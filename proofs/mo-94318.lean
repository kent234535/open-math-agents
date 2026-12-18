import OMAStatements.S_mo_94318
import Mathlib.Init

open OMA.S_mo_94318

/-!
# Proof of mo-94318: KLT Fano Varieties with a Normal Anticanonical Element

Complete first-principles proof with zero `Classical.choice`:
1. Toric fan of `P(1, ..., 1, n)`: primitive linear relation, strict convexity
   of `-K_X`, unimodularity of the `d` smooth charts, and non-smoothness of
   the `1/n (1, ..., 1)` quotient vertex.
2. Exact toric discrepancy criterion on `sigma_0`: universal KLT and the exact
   canonical dichotomy (`canonical <-> n <= d`).
3. Anticanonical monomial structure and exact adjunction discrepancy `-1`.
4. Over any characteristic-zero integral domain with decidable equality:
   Horner/Ruffini polynomial root bound, finite singular locus bound
   `<= (n + 1)^d`, dimension dichotomy (`d = 2` vs `d >= 3`), and explicit `d = 3`
   non-degeneracy.
-/

/-! ## Section 1: Elementary Integer and `sumFin` Lemmas -/

private theorem ofNat_zero : Int.ofNat 0 = 0 := rfl
private theorem ofNat_one : Int.ofNat 1 = 1 := rfl
private theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
private theorem ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private theorem ofNat_nonneg (a : Nat) : (0 : Int) ≤ Int.ofNat a := Int.natCast_nonneg a
private theorem ofNat_le_iff {a b : Nat} : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := Int.ofNat_le
private theorem ofNat_lt_iff {a b : Nat} : Int.ofNat a < Int.ofNat b ↔ a < b := Int.ofNat_lt
private theorem sumFin_succ {d : Nat} (f : Fin (d + 1) → Int) :
    sumFin (d + 1) f =
      sumFin d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨d, Nat.lt_succ_self d⟩ := rfl

private theorem sumFin_zero (d : Nat) : sumFin d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [sumFin]
    rw [ih, Int.zero_add]

private theorem sumFin_congr {d : Nat} {f g : Fin d → Int} (h : ∀ i : Fin d, f i = g i) :
    sumFin d f = sumFin d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨d, Nat.lt_succ_self d⟩]

private theorem sumFin_add {d : Nat} (f g : Fin d → Int) :
    sumFin d (fun i => f i + g i) = sumFin d f + sumFin d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_const (d : Nat) (c : Int) :
    sumFin d (fun _ => c) = Int.ofNat d * c := by
  induction d with
  | zero => simp only [sumFin, ofNat_zero, Int.zero_mul]
  | succ d ih =>
    dsimp only [sumFin]
    rw [ih, ofNat_add, ofNat_one, Int.add_mul, Int.one_mul]

private theorem sumFin_nonneg {d : Nat} {f : Fin d → Int} (h : ∀ i : Fin d, 0 ≤ f i) :
    0 ≤ sumFin d f := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ d ih =>
    dsimp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨d, Nat.lt_succ_self d⟩
    omega

private theorem sumFin_ge_of_elem {d : Nat} {f : Fin d → Int} (h : ∀ i : Fin d, 0 ≤ f i)
    (i0 : Fin d) : f i0 ≤ sumFin d f := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ i0.isLt)
  | succ d ih =>
    dsimp only [sumFin]
    by_cases hlt : i0.val < d
    · have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i0.val, hlt⟩
      have h2 := h ⟨d, Nat.lt_succ_self d⟩
      have heq : (⟨i0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (d + 1)) = i0 := Fin.ext rfl
      rw [heq] at h1
      omega
    · have heq : i0 = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := i0.isLt; dsimp only; omega)
      rw [heq]
      have h1 := sumFin_nonneg (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega

private theorem sumFin_ge_const {d : Nat} {f : Fin d → Int} (c : Int)
    (h : ∀ i : Fin d, c ≤ f i) : Int.ofNat d * c ≤ sumFin d f := by
  induction d with
  | zero =>
    simp only [sumFin, ofNat_zero, Int.zero_mul]
    exact Int.le_refl 0
  | succ d ih =>
    dsimp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨d, Nat.lt_succ_self d⟩
    rw [ofNat_add, ofNat_one, Int.add_mul, Int.one_mul]
    omega

private theorem sumFin_ite_eq {d : Nat} (k : Nat) (hk : k < d) (c : Int) :
    sumFin d (fun i => if i.val == k then c else 0) = c := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ d ih =>
    dsimp only [sumFin]
    by_cases hlt : k < d
    · have hne : (d == k) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      exact ih hlt
    · have heq : d = k := by omega
      have hbt : (d == k) = true := beq_iff_eq.mpr heq
      simp only [hbt, ↓reduceIte]
      have hz : sumFin d (fun i => if i.val == k then c else 0) = sumFin d (fun _ => 0) := by
        apply sumFin_congr
        intro i
        have hne : (i.val == k) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [hz, sumFin_zero, Int.zero_add]

private theorem sumFin_ite_eq_const {d : Nat} (k : Nat) (hk : k < d) (a b : Int) :
    sumFin d (fun i => if i.val == k then a else b) = a + Int.ofNat (d - 1) * b := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ d ih =>
    dsimp only [sumFin]
    by_cases hlt : k < d
    · have hne : (d == k) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hlt]
      have hsub : d + 1 - 1 = (d - 1) + 1 := by omega
      rw [hsub, ofNat_add, ofNat_one, Int.add_mul, Int.one_mul]
      omega
    · have heq : d = k := by omega
      have hbt : (d == k) = true := beq_iff_eq.mpr heq
      simp only [hbt, ↓reduceIte]
      have hc : sumFin d (fun i => if i.val == k then a else b) = sumFin d (fun _ => b) := by
        apply sumFin_congr
        intro i
        have hne : (i.val == k) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [hc, sumFin_const, Nat.add_sub_cancel]
      omega

private theorem sumFin_succ_left (d : Nat) (f : Fin (d + 1) → Int) :
    sumFin (d + 1) f = f ⟨0, Nat.zero_lt_succ d⟩ +
      sumFin d (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction d with
  | zero =>
    dsimp only [sumFin]
    rw [Int.zero_add, Int.add_zero]
  | succ d ih =>
    rw [sumFin_succ, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_assoc]
    rfl

/-! ## Section 2: Part 1 — Toric Fan of `P(1, ..., 1, n)` -/

private theorem rayVec_zero_eq (d n : Nat) (k : Fin d) :
    rayVec d n ⟨0, Nat.zero_lt_succ d⟩ k = if k.val + 1 == d then -1 else 0 := rfl

private theorem rayVec_last_eq (d n : Nat) (hd : 1 ≤ d) (k : Fin d) :
    rayVec d n ⟨d, Nat.lt_succ_self d⟩ k = if k.val + 1 == d then Int.ofNat n else -1 := by
  dsimp only [rayVec]
  have h0 : (d == 0) = false := beq_false_of_ne (by omega)
  have hd' : (d == d) = true := beq_iff_eq.mpr rfl
  simp only [h0, hd', Bool.false_eq_true, ↓reduceIte]

private theorem rayVec_mid_eq (d n : Nat) (i : Fin (d + 1)) (h0 : i.val ≠ 0) (hd : i.val ≠ d)
    (k : Fin d) :
    rayVec d n i k = if k.val + 1 == i.val then 1 else 0 := by
  dsimp only [rayVec]
  have hb0 : (i.val == 0) = false := beq_false_of_ne h0
  have hbd : (i.val == d) = false := beq_false_of_ne hd
  simp only [hb0, hbd, Bool.false_eq_true, ↓reduceIte]

private theorem part1_ray_relation (d n : Nat) (hd : 2 ≤ d) :
    ∀ k : Fin d,
      Int.ofNat n * rayVec d n ⟨0, Nat.zero_lt_succ d⟩ k +
      sumFin d (fun j => rayVec d n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ k) = 0 := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ d' =>
    intro k
    dsimp only [sumFin]
    rw [rayVec_zero_eq, rayVec_last_eq (d' + 1) n (by omega)]
    by_cases hk : k.val = d'
    · have hbt : (k.val + 1 == d' + 1) = true := beq_iff_eq.mpr (by omega)
      simp only [hbt, ↓reduceIte]
      have hz : sumFin d' (fun j => rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ k) =
          sumFin d' (fun _ => 0) := by
        apply sumFin_congr
        intro j
        rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
        have hne : (k.val + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [hz, sumFin_zero, Int.zero_add]
      have hneg : Int.ofNat n * (-1 : Int) = -(Int.ofNat n) := by omega
      rw [hneg]
      omega
    · have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      have h1 : sumFin d' (fun j => rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ k) =
          sumFin d' (fun j => if j.val == k.val then 1 else 0) := by
        apply sumFin_congr
        intro j
        rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
        by_cases hjk : j.val = k.val
        · have h1' : (k.val + 1 == j.val + 1) = true := beq_iff_eq.mpr (by omega)
          have h2' : (j.val == k.val) = true := beq_iff_eq.mpr hjk
          simp only [h1', h2', ↓reduceIte]
        · have h1' : (k.val + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
          have h2' : (j.val == k.val) = false := beq_false_of_ne hjk
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
      rw [h1, sumFin_ite_eq k.val (by omega) 1]
      omega

private theorem part1_strict_convex (d n : Nat) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∀ i : Fin (d + 1),
      (∀ j : Fin (d + 1), j ≠ i → dotInt (mCone d n i) (rayVec d n j) = coneDenom n i) ∧
      dotInt (mCone d n i) (rayVec d n i) < coneDenom n i := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ d' =>
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ (d' + 1)⟩ := Fin.ext hi0
      subst hi
      have hden : coneDenom n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ = Int.ofNat n := rfl
      rw [hden]
      have hm : ∀ k : Fin (d' + 1),
          mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ k =
          if k.val + 1 == d' + 1 then Int.ofNat (d' + 1) else Int.ofNat n := fun _ => rfl
      refine ⟨?_, ?_⟩
      · intro j hji
        have hj0 : j.val ≠ 0 := fun h => hji (Fin.ext h)
        dsimp only [dotInt, sumFin]
        by_cases hjd : j.val = d' + 1
        · have hj : j = ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ := Fin.ext hjd
          subst hj
          have hlast : mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ *
              rayVec (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ =
              Int.ofNat (d' + 1) * Int.ofNat n := by
            rw [hm, rayVec_last_eq (d' + 1) n (by omega)]
            have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
            simp only [hbt, ↓reduceIte]
          have hinit : sumFin d' (fun k =>
                mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                rayVec (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
              sumFin d' (fun _ => -(Int.ofNat n)) := by
            apply sumFin_congr
            intro k
            rw [hm, rayVec_last_eq (d' + 1) n (by omega)]
            have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            omega
          rw [hlast, hinit, sumFin_const, ofNat_add, ofNat_one, Int.add_mul, Int.one_mul,
              Int.mul_neg]
          omega
        · have hlast : mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ *
              rayVec (d' + 1) n j ⟨d', Nat.lt_succ_self d'⟩ = 0 := by
            rw [rayVec_mid_eq (d' + 1) n j hj0 hjd]
            have hbf : (d' + 1 == j.val) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          have hinit : sumFin d' (fun k =>
                mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                rayVec (d' + 1) n j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
              sumFin d' (fun k => if k.val == j.val - 1 then Int.ofNat n else 0) := by
            apply sumFin_congr
            intro k
            rw [hm, rayVec_mid_eq (d' + 1) n j hj0 hjd]
            have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            by_cases hkj : k.val = j.val - 1
            · have h1 : (k.val + 1 == j.val) = true := beq_iff_eq.mpr (by omega)
              have h2 : (k.val == j.val - 1) = true := beq_iff_eq.mpr hkj
              simp only [h1, h2, ↓reduceIte, Int.mul_one]
            · have h1 : (k.val + 1 == j.val) = false := beq_false_of_ne (by omega)
              have h2 : (k.val == j.val - 1) = false := beq_false_of_ne hkj
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          rw [hlast, hinit, Int.add_zero, sumFin_ite_eq (j.val - 1) (by omega) (Int.ofNat n)]
      · dsimp only [dotInt, sumFin]
        have hlast : mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ *
            rayVec (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ =
            -(Int.ofNat (d' + 1)) := by
          rw [hm, rayVec_zero_eq]
          have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
          simp only [hbt, ↓reduceIte]
          omega
        have hinit : sumFin d' (fun k =>
              mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
              rayVec (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
            sumFin d' (fun _ => 0) := by
          apply sumFin_congr
          intro k
          rw [rayVec_zero_eq]
          have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        rw [hlast, hinit, sumFin_zero, Int.zero_add]
        have h1 : (0 : Int) < Int.ofNat (d' + 1) := ofNat_lt_iff.mpr (Nat.zero_lt_succ d')
        have h2 : (0 : Int) < Int.ofNat n := ofNat_lt_iff.mpr hn
        omega
    · have hden : coneDenom n i = 1 := by
        dsimp only [coneDenom]
        have hbf : (i.val == 0) = false := beq_false_of_ne hi0
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hden]
      by_cases hid : i.val = d' + 1
      · have hi : i = ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ := Fin.ext hid
        subst hi
        have hm : ∀ k : Fin (d' + 1),
            mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ k =
            if k.val + 1 == d' + 1 then -1 else 1 := by
          intro k
          dsimp only [mCone]
          have h0 : (d' + 1 == 0) = false := beq_false_of_ne (by omega)
          have h1 : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro j hji
          have hjd : j.val ≠ d' + 1 := fun h => hji (Fin.ext h)
          dsimp only [dotInt, sumFin]
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, Nat.zero_lt_succ (d' + 1)⟩ := Fin.ext hj0
            subst hj
            have hlast : mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ *
                rayVec (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ = 1 := by
              rw [hm, rayVec_zero_eq]
              have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
              simp only [hbt, ↓reduceIte]; rfl
            have hinit : sumFin d' (fun k =>
                  mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                  rayVec (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
                sumFin d' (fun _ => 0) := by
              apply sumFin_congr
              intro k
              rw [rayVec_zero_eq]
              have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            rw [hlast, hinit, sumFin_zero, Int.zero_add]
          · have hlast : mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ *
                rayVec (d' + 1) n j ⟨d', Nat.lt_succ_self d'⟩ = 0 := by
              rw [rayVec_mid_eq (d' + 1) n j hj0 hjd]
              have hbf : (d' + 1 == j.val) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            have hinit : sumFin d' (fun k =>
                  mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                  rayVec (d' + 1) n j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
                sumFin d' (fun k => if k.val == j.val - 1 then 1 else 0) := by
              apply sumFin_congr
              intro k
              rw [hm, rayVec_mid_eq (d' + 1) n j hj0 hjd]
              have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
              by_cases hkj : k.val = j.val - 1
              · have h1 : (k.val + 1 == j.val) = true := beq_iff_eq.mpr (by omega)
                have h2 : (k.val == j.val - 1) = true := beq_iff_eq.mpr hkj
                simp only [h1, h2, ↓reduceIte]
              · have h1 : (k.val + 1 == j.val) = false := beq_false_of_ne (by omega)
                have h2 : (k.val == j.val - 1) = false := beq_false_of_ne hkj
                simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
            rw [hlast, hinit, Int.add_zero, sumFin_ite_eq (j.val - 1) (by omega) 1]
        · dsimp only [dotInt, sumFin]
          have hlast : mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ *
              rayVec (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ =
              -(Int.ofNat n) := by
            rw [hm, rayVec_last_eq (d' + 1) n (by omega)]
            have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
            simp only [hbt, ↓reduceIte]; omega
          have hinit : sumFin d' (fun k =>
                mCone (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                rayVec (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
              sumFin d' (fun _ => -1) := by
            apply sumFin_congr
            intro k
            rw [hm, rayVec_last_eq (d' + 1) n (by omega)]
            have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rfl
          rw [hlast, hinit, sumFin_const]
          have h1 : Int.ofNat d' * (-1 : Int) = -(Int.ofNat d') := by omega
          have h2 : (0 : Int) ≤ Int.ofNat d' := ofNat_nonneg d'
          have h3 : (0 : Int) < Int.ofNat n := ofNat_lt_iff.mpr hn
          rw [h1]
          omega
      · have hm : ∀ k : Fin (d' + 1),
            mCone (d' + 1) n i k =
            if k.val + 1 == d' + 1 then -1
            else if k.val + 1 == i.val then -(Int.ofNat n + Int.ofNat (d' + 1) - 1)
            else 1 := by
          intro k
          dsimp only [mCone]
          have h0 : (i.val == 0) = false := beq_false_of_ne hi0
          have h1 : (i.val == d' + 1) = false := beq_false_of_ne hid
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro j hji
          dsimp only [dotInt, sumFin]
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, Nat.zero_lt_succ (d' + 1)⟩ := Fin.ext hj0
            subst hj
            have hlast : mCone (d' + 1) n i ⟨d', Nat.lt_succ_self d'⟩ *
                rayVec (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ = 1 := by
              rw [hm, rayVec_zero_eq]
              have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
              simp only [hbt, ↓reduceIte]; rfl
            have hinit : sumFin d' (fun k =>
                  mCone (d' + 1) n i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                  rayVec (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
                sumFin d' (fun _ => 0) := by
              apply sumFin_congr
              intro k
              rw [rayVec_zero_eq]
              have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            rw [hlast, hinit, sumFin_zero, Int.zero_add]
          · by_cases hjd : j.val = d' + 1
            · have hj : j = ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ := Fin.ext hjd
              subst hj
              have hlast : mCone (d' + 1) n i ⟨d', Nat.lt_succ_self d'⟩ *
                  rayVec (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ =
                  -(Int.ofNat n) := by
                rw [hm, rayVec_last_eq (d' + 1) n (by omega)]
                have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
                simp only [hbt, ↓reduceIte]; omega
              have hinit : sumFin d' (fun k =>
                    mCone (d' + 1) n i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                    rayVec (d' + 1) n ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
                  sumFin d' (fun k =>
                    if k.val == i.val - 1 then (Int.ofNat n + Int.ofNat (d' + 1) - 1) else -1) := by
                apply sumFin_congr
                intro k
                rw [hm, rayVec_last_eq (d' + 1) n (by omega)]
                have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                by_cases hki : k.val = i.val - 1
                · have h1 : (k.val + 1 == i.val) = true := beq_iff_eq.mpr (by omega)
                  have h2 : (k.val == i.val - 1) = true := beq_iff_eq.mpr hki
                  simp only [h1, h2, ↓reduceIte]; omega
                · have h1 : (k.val + 1 == i.val) = false := beq_false_of_ne (by omega)
                  have h2 : (k.val == i.val - 1) = false := beq_false_of_ne hki
                  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl
              rw [hlast, hinit, sumFin_ite_eq_const (i.val - 1) (by omega)]
              have h1 : Int.ofNat (d' - 1) * (-1 : Int) = -(Int.ofNat (d' - 1)) := by omega
              have h2 : Int.ofNat (d' + 1) = Int.ofNat (d' - 1) + 2 := by
                have : d' + 1 = (d' - 1) + 2 := by omega
                rw [this, ofNat_add]; rfl
              rw [h1, h2]
              omega
            · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              have hlast : mCone (d' + 1) n i ⟨d', Nat.lt_succ_self d'⟩ *
                  rayVec (d' + 1) n j ⟨d', Nat.lt_succ_self d'⟩ = 0 := by
                rw [rayVec_mid_eq (d' + 1) n j hj0 hjd]
                have hbf : (d' + 1 == j.val) = false := beq_false_of_ne (by omega)
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
              have hinit : sumFin d' (fun k =>
                    mCone (d' + 1) n i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                    rayVec (d' + 1) n j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
                  sumFin d' (fun k => if k.val == j.val - 1 then 1 else 0) := by
                apply sumFin_congr
                intro k
                rw [hm, rayVec_mid_eq (d' + 1) n j hj0 hjd]
                have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                by_cases hkj : k.val = j.val - 1
                · have h1 : (k.val + 1 == j.val) = true := beq_iff_eq.mpr (by omega)
                  have h2 : (k.val == j.val - 1) = true := beq_iff_eq.mpr hkj
                  have h3 : (k.val + 1 == i.val) = false := beq_false_of_ne (by omega)
                  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
                · have h1 : (k.val + 1 == j.val) = false := beq_false_of_ne (by omega)
                  have h2 : (k.val == j.val - 1) = false := beq_false_of_ne hkj
                  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
              rw [hlast, hinit, Int.add_zero, sumFin_ite_eq (j.val - 1) (by omega) 1]
        · dsimp only [dotInt, sumFin]
          have hlast : mCone (d' + 1) n i ⟨d', Nat.lt_succ_self d'⟩ *
              rayVec (d' + 1) n i ⟨d', Nat.lt_succ_self d'⟩ = 0 := by
            rw [rayVec_mid_eq (d' + 1) n i hi0 hid]
            have hbf : (d' + 1 == i.val) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          have hinit : sumFin d' (fun k =>
                mCone (d' + 1) n i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                rayVec (d' + 1) n i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
              sumFin d' (fun k =>
                if k.val == i.val - 1 then -(Int.ofNat n + Int.ofNat (d' + 1) - 1) else 0) := by
            apply sumFin_congr
            intro k
            rw [hm, rayVec_mid_eq (d' + 1) n i hi0 hid]
            have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            by_cases hki : k.val = i.val - 1
            · have h1 : (k.val + 1 == i.val) = true := beq_iff_eq.mpr (by omega)
              have h2 : (k.val == i.val - 1) = true := beq_iff_eq.mpr hki
              simp only [h1, h2, ↓reduceIte, Int.mul_one]
            · have h1 : (k.val + 1 == i.val) = false := beq_false_of_ne (by omega)
              have h2 : (k.val == i.val - 1) = false := beq_false_of_ne hki
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          rw [hlast, hinit, Int.add_zero, sumFin_ite_eq (i.val - 1) (by omega)]
          have h1 : (2 : Int) ≤ Int.ofNat (d' + 1) := ofNat_le_iff.mpr hd
          have h2 : (1 : Int) ≤ Int.ofNat n := ofNat_le_iff.mpr hn
          omega

private theorem part1_smooth_cones (d n : Nat) (hd : 2 ≤ d) :
    ∀ i : Fin (d + 1), i.val ≠ 0 → ∀ w : Fin d → Int, InConeZSpan d n i w := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ d' =>
    intro i hi0 w
    by_cases hid : i.val = d' + 1
    · have hi : i = ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ := Fin.ext hid
      subst hi
      let c : Fin (d' + 2) → Int := fun j =>
        if j.val == 0 then -w ⟨d', Nat.lt_succ_self d'⟩
        else if hlt : j.val < d' + 1 then w ⟨j.val - 1, by omega⟩
        else 0
      refine ⟨c, ?_, ?_⟩
      · dsimp only [c]
        have h0 : (d' + 1 == 0) = false := beq_false_of_ne (by omega)
        have h1 : ¬ (d' + 1 < d' + 1) := Nat.lt_irrefl _
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      · intro k
        rw [sumFin_succ_left (d' + 1)]
        dsimp only [sumFin]
        have hc0 : c ⟨0, Nat.zero_lt_succ (d' + 1)⟩ = -w ⟨d', Nat.lt_succ_self d'⟩ := rfl
        have hcd : c ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ = 0 := by
          dsimp only [c]
          have h0 : (d' + 1 == 0) = false := beq_false_of_ne (by omega)
          have h1 : ¬ (d' + 1 < d' + 1) := Nat.lt_irrefl _
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        rw [hc0, hcd, Int.zero_mul, Int.add_zero, rayVec_zero_eq]
        by_cases hk : k.val = d'
        · have hkeq : k = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext hk
          subst hkeq
          have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
          simp only [hbt, ↓reduceIte]
          have hz : sumFin d' (fun j =>
                c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ *
                rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩
                  ⟨d', Nat.lt_succ_self d'⟩) = sumFin d' (fun _ => 0) := by
            apply sumFin_congr
            intro j
            rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
            have hbf : (d' + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          rw [hz, sumFin_zero, Int.add_zero]
          omega
        · have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
          have h1 : sumFin d' (fun j =>
                c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ *
                rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ k) =
              sumFin d' (fun j => if j.val == k.val then w k else 0) := by
            apply sumFin_congr
            intro j
            rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
            by_cases hjk : j.val = k.val
            · have hb1 : (k.val + 1 == j.val + 1) = true := beq_iff_eq.mpr (by omega)
              have hb2 : (j.val == k.val) = true := beq_iff_eq.mpr hjk
              simp only [hb1, hb2, ↓reduceIte, Int.mul_one]
              dsimp only [c]
              have h0 : (j.val + 1 == 0) = false := beq_false_of_ne (by omega)
              have hlt : j.val + 1 < d' + 1 := by omega
              simp only [h0, hlt, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · have hb1 : (k.val + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
              have hb2 : (j.val == k.val) = false := beq_false_of_ne hjk
              simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          rw [h1, sumFin_ite_eq k.val (by omega) (w k)]
    · have hi_lt : i.val - 1 < d' + 1 := by omega
      let wi := w ⟨i.val - 1, hi_lt⟩
      let wl := w ⟨d', Nat.lt_succ_self d'⟩
      let c : Fin (d' + 2) → Int := fun j =>
        if j.val == 0 then -(Int.ofNat n * wi) - wl
        else if j.val == i.val then 0
        else if hlt : j.val < d' + 1 then w ⟨j.val - 1, by omega⟩ - wi
        else -wi
      refine ⟨c, ?_, ?_⟩
      · dsimp only [c]
        have h0 : (i.val == 0) = false := beq_false_of_ne hi0
        have h1 : (i.val == i.val) = true := beq_iff_eq.mpr rfl
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      · intro k
        rw [sumFin_succ_left (d' + 1)]
        dsimp only [sumFin]
        have hc0 : c ⟨0, Nat.zero_lt_succ (d' + 1)⟩ = -(Int.ofNat n * wi) - wl := rfl
        have hcd : c ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩ = -wi := by
          dsimp only [c]
          have h0 : (d' + 1 == 0) = false := beq_false_of_ne (by omega)
          have h1 : (d' + 1 == i.val) = false := beq_false_of_ne (by omega)
          have h2 : ¬ (d' + 1 < d' + 1) := Nat.lt_irrefl _
          simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        rw [hc0, hcd, rayVec_zero_eq, rayVec_last_eq (d' + 1) n (by omega)]
        by_cases hk : k.val = d'
        · have hkeq : k = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext hk
          subst hkeq
          have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
          simp only [hbt, ↓reduceIte]
          have hz : sumFin d' (fun j =>
                c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ *
                rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩
                  ⟨d', Nat.lt_succ_self d'⟩) = sumFin d' (fun _ => 0) := by
            apply sumFin_congr
            intro j
            rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
            have hbf : (d' + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
          rw [hz, sumFin_zero, Int.zero_add]
          have hmul : (-wi) * Int.ofNat n = -(Int.ofNat n * wi) := by
            rw [Int.neg_mul, Int.mul_comm]
          rw [hmul]
          have : (-(Int.ofNat n * wi) - wl) * (-1 : Int) = Int.ofNat n * wi + wl := by omega
          rw [this]
          omega
        · have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
          by_cases hki : k.val + 1 = i.val
          · have hkeq : k = ⟨i.val - 1, hi_lt⟩ := Fin.ext (by dsimp only; omega)
            have hz : sumFin d' (fun j =>
                  c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ *
                  rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ k) =
                sumFin d' (fun _ => 0) := by
              apply sumFin_congr
              intro j
              rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
              by_cases hji : j.val + 1 = i.val
              · have hcj : c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ = 0 := by
                  dsimp only [c]
                  have h0 : (j.val + 1 == 0) = false := beq_false_of_ne (by omega)
                  have h1 : (j.val + 1 == i.val) = true := beq_iff_eq.mpr hji
                  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
                rw [hcj, Int.zero_mul]
              · have hne : (k.val + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            rw [hz, sumFin_zero, Int.zero_add, hkeq]
            dsimp only [wi]
            omega
          · have h1 : sumFin d' (fun j =>
                  c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ *
                  rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ k) =
                sumFin d' (fun j => if j.val == k.val then w k - wi else 0) := by
              apply sumFin_congr
              intro j
              rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
              by_cases hjk : j.val = k.val
              · have hb1 : (k.val + 1 == j.val + 1) = true := beq_iff_eq.mpr (by omega)
                have hb2 : (j.val == k.val) = true := beq_iff_eq.mpr hjk
                simp only [hb1, hb2, ↓reduceIte, Int.mul_one]
                dsimp only [c]
                have h0 : (j.val + 1 == 0) = false := beq_false_of_ne (by omega)
                have h1' : (j.val + 1 == i.val) = false := beq_false_of_ne (by omega)
                have hlt : j.val + 1 < d' + 1 := by omega
                simp only [h0, h1', hlt, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                have hfe : (⟨j.val + 1 - 1, by omega⟩ : Fin (d' + 1)) = k := Fin.ext (by dsimp only; omega)
                rw [hfe]
              · have hb1 : (k.val + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
                have hb2 : (j.val == k.val) = false := beq_false_of_ne hjk
                simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            rw [h1, sumFin_ite_eq k.val (by omega) (w k - wi)]
            omega

private theorem part1_sigma0_nonsmooth (d n : Nat) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (∀ k : Fin d,
      Int.ofNat n * blowupRay d k =
      sumFin d (fun j => rayVec d n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ k)) ∧
    ¬ InConeZSpan d n ⟨0, Nat.zero_lt_succ d⟩ (blowupRay d) := by
  refine ⟨?_, ?_⟩
  · intro k
    have hrel := part1_ray_relation d n hd k
    have hneg : rayVec d n ⟨0, Nat.zero_lt_succ d⟩ k = -(blowupRay d k) := by
      dsimp only [rayVec, blowupRay]
      rcases Bool.eq_false_or_eq_true (k.val + 1 == d) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] <;> rfl
    rw [hneg, Int.mul_neg] at hrel
    omega
  · rintro ⟨c, hc0, hspan⟩
    cases d with
    | zero => exact False.elim (by omega)
    | succ d' =>
      have hlast := hspan ⟨d', Nat.lt_succ_self d'⟩
      rw [sumFin_succ_left (d' + 1)] at hlast
      dsimp only [sumFin] at hlast
      rw [hc0, Int.zero_mul, Int.zero_add, rayVec_last_eq (d' + 1) n (by omega)] at hlast
      have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
      have hbr : blowupRay (d' + 1) ⟨d', Nat.lt_succ_self d'⟩ = 1 := by
        dsimp only [blowupRay]; simp only [hbt, ↓reduceIte]
      have hz : sumFin d' (fun j =>
            c ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ *
            rayVec (d' + 1) n ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩
              ⟨d', Nat.lt_succ_self d'⟩) = sumFin d' (fun _ => 0) := by
        apply sumFin_congr
        intro j
        rw [rayVec_mid_eq (d' + 1) n _ (Nat.succ_ne_zero j.val) (Nat.ne_of_lt (Nat.succ_lt_succ j.isLt))]
        have hbf : (d' + 1 == j.val + 1) = false := beq_false_of_ne (by omega)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [hz, sumFin_zero, Int.zero_add, hbr] at hlast
      simp only [hbt, ↓reduceIte] at hlast
      let a := c ⟨d' + 1, Nat.lt_succ_self (d' + 1)⟩
      have ha : a * Int.ofNat n = 1 := hlast
      have hn2 : (2 : Int) ≤ Int.ofNat n := ofNat_le_iff.mpr hn
      by_cases hpos : 1 ≤ a
      · have hle : 1 * Int.ofNat n ≤ a * Int.ofNat n :=
          Int.mul_le_mul_of_nonneg_right hpos (ofNat_nonneg n)
        rw [Int.one_mul, ha] at hle
        omega
      · have hle0 : a ≤ 0 := by omega
        have hle : a * Int.ofNat n ≤ 0 * Int.ofNat n :=
          Int.mul_le_mul_of_nonneg_right hle0 (ofNat_nonneg n)
        rw [Int.zero_mul, ha] at hle
        omega

/-! ## Section 3: Part 2 — Exact KLT vs. Canonical Dichotomy -/

private theorem scaledLogDiscrep_expand (d' n : Nat) (w : Fin (d' + 1) → Int) :
    scaledLogDiscrep (d' + 1) n w =
    sumFin d' (fun k =>
      Int.ofNat n * w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + w ⟨d', Nat.lt_succ_self d'⟩) +
    w ⟨d', Nat.lt_succ_self d'⟩ := by
  dsimp only [scaledLogDiscrep, dotInt, sumFin]
  have hlast : mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨d', Nat.lt_succ_self d'⟩ =
      Int.ofNat (d' + 1) := by
    dsimp only [mCone]
    have h0 : (0 == 0) = true := rfl
    have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
    simp only [h0, hbt, ↓reduceIte]
  have hinit : sumFin d' (fun k =>
        mCone (d' + 1) n ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
        w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
      sumFin d' (fun k => Int.ofNat n * w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
    apply sumFin_congr
    intro k
    dsimp only [mCone]
    have h0 : (0 == 0) = true := rfl
    have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
    simp only [h0, hbf, Bool.false_eq_true, ↓reduceIte]
  rw [hlast, hinit, sumFin_add, sumFin_const, ofNat_add, ofNat_one, Int.add_mul, Int.one_mul]
  omega

private theorem part2_klt_bound (d n : Nat) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (w : Fin d → Int) (hcone : InSigma0 d n w) (hnz : NonZeroVec w) :
    min (Int.ofNat n) (Int.ofNat d) ≤ scaledLogDiscrep d n w ∧
    0 < scaledLogDiscrep d n w := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ d' =>
    rcases hcone with ⟨hlast_nn, hcoord_nn⟩
    have hwl_nn : 0 ≤ w ⟨d', Nat.lt_succ_self d'⟩ := hlast_nn ⟨d', Nat.lt_succ_self d'⟩ rfl
    have hterm_nn : ∀ k : Fin d',
        0 ≤ Int.ofNat n * w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + w ⟨d', Nat.lt_succ_self d'⟩ :=
      fun k => hcoord_nn ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ⟨d', Nat.lt_succ_self d'⟩
        (Nat.succ_lt_succ k.isLt) rfl
    have hge : min (Int.ofNat n) (Int.ofNat (d' + 1)) ≤ scaledLogDiscrep (d' + 1) n w := by
      rw [scaledLogDiscrep_expand]
      by_cases hwl0 : w ⟨d', Nat.lt_succ_self d'⟩ = 0
      · rcases hnz with ⟨k0, hk0⟩
        have hk0_lt : k0.val < d' := by
          by_cases hlt' : k0.val < d'
          · exact hlt'
          · have : k0 = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext (by have := k0.isLt; dsimp only; omega)
            rw [this] at hk0
            exact False.elim (hk0 hwl0)
        have hk0_nn : 0 ≤ Int.ofNat n * w k0 := by
          have := hterm_nn ⟨k0.val, hk0_lt⟩
          have heq : (⟨k0.val, Nat.lt_succ_of_lt hk0_lt⟩ : Fin (d' + 1)) = k0 := Fin.ext rfl
          rw [heq, hwl0, Int.add_zero] at this
          exact this
        have hn_pos : (0 : Int) < Int.ofNat n := ofNat_lt_iff.mpr hn
        have hwk0_pos : 1 ≤ w k0 := by
          by_cases hpos : 1 ≤ w k0
          · exact hpos
          · have hlt0 : w k0 ≤ -1 := by omega
            have hmul : w k0 * Int.ofNat n ≤ (-1 : Int) * Int.ofNat n :=
              Int.mul_le_mul_of_nonneg_right hlt0 (ofNat_nonneg n)
            rw [Int.mul_comm] at hmul
            omega
        have hk0_ge_n : Int.ofNat n ≤
            Int.ofNat n * w ⟨k0.val, Nat.lt_succ_of_lt hk0_lt⟩ + w ⟨d', Nat.lt_succ_self d'⟩ := by
          have heq : (⟨k0.val, Nat.lt_succ_of_lt hk0_lt⟩ : Fin (d' + 1)) = k0 := Fin.ext rfl
          rw [heq, hwl0, Int.add_zero]
          have := Int.mul_le_mul_of_nonneg_left hwk0_pos (ofNat_nonneg n)
          rw [Int.mul_one] at this
          exact this
        have hsum_ge := sumFin_ge_of_elem hterm_nn ⟨k0.val, hk0_lt⟩
        have hmin : min (Int.ofNat n) (Int.ofNat (d' + 1)) ≤ Int.ofNat n := Int.min_le_left _ _
        have htriv : (⟨(⟨k0.val, hk0_lt⟩ : Fin d').val, Nat.lt_succ_of_lt (⟨k0.val, hk0_lt⟩ : Fin d').isLt⟩ : Fin (d' + 1)) =
            ⟨k0.val, Nat.lt_succ_of_lt hk0_lt⟩ := rfl
        rw [htriv] at hsum_ge
        rw [hwl0] at hsum_ge hk0_ge_n ⊢
        rw [Int.add_zero]
        omega
      · have hwl_pos : 1 ≤ w ⟨d', Nat.lt_succ_self d'⟩ := by omega
        let m : Nat := (w ⟨d', Nat.lt_succ_self d'⟩).toNat
        have hm_eq : Int.ofNat m = w ⟨d', Nat.lt_succ_self d'⟩ := Int.toNat_of_nonneg hwl_nn
        have hm_pos : 1 ≤ m := ofNat_le_iff.mp (by rw [hm_eq]; exact hwl_pos)
        let q : Nat := m / n
        let r : Nat := m % n
        have hdiv : n * q + r = m := Nat.div_add_mod m n
        have hr_lt : r < n := Nat.mod_lt m (by omega)
        by_cases hr0 : r = 0
        · have hq_pos : 1 ≤ q := by
            by_cases hq0 : q = 0
            · rw [hq0, hr0, Nat.mul_zero, Nat.add_zero] at hdiv; omega
            · exact Nat.pos_of_ne_zero hq0
          have hm_mul : w ⟨d', Nat.lt_succ_self d'⟩ = Int.ofNat n * Int.ofNat q := by
            rw [← hm_eq, ← hdiv, hr0, Nat.add_zero, ofNat_mul]
          have hwl_ge_n : Int.ofNat n ≤ w ⟨d', Nat.lt_succ_self d'⟩ := by
            rw [hm_mul]
            have := Int.mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hq_pos) (ofNat_nonneg n)
            rw [ofNat_one, Int.mul_one] at this
            exact this
          have hsum_nn := sumFin_nonneg hterm_nn
          have hmin : min (Int.ofNat n) (Int.ofNat (d' + 1)) ≤ Int.ofNat n := Int.min_le_left _ _
          omega
        · have hr_pos : 1 ≤ r := by omega
          have hwl_eq : w ⟨d', Nat.lt_succ_self d'⟩ = Int.ofNat n * Int.ofNat q + Int.ofNat r := by
            rw [← hm_eq, ← hdiv, ofNat_add, ofNat_mul]
          have hterm_ge_r : ∀ k : Fin d',
              Int.ofNat r ≤
                Int.ofNat n * w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + w ⟨d', Nat.lt_succ_self d'⟩ := by
            intro k
            have hk_nn := hterm_nn k
            rw [hwl_eq] at hk_nn ⊢
            have hr_lt_int : Int.ofNat r < Int.ofNat n := ofNat_lt_iff.mpr hr_lt
            have hsum_nn : 0 ≤ w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + Int.ofNat q := by
              by_cases hnn : 0 ≤ w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + Int.ofNat q
              · exact hnn
              · have hle1 : w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + Int.ofNat q ≤ -1 := by omega
                have hmul := Int.mul_le_mul_of_nonneg_left hle1 (ofNat_nonneg n)
                rw [Int.mul_add] at hmul
                omega
            have hmul := Int.mul_le_mul_of_nonneg_left hsum_nn (ofNat_nonneg n)
            rw [Int.mul_add, Int.mul_zero] at hmul
            omega
          have hsum_ge := sumFin_ge_const (Int.ofNat r) hterm_ge_r
          have hwl_ge_r : Int.ofNat r ≤ w ⟨d', Nat.lt_succ_self d'⟩ := by
            rw [hwl_eq]
            have : (0 : Int) ≤ Int.ofNat n * Int.ofNat q :=
              Int.mul_nonneg (ofNat_nonneg n) (ofNat_nonneg q)
            omega
          have htot : Int.ofNat (d' + 1) * Int.ofNat r ≤
              sumFin d' (fun k =>
                Int.ofNat n * w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + w ⟨d', Nat.lt_succ_self d'⟩) +
              w ⟨d', Nat.lt_succ_self d'⟩ := by
            rw [ofNat_add, ofNat_one, Int.add_mul, Int.one_mul]
            omega
          have hmul_r : Int.ofNat (d' + 1) ≤ Int.ofNat (d' + 1) * Int.ofNat r := by
            have := Int.mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hr_pos) (ofNat_nonneg (d' + 1))
            rw [ofNat_one, Int.mul_one] at this
            exact this
          have hmin : min (Int.ofNat n) (Int.ofNat (d' + 1)) ≤ Int.ofNat (d' + 1) :=
            Int.min_le_right _ _
          omega
    refine ⟨hge, ?_⟩
    have hmin_pos : 0 < min (Int.ofNat n) (Int.ofNat (d' + 1)) := by
      have hn_pos : (0 : Int) < Int.ofNat n := ofNat_lt_iff.mpr hn
      have hd_pos : (0 : Int) < Int.ofNat (d' + 1) := ofNat_lt_iff.mpr (Nat.zero_lt_succ d')
      rcases Int.le_total (Int.ofNat n) (Int.ofNat (d' + 1)) with hle | hle
      · rw [Int.min_eq_left hle]; omega
      · rw [Int.min_eq_right hle]; omega
    omega

private theorem part2_blowup_ray (d n : Nat) (hd : 2 ≤ d) :
    InSigma0 d n (blowupRay d) ∧ NonZeroVec (blowupRay d) ∧
    scaledLogDiscrep d n (blowupRay d) = Int.ofNat d := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ d' =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro k hk
      dsimp only [blowupRay]
      have hbt : (k.val + 1 == d' + 1) = true := beq_iff_eq.mpr hk
      simp only [hbt, ↓reduceIte]
      omega
    · intro k l hlt hl
      dsimp only [blowupRay]
      have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
      have hbt : (l.val + 1 == d' + 1) = true := beq_iff_eq.mpr hl
      simp only [hbf, hbt, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      omega
    · refine ⟨⟨d', Nat.lt_succ_self d'⟩, ?_⟩
      dsimp only [blowupRay]
      have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
      simp only [hbt, ↓reduceIte]
      omega
    · rw [scaledLogDiscrep_expand]
      have hlast : blowupRay (d' + 1) ⟨d', Nat.lt_succ_self d'⟩ = 1 := by
        dsimp only [blowupRay]
        have hbt : (d' + 1 == d' + 1) = true := beq_iff_eq.mpr rfl
        simp only [hbt, ↓reduceIte]
      have hinit : sumFin d' (fun k =>
            Int.ofNat n * blowupRay (d' + 1) ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ +
            blowupRay (d' + 1) ⟨d', Nat.lt_succ_self d'⟩) = sumFin d' (fun _ => 1) := by
        apply sumFin_congr
        intro k
        rw [hlast]
        dsimp only [blowupRay]
        have hbf : (k.val + 1 == d' + 1) = false := beq_false_of_ne (by omega)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      rw [hinit, hlast, sumFin_const, Int.mul_one, ofNat_add, ofNat_one]

private theorem part2_canonical_iff (d n : Nat) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (∀ w : Fin d → Int, InSigma0 d n w → NonZeroVec w →
      Int.ofNat n ≤ scaledLogDiscrep d n w) ↔ n ≤ d := by
  constructor
  · intro hcan
    have ⟨hin, hnz, hval⟩ := part2_blowup_ray d n hd
    have hle := hcan (blowupRay d) hin hnz
    rw [hval] at hle
    exact ofNat_le_iff.mp hle
  · intro hle w hin hnz
    have ⟨hbound, _⟩ := part2_klt_bound d n hd hn w hin hnz
    have hmin : min (Int.ofNat n) (Int.ofNat d) = Int.ofNat n :=
      Int.min_eq_left (ofNat_le_iff.mpr hle)
    rw [hmin] at hbound
    exact hbound

/-! ## Section 4: Part 3 — Anticanonical Monomials and Adjunction Discrepancy -/

private theorem part3_anticanonical (d n : Nat) (hd : 2 ≤ d) (hnd : d < n) :
    (∀ (alpha : Fin d → Nat) (m : Nat),
      weightedDeg d n alpha m = d + n →
      m ≤ 1 ∧ d ≤ sumFinNat d alpha ∧ 2 ≤ sumFinNat d alpha ∧
      (sumFinNat d alpha = d ↔ m = 1)) ∧
    scaledLogDiscrep d n (blowupRay d) - Int.ofNat n - Int.ofNat d = -(Int.ofNat n) := by
  refine ⟨?_, ?_⟩
  · intro alpha m hdeg
    dsimp only [weightedDeg] at hdeg
    have hm : m ≤ 1 := by
      by_cases hle : m ≤ 1
      · exact hle
      · have h2 : 2 ≤ m := by omega
        have hmul : n * 2 ≤ n * m := Nat.mul_le_mul_left n h2
        omega
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero] at hdeg
      refine ⟨by omega, by omega, by omega, ⟨fun h => by omega, fun h => by omega⟩⟩
    · simp only [Nat.mul_one] at hdeg
      refine ⟨by omega, by omega, by omega, ⟨fun _ => rfl, fun _ => by omega⟩⟩
  · have ⟨_, _, hval⟩ := part2_blowup_ray d n hd
    rw [hval]
    omega

/-! ## Section 5: Part 4 — Characteristic-Zero Domains, Polynomial Root Bound, and Singularity Count -/

private theorem domNatCast_int (k : Nat) : domNatCast (0 : Int) 1 (· + ·) k = Int.ofNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [domNatCast]
    rw [ih, ofNat_add, ofNat_one]

private def intDomain : CharZeroDomain Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  decEq := inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := fun a => by omega
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add
  mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h
  natCast_ne_zero := fun k hk => by
    rw [domNatCast_int]
    intro h0
    have hpos : (0 : Int) < Int.ofNat k := ofNat_lt_iff.mpr (Nat.pos_of_ne_zero hk)
    omega

private theorem dom_add_zero {R : Type} (D : CharZeroDomain R) (a : R) :
    D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

private theorem dom_neg_add {R : Type} (D : CharZeroDomain R) (a : R) :
    D.add (D.neg a) a = D.zero := by
  rw [D.add_comm, D.add_neg]

private theorem dom_add_left_cancel {R : Type} (D : CharZeroDomain R) {a b c : R}
    (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, dom_neg_add, D.zero_add, D.zero_add] at h1
  exact h1

private theorem dom_mul_zero {R : Type} (D : CharZeroDomain R) (a : R) :
    D.mul a D.zero = D.zero := by
  have h : D.add (D.mul a D.zero) (D.mul a D.zero) = D.add (D.mul a D.zero) D.zero := by
    rw [← D.mul_add, D.zero_add, dom_add_zero]
  exact dom_add_left_cancel D h

private theorem dom_zero_mul {R : Type} (D : CharZeroDomain R) (a : R) :
    D.mul D.zero a = D.zero := by
  rw [D.mul_comm, dom_mul_zero]

private theorem dom_mul_one {R : Type} (D : CharZeroDomain R) (a : R) :
    D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

private theorem dom_add_mul {R : Type} (D : CharZeroDomain R) (a b c : R) :
    D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.mul_add, D.mul_comm c a, D.mul_comm c b]

private theorem dom_mul_neg {R : Type} (D : CharZeroDomain R) (a b : R) :
    D.mul a (D.neg b) = D.neg (D.mul a b) := by
  have h : D.add (D.mul a b) (D.mul a (D.neg b)) = D.add (D.mul a b) (D.neg (D.mul a b)) := by
    rw [← D.mul_add, D.add_neg, dom_mul_zero, D.add_neg]
  exact dom_add_left_cancel D h

private theorem dom_neg_mul {R : Type} (D : CharZeroDomain R) (a b : R) :
    D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, dom_mul_neg, D.mul_comm]

private theorem dom_neg_neg {R : Type} (D : CharZeroDomain R) (a : R) :
    D.neg (D.neg a) = a := by
  have h : D.add (D.neg a) (D.neg (D.neg a)) = D.add (D.neg a) a := by
    rw [D.add_neg, dom_neg_add]
  exact dom_add_left_cancel D h

private theorem dom_sub_eq_zero_iff {R : Type} (D : CharZeroDomain R) (a b : R) :
    D.add a (D.neg b) = D.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => D.add x b) h
    rw [D.add_assoc, dom_neg_add, dom_add_zero, D.zero_add] at h1
    exact h1
  · intro h
    rw [h, D.add_neg]

private theorem domPow_zero_base {R : Type} (D : CharZeroDomain R) (k : Nat) (hk : 1 ≤ k) :
    domPow D.one D.mul D.zero k = D.zero := by
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
    dsimp only [domPow]
    exact dom_mul_zero D _

private theorem domPow_one_base {R : Type} (D : CharZeroDomain R) (k : Nat) :
    domPow D.one D.mul D.one k = D.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [domPow]
    rw [ih, D.one_mul]

private theorem domPow_add {R : Type} (D : CharZeroDomain R) (a : R) (m k : Nat) :
    domPow D.one D.mul a (m + k) = D.mul (domPow D.one D.mul a m) (domPow D.one D.mul a k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    dsimp only [domPow]
    rw [dom_mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    dsimp only [domPow]
    rw [ih, D.mul_assoc]

private theorem domPow_eq_zero {R : Type} (D : CharZeroDomain R) (a : R) (k : Nat)
    (h : domPow D.one D.mul a k = D.zero) : a = D.zero := by
  induction k with
  | zero =>
    have h1 : D.one ≠ D.zero := by
      have := D.natCast_ne_zero 1 (by omega)
      dsimp only [domNatCast] at this
      rw [D.zero_add] at this
      exact this
    exact False.elim (h1 h)
  | succ k ih =>
    dsimp only [domPow] at h
    rcases D.mul_eq_zero _ _ h with h1 | h2
    · exact ih h1
    · exact h2

private theorem domSumFin_zero_fn {R : Type} (D : CharZeroDomain R) (d : Nat) :
    domSumFin D.zero D.add d (fun _ => D.zero) = D.zero := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [domSumFin]
    rw [ih, D.zero_add]

private theorem domSumFin_congr {R : Type} (D : CharZeroDomain R) {d : Nat} {f g : Fin d → R}
    (h : ∀ i : Fin d, f i = g i) :
    domSumFin D.zero D.add d f = domSumFin D.zero D.add d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [domSumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨d, Nat.lt_succ_self d⟩]

private theorem part4_no_proj_sing_y0 {R : Type} (D : CharZeroDomain R) (d n : Nat)
    (hd : 2 ≤ d) (hnd : d < n) (x : Fin d → R) (hsing : IsProjSing D d n x D.zero) :
    ∀ j : Fin d, x j = D.zero := by
  intro j
  have hp := hsing.2.2 j
  dsimp only [partialX] at hp
  rw [dom_mul_zero, dom_zero_mul, D.zero_add] at hp
  have hne : domNatCast D.zero D.one D.add ((d + n) * (j.val + 1)) ≠ D.zero :=
    D.natCast_ne_zero _ (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
  rcases D.mul_eq_zero _ _ hp with h1 | h2
  · exact False.elim (hne h1)
  · exact domPow_eq_zero D (x j) (d + n - 1) h2

private theorem part4_vertex_is_sing {R : Type} (D : CharZeroDomain R) (d n : Nat)
    (hd : 2 ≤ d) (hnd : d < n) :
    IsAffineSing D d n (fun _ => D.zero) := by
  refine ⟨?_, ?_⟩
  · dsimp only [antiCanF, fermatG, weightedH]
    have hg : domSumFin D.zero D.add d (fun _ => domPow D.one D.mul D.zero d) = D.zero := by
      rw [domSumFin_congr D (fun _ => domPow_zero_base D d (by omega)), domSumFin_zero_fn]
    have hh : domSumFin D.zero D.add d (fun j =>
          D.mul (domNatCast D.zero D.one D.add (j.val + 1))
                (domPow D.one D.mul D.zero (d + n))) = D.zero := by
      have hcongr : ∀ j : Fin d,
          D.mul (domNatCast D.zero D.one D.add (j.val + 1))
                (domPow D.one D.mul D.zero (d + n)) = D.zero := fun j => by
        rw [domPow_zero_base D (d + n) (by omega), dom_mul_zero]
      rw [domSumFin_congr D hcongr, domSumFin_zero_fn]
    rw [hg, hh, dom_mul_zero, D.zero_add]
  · intro j
    dsimp only [partialX]
    rw [domPow_zero_base D (d - 1) (by omega), domPow_zero_base D (d + n - 1) (by omega),
        dom_mul_zero, dom_mul_zero, D.zero_add]

/-! ### Horner Polynomial Evaluation and Ruffini Root Bound -/

private def polyEval {R : Type} (D : CharZeroDomain R) : List R → R → R
  | [], _ => D.zero
  | a :: ps, t => D.add a (D.mul t (polyEval D ps t))

private def polyLast {R : Type} (D : CharZeroDomain R) : List R → R
  | [] => D.zero
  | [a] => a
  | _ :: ps => polyLast D ps

private def polyQuot {R : Type} (D : CharZeroDomain R) (r : R) : List R → List R
  | [] => []
  | [_] => []
  | _ :: p1 :: ps => polyEval D (p1 :: ps) r :: polyQuot D r (p1 :: ps)

private theorem polyQuot_length {R : Type} (D : CharZeroDomain R) (r : R) :
    ∀ p : List R, (polyQuot D r p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: p1 :: ps => by
    dsimp only [polyQuot, List.length_cons]
    rw [polyQuot_length D r (p1 :: ps)]
    simp only [List.length_cons]
    omega

private theorem polyQuot_last {R : Type} (D : CharZeroDomain R) (r : R) :
    ∀ p : List R, 2 ≤ p.length → polyLast D (polyQuot D r p) = polyLast D p
  | [], h => False.elim (by simp only [List.length_nil] at h; omega)
  | [_], h => False.elim (by simp only [List.length_cons, List.length_nil] at h; omega)
  | [_, b], _ => by
    dsimp only [polyQuot, polyLast, polyEval]
    rw [dom_mul_zero, dom_add_zero]
  | _ :: p1 :: p2 :: ps, _ => by
    have ih := polyQuot_last D r (p1 :: p2 :: ps) (by simp only [List.length_cons]; omega)
    have hne : polyQuot D r (p1 :: p2 :: ps) ≠ [] := by
      intro h
      have hlen := polyQuot_length D r (p1 :: p2 :: ps)
      rw [h] at hlen
      simp only [List.length_nil, List.length_cons] at hlen
      omega
    have hlast_cons : ∀ (a : R) (xs : List R), xs ≠ [] → polyLast D (a :: xs) = polyLast D xs := by
      intro a xs h
      cases xs with
      | nil => exact False.elim (h rfl)
      | cons _ _ => rfl
    change polyLast D (polyEval D (p1 :: p2 :: ps) r :: polyQuot D r (p1 :: p2 :: ps)) =
      polyLast D (p1 :: p2 :: ps)
    rw [hlast_cons _ _ hne, ih]

private theorem dom_add_left_comm {R : Type} (D : CharZeroDomain R) (a b c : R) :
    D.add a (D.add b c) = D.add b (D.add a c) := by
  rw [← D.add_assoc, D.add_comm a b, D.add_assoc]

private theorem dom_mul_left_comm {R : Type} (D : CharZeroDomain R) (a b c : R) :
    D.mul a (D.mul b c) = D.mul b (D.mul a c) := by
  rw [← D.mul_assoc, D.mul_comm a b, D.mul_assoc]

private theorem polyQuot_spec {R : Type} (D : CharZeroDomain R) (r : R) :
    ∀ (p : List R) (t : R),
      polyEval D p t = D.add (polyEval D p r) (D.mul (D.add t (D.neg r)) (polyEval D (polyQuot D r p) t))
  | [], t => by
    dsimp only [polyQuot, polyEval]
    rw [dom_mul_zero, D.zero_add]
  | [a], t => by
    dsimp only [polyQuot, polyEval]
    rw [dom_mul_zero, dom_add_zero, dom_mul_zero, dom_add_zero, dom_mul_zero, dom_add_zero]
  | a :: p1 :: ps, t => by
    have ih := polyQuot_spec D r (p1 :: ps) t
    dsimp only [polyQuot, polyEval]
    let B := polyEval D (p1 :: ps) r
    let Q := polyEval D (polyQuot D r (p1 :: ps)) t
    change D.add a (D.mul t (polyEval D (p1 :: ps) t)) =
      D.add (D.add a (D.mul r B)) (D.mul (D.add t (D.neg r)) (D.add B (D.mul t Q)))
    rw [ih]
    change D.add a (D.mul t (D.add B (D.mul (D.add t (D.neg r)) Q))) =
      D.add (D.add a (D.mul r B)) (D.mul (D.add t (D.neg r)) (D.add B (D.mul t Q)))
    rw [D.mul_add, D.mul_add, D.add_assoc a]
    apply congrArg (D.add a)
    rw [← D.add_assoc (D.mul r B), dom_add_mul D t (D.neg r) B, dom_neg_mul]
    rw [dom_add_left_comm D (D.mul r B) (D.mul t B), D.add_assoc (D.mul t B), D.add_neg, D.zero_add]
    rw [dom_mul_left_comm D t (D.add t (D.neg r)) Q]

private theorem poly_roots_le_deg {R : Type} (D : CharZeroDomain R) :
    ∀ (deg : Nat) (p : List R) (roots : List R),
      p.length = deg + 1 →
      polyLast D p ≠ D.zero →
      NoDup roots →
      (∀ x ∈ roots, polyEval D p x = D.zero) →
      roots.length ≤ deg
  | 0, p, roots, hlen, hlast, _, hroots => by
    cases p with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a ps =>
      cases ps with
      | nil =>
        cases roots with
        | nil => exact Nat.le_refl 0
        | cons r _ =>
          have hr := hroots r (List.Mem.head _)
          dsimp only [polyEval] at hr
          rw [dom_mul_zero, dom_add_zero] at hr
          exact False.elim (hlast hr)
      | cons _ _ => simp only [List.length_cons] at hlen; omega
  | deg + 1, p, roots, hlen, hlast, hnd, hroots => by
    cases roots with
    | nil => exact Nat.zero_le _
    | cons r rest =>
      rcases hnd with ⟨hr_ne, hrest_nd⟩
      have hr0 := hroots r (List.Mem.head _)
      let q := polyQuot D r p
      have hq_len : q.length = deg + 1 := by
        dsimp only [q]; rw [polyQuot_length, hlen]; omega
      have hq_last : polyLast D q ≠ D.zero := by
        dsimp only [q]; rw [polyQuot_last D r p (by omega)]; exact hlast
      have hq_roots : ∀ x ∈ rest, polyEval D q x = D.zero := by
        intro x hx
        have hx0 := hroots x (List.Mem.tail _ hx)
        rw [polyQuot_spec D r p x, hr0, D.zero_add] at hx0
        rcases D.mul_eq_zero _ _ hx0 with hsub | hq0
        · exact False.elim (hr_ne x hx ((dom_sub_eq_zero_iff D x r).mp hsub).symm)
        · exact hq0
      have ih := poly_roots_le_deg D deg q rest hq_len hq_last hrest_nd hq_roots
      simp only [List.length_cons]
      omega

private def zerosList {R : Type} (D : CharZeroDomain R) : Nat → List R
  | 0 => []
  | k + 1 => D.zero :: zerosList D k

private theorem zerosList_length {R : Type} (D : CharZeroDomain R) (k : Nat) :
    (zerosList D k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [zerosList, List.length_cons, ih]

private theorem polyEval_zeros_append {R : Type} (D : CharZeroDomain R) (k : Nat) (c t : R) :
    polyEval D (zerosList D k ++ [c]) t = D.mul c (domPow D.one D.mul t k) := by
  induction k with
  | zero =>
    dsimp only [zerosList, List.nil_append, polyEval, domPow]
    rw [dom_mul_zero, dom_add_zero, dom_mul_one]
  | succ k ih =>
    dsimp only [zerosList, List.cons_append, polyEval, domPow]
    rw [D.zero_add, ih, ← D.mul_assoc, D.mul_comm t c, D.mul_assoc, D.mul_comm t (domPow D.one D.mul t k)]

private theorem polyLast_zeros_append {R : Type} (D : CharZeroDomain R) (k : Nat) (c : R) :
    polyLast D (zerosList D k ++ [c]) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [zerosList, List.cons_append]
    cases h : (zerosList D k ++ [c]) with
    | nil =>
      cases k <;> simp only [zerosList, List.nil_append, List.cons_append] at h <;> cases h
    | cons _ _ =>
      dsimp only [polyLast]
      rw [← h]
      exact ih

private def coordPoly {R : Type} (D : CharZeroDomain R) (d n : Nat) (j : Fin d) : List R :=
  D.zero :: domNatCast D.zero D.one D.add d ::
    (zerosList D (n - 1) ++ [domNatCast D.zero D.one D.add ((d + n) * (j.val + 1))])

private theorem coordPoly_length {R : Type} (D : CharZeroDomain R) (d n : Nat) (hn : 1 ≤ n)
    (j : Fin d) :
    (coordPoly D d n j).length = (n + 1) + 1 := by
  dsimp only [coordPoly]
  simp only [List.length_cons, List.length_append, zerosList_length, List.length_nil]
  omega

private theorem coordPoly_last {R : Type} (D : CharZeroDomain R) (d n : Nat) (j : Fin d) :
    polyLast D (coordPoly D d n j) = domNatCast D.zero D.one D.add ((d + n) * (j.val + 1)) := by
  dsimp only [coordPoly]
  have h1 : ∀ a b : R, ∀ xs : List R, xs ≠ [] → polyLast D (a :: b :: xs) = polyLast D xs := by
    intro a b xs hne
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => rfl
  have hne : zerosList D (n - 1) ++ [domNatCast D.zero D.one D.add ((d + n) * (j.val + 1))] ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  rw [h1 _ _ _ hne, polyLast_zeros_append]

private theorem coordPoly_eval_eq_zero {R : Type} (D : CharZeroDomain R) (d n : Nat)
    (hd : 2 ≤ d) (hnd : d < n) (x : Fin d → R) (j : Fin d)
    (hp : partialX D d n x D.one j = D.zero) :
    polyEval D (coordPoly D d n j) (x j) = D.zero := by
  have heval : polyEval D (coordPoly D d n j) (x j) =
      D.mul (x j) (D.add (domNatCast D.zero D.one D.add d)
        (D.mul (domNatCast D.zero D.one D.add ((d + n) * (j.val + 1)))
               (domPow D.one D.mul (x j) n))) := by
    dsimp only [coordPoly, polyEval]
    rw [D.zero_add, polyEval_zeros_append]
    congr 1
    congr 1
    have hpow : D.mul (x j) (D.mul (domNatCast D.zero D.one D.add ((d + n) * (j.val + 1)))
        (domPow D.one D.mul (x j) (n - 1))) =
        D.mul (domNatCast D.zero D.one D.add ((d + n) * (j.val + 1)))
          (domPow D.one D.mul (x j) n) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hpow' : D.mul (domPow D.one D.mul (x j) (n - 1)) (x j) = domPow D.one D.mul (x j) n := by
        rw [hn1]; rfl
      rw [dom_mul_left_comm, D.mul_comm (x j), hpow']
    exact hpow
  rw [heval]
  dsimp only [partialX] at hp
  rw [dom_mul_one] at hp
  have hsplit : d + n - 1 = (d - 1) + n := by omega
  rw [hsplit, domPow_add, dom_mul_left_comm D (domNatCast D.zero D.one D.add ((d + n) * (j.val + 1))),
      D.mul_comm (domNatCast D.zero D.one D.add d), ← D.mul_add] at hp
  rcases D.mul_eq_zero _ _ hp with hx0 | hfac0
  · rw [domPow_eq_zero D (x j) (d - 1) hx0, dom_zero_mul]
  · rw [hfac0, dom_mul_zero]

/-! ### Constructive Fiber Bound on `Fin d -> R` (Zero `Classical.choice`) -/

private def memBool {α : Type} (dec : DecidableEq α) (a : α) : List α → Bool
  | [] => false
  | x :: xs => if a = x then true else memBool dec a xs

private theorem memBool_true_iff {α : Type} (dec : DecidableEq α) (a : α) (xs : List α) :
    memBool dec a xs = true ↔ a ∈ xs := by
  let _ : DecidableEq α := dec
  induction xs with
  | nil =>
    dsimp only [memBool]
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons x rest ih =>
    dsimp only [memBool]
    by_cases hax : a = x
    · rw [if_pos hax]
      exact ⟨fun _ => hax ▸ List.Mem.head _, fun _ => rfl⟩
    · rw [if_neg hax]
      constructor
      · intro h; exact List.Mem.tail _ (ih.mp h)
      · intro h
        cases h with
        | head => exact False.elim (hax rfl)
        | tail _ hm => exact ih.mpr hm

private def dedupList {α : Type} (dec : DecidableEq α) : List α → List α
  | [] => []
  | x :: xs => if memBool dec x xs then dedupList dec xs else x :: dedupList dec xs

private theorem mem_dedupList_iff {α : Type} (dec : DecidableEq α) (a : α) (xs : List α) :
    a ∈ dedupList dec xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [dedupList]
    rcases Bool.eq_false_or_eq_true (memBool dec x rest) with hm | hm
    · simp only [hm, ↓reduceIte]
      rw [ih]
      have hx : x ∈ rest := (memBool_true_iff dec x rest).mp hm
      constructor
      · intro h; exact List.Mem.tail _ h
      · intro h
        cases h with
        | head => exact hx
        | tail _ h' => exact h'
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (ih.mp h')
      · intro h
        cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (ih.mpr h')

private theorem dedupList_nodup {α : Type} (dec : DecidableEq α) (xs : List α) :
    NoDup (dedupList dec xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    dsimp only [dedupList]
    rcases Bool.eq_false_or_eq_true (memBool dec x rest) with hm | hm
    · simp only [hm, ↓reduceIte]; exact ih
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ih⟩
      intro y hy heq
      subst heq
      have hmem : x ∈ rest := (mem_dedupList_iff dec x rest).mp hy
      rw [(memBool_true_iff dec x rest).mpr hmem] at hm
      cases hm

private theorem length_le_sum_fibers {α β : Type} (dec : DecidableEq β) (f : α → β)
    (B : Nat) (L : List α) (S : List β)
    (hcover : ∀ x ∈ L, f x ∈ S)
    (hfiber : ∀ b ∈ S, (L.filter (fun x => @decide (f x = b) (dec (f x) b))).length ≤ B) :
    L.length ≤ S.length * B := by
  have hfold_acc : ∀ (ns : List Nat) (acc : Nat), ns.foldl (· + ·) acc = acc + ns.foldl (· + ·) 0 := by
    intro ns
    induction ns with
    | nil => intro acc; simp only [List.foldl_nil, Nat.add_zero]
    | cons n r ihn =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ihn (acc + n), ihn n, Nat.add_assoc]
  have hfilt_cons : ∀ (a : α) (rest : List α) (b : β),
      ((a :: rest).filter (fun x => @decide (f x = b) (dec (f x) b))).length =
      (if f a = b then 1 else 0) + (rest.filter (fun x => @decide (f x = b) (dec (f x) b))).length := by
    intro a rest b
    dsimp only [List.filter]
    cases hd : @decide (f a = b) (dec (f a) b) with
    | true =>
      have h : f a = b := @of_decide_eq_true (f a = b) (dec (f a) b) hd
      rw [if_pos h]
      simp only [List.length_cons]
      omega
    | false =>
      have h : ¬ f a = b := @of_decide_eq_false (f a = b) (dec (f a) b) hd
      rw [if_neg h, Nat.zero_add]
  have hsum : ∀ (Ts : List β),
      (∀ x ∈ L, f x ∈ Ts) →
      L.length ≤ (Ts.map (fun b => (L.filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 := by
    intro Ts hcov
    have haux : ∀ (xs : List α), (∀ x ∈ xs, f x ∈ Ts) →
        xs.length ≤ (Ts.map (fun b => (xs.filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 := by
      intro xs
      induction xs with
      | nil =>
        intro _; exact Nat.zero_le _
      | cons a rest ih =>
        intro hcov'
        have ha : f a ∈ Ts := hcov' a (List.Mem.head _)
        have hrest := ih (fun x hx => hcov' x (List.Mem.tail _ hx))
        have hstep_le : ∀ (Vs : List β),
            (Vs.map (fun b => (rest.filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 ≤
            (Vs.map (fun b => ((a :: rest).filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 := by
          intro Vs
          induction Vs with
          | nil => exact Nat.le_refl 0
          | cons u us ihv =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            rw [hfold_acc (us.map (fun b => (rest.filter (fun x => @decide (f x = b) (dec (f x) b))).length)),
                hfold_acc (us.map (fun b => ((a :: rest).filter (fun x => @decide (f x = b) (dec (f x) b))).length)),
                hfilt_cons a rest u]
            omega
        have hinc : ∀ (Us : List β), f a ∈ Us →
            (Us.map (fun b => (rest.filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 + 1 ≤
            (Us.map (fun b => ((a :: rest).filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 := by
          intro Us hmem
          induction Us with
          | nil => cases hmem
          | cons u us ihu =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            rw [hfold_acc (us.map (fun b => (rest.filter (fun x => @decide (f x = b) (dec (f x) b))).length)),
                hfold_acc (us.map (fun b => ((a :: rest).filter (fun x => @decide (f x = b) (dec (f x) b))).length)),
                hfilt_cons a rest u]
            cases hmem with
            | head =>
              rw [if_pos rfl]
              have hle := hstep_le us
              omega
            | tail _ hmem' =>
              have hle := ihu hmem'
              omega
        have hstep := hinc Ts ha
        simp only [List.length_cons]
        omega
    exact haux L hcov
  have hbound : ∀ (Ts : List β),
      (∀ b ∈ Ts, (L.filter (fun x => @decide (f x = b) (dec (f x) b))).length ≤ B) →
      (Ts.map (fun b => (L.filter (fun x => @decide (f x = b) (dec (f x) b))).length)).foldl (· + ·) 0 ≤ Ts.length * B := by
    intro Ts
    induction Ts with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldl_nil, List.length_nil, Nat.zero_mul]
      exact Nat.le_refl 0
    | cons b bs ih =>
      intro hfb
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [hfold_acc, Nat.succ_mul]
      have h1 := hfb b (List.Mem.head _)
      have h2 := ih (fun u hu => hfb u (List.Mem.tail _ hu))
      omega
  exact Nat.le_trans (hsum S hcover) (hbound S hfiber)

private theorem filter_nodup {α : Type} (p : α → Bool) (L : List α) (hnd : NoDup L) :
    NoDup (L.filter p) := by
  induction L with
  | nil => trivial
  | cons x rest ih =>
    rcases hnd with ⟨hx, hrest⟩
    dsimp only [List.filter]
    rcases Bool.eq_false_or_eq_true (p x) with hp | hp
    · rw [hp]
      refine ⟨?_, ih hrest⟩
      intro y hy
      exact hx y (List.mem_filter.mp hy).1
    · rw [hp]
      exact ih hrest

private theorem map_nodup_of_inj {α β : Type} (g : α → β) (L : List α)
    (hnd : NoDup L) (hinj : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) :
    NoDup (L.map g) := by
  induction L with
  | nil => trivial
  | cons x rest ih =>
    rcases hnd with ⟨hx, hrest⟩
    dsimp only [List.map]
    refine ⟨?_, ih hrest (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))⟩
    intro y hy heq
    rcases List.mem_map.mp hy with ⟨z, hz, hgz⟩
    have hxz : x = z := hinj x (List.Mem.head _) z (List.Mem.tail _ hz) (heq.trans hgz.symm)
    exact hx z hz hxz

private theorem finite_box_card {R : Type} (dec : DecidableEq R) (M : Nat) :
    ∀ (d : Nat) (P : Fin d → R → Prop),
      (∀ (j : Fin d) (S : List R), NoDup S → (∀ r ∈ S, P j r) → S.length ≤ M) →
      ∀ (L : List (Fin d → R)),
        NoDup L → (∀ x ∈ L, ∀ j : Fin d, P j (x j)) → L.length ≤ M ^ d
  | 0, _, _, L, hnd, _ => by
    cases L with
    | nil => exact Nat.zero_le 1
    | cons f rest =>
      cases rest with
      | nil => exact Nat.le_refl 1
      | cons g _ =>
        rcases hnd with ⟨hfg, _⟩
        have heq : f = g := funext (fun j => False.elim (Nat.not_lt_zero _ j.isLt))
        exact False.elim (hfg g (List.Mem.head _) heq)
  | d + 1, P, hbound, L, hnd, hL => by
    let f0 : (Fin (d + 1) → R) → R := fun x => x ⟨0, Nat.zero_lt_succ d⟩
    let S : List R := dedupList dec (L.map f0)
    have hndS : NoDup S := dedupList_nodup dec (L.map f0)
    have hcover : ∀ x ∈ L, f0 x ∈ S := fun x hx =>
      (mem_dedupList_iff dec (f0 x) (L.map f0)).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hS_prop : ∀ r ∈ S, P ⟨0, Nat.zero_lt_succ d⟩ r := by
      intro r hr
      rcases List.mem_map.mp ((mem_dedupList_iff dec r (L.map f0)).mp hr) with ⟨x, hx, hxr⟩
      rw [← hxr]
      exact hL x hx ⟨0, Nat.zero_lt_succ d⟩
    have hS_le : S.length ≤ M := hbound ⟨0, Nat.zero_lt_succ d⟩ S hndS hS_prop
    have hfiber : ∀ r ∈ S, (L.filter (fun x => @decide (f0 x = r) (dec (f0 x) r))).length ≤ M ^ d := by
      intro r _
      let F := L.filter (fun x => @decide (f0 x = r) (dec (f0 x) r))
      let tailFn : (Fin (d + 1) → R) → (Fin d → R) := fun x k => x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      have hF_nd : NoDup F := filter_nodup _ L hnd
      have hF_inj : ∀ x ∈ F, ∀ y ∈ F, tailFn x = tailFn y → x = y := by
        intro x hx y hy htail
        have hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = r :=
          @of_decide_eq_true (f0 x = r) (dec (f0 x) r) (List.mem_filter.mp hx).2
        have hy0 : y ⟨0, Nat.zero_lt_succ d⟩ = r :=
          @of_decide_eq_true (f0 y = r) (dec (f0 y) r) (List.mem_filter.mp hy).2
        funext j
        cases hj : j.val with
        | zero =>
          have hj0 : j = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hj
          rw [hj0, hx0, hy0]
        | succ k =>
          have hlt : k < d := by omega
          have hjk : j = ⟨k + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext hj
          rw [hjk]
          exact congrFun htail ⟨k, hlt⟩
      have hmap_nd : NoDup (F.map tailFn) := map_nodup_of_inj tailFn F hF_nd hF_inj
      have hmap_P : ∀ v ∈ F.map tailFn, ∀ k : Fin d,
          P ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (v k) := by
        intro v hv k
        rcases List.mem_map.mp hv with ⟨x, hx, hxv⟩
        rw [← hxv]
        exact hL x (List.mem_filter.mp hx).1 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      have hih := finite_box_card dec M d (fun k r => P ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ r)
        (fun k => hbound ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) (F.map tailFn) hmap_nd hmap_P
      rw [List.length_map] at hih
      exact hih
    have hstep := length_le_sum_fibers dec f0 (M ^ d) L S hcover hfiber
    have hmul : S.length * M ^ d ≤ M * M ^ d := Nat.mul_le_mul_right (M ^ d) hS_le
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans hstep hmul

private theorem part4_affine_sing_finite {R : Type} (D : CharZeroDomain R) (d n : Nat)
    (hd : 2 ≤ d) (hnd : d < n) (L : List (Fin d → R))
    (hndL : NoDup L) (hL : ∀ x ∈ L, IsAffineSing D d n x) :
    L.length ≤ (n + 1) ^ d := by
  apply finite_box_card D.decEq (n + 1) d (fun j r => polyEval D (coordPoly D d n j) r = D.zero)
  · intro j S hndS hS
    apply poly_roots_le_deg D (n + 1) (coordPoly D d n j) S
    · exact coordPoly_length D d n (by omega) j
    · rw [coordPoly_last]
      exact D.natCast_ne_zero _ (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    · exact hndS
    · exact hS
  · exact hndL
  · intro x hx j
    exact coordPoly_eval_eq_zero D d n hd hnd x j ((hL x hx).2 j)

private theorem domPow_neg_one_parity {R : Type} (D : CharZeroDomain R) (k : Nat) :
    domPow D.one D.mul (D.neg D.one) k = if k % 2 == 0 then D.one else D.neg D.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [domPow]
    rw [ih]
    by_cases hpar : k % 2 = 0
    · have h1 : (k % 2 == 0) = true := beq_iff_eq.mpr hpar
      have h2 : ((k + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, D.one_mul]
    · have h1 : (k % 2 == 0) = false := beq_false_of_ne hpar
      have h2 : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [dom_mul_neg, dom_neg_mul, dom_mul_one, dom_neg_neg]

private theorem part4_dim3_nondegenerate {R : Type} (D : CharZeroDomain R) (n : Nat) :
    fermatG D 3 (witness3 D) = D.zero ∧ weightedH D 3 n (witness3 D) ≠ D.zero := by
  have hw0 : witness3 D ⟨0, by omega⟩ = D.one := rfl
  have hw1 : witness3 D ⟨1, by omega⟩ = D.neg D.one := rfl
  have hw2 : witness3 D ⟨2, by omega⟩ = D.zero := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [fermatG, domSumFin]
    rw [hw0, hw1, hw2, domPow_one_base, domPow_neg_one_parity, domPow_zero_base D 3 (by omega)]
    have h3 : (3 % 2 == 0) = false := rfl
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    rw [D.zero_add, D.add_neg, D.zero_add]
  · dsimp only [weightedH, domSumFin]
    rw [hw0, hw1, hw2, domPow_one_base, domPow_neg_one_parity,
        domPow_zero_base D (3 + n) (by omega), dom_mul_zero, dom_add_zero, D.zero_add]
    have hc1 : domNatCast D.zero D.one D.add 1 = D.one := by
      dsimp only [domNatCast]; exact D.zero_add D.one
    have hc2 : domNatCast D.zero D.one D.add 2 = D.add D.one D.one := by
      dsimp only [domNatCast]; rw [D.zero_add]
    rw [hc1, hc2, D.one_mul]
    by_cases hpar : (3 + n) % 2 = 0
    · have hbt : ((3 + n) % 2 == 0) = true := beq_iff_eq.mpr hpar
      simp only [hbt, ↓reduceIte]
      rw [dom_mul_one]
      have hc3 : domNatCast D.zero D.one D.add 3 = D.add D.one (D.add D.one D.one) := by
        dsimp only [domNatCast]; rw [D.zero_add, D.add_assoc]
      rw [← hc3]
      exact D.natCast_ne_zero 3 (by omega)
    · have hbf : ((3 + n) % 2 == 0) = false := beq_false_of_ne hpar
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [dom_mul_neg, dom_mul_one]
      -- We have D.add D.one (D.neg (D.add D.one D.one)) = D.neg D.one != D.zero
      have hsimp : D.add D.one (D.neg (D.add D.one D.one)) = D.neg D.one := by
        have h : D.add (D.add D.one D.one) (D.add D.one (D.neg (D.add D.one D.one))) =
            D.add (D.add D.one D.one) (D.neg D.one) := by
          rw [dom_add_left_comm D (D.add D.one D.one) D.one, D.add_neg, dom_add_zero,
              D.add_assoc, D.add_neg, dom_add_zero]
        exact dom_add_left_cancel D h
      rw [hsimp]
      intro hneg0
      have h1 : D.one = D.zero := by
        have := congrArg (D.add D.one) hneg0
        rw [D.add_neg, dom_add_zero] at this
        exact this.symm
      have hne1 : D.one ≠ D.zero := by
        rw [← hc1]; exact D.natCast_ne_zero 1 (by omega)
      exact hne1 h1

/-! ## Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_94318.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n hd hn
    exact ⟨part1_ray_relation d n hd,
           part1_strict_convex d n hd hn,
           part1_smooth_cones d n hd,
           part1_sigma0_nonsmooth d n hd⟩
  · intro d n hd hn
    exact ⟨part2_klt_bound d n hd hn,
           part2_blowup_ray d n hd,
           part2_canonical_iff d n hd hn⟩
  · intro d n hd hnd
    exact part3_anticanonical d n hd hnd
  · refine ⟨⟨intDomain⟩, ?_⟩
    intro R D d n hd hnd
    refine ⟨part4_no_proj_sing_y0 D d n hd hnd,
            part4_vertex_is_sing D d n hd hnd,
            part4_affine_sing_finite D d n hd hnd,
            ⟨fun h => by omega, fun h => by omega⟩,
            fun h3 => ?_⟩
    subst h3
    exact part4_dim3_nondegenerate D n
