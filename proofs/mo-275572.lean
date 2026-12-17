import OMAStatements.S_mo_275572

namespace OMA.P_mo_275572

open OMA.S_mo_275572

private theorem prodFin_congr {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R), (∀ i, i < n → f i = g i) → prodFin n f = prodFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [prodFin]
    rw [prodFin_congr n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem prodFin_mul {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R),
      prodFin n (fun i => f i * g i) = prodFin n f * prodFin n g
  | 0, _, _ => by simp [prodFin]
  | n + 1, f, g => by
    simp only [prodFin, prodFin_mul n f g]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, mul_comm (prodFin n g), mul_assoc]

private theorem prodFin_succ_shift {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Nat → R),
      prodFin (n + 1) f = f 0 * prodFin n (fun j => f (j + 1))
  | 0, f => by simp [prodFin]
  | n + 1, f => by
    change prodFin (n + 1) f * f (n + 1) = f 0 * (prodFin n (fun j => f (j + 1)) * f (n + 1))
    rw [prodFin_succ_shift n f, mul_assoc]

private theorem prodFin_rev {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Nat → R),
      prodFin n (fun j => f (n - 1 - j)) = prodFin n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [prodFin_succ_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hshift :
        prodFin n (fun j => f (n + 1 - 1 - (j + 1))) =
        prodFin n (fun j => f (n - 1 - j)) := by
      apply prodFin_congr
      intro j hj
      have hidx : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [hidx]
    rw [hshift, prodFin_rev n f, mul_comm]
    rfl

private theorem sumFin_zero {R : Type} [CommRing R] :
    ∀ n : Nat, sumFin n (fun _ => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero n]

private theorem sumFin_congr {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R), (∀ i, i < n → f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_congr n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumFin_add {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R),
      sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add n f g]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumFin n g), add_assoc]

private theorem sumFin_succ_shift {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Nat → R),
      sumFin (n + 1) f = f 0 + sumFin n (fun j => f (j + 1))
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    change sumFin (n + 1) f + f (n + 1) = f 0 + (sumFin n (fun j => f (j + 1)) + f (n + 1))
    rw [sumFin_succ_shift n f, add_assoc]

private theorem sumFin_rev {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Nat → R),
      sumFin n (fun j => f (n - 1 - j)) = sumFin n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [sumFin_succ_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hshift :
        sumFin n (fun j => f (n + 1 - 1 - (j + 1))) =
        sumFin n (fun j => f (n - 1 - j)) := by
      apply sumFin_congr
      intro j hj
      have hidx : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [hidx]
    rw [hshift, sumFin_rev n f, add_comm]
    rfl

private theorem spehEulerInv_factor {K : Type} [Field K]
    (d m : Nat) (α : Nat → K) (r T : K) :
    spehEulerInv d m α r T =
      prodFin m (fun j =>
        localEulerInv d α (r ^ (2 * (j : Int) - ((m - 1 : Nat) : Int)) * T)) := by
  unfold spehEulerInv localEulerInv
  apply prodFin_congr
  intro j _
  apply prodFin_congr
  intro i _
  rw [mul_assoc]

private theorem spehShift_rev (m j : Nat) (hj : j < m) :
    spehShift m (m - 1 - j) = -spehShift m j := by
  unfold spehShift
  have hle : j ≤ m - 1 := by omega
  rw [Nat.cast_sub hle]
  let x : ℚ := ((m - 1 : Nat) : ℚ)
  let y : ℚ := (j : ℚ)
  change x / 2 - (x - y) = -(x / 2 - y)
  have hhalf : x / 2 + x / 2 = x := by
    rw [← two_mul, div_eq_mul_inv, ← mul_assoc, mul_comm (2 : ℚ) x, mul_assoc,
      mul_inv_cancel₀ (by decide), mul_one]
  calc
    x / 2 - (x - y) = x / 2 + y - x := by
      rw [sub_sub_eq_add_sub]
    _ = x / 2 + y - (x / 2 + x / 2) := by rw [hhalf]
    _ = y - x / 2 := by rw [sub_add_eq_sub_sub, add_sub_cancel_left]
    _ = -(x / 2 - y) := (neg_sub (x / 2) y).symm

private theorem spehShift_sum_zero (m : Nat) (_ : 0 < m) :
    sumFin m (fun j => spehShift m j) = 0 := by
  have hdouble :
      sumFin m (fun j => spehShift m j) + sumFin m (fun j => spehShift m j) = 0 := by
    conv_rhs => rw [← sumFin_zero (R := ℚ) m]
    conv_lhs => arg 2; rw [← sumFin_rev m (fun j => spehShift m j)]
    rw [← sumFin_add]
    apply sumFin_congr
    intro j hj
    rw [spehShift_rev m j hj, add_neg_cancel]
  have h2 : (2 : ℚ) * sumFin m (fun j => spehShift m j) = 0 := by
    rw [two_mul]
    exact hdouble
  have h2ne : (2 : ℚ) ≠ 0 := by decide
  exact (mul_eq_zero.mp h2).resolve_left h2ne

private theorem spehCompletedL_funcEq {K : Type} [CommRing K]
    (m : Nat) (L Ldual eps : ℚ → K)
    (hfe : ∀ s : ℚ, L s = eps s * Ldual (1 - s)) (s : ℚ) :
    spehCompletedL m L s =
      spehCompletedL m eps s * spehCompletedL m Ldual (1 - s) := by
  unfold spehCompletedL
  have h1 :
      prodFin m (fun j => L (s + spehShift m j)) =
      prodFin m (fun j => eps (s + spehShift m j) * Ldual (1 - (s + spehShift m j))) := by
    apply prodFin_congr
    intro j _
    exact hfe (s + spehShift m j)
  rw [h1, prodFin_mul]
  congr 1
  rw [← prodFin_rev m (fun j => Ldual ((1 - s) + spehShift m j))]
  apply prodFin_congr
  intro j hj
  rw [spehShift_rev m j hj]
  congr 1
  rw [sub_add_eq_sub_sub, sub_eq_add_neg]

private theorem spehEulerInv_one {K : Type} [Field K]
    (d : Nat) (α : Nat → K) (r T : K) :
    spehEulerInv d 1 α r T = (localEulerInv d α T) ^ 1 := by
  rw [spehEulerInv_factor, pow_one]
  simp [prodFin]

private theorem two_pow_succ_ne_one_nat : ∀ r : Nat, 2 ^ (r + 1) ≠ 1
  | 0 => by decide
  | r + 1 => by
    have hge : 2 ≤ 2 ^ (r + 1) := by
      induction r with
      | zero => decide
      | succ t iht =>
        rw [Nat.pow_succ]
        omega
    rw [Nat.pow_succ]
    omega

private theorem spehEulerInv_separates_naive (m : Nat) (hm : 2 ≤ m) :
    spehEulerInv 1 m (fun _ => (1 : ℚ)) (2 : ℚ) ((2 : ℚ) ^ (1 - (m : Int))) = 0 ∧
    (localEulerInv 1 (fun _ => (1 : ℚ)) ((2 : ℚ) ^ (1 - (m : Int)))) ^ m ≠ 0 := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ r =>
      constructor
      · unfold spehEulerInv
        simp only [prodFin, one_mul]
        have hexp :
            2 * (((r + 1 : Nat) : Int)) - (((r + 1 + 1 - 1 : Nat) : Int)) = ((r + 1 : Nat) : Int) := by
          omega
        have hexp2 : (1 : Int) - (((r + 1 + 1 : Nat) : Int)) = -(((r + 1 : Nat) : Int)) := by
          omega
        rw [hexp, hexp2]
        have h2ne : (2 : ℚ) ≠ 0 := by decide
        have hlast :
            (1 : ℚ) - (2 : ℚ) ^ (((r + 1 : Nat) : Int)) * (2 : ℚ) ^ (-(((r + 1 : Nat) : Int))) = 0 := by
          rw [← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, sub_self]
        rw [hlast, mul_zero]
      · unfold localEulerInv
        simp only [prodFin, one_mul]
        apply pow_ne_zero
        have hexp2 : (1 : Int) - (((r + 1 + 1 : Nat) : Int)) = -(((r + 1 : Nat) : Int)) := by
          omega
        rw [hexp2, zpow_neg, zpow_natCast]
        intro hsub
        have hinv : ((2 : ℚ) ^ (r + 1))⁻¹ = 1 := (sub_eq_zero.mp hsub).symm
        have hpow : (2 : ℚ) ^ (r + 1) = 1 := by
          have := congrArg Inv.inv hinv
          simpa using this
        have hcast : ((2 ^ (r + 1) : Nat) : ℚ) = ((1 : Nat) : ℚ) := by
          simpa using hpow
        exact two_pow_succ_ne_one_nat r (Nat.cast_injective hcast)

end OMA.P_mo_275572

theorem OMA.solution : type_of% @OMA.S_mo_275572.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ d m α r T
    exact OMA.P_mo_275572.spehEulerInv_factor d m α r T
  · exact OMA.P_mo_275572.spehShift_rev
  · exact OMA.P_mo_275572.spehShift_sum_zero
  · intro K _ m L Ldual eps hfe s
    exact OMA.P_mo_275572.spehCompletedL_funcEq m L Ldual eps hfe s
  · intro K _ d α r T
    exact OMA.P_mo_275572.spehEulerInv_one d α r T
  · exact OMA.P_mo_275572.spehEulerInv_separates_naive
