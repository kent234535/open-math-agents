import OMAStatements.S_mo_122724

namespace OMA.S_mo_122724

private theorem signPow_mul_self (n : Nat) : signPow n * signPow n = 1 := by
  unfold signPow
  cases hm : n % 2 with
  | zero => decide
  | succ r =>
    have hne : Nat.succ r ≠ 0 := Nat.succ_ne_zero r
    rw [if_neg hne]
    decide

private theorem signPow_even (d : Nat) : signPow (2 * d) = 1 := by
  unfold signPow
  rw [Nat.mul_mod_right]
  decide

private theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow
  rw [Nat.add_mod]
  have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
  cases h1 : a % 2 with
  | zero =>
    cases h2 : b % 2 with
    | zero => decide
    | succ r2 =>
      cases r2 with
      | zero => decide
      | succ r2' =>
        rw [h2] at hb
        exact absurd hb (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r2'))))
  | succ r1 =>
    cases r1 with
    | zero =>
      cases h2 : b % 2 with
      | zero => decide
      | succ r2 =>
        cases r2 with
        | zero => decide
        | succ r2' =>
          rw [h2] at hb
          exact absurd hb (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r2'))))
    | succ r1' =>
      rw [h1] at ha
      exact absurd ha (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r1'))))

private theorem signPow_sub_even (d m : Nat) (hm : m ≤ 2 * d) :
    signPow (2 * d - m) = signPow m := by
  have hsum : signPow (2 * d - m) * signPow m = 1 := by
    rw [← signPow_add, Nat.sub_add_cancel hm, signPow_even]
  calc signPow (2 * d - m)
      = signPow (2 * d - m) * (signPow m * signPow m) := by
        rw [signPow_mul_self, Int.mul_one]
    _ = (signPow (2 * d - m) * signPow m) * signPow m := (Int.mul_assoc _ _ _).symm
    _ = signPow m := by rw [hsum, Int.one_mul]

private theorem part1_involutions (d : Nat) (p : Nat → Int) (m : Nat) :
    (m ≤ 2 * d → actS (2 * d) (actS (2 * d) p) m = p m) ∧
    actConj (actConj p) m = p m ∧
    actS (2 * d) (actConj p) m = actConj (actS (2 * d) p) m := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    simp only [actS]
    have hsub_le : 2 * d - m ≤ 2 * d := Nat.sub_le (2 * d) m
    rw [if_pos hm, if_pos hsub_le, Nat.sub_sub_self hm,
        signPow_sub_even d m hm, ← Int.mul_assoc, signPow_mul_self, Int.one_mul]
  · simp only [actConj]
    rw [← Int.mul_assoc, signPow_mul_self, Int.one_mul]
  · simp only [actS, actConj]
    cases Nat.lt_or_ge (2 * d) m with
    | inl hgt =>
      have hnot : ¬ (m ≤ 2 * d) := Nat.not_le_of_gt hgt
      simp only [if_neg hnot, Int.mul_zero]
    | inr hm =>
      simp only [if_pos hm]
      rw [← Int.mul_assoc, ← Int.mul_assoc, signPow_sub_even d m hm]

private theorem part2_eigenspace_decomp (d : Nat) (p : Nat → Int) (m : Nat) :
    evenPart p m + oddPart p m = 2 * p m ∧
    actConj (evenPart p) m = evenPart p m ∧
    actConj (oddPart p) m = -(oddPart p m) ∧
    (m % 2 = 1 → evenPart p m = 0) ∧
    (m % 2 = 0 → oddPart p m = 0) ∧
    ((∀ j : Nat, p j + actS (2 * d) p j = 0) →
      evenPart p m + actS (2 * d) (evenPart p) m = 0 ∧
      oddPart p m + actS (2 * d) (oddPart p) m = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [evenPart, oddPart]
    rw [Int.add_assoc (p m), Int.add_comm (actConj p m) (p m - actConj p m),
        Int.sub_add_cancel, ← Int.two_mul]
  · simp only [actConj, evenPart]
    rw [Int.mul_add, ← Int.mul_assoc, signPow_mul_self, Int.one_mul, Int.add_comm]
  · simp only [actConj, oddPart]
    rw [Int.mul_sub, ← Int.mul_assoc, signPow_mul_self, Int.one_mul, Int.neg_sub]
  · intro hm1
    simp only [evenPart, actConj, signPow]
    rw [hm1]
    have hne : (1 : Nat) ≠ 0 := by decide
    rw [if_neg hne, Int.neg_one_mul, Int.add_right_neg]
  · intro hm0
    simp only [oddPart, actConj, signPow]
    rw [hm0, if_pos rfl, Int.one_mul, Int.sub_self]
  · intro hS
    have hadd : ∀ (a b : Nat → Int) (k : Nat),
        actS (2 * d) (fun j => a j + b j) k = actS (2 * d) a k + actS (2 * d) b k := by
      intro a b k
      simp only [actS]
      cases Nat.lt_or_ge (2 * d) k with
      | inl hgt =>
        have hnot : ¬ (k ≤ 2 * d) := Nat.not_le_of_gt hgt
        simp only [if_neg hnot, Int.add_zero]
      | inr hk =>
        simp only [if_pos hk, Int.mul_add]
    have hsub : ∀ (a b : Nat → Int) (k : Nat),
        actS (2 * d) (fun j => a j - b j) k = actS (2 * d) a k - actS (2 * d) b k := by
      intro a b k
      simp only [actS]
      cases Nat.lt_or_ge (2 * d) k with
      | inl hgt =>
        have hnot : ¬ (k ≤ 2 * d) := Nat.not_le_of_gt hgt
        simp only [if_neg hnot, Int.sub_self]
      | inr hk =>
        simp only [if_pos hk, Int.mul_sub]
    have hSconj : actConj p m + actS (2 * d) (actConj p) m = 0 := by
      rw [(part1_involutions d p m).2.2]
      simp only [actConj]
      rw [← Int.mul_add, hS m, Int.mul_zero]
    constructor
    · change (p m + actConj p m) + actS (2 * d) (fun j => p j + actConj p j) m = 0
      rw [hadd p (actConj p) m]
      have hrearr : (p m + actConj p m) + (actS (2 * d) p m + actS (2 * d) (actConj p) m) =
          (p m + actS (2 * d) p m) + (actConj p m + actS (2 * d) (actConj p) m) := by
        rw [Int.add_assoc (p m), ← Int.add_assoc (actConj p m),
            Int.add_comm (actConj p m) (actS (2 * d) p m),
            Int.add_assoc (actS (2 * d) p m), ← Int.add_assoc (p m)]
      rw [hrearr, hS m, hSconj, Int.add_zero]
    · change (p m - actConj p m) + actS (2 * d) (fun j => p j - actConj p j) m = 0
      rw [hsub p (actConj p) m]
      have hrearr : (p m - actConj p m) + (actS (2 * d) p m - actS (2 * d) (actConj p) m) =
          (p m + actS (2 * d) p m) - (actConj p m + actS (2 * d) (actConj p) m) := by
        rw [Int.sub_eq_add_neg (a := p m), Int.sub_eq_add_neg (a := actS (2 * d) p m),
            Int.sub_eq_add_neg (a := p m + actS (2 * d) p m), Int.neg_add,
            Int.add_assoc (p m), ← Int.add_assoc (-(actConj p m)),
            Int.add_comm (-(actConj p m)) (actS (2 * d) p m),
            Int.add_assoc (actS (2 * d) p m), ← Int.add_assoc (p m)]
      rw [hrearr, hS m, hSconj, Int.sub_self]

private theorem sumUpTo_congr (F G : Nat → Int) :
    ∀ n : Nat, (∀ j : Nat, j ≤ n → F j = G j) → sumUpTo F n = sumUpTo G n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    rw [sumUpTo_congr F G n (fun j hj => h j (Nat.le_succ_of_le hj)), h (n + 1) (Nat.le_refl _)]

private theorem sumUpTo_shift (F : Nat → Int) :
    ∀ n : Nat, sumUpTo F (n + 1) = F 0 + sumUpTo (fun j => F (j + 1)) n
  | 0 => rfl
  | n + 1 => by
    change sumUpTo F (n + 1) + F (n + 2) = F 0 + (sumUpTo (fun j => F (j + 1)) n + F (n + 2))
    rw [sumUpTo_shift F n, Int.add_assoc]

private theorem sumUpTo_reverse (F : Nat → Int) :
    ∀ n : Nat, sumUpTo (fun j => F (n - j)) n = sumUpTo F n
  | 0 => rfl
  | n + 1 => by
    rw [sumUpTo_shift (fun j => F (n + 1 - j)) n, Nat.sub_zero]
    have hcongr : sumUpTo (fun j => F (n + 1 - (j + 1))) n = sumUpTo (fun j => F (n - j)) n :=
      sumUpTo_congr _ _ n (fun j _ => by rw [Nat.succ_sub_succ])
    rw [hcongr, sumUpTo_reverse F n, Int.add_comm]
    rfl

private theorem sumUpTo_mul_left (c : Int) (F : Nat → Int) :
    ∀ n : Nat, sumUpTo (fun j => c * F j) n = c * sumUpTo F n
  | 0 => rfl
  | n + 1 => by
    simp only [sumUpTo]
    rw [sumUpTo_mul_left c F n, ← Int.mul_add]

private theorem sumUpTo_neg (F : Nat → Int) :
    ∀ n : Nat, sumUpTo (fun j => -(F j)) n = -(sumUpTo F n)
  | 0 => rfl
  | n + 1 => by
    simp only [sumUpTo]
    rw [sumUpTo_neg F n, Int.neg_add]

private theorem part3_pairing :
    (∀ (d : Nat) (p q : Nat → Int),
      periodPairing (2 * d) p q = periodPairing (2 * d) q p ∧
      periodPairing (2 * d) (actS (2 * d) p) (actS (2 * d) q) = periodPairing (2 * d) p q ∧
      periodPairing (2 * d) (actConj p) (actConj q) = periodPairing (2 * d) p q ∧
      ((∀ j : Nat, actConj p j = p j) → (∀ j : Nat, actConj q j = -(q j)) →
        periodPairing (2 * d) p q = 0)) ∧
    (∀ (w : Nat) (c1 c2 : Int) (p q : Nat → Int),
      periodPairing w (fun m => c1 * p m) (fun m => c2 * q m) =
        c1 * c2 * periodPairing w p q) := by
  constructor
  · intro d p q
    have hsymm : periodPairing (2 * d) p q = periodPairing (2 * d) q p := by
      unfold periodPairing
      rw [← sumUpTo_reverse (fun j => signPow j * q j * p (2 * d - j)) (2 * d)]
      apply sumUpTo_congr
      intro j hj
      rw [Nat.sub_sub_self hj, signPow_sub_even d j hj,
          Int.mul_assoc, Int.mul_comm (p j) (q (2 * d - j)), ← Int.mul_assoc]
    have hSinv : periodPairing (2 * d) (actS (2 * d) p) (actS (2 * d) q) =
        periodPairing (2 * d) p q := by
      unfold periodPairing
      rw [← sumUpTo_reverse (fun j => signPow j * p j * q (2 * d - j)) (2 * d)]
      apply sumUpTo_congr
      intro j hj
      simp only [actS]
      have hsub_le : 2 * d - j ≤ 2 * d := Nat.sub_le (2 * d) j
      rw [if_pos hj, if_pos hsub_le, Nat.sub_sub_self hj, signPow_sub_even d j hj]
      have h1 : signPow j * (signPow j * p (2 * d - j)) = p (2 * d - j) := by
        rw [← Int.mul_assoc, signPow_mul_self, Int.one_mul]
      rw [h1, Int.mul_comm (p (2 * d - j)) (signPow j * q j),
          Int.mul_assoc, Int.mul_comm (q j) (p (2 * d - j)), ← Int.mul_assoc]
    have hCinv : periodPairing (2 * d) (actConj p) (actConj q) =
        periodPairing (2 * d) p q := by
      unfold periodPairing
      apply sumUpTo_congr
      intro j hj
      simp only [actConj]
      rw [signPow_sub_even d j hj]
      have h1 : signPow j * (signPow j * p j) = p j := by
        rw [← Int.mul_assoc, signPow_mul_self, Int.one_mul]
      rw [h1, Int.mul_comm (p j) (signPow j * q (2 * d - j)),
          Int.mul_assoc, Int.mul_comm (q (2 * d - j)) (p j), ← Int.mul_assoc]
    refine ⟨hsymm, hSinv, hCinv, ?_⟩
    intro hp hq
    have hneg : periodPairing (2 * d) p q = -(periodPairing (2 * d) p q) := by
      calc periodPairing (2 * d) p q
          = periodPairing (2 * d) (actConj p) (actConj q) := hCinv.symm
        _ = -(periodPairing (2 * d) p q) := by
            unfold periodPairing
            rw [← sumUpTo_neg]
            apply sumUpTo_congr
            intro j _
            rw [hp j, hq (2 * d - j), Int.mul_neg]
    have h2 : 2 * periodPairing (2 * d) p q = 0 := by
      rw [Int.two_mul]
      have hadd := congrArg (· + periodPairing (2 * d) p q) hneg
      rw [Int.add_left_neg] at hadd
      exact hadd
    cases Int.mul_eq_zero.mp h2 with
    | inl h20 => exact absurd h20 (by decide)
    | inr hz => exact hz
  · intro w c1 c2 p q
    unfold periodPairing
    rw [← sumUpTo_mul_left (c1 * c2)]
    apply sumUpTo_congr
    intro j _
    have h1 : signPow j * (c1 * p j) * (c2 * q (w - j)) =
        c1 * c2 * (signPow j * p j * q (w - j)) := by
      rw [← Int.mul_assoc (signPow j) c1 (p j), Int.mul_comm (signPow j) c1,
          Int.mul_assoc c1 (signPow j) (p j), Int.mul_assoc c1 (signPow j * p j),
          ← Int.mul_assoc (signPow j * p j) c2 (q (w - j)),
          Int.mul_comm (signPow j * p j) c2, Int.mul_assoc c2 (signPow j * p j),
          ← Int.mul_assoc c1 c2]
    exact h1

private theorem part4_central_critical (d : Nat) (p : Nat → Int) :
    (d % 2 = 0 → p d + actS (2 * d) p d = 0 → p d = 0) ∧
    (d % 2 = 1 → p d + actS (2 * d) p d = 0) := by
  have hd_le : d ≤ 2 * d := by
    rw [Nat.two_mul]
    exact Nat.le_add_right d d
  have hsub : 2 * d - d = d := by
    rw [Nat.two_mul, Nat.add_sub_cancel]
  constructor
  · intro heven hS
    simp only [actS, signPow] at hS
    rw [if_pos hd_le, hsub, heven, if_pos rfl, Int.one_mul, ← Int.two_mul] at hS
    cases Int.mul_eq_zero.mp hS with
    | inl h20 => exact absurd h20 (by decide)
    | inr hz => exact hz
  · intro hodd
    simp only [actS, signPow]
    rw [if_pos hd_le, hsub, hodd]
    have hne : (1 : Nat) ≠ 0 := by decide
    rw [if_neg hne, Int.neg_one_mul, Int.add_right_neg]

end OMA.S_mo_122724

theorem OMA.solution : type_of% @OMA.S_mo_122724.main :=
  ⟨OMA.S_mo_122724.part1_involutions,
   OMA.S_mo_122724.part2_eigenspace_decomp,
   OMA.S_mo_122724.part3_pairing,
   OMA.S_mo_122724.part4_central_critical⟩
