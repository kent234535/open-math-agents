import OMAStatements.S_mo_245014

open OMA.S_mo_245014

private lemma weyl_comm (f : Series) : commOp dOp xMul f = f := by
  funext k
  cases k with
  | zero =>
    dsimp [commOp, pSub, dOp, xMul]
    ring
  | succ m =>
    dsimp [commOp, pSub, dOp, xMul]
    ring

private lemma leibniz_xPow (n : Nat) (f : Series) (hn : 1 ≤ n) :
    dOp (xPowMul n f) = pAdd (pScale (n : Int) (xPowMul (n - 1) f)) (xPowMul n (dOp f)) := by
  funext k
  dsimp [dOp, xPowMul, pAdd, pScale]
  by_cases h1 : k + 1 < n
  · have h2 : k < n - 1 := Nat.lt_sub_iff_add_lt.mpr h1
    have h3 : k < n := Nat.lt_trans (Nat.lt_succ_self k) h1
    rw [if_pos h1, if_pos h2, if_pos h3]
    ring
  · have hge1 : n ≤ k + 1 := Nat.not_lt.mp h1
    have hnot2 : ¬ (k < n - 1) := fun hlt => h1 (Nat.lt_sub_iff_add_lt.mp hlt)
    by_cases h3 : k < n
    · have hk_eq : k + 1 = n := Nat.le_antisymm h3 hge1
      have hsub0 : k + 1 - n = 0 := by rw [hk_eq, Nat.sub_self]
      have hsub1 : k - (n - 1) = 0 := by
        have hk : k = n - 1 := by rw [← hk_eq]; rfl
        rw [hk, Nat.sub_self]
      have hkn : (k : Int) + 1 = (n : Int) := by rw [← hk_eq]; rfl
      rw [if_neg h1, if_neg hnot2, if_pos h3, hsub0, hsub1, hkn]
      ring
    · have hge3 : n ≤ k := Nat.not_lt.mp h3
      have hsub_eq1 : k + 1 - n = (k - n) + 1 := Nat.succ_sub hge3
      have hsub_eq2 : k - (n - 1) = (k - n) + 1 := by
        have h1' : k - (n - 1) + (n - 1) = (k - n) + 1 + (n - 1) := by
          rw [Nat.sub_add_cancel (Nat.le_trans (Nat.sub_le n 1) hge3),
              Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn,
              Nat.sub_add_cancel hge3]
        exact Nat.add_right_cancel h1'
      have hnat_sum : n + (k - n) = k := by
        rw [Nat.add_comm, Nat.sub_add_cancel hge3]
      have hint_sum : (n : Int) + ((k - n : Nat) : Int) = (k : Int) := by
        have := congrArg (fun m : Nat => (m : Int)) hnat_sum
        exact this
      rw [if_neg h1, if_neg hnot2, if_neg h3, hsub_eq1, hsub_eq2]
      have hl : (((k : Int) + 1) * f (k - n + 1)) =
          ((n : Int) + ((k - n : Nat) : Int) + 1) * f (k - n + 1) := by
        rw [hint_sum]
      exact Eq.trans hl (by ring)

private lemma sl2_he (lam : Int) (f : Series) :
    commOp (hOp lam) eOp f = pScale 2 (eOp f) := by
  funext k
  cases k with
  | zero =>
    dsimp [commOp, pSub, pScale, hOp, eOp, dOp, xMul]
    ring
  | succ m =>
    dsimp [commOp, pSub, pScale, hOp, eOp, dOp, xMul]
    ring

private lemma sl2_hf (lam : Int) (f : Series) :
    commOp (hOp lam) (fOp lam) f = pScale (-2) (fOp lam f) := by
  funext k
  cases k with
  | zero =>
    dsimp [commOp, pSub, pScale, hOp, fOp, dOp, xMul]
    ring
  | succ m =>
    cases m with
    | zero =>
      dsimp [commOp, pSub, pScale, hOp, fOp, dOp, xMul]
      ring
    | succ r =>
      dsimp [commOp, pSub, pScale, hOp, fOp, dOp, xMul]
      ring

private lemma sl2_ef (lam : Int) (f : Series) :
    commOp eOp (fOp lam) f = hOp lam f := by
  funext k
  cases k with
  | zero =>
    dsimp [commOp, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
    ring
  | succ m =>
    cases m with
    | zero =>
      dsimp [commOp, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
      ring
    | succ r =>
      dsimp [commOp, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
      ring

private lemma casimir_scalar (lam : Int) (f : Series) :
    casimirOp lam f = pScale (lam * (lam + 2)) f := by
  funext k
  cases k with
  | zero =>
    dsimp [casimirOp, pAdd, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
    ring
  | succ m =>
    cases m with
    | zero =>
      dsimp [casimirOp, pAdd, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
      ring
    | succ r =>
      dsimp [casimirOp, pAdd, pSub, pScale, hOp, eOp, fOp, dOp, xMul]
      ring

private lemma global_sections_preserved (lam : Nat) (f : Series)
    (hf : ∀ k, lam < k → f k = 0) :
    (∀ k, lam < k → eOp f k = 0) ∧
    (∀ k, lam < k → hOp (lam : Int) f k = 0) ∧
    (∀ k, lam < k → fOp (lam : Int) f k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp [eOp, dOp]
    rw [hf (k + 1) (Nat.lt_trans hk (Nat.lt_succ_self k))]
    ring
  · intro k hk
    cases k with
    | zero => exact absurd hk (Nat.not_lt_zero lam)
    | succ m =>
      dsimp [hOp, pSub, pScale, xMul, dOp]
      rw [hf (m + 1) hk]
      ring
  · intro k hk
    cases k with
    | zero => exact absurd hk (Nat.not_lt_zero lam)
    | succ m =>
      cases m with
      | zero =>
        have hlam0 : lam = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hk)
        dsimp [fOp, pSub, pScale, xMul, dOp]
        rw [hlam0]
        ring
      | succ r =>
        dsimp [fOp, pSub, pScale, xMul, dOp]
        have hge : lam ≤ r + 1 := Nat.lt_succ_iff.mp hk
        rcases Nat.eq_or_lt_of_le hge with hEq | hLt
        · rw [hEq, Int.natCast_add]
          ring
        · rw [hf (r + 1) hLt]
          ring

private lemma intPow_eq_zero {x : Int} : ∀ n : Nat, intPow x n = 0 → x = 0
  | 0, h => by dsimp [intPow] at h; exact absurd h (by decide)
  | n + 1, h => by
    dsimp [intPow] at h
    rcases Int.mul_eq_zero.mp h with hx | hrest
    · exact hx
    · exact intPow_eq_zero n hrest

private lemma fermat_smooth (n : Nat) (x y z : Int) (hn : 1 ≤ n)
    (hx : (n : Int) * intPow x (n - 1) = 0)
    (hy : (n : Int) * intPow y (n - 1) = 0)
    (hz : -((n : Int) * intPow z (n - 1)) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hn0 : (n : Int) ≠ 0 := by
    intro h
    have hnat : n = 0 := Int.ofNat.inj h
    rw [hnat] at hn
    exact Nat.not_succ_le_zero 0 hn
  have hpx : intPow x (n - 1) = 0 :=
    (Int.mul_eq_zero.mp hx).resolve_left hn0
  have hpy : intPow y (n - 1) = 0 :=
    (Int.mul_eq_zero.mp hy).resolve_left hn0
  have hnz : (n : Int) * intPow z (n - 1) = 0 := by
    have : (n : Int) * intPow z (n - 1) = -(-((n : Int) * intPow z (n - 1))) := by ring
    rw [this, hz]; rfl
  have hpz : intPow z (n - 1) = 0 :=
    (Int.mul_eq_zero.mp hnz).resolve_left hn0
  exact ⟨intPow_eq_zero (n - 1) hpx, intPow_eq_zero (n - 1) hpy, intPow_eq_zero (n - 1) hpz⟩

private lemma intPow_mul_pred (x : Int) (n : Nat) (hn : 1 ≤ n) :
    x * intPow x (n - 1) = intPow x n := by
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ m => rfl

private lemma fermat_euler (n : Nat) (x y z : Int) (hn : 1 ≤ n) :
    x * ((n : Int) * intPow x (n - 1)) +
    y * ((n : Int) * intPow y (n - 1)) +
    z * (-((n : Int) * intPow z (n - 1))) =
    (n : Int) * (intPow x n + intPow y n - intPow z n) := by
  have hx := intPow_mul_pred x n hn
  have hy := intPow_mul_pred y n hn
  have hz := intPow_mul_pred z n hn
  have hstep :
      x * ((n : Int) * intPow x (n - 1)) +
      y * ((n : Int) * intPow y (n - 1)) +
      z * (-((n : Int) * intPow z (n - 1))) =
      (n : Int) * (x * intPow x (n - 1) + y * intPow y (n - 1) - z * intPow z (n - 1)) := by ring
  rw [hstep, hx, hy, hz]

private lemma fermat_koszul (n : Nat) (x y z : Int) :
    intPow y (n - 1) * ((n : Int) * intPow x (n - 1)) -
    intPow x (n - 1) * ((n : Int) * intPow y (n - 1)) = 0 ∧
    intPow z (n - 1) * ((n : Int) * intPow x (n - 1)) +
    intPow x (n - 1) * (-((n : Int) * intPow z (n - 1))) = 0 ∧
    intPow z (n - 1) * ((n : Int) * intPow y (n - 1)) +
    intPow y (n - 1) * (-((n : Int) * intPow z (n - 1))) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

private lemma fermat_flat_section (n : Nat) (hn : 1 ≤ n) :
    ∀ k : Nat, fermatOp n ((k * n : Nat) : Int) (oneMinusXPow n k) = zeroSeries
  | 0 => by
    funext m
    dsimp [fermatOp, oneMinusXPow, unitSeries, zeroSeries, pAdd, pSub, pScale, dOp, xPowMul]
    split <;> ring
  | k + 1 => by
    have ih := fermat_flat_section n hn k
    have hleib := leibniz_xPow n (oneMinusXPow n k) hn
    funext m
    have hih := congrFun ih m
    have hl1 := congrFun hleib m
    have hl2 : dOp (xPowMul n (oneMinusXPow n k)) (m - n) =
        pAdd (pScale (n : Int) (xPowMul (n - 1) (oneMinusXPow n k)))
          (xPowMul n (dOp (oneMinusXPow n k))) (m - n) := congrFun hleib (m - n)
    dsimp [fermatOp, oneMinusXPow, zeroSeries, pAdd, pSub, pScale, dOp, xPowMul] at hih hl1 hl2 ⊢
    by_cases hm : m < n
    · rw [if_pos hm] at hih hl1 ⊢
      by_cases hm1 : m < n - 1
      · rw [if_pos hm1] at hih hl1 ⊢
        have hstep : ((m : Int) + 1) * (oneMinusXPow n k (m + 1) -
            (if m + 1 < n then 0 else oneMinusXPow n k (m + 1 - n))) =
            ((m : Int) + 1) * oneMinusXPow n k (m + 1) -
            ((m : Int) + 1) * (if m + 1 < n then 0 else oneMinusXPow n k (m + 1 - n)) := by ring
        rw [hstep, hl1]
        have : ((m : Int) + 1) * oneMinusXPow n k (m + 1) - ((n : Int) * 0 + 0) - 0 +
            ((k : Int) + 1) * (n : Int) * 0 =
            ((m : Int) + 1) * oneMinusXPow n k (m + 1) - 0 + (k : Int) * (n : Int) * 0 := by ring
        rw [this]; exact hih
      · rw [if_neg hm1] at hih hl1 ⊢
        have hstep : ((m : Int) + 1) * (oneMinusXPow n k (m + 1) -
            (if m + 1 < n then 0 else oneMinusXPow n k (m + 1 - n))) =
            ((m : Int) + 1) * oneMinusXPow n k (m + 1) -
            ((m : Int) + 1) * (if m + 1 < n then 0 else oneMinusXPow n k (m + 1 - n)) := by ring
        rw [hstep, hl1]
        have hm1_lt : m - (n - 1) < n := by
          have : m - (n - 1) ≤ m := Nat.sub_le m (n - 1)
          exact Nat.lt_of_le_of_lt this hm
        rw [if_pos hm1_lt]
        have : ((m : Int) + 1) * oneMinusXPow n k (m + 1) -
            ((n : Int) * oneMinusXPow n k (m - (n - 1)) + 0) - 0 +
            ((k : Int) + 1) * (n : Int) * (oneMinusXPow n k (m - (n - 1)) - 0) =
            ((m : Int) + 1) * oneMinusXPow n k (m + 1) - 0 +
            (k : Int) * (n : Int) * oneMinusXPow n k (m - (n - 1)) := by ring
        rw [this]; exact hih
    · have hge : n ≤ m := Nat.not_lt.mp hm
      have hnot1 : ¬ (m < n - 1) := Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le n 1) hge)
      have hih_sub := congrFun ih (m - n)
      dsimp [fermatOp, zeroSeries, pAdd, pSub, pScale, dOp, xPowMul] at hih_sub
      rw [if_neg hm, if_neg hnot1] at hih hl1 ⊢
      have hstep1 : ((m : Int) + 1) * (oneMinusXPow n k (m + 1) -
          (if m + 1 < n then 0 else oneMinusXPow n k (m + 1 - n))) =
          ((m : Int) + 1) * oneMinusXPow n k (m + 1) -
          ((m : Int) + 1) * (if m + 1 < n then 0 else oneMinusXPow n k (m + 1 - n)) := by ring
      have hstep2 : (((m - n : Nat) : Int) + 1) * (oneMinusXPow n k (m - n + 1) -
          (if m - n + 1 < n then 0 else oneMinusXPow n k (m - n + 1 - n))) =
          (((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) -
          (((m - n : Nat) : Int) + 1) * (if m - n + 1 < n then 0 else oneMinusXPow n k (m - n + 1 - n)) := by ring
      rw [hstep1, hl1, hstep2, hl2]
      have hlt_iff : (m - (n - 1) < n) ↔ (m - n < n - 1) := by
        have heq : m - (n - 1) = (m - n) + 1 := by
          have h1' : m - (n - 1) + (n - 1) = (m - n) + 1 + (n - 1) := by
            rw [Nat.sub_add_cancel (Nat.le_trans (Nat.sub_le n 1) hge),
                Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn,
                Nat.sub_add_cancel hge]
          exact Nat.add_right_cancel h1'
        rw [heq]
        exact Nat.lt_sub_iff_add_lt.symm
      by_cases hsub : m - n < n - 1
      · have hsub1 : m - (n - 1) < n := hlt_iff.mpr hsub
        rw [if_pos hsub] at hih_sub hl2 ⊢
        rw [if_pos hsub1]
        have hcomb :
            ((m : Int) + 1) * oneMinusXPow n k (m + 1) -
            ((n : Int) * oneMinusXPow n k (m - (n - 1)) +
              (((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1)) -
            ((((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) -
              ((n : Int) * 0 + (if m - n < n then 0 else (((m - n - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n - n + 1)))) +
            ((k : Int) + 1) * (n : Int) * (oneMinusXPow n k (m - (n - 1)) - 0) =
            (((m : Int) + 1) * oneMinusXPow n k (m + 1) -
              (((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) +
              (k : Int) * (n : Int) * oneMinusXPow n k (m - (n - 1))) -
            ((((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) -
              (if m - n < n then 0 else (((m - n - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n - n + 1)) +
              (k : Int) * (n : Int) * 0) := by ring
        rw [hcomb, hih, hih_sub]; ring
      · have hsub1 : ¬ (m - (n - 1) < n) := fun h => hsub (hlt_iff.mp h)
        have hidx_eq : m - (n - 1) - n = m - n - (n - 1) := by
          rw [Nat.sub_right_comm]
        rw [if_neg hsub] at hih_sub hl2 ⊢
        rw [if_neg hsub1, hidx_eq]
        have hcomb :
            ((m : Int) + 1) * oneMinusXPow n k (m + 1) -
            ((n : Int) * oneMinusXPow n k (m - (n - 1)) +
              (((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1)) -
            ((((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) -
              ((n : Int) * oneMinusXPow n k (m - n - (n - 1)) +
                (if m - n < n then 0 else (((m - n - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n - n + 1)))) +
            ((k : Int) + 1) * (n : Int) * (oneMinusXPow n k (m - (n - 1)) - oneMinusXPow n k (m - n - (n - 1))) =
            (((m : Int) + 1) * oneMinusXPow n k (m + 1) -
              (((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) +
              (k : Int) * (n : Int) * oneMinusXPow n k (m - (n - 1))) -
            ((((m - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n + 1) -
              (if m - n < n then 0 else (((m - n - n : Nat) : Int) + 1) * oneMinusXPow n k (m - n - n + 1)) +
              (k : Int) * (n : Int) * oneMinusXPow n k (m - n - (n - 1))) := by ring
        rw [hcomb, hih, hih_sub]; ring

theorem OMA.solution : type_of% @OMA.S_mo_245014.main :=
  ⟨⟨weyl_comm, leibniz_xPow⟩,
   ⟨sl2_he, sl2_hf, sl2_ef, casimir_scalar, global_sections_preserved⟩,
   ⟨fermat_smooth, fermat_euler, fermat_koszul, fun n k hn => fermat_flat_section n hn k⟩⟩
