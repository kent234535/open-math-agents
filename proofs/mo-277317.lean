import OMAStatements.S_mo_277317

namespace OMA.S_mo_277317

private theorem mul_zero (R : CommRingF2) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

private def sumRange (R : CommRingF2) (F : Nat → R.Carrier) (a : Nat) : Nat → R.Carrier
  | 0 => F a
  | b + 1 => R.add (sumRange R F a b) (F (a + (b + 1)))

private theorem sumRange_zero_eq (R : CommRingF2) (F : Nat → R.Carrier) :
    ∀ n : Nat, sumRange R F 0 n = sumUpToR R F n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumUpToR, Nat.zero_add]
    rw [sumRange_zero_eq R F n]

private theorem sumRange_shift (R : CommRingF2) (F : Nat → R.Carrier) (a : Nat) :
    ∀ b : Nat, sumRange R F a (b + 1) = R.add (F a) (sumRange R F (a + 1) b)
  | 0 => rfl
  | b + 1 => by
    change R.add (sumRange R F a (b + 1)) (F (a + (b + 2))) =
           R.add (F a) (R.add (sumRange R F (a + 1) b) (F ((a + 1) + (b + 1))))
    rw [sumRange_shift R F a b, R.add_assoc]
    have hidx : a + (b + 2) = (a + 1) + (b + 1) := by
      rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1)]
    rw [hidx]

private theorem sumRange_peel_ends (R : CommRingF2) (F : Nat → R.Carrier) (a b : Nat)
    (heq : F a = F (a + (b + 2))) :
    sumRange R F a (b + 2) = sumRange R F (a + 1) b := by
  change R.add (sumRange R F a (b + 1)) (F (a + (b + 2))) = sumRange R F (a + 1) b
  rw [sumRange_shift R F a b, ← heq, R.add_comm (F a) (sumRange R F (a + 1) b),
      R.add_assoc, R.add_self, R.add_zero]

private theorem sumRange_symm_odd (R : CommRingF2) (F : Nat → R.Carrier) :
    ∀ (k a : Nat), (∀ j : Nat, j ≤ 2 * k + 1 → F (a + j) = F (a + (2 * k + 1 - j))) →
      sumRange R F a (2 * k + 1) = R.zero
  | 0, a, hsym => by
    change R.add (F a) (F (a + 1)) = R.zero
    have h0 := hsym 0 (by decide)
    simp only [Nat.add_zero, Nat.sub_zero] at h0
    rw [h0, R.add_self]
  | k + 1, a, hsym => by
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      rw [Nat.mul_succ, Nat.add_assoc (2 * k) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc]
    rw [h2]
    have hend : F a = F (a + ((2 * k + 1) + 2)) := by
      have h0 := hsym 0 (Nat.zero_le _)
      rw [Nat.add_zero, Nat.sub_zero, h2] at h0
      exact h0
    rw [sumRange_peel_ends R F a (2 * k + 1) hend]
    apply sumRange_symm_odd R F k (a + 1)
    intro j hj
    have hstep := hsym (j + 1) (by
      rw [h2]
      exact Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_succ _))
    have hL : a + (j + 1) = a + 1 + j := by
      rw [Nat.add_assoc, Nat.add_comm 1 j]
    have hR : a + (2 * (k + 1) + 1 - (j + 1)) = a + 1 + (2 * k + 1 - j) := by
      rw [h2, Nat.succ_sub_succ, Nat.add_assoc]
      have hsub : 2 * k + 1 + 1 - j = 1 + (2 * k + 1 - j) := by
        rw [Nat.add_comm (2 * k + 1) 1, Nat.add_sub_assoc hj]
      rw [hsub]
    rw [← hL, ← hR]
    exact hstep

private theorem sumRange_symm_even (R : CommRingF2) (F : Nat → R.Carrier) :
    ∀ (k a : Nat), (∀ j : Nat, j ≤ 2 * k → F (a + j) = F (a + (2 * k - j))) →
      sumRange R F a (2 * k) = F (a + k)
  | 0, a, _ => by simp only [sumRange, Nat.add_zero]
  | k + 1, a, hsym => by
    have h2 : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
    rw [h2]
    have hend : F a = F (a + (2 * k + 2)) := by
      have h0 := hsym 0 (Nat.zero_le _)
      rw [Nat.add_zero, Nat.sub_zero, h2] at h0
      exact h0
    rw [sumRange_peel_ends R F a (2 * k) hend]
    have hmid : a + 1 + k = a + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [← hmid]
    apply sumRange_symm_even R F k (a + 1)
    intro j hj
    have hstep := hsym (j + 1) (by
      rw [h2]
      exact Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_succ _))
    have hL : a + (j + 1) = a + 1 + j := by
      rw [Nat.add_assoc, Nat.add_comm 1 j]
    have hR : a + (2 * (k + 1) - (j + 1)) = a + 1 + (2 * k - j) := by
      rw [h2, Nat.succ_sub_succ, Nat.add_assoc]
      have hsub : 2 * k + 1 - j = 1 + (2 * k - j) := by
        rw [Nat.add_comm (2 * k) 1, Nat.add_sub_assoc hj]
      rw [hsub]
    rw [← hL, ← hR]
    exact hstep

private theorem part1_frobenius_sq (R : CommRingF2) (p : Nat → R.Carrier) (k : Nat) :
    polyMul R p p (2 * k + 1) = R.zero ∧
    polyMul R p p (2 * k) = R.mul (p k) (p k) := by
  unfold polyMul
  constructor
  · rw [← sumRange_zero_eq]
    apply sumRange_symm_odd R (fun j => R.mul (p j) (p (2 * k + 1 - j))) k 0
    intro j hj
    simp only [Nat.zero_add]
    rw [Nat.sub_sub_self hj, R.mul_comm]
  · rw [← sumRange_zero_eq]
    have h := sumRange_symm_even R (fun j => R.mul (p j) (p (2 * k - j))) k 0 (fun j hj => by
      simp only [Nat.zero_add]
      rw [Nat.sub_sub_self hj, R.mul_comm])
    rw [h, Nat.zero_add]
    have hsub : 2 * k - k = k := by
      rw [Nat.two_mul, Nat.add_sub_cancel]
    rw [hsub]

private theorem part2_dickson_pow2_support (R : CommRingF2) :
    ∀ (xs : List R.Carrier) (d : Nat), ¬ IsPow2 d → moorePoly R xs d = R.zero
  | [], d, hnot => by
    simp only [moorePoly]
    have hne : d ≠ 1 := fun h => hnot ⟨0, h⟩
    rw [if_neg hne]
  | a :: xs, d, hnot => by
    simp only [moorePoly, polyAdd, polyScale]
    have hscale : R.mul a (moorePoly R xs d) = R.zero := by
      rw [part2_dickson_pow2_support R xs d hnot, mul_zero]
    have hsq : polyMul R (moorePoly R xs) (moorePoly R xs) d = R.zero := by
      have hdiv := Nat.div_add_mod d 2
      cases hm : d % 2 with
      | zero =>
        rw [hm, Nat.add_zero] at hdiv
        rw [← hdiv, (part1_frobenius_sq R (moorePoly R xs) (d / 2)).2]
        have hnot_half : ¬ IsPow2 (d / 2) := by
          intro ⟨j, hj⟩
          apply hnot
          refine ⟨j + 1, ?_⟩
          rw [← hdiv, hj, Nat.pow_succ, Nat.mul_comm]
        rw [part2_dickson_pow2_support R xs (d / 2) hnot_half, R.zero_mul]
      | succ r =>
        cases r with
        | zero =>
          rw [hm] at hdiv
          rw [← hdiv, (part1_frobenius_sq R (moorePoly R xs) (d / 2)).1]
        | succ r' =>
          have hlt : d % 2 < 2 := Nat.mod_lt d (by decide)
          rw [hm] at hlt
          exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))))
    rw [hsq, hscale, R.add_zero]

private theorem not_isPow2_between (k m : Nat) (hlo : 2 ^ k < m) (hhi : m < 2 ^ (k + 1)) :
    ¬ IsPow2 m := by
  intro ⟨j, hj⟩
  rw [hj] at hlo hhi
  have h1 : k < j := by
    cases Nat.lt_or_ge k j with
    | inl h => exact h
    | inr h =>
      have hle : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
      exact absurd hlo (Nat.not_lt_of_ge hle)
  have h2 : k + 1 ≤ j := h1
  have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h2
  exact Nat.not_lt_of_ge hle hhi

private theorem part3_swBlock_vanishing (R : CommRingF2) (r : Nat) (xs : List R.Carrier)
    (hlen : xs.length = r + 1) :
    (∀ i : Nat, 0 < i → i < 2 ^ r → swBlock R xs i = R.zero) ∧
    (2 ≤ r → ∀ i : Nat, 2 ^ r < i → i < 2 ^ r + 2 ^ (r - 1) → swBlock R xs i = R.zero) := by
  constructor
  · intro i hi0 hir
    unfold swBlock
    rw [hlen]
    apply part2_dickson_pow2_support
    apply not_isPow2_between r
    · have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
      rw [h2]
      exact Nat.lt_sub_of_add_lt (Nat.add_lt_add_left hir (2 ^ r))
    · exact Nat.sub_lt (Nat.one_le_pow (r + 1) 2 (by decide)) hi0
  · intro hr i hlo hhi
    unfold swBlock
    rw [hlen]
    apply part2_dickson_pow2_support
    have hr1 : 1 ≤ r := Nat.le_trans (by decide) hr
    have hpow_r : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
      have heq : 2 ^ r = 2 ^ ((r - 1) + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hr1).symm
      rw [heq, Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    have hpow_r1 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    have htop : 2 ^ (r - 1 + 1) = 2 ^ r := by rw [Nat.sub_add_cancel hr1]
    apply not_isPow2_between (r - 1)
    · rw [hpow_r1]
      have hadd : 2 ^ (r - 1) + i < 2 ^ r + 2 ^ r := by
        have := Nat.add_lt_add_left hhi (2 ^ (r - 1))
        rw [← Nat.add_assoc, Nat.add_comm (2 ^ (r - 1)) (2 ^ r), Nat.add_assoc, ← hpow_r] at this
        exact this
      exact Nat.lt_sub_of_add_lt hadd
    · rw [htop, hpow_r1]
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_lt (Nat.lt_trans hhi (by
        have hpos : 2 ^ (r - 1) < 2 ^ r := by
          rw [hpow_r]
          exact Nat.lt_add_of_pos_right (Nat.one_le_pow (r - 1) 2 (by decide))
        exact Nat.add_lt_add_left hpos (2 ^ r)))) (Nat.add_lt_add_right hlo (2 ^ r))

private theorem sumUpToR_all_zero (R : CommRingF2) (F : Nat → R.Carrier) :
    ∀ n : Nat, (∀ k : Nat, k ≤ n → F k = R.zero) → sumUpToR R F n = R.zero
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpToR]
    rw [sumUpToR_all_zero R F n (fun k hk => h k (Nat.le_succ_of_le hk)),
        h (n + 1) (Nat.le_refl _), R.add_zero]

private theorem polyMul_gap_preserved (R : CommRingF2) (r i : Nat)
    (hi_hi : i < 2 ^ (r + 1))
    (u v : Nat → R.Carrier)
    (hu_low : ∀ k : Nat, 0 < k → k < 2 ^ r → u k = R.zero) (hu_i : u i = R.zero)
    (hv_low : ∀ k : Nat, 0 < k → k < 2 ^ r → v k = R.zero) (hv_i : v i = R.zero) :
    (∀ k : Nat, 0 < k → k < 2 ^ r → polyMul R u v k = R.zero) ∧
    polyMul R u v i = R.zero := by
  constructor
  · intro k hk0 hkr
    unfold polyMul
    apply sumUpToR_all_zero
    intro j hjk
    cases j with
    | zero =>
      rw [Nat.sub_zero, hv_low k hk0 hkr, mul_zero]
    | succ j' =>
      have hj0 : 0 < j' + 1 := Nat.succ_pos j'
      have hjr : j' + 1 < 2 ^ r := Nat.lt_of_le_of_lt hjk hkr
      rw [hu_low (j' + 1) hj0 hjr, R.zero_mul]
  · unfold polyMul
    apply sumUpToR_all_zero
    intro j hji
    cases j with
    | zero =>
      rw [Nat.sub_zero, hv_i, mul_zero]
    | succ j' =>
      cases Nat.lt_or_ge (j' + 1) (2 ^ r) with
      | inl hjr =>
        rw [hu_low (j' + 1) (Nat.succ_pos j') hjr, R.zero_mul]
      | inr hjge =>
        cases Nat.lt_or_eq_of_le hji with
        | inl hlt =>
          have hsub0 : 0 < i - (j' + 1) := Nat.sub_pos_of_lt hlt
          have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
            rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
          have hsubr : i - (j' + 1) < 2 ^ r := by
            apply Nat.sub_lt_left_of_lt_add (Nat.le_of_lt hlt)
            exact Nat.lt_of_lt_of_le hi_hi (h2 ▸ Nat.add_le_add_right hjge (2 ^ r))
          rw [hv_low (i - (j' + 1)) hsub0 hsubr, mul_zero]
        | inr heq =>
          rw [heq, hu_i, R.zero_mul]

private theorem whitneyProd_gap_zero (R : CommRingF2) (r i : Nat)
    (hi_lo : 2 ^ r < i) (hi_hi : i < 2 ^ (r + 1)) :
    ∀ ws : List (Nat → R.Carrier),
      (∀ w ∈ ws, (∀ k : Nat, 0 < k → k < 2 ^ r → w k = R.zero) ∧ w i = R.zero) →
      (∀ k : Nat, 0 < k → k < 2 ^ r → whitneyProd R ws k = R.zero) ∧
      whitneyProd R ws i = R.zero
  | [], _ => by
    refine ⟨?_, ?_⟩
    · intro k hk0 _
      simp only [whitneyProd, if_neg (Nat.ne_of_gt hk0)]
    · have hi0 : 0 < i := Nat.lt_trans (Nat.one_le_pow r 2 (by decide)) hi_lo
      simp only [whitneyProd, if_neg (Nat.ne_of_gt hi0)]
  | w :: ws, hall => by
    have hw := hall w (List.Mem.head ws)
    have hws := whitneyProd_gap_zero R r i hi_lo hi_hi ws
      (fun u hu => hall u (List.Mem.tail w hu))
    exact polyMul_gap_preserved R r i hi_hi w (whitneyProd R ws) hw.1 hw.2 hws.1 hws.2

private theorem part4_whitney_obstruction (R : CommRingF2) (r : Nat) (hr : 2 ≤ r)
    (blocks : List (List R.Carrier)) (hblocks : ∀ xs ∈ blocks, xs.length = r + 1)
    (i : Nat) (hlo : 2 ^ r < i) (hhi : i < 2 ^ r + 2 ^ (r - 1)) :
    whitneyProd R (blocks.map (swBlock R)) i = R.zero ∧
    (∀ (HX : Type) (zX : HX) (fstar : HX → R.Carrier),
      (∀ x y : HX, fstar x = fstar y → x = y) →
      fstar zX = R.zero →
      ∀ wE : HX, fstar wE = whitneyProd R (blocks.map (swBlock R)) i → wE = zX) := by
  have hi_hi : i < 2 ^ (r + 1) := by
    have hr1 : 1 ≤ r := Nat.le_trans (by decide) hr
    have hpow_r : 2 ^ (r - 1) < 2 ^ r := by
      have heq : 2 ^ r = 2 ^ ((r - 1) + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hr1).symm
      rw [heq, Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
      exact Nat.lt_add_of_pos_right (Nat.one_le_pow (r - 1) 2 (by decide))
    have hpow_r1 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    rw [hpow_r1]
    exact Nat.lt_trans hhi (Nat.add_lt_add_left hpow_r (2 ^ r))
  have hzero : whitneyProd R (blocks.map (swBlock R)) i = R.zero := by
    refine (whitneyProd_gap_zero R r i hlo hi_hi (blocks.map (swBlock R)) ?_).2
    intro w hw
    obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hw
    have hsw := part3_swBlock_vanishing R r xs (hblocks xs hxs)
    exact ⟨hsw.1, hsw.2 hr i hlo hhi⟩
  refine ⟨hzero, ?_⟩
  intro HX zX fstar hinj hf0 wE hwE
  rw [hzero, ← hf0] at hwE
  exact hinj wE zX hwE

end OMA.S_mo_277317

theorem OMA.solution : type_of% @OMA.S_mo_277317.main :=
  ⟨OMA.S_mo_277317.part1_frobenius_sq,
   OMA.S_mo_277317.part2_dickson_pow2_support,
   OMA.S_mo_277317.part3_swBlock_vanishing,
   OMA.S_mo_277317.part4_whitney_obstruction⟩
