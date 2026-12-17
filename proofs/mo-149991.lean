import OMAStatements.S_mo_149991

namespace OMA.S_mo_149991

private theorem sumUpTo_zero_tail (F : Nat → Nat) :
    ∀ n : Nat, (∀ k : Nat, 0 < k → k ≤ n → F k = 0) → sumUpTo F n = F 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumUpTo]
    rw [sumUpTo_zero_tail F n (fun k hk1 hk2 => h k hk1 (Nat.le_succ_of_le hk2)),
        h (n + 1) (Nat.succ_pos n) (Nat.le_refl _), Nat.add_zero]

private theorem mulSeries_hasseQ (p : Nat) (f : Nat → Nat) (n : Nat) :
    mulSeries p (hasseQ p) f n = f n % p := by
  unfold mulSeries
  have htail : ∀ k : Nat, 0 < k → k ≤ n → hasseQ p k * f (n - k) = 0 := by
    intro k hk _
    have hne : k ≠ 0 := Nat.ne_of_gt hk
    simp only [hasseQ, if_neg hne, Nat.zero_mul]
  rw [sumUpTo_zero_tail (fun k => hasseQ p k * f (n - k)) n htail]
  simp only [hasseQ, ↓reduceIte, Nat.sub_zero]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]

private theorem part1_q_identities (p : Nat) (hp : 0 < p) (f : Nat → Nat) (n : Nat) :
    Up p (Vp p f) n = f n % p ∧
    mulSeries p (hasseQ p) f n = f n % p ∧
    Up p (mulSeries p (hasseQ p) f) n = Up p f n ∧
    thetaOp p (Vp p f) n = 0 ∧
    Up p (thetaOp p f) n = 0 := by
  refine ⟨?_, mulSeries_hasseQ p f n, ?_, ?_, ?_⟩
  · unfold Up Vp
    rw [Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left n hp, Nat.mod_mod]
  · unfold Up
    rw [mulSeries_hasseQ p f (p * n), Nat.mod_mod]
  · unfold thetaOp Vp
    by_cases h : n % p = 0
    · rw [if_pos h, Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
    · rw [if_neg h, Nat.mul_zero, Nat.zero_mod]
  · unfold Up thetaOp
    rw [Nat.mod_mod, Nat.mul_assoc, Nat.mul_mod_right]

private theorem sumUpTo_add_zeros (F : Nat → Nat) (a : Nat) :
    ∀ m : Nat, (∀ j : Nat, 0 < j → j ≤ m → F (a + j) = 0) → sumUpTo F (a + m) = sumUpTo F a
  | 0, _ => rfl
  | m + 1, h => by
    change sumUpTo F (a + m) + F (a + (m + 1)) = sumUpTo F a
    rw [sumUpTo_add_zeros F a m (fun j hj1 hj2 => h j hj1 (Nat.le_succ_of_le hj2)),
        h (m + 1) (Nat.succ_pos m) (Nat.le_refl _), Nat.add_zero]

private theorem sumUpTo_p_blocks (p : Nat) (hp : 0 < p) (F : Nat → Nat) :
    ∀ n : Nat, (∀ k : Nat, k ≤ p * n → k % p ≠ 0 → F k = 0) →
      sumUpTo F (p * n) = sumUpTo (fun j => F (p * j)) n
  | 0, _ => by simp only [Nat.mul_zero, sumUpTo]
  | n + 1, h => by
    have ih := sumUpTo_p_blocks p hp F n (fun k hk hmod =>
      h k (Nat.le_trans hk (Nat.mul_le_mul_left p (Nat.le_succ n))) hmod)
    have hsplit : p * (n + 1) = (p * n + (p - 1)) + 1 := by
      rw [Nat.mul_succ, Nat.add_assoc, Nat.sub_add_cancel hp]
    rw [hsplit]
    change sumUpTo F (p * n + (p - 1)) + F ((p * n + (p - 1)) + 1) =
      sumUpTo (fun j => F (p * j)) n + F (p * (n + 1))
    rw [← hsplit]
    have hzeros : ∀ j : Nat, 0 < j → j ≤ p - 1 → F (p * n + j) = 0 := by
      intro j hj1 hj2
      have hjp : j < p := Nat.lt_of_le_of_lt hj2 (Nat.sub_lt hp (Nat.succ_pos 0))
      have hle : p * n + j ≤ p * (n + 1) := by
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.le_of_lt hjp) (p * n)
      have hmod : (p * n + j) % p ≠ 0 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjp]
        exact Nat.ne_of_gt hj1
      exact h (p * n + j) hle hmod
    rw [sumUpTo_add_zeros F (p * n) (p - 1) hzeros, ih]

private theorem sumUpTo_mod_congr (p : Nat) (F G : Nat → Nat) :
    ∀ n : Nat, (∀ j : Nat, j ≤ n → F j % p = G j % p) →
      sumUpTo F n % p = sumUpTo G n % p
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    rw [Nat.add_mod, sumUpTo_mod_congr p F G n (fun j hj => h j (Nat.le_succ_of_le hj)),
        h (n + 1) (Nat.le_refl _), ← Nat.add_mod]

private theorem sub_mod_ne_zero (p n k : Nat) (hle : k ≤ p * n) (hk : k % p ≠ 0) :
    (p * n - k) % p ≠ 0 := by
  intro hsub
  have hdvd1 : p ∣ p * n - k := Nat.dvd_of_mod_eq_zero hsub
  have hdvd2 : p ∣ p * n := Nat.dvd_mul_right p n
  have hsum : (p * n - k) + k = p * n := Nat.sub_add_cancel hle
  have hdvd_k : p ∣ k := (Nat.dvd_add_right hdvd1).mp (hsum.symm ▸ hdvd2)
  exact hk (Nat.mod_eq_zero_of_dvd hdvd_k)

private theorem part2_projection_formula (p : Nat) (hp : 0 < p) (f g : Nat → Nat) (n : Nat) :
    Up p (mulSeries p f (Vp p g)) n = mulSeries p (Up p f) g n := by
  unfold Up mulSeries
  rw [Nat.mod_mod]
  let F : Nat → Nat := fun k => f k * Vp p g (p * n - k)
  have hF0 : ∀ k : Nat, k ≤ p * n → k % p ≠ 0 → F k = 0 := by
    intro k hle hmod
    have hsub := sub_mod_ne_zero p n k hle hmod
    change f k * (if (p * n - k) % p = 0 then g ((p * n - k) / p) % p else 0) = 0
    rw [if_neg hsub, Nat.mul_zero]
  rw [sumUpTo_p_blocks p hp F n hF0]
  apply sumUpTo_mod_congr p
  intro j _
  change (f (p * j) * Vp p g (p * n - p * j)) % p = ((f (p * j) % p) * g (n - j)) % p
  rw [← Nat.mul_sub_left_distrib]
  unfold Vp
  rw [Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left (n - j) hp]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod (f (p * j) % p), Nat.mod_mod, ← Nat.mul_mod]

private theorem part3_gross_weight1_qexp (p : Nat) (hp : 0 < p) (f df : Nat → Nat) (n : Nat) :
    (Up p (mulSeries p (hasseQ p) f) n + Vp p df n) % p = (Up p f n + Vp p df n) % p := by
  have h := (part1_q_identities p hp f n).2.2.1
  rw [h]

private def sumTailZ : ∀ n : Nat, ((k : Nat) → k < n → Int) → Int
  | 0, _ => 0
  | m + 1, F => sumTailZ m (fun k hk => F k (Nat.lt_succ_of_lt hk)) + F m (Nat.lt_succ_self m)

private def divHasse (p : Nat) (u : Int) (A H : Nat → Int) : Nat → Int
  | n =>
    let rem := sumTailZ n (fun k (_ : k < n) => A (n + 1 - k) * divHasse p u A H k)
    (u * (H (n + 1) - rem)) % (p : Int)

private theorem sumUpToZ_shift_succ (F : Nat → Int) :
    ∀ n : Nat, sumUpToZ F (n + 1) = F 0 + sumUpToZ (fun k => F (k + 1)) n
  | 0 => rfl
  | n + 1 => by
    change sumUpToZ F (n + 1) + F (n + 2) = F 0 + (sumUpToZ (fun k => F (k + 1)) n + F (n + 2))
    rw [sumUpToZ_shift_succ F n, Int.add_assoc]

private theorem sumUpToZ_rev (G : Nat → Int) :
    ∀ m : Nat, sumUpToZ (fun k => G (m - k)) m = sumUpToZ G m
  | 0 => rfl
  | m + 1 => by
    rw [sumUpToZ_shift_succ (fun k => G (m + 1 - k)) m]
    have hsub : ∀ k : Nat, m + 1 - (k + 1) = m - k := fun k => Nat.succ_sub_succ m k
    simp only [Nat.sub_zero, hsub]
    rw [sumUpToZ_rev G m, Int.add_comm]
    rfl

private theorem sumTailZ_eq_sumUpToZ (G : Nat → Int) :
    ∀ n : Nat, sumTailZ (n + 1) (fun k _ => G k) = sumUpToZ G n
  | 0 => by simp only [sumTailZ, sumUpToZ, Int.zero_add]
  | n + 1 => by
    change sumTailZ (n + 1) (fun k _ => G k) + G (n + 1) = sumUpToZ G n + G (n + 1)
    rw [sumTailZ_eq_sumUpToZ G n]

private theorem sumUpToZ_congr (F₁ F₂ : Nat → Int) :
    ∀ m : Nat, (∀ k : Nat, k ≤ m → F₁ k = F₂ k) → sumUpToZ F₁ m = sumUpToZ F₂ m
  | 0, h => h 0 (Nat.le_refl 0)
  | m + 1, h => by
    change sumUpToZ F₁ m + F₁ (m + 1) = sumUpToZ F₂ m + F₂ (m + 1)
    rw [sumUpToZ_congr F₁ F₂ m (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumUpToZ_split_hasse (A Q : Nat → Int) (n : Nat) :
    sumUpToZ (fun k => A k * Q (n + 1 - k)) (n + 1) =
    A 0 * Q (n + 1) + (sumTailZ n (fun k _ => A (n + 1 - k) * Q k) + A 1 * Q n) := by
  rw [sumUpToZ_shift_succ (fun k => A k * Q (n + 1 - k)) n]
  simp only [Nat.sub_zero]
  congr 1
  have hmatch : ∀ k : Nat, k ≤ n →
      A (k + 1) * Q (n + 1 - (k + 1)) = A (n + 1 - (n - k)) * Q (n - k) := by
    intro k hk
    have ha : n + 1 - (n - k) = k + 1 := by omega
    have hb : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [ha, hb]
  rw [sumUpToZ_congr _ _ n hmatch, sumUpToZ_rev (fun j => A (n + 1 - j) * Q j) n]
  cases n with
  | zero =>
    simp only [sumUpToZ, sumTailZ, Nat.sub_zero, Int.zero_add]
  | succ m =>
    change sumUpToZ (fun j => A (m + 2 - j) * Q j) m + A (m + 2 - (m + 1)) * Q (m + 1) = _
    rw [← sumTailZ_eq_sumUpToZ (fun j => A (m + 2 - j) * Q j) m]
    have hsub1 : m + 2 - (m + 1) = 1 := by omega
    rw [hsub1]

private theorem part4_local_hasse_divisibility (p : Nat) (_hp : 0 < p) (A H : Nat → Int)
    (hA0 : A 0 % (p : Int) = 0) (hu_ex : ∃ u : Int, (u * A 1) % (p : Int) = 1 % (p : Int)) :
    (∃ Q : Nat → Int, ∀ n : Nat, mulSeriesZ p A Q n = H n % (p : Int)) ↔
    H 0 % (p : Int) = 0 := by
  constructor
  · intro ⟨Q, hQ⟩
    have h0 := hQ 0
    unfold mulSeriesZ sumUpToZ at h0
    rw [Int.mul_emod, hA0, Int.zero_mul, Int.zero_emod] at h0
    exact h0.symm
  · intro hH0
    obtain ⟨u, hu⟩ := hu_ex
    let Q := divHasse p u A H
    refine ⟨Q, ?_⟩
    intro n
    cases n with
    | zero =>
      unfold mulSeriesZ sumUpToZ
      rw [Int.mul_emod, hA0, Int.zero_mul, Int.zero_emod, hH0]
    | succ n =>
      unfold mulSeriesZ
      rw [sumUpToZ_split_hasse A Q n]
      let rem := sumTailZ n (fun k _ => A (n + 1 - k) * Q k)
      have hQdef : Q n = (u * (H (n + 1) - rem)) % (p : Int) := by
        change divHasse p u A H n = (u * (H (n + 1) - rem)) % (p : Int)
        rw [divHasse]
      have hA0Q : (A 0 * Q (n + 1)) % (p : Int) = 0 := by
        rw [Int.mul_emod, hA0, Int.zero_mul, Int.zero_emod]
      have hA1Q : (A 1 * Q n) % (p : Int) = (H (n + 1) - rem) % (p : Int) := by
        rw [hQdef, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
            ← Int.mul_assoc, Int.mul_comm (A 1) u,
            Int.mul_emod (u * A 1), hu, ← Int.mul_emod, Int.one_mul]
      change (A 0 * Q (n + 1) + (rem + A 1 * Q n)) % (p : Int) = H (n + 1) % (p : Int)
      rw [Int.add_emod, hA0Q, Int.zero_add, Int.emod_emod,
          Int.add_emod rem (A 1 * Q n), hA1Q, ← Int.add_emod]
      have hcancel : rem + (H (n + 1) - rem) = H (n + 1) := by omega
      rw [hcancel]

end OMA.S_mo_149991

theorem OMA.solution : type_of% @OMA.S_mo_149991.main :=
  ⟨OMA.S_mo_149991.part1_q_identities,
   OMA.S_mo_149991.part2_projection_formula,
   OMA.S_mo_149991.part3_gross_weight1_qexp,
   OMA.S_mo_149991.part4_local_hasse_divisibility⟩
