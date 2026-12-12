import OMAStatements.S_mo_260631

-- Proof of mo-260631: Ampleness after repeated blow-ups

namespace OMA.P_mo_260631

open OMA.S_mo_260631

private lemma int_mul_nonneg_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have ha' : a = (a.toNat : ℤ) := by omega
  have hb' : b = (b.toNat : ℤ) := by omega
  rw [ha', hb']
  have hcast : (a.toNat : ℤ) * (b.toNat : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  omega

private lemma int_mul_pos_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha' : a = (a.toNat : ℤ) := by omega
  have hb' : b = (b.toNat : ℤ) := by omega
  have hnat : 0 < a.toNat * b.toNat := Nat.mul_pos (by omega) (by omega)
  rw [ha', hb']
  have hcast : (a.toNat : ℤ) * (b.toNat : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  omega

private lemma part1_necessary_cone (n a b m : ℤ) :
    pair3 n a b curveF1.1 curveF1.2.1 curveF1.2.2 = a ∧
    pair3 n a b curveF2.1 curveF2.2.1 curveF2.2.2 = b ∧
    pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 = a - m * b ∧
    (1 ≤ m →
      ((0 < pair3 n a b curveF1.1 curveF1.2.1 curveF1.2.2 ∧
        0 < pair3 n a b curveF2.1 curveF2.2.1 curveF2.2.2 ∧
        0 < pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2) ↔
        (0 < b ∧ m * b < a))) ∧
    (1 ≤ m → pair3 n 1 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 ≤ 0) ∧
    (a ≤ m * b → pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 ≤ 0) := by
  have hf1 : pair3 n a b curveF1.1 curveF1.2.1 curveF1.2.2 = a := by
    unfold pair3 curveF1
    ring
  have hf2 : pair3 n a b curveF2.1 curveF2.2.1 curveF2.2.2 = b := by
    unfold pair3 curveF2
    ring
  have hlp : pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 = a - m * b := by
    unfold pair3 curveLPrime
    ring
  refine ⟨hf1, hf2, hlp, ?_, ?_, ?_⟩
  · intro hm
    rw [hf1, hf2, hlp]
    constructor
    · rintro ⟨_, hb, hmb⟩
      exact ⟨hb, by omega⟩
    · rintro ⟨hb, hmb⟩
      have hpos : 0 < m * b := int_mul_pos_of_pos (by omega) hb
      exact ⟨by omega, hb, by omega⟩
  · intro hm
    have h11 : pair3 n 1 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 = 1 - m := by
      unfold pair3 curveLPrime
      ring
    omega
  · intro hle
    omega

private lemma part2_hartshorne_x2 (n a b n1 n2 m h e1 e2 : ℤ) :
    pair3 n a b h e1 e2 =
      b * pair3 (n2 * n1) n2 1 h e1 e2 +
      (a - n2 * b) * pair3 n1 1 0 h e1 e2 +
      (n - n1 * a) * h ∧
    (0 < pair3 (n2 * n1) n2 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 ↔
      m < n2) ∧
    (0 < pair3 (n2 * n1) n2 1 h e1 e2 →
      0 ≤ pair3 n1 1 0 h e1 e2 →
      0 ≤ h →
      0 < b → n2 * b ≤ a → n1 * a ≤ n →
      0 < pair3 n a b h e1 e2) := by
  have hdecomp : pair3 n a b h e1 e2 =
      b * pair3 (n2 * n1) n2 1 h e1 e2 +
      (a - n2 * b) * pair3 n1 1 0 h e1 e2 +
      (n - n1 * a) * h := by
    unfold pair3
    ring
  refine ⟨hdecomp, ?_, ?_⟩
  · have hval : pair3 (n2 * n1) n2 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 =
        n2 - m := by
      unfold pair3 curveLPrime
      ring
    rw [hval]
    omega
  · intro hH2 hH1 hh hb ha hn
    rw [hdecomp]
    have t1 : 0 < b * pair3 (n2 * n1) n2 1 h e1 e2 := int_mul_pos_of_pos hb hH2
    have t2 : 0 ≤ (a - n2 * b) * pair3 n1 1 0 h e1 e2 :=
      int_mul_nonneg_of_nonneg (by omega) hH1
    have t3 : 0 ≤ (n - n1 * a) * h := int_mul_nonneg_of_nonneg (by omega) hh
    omega

private lemma sumProd_mul_right (f e : ℕ → ℤ) (c : ℤ) :
    ∀ k : ℕ, sumProd (fun r => f r * c) e k = sumProd f e k * c
  | 0 => by simp [sumProd]
  | k + 1 => by
    simp only [sumProd, sumProd_mul_right f e c k]
    ring

private lemma sumProd_congr {f g e : ℕ → ℤ} :
    ∀ {k : ℕ}, (∀ r, r < k → f r = g r) → sumProd f e k = sumProd g e k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumProd]
    rw [sumProd_congr (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

private lemma towerH_eq_tailProd (steps e : ℕ → ℤ) (h : ℤ) :
    ∀ k : ℕ,
      towerH steps e h k =
        tailProd steps 0 k * h - sumProd (fun r => tailProd steps (r + 1) k) e k
  | 0 => by
    simp [towerH, tailProd, sumProd]
  | k + 1 => by
    have ih := towerH_eq_tailProd steps e h k
    have hsum :
        sumProd (fun r => tailProd steps (r + 1) (k + 1)) e (k + 1) =
          sumProd (fun r => tailProd steps (r + 1) k) e k * steps k + e k := by
      simp only [sumProd]
      have htop : tailProd steps (k + 1) (k + 1) = 1 := by
        simp [tailProd]
      rw [htop, one_mul]
      have hcongr :
          sumProd (fun r => tailProd steps (r + 1) (k + 1)) e k =
            sumProd (fun r => tailProd steps (r + 1) k * steps k) e k := by
        apply sumProd_congr
        intro r hr
        have hle : r + 1 ≤ k := by omega
        simp [tailProd, hle]
      rw [hcongr, sumProd_mul_right]
    have htop0 : tailProd steps 0 (k + 1) = tailProd steps 0 k * steps k := by
      simp [tailProd]
    change steps k * towerH steps e h k - e k =
      tailProd steps 0 (k + 1) * h - sumProd (fun r => tailProd steps (r + 1) (k + 1)) e (k + 1)
    rw [ih, htop0, hsum]
    ring

private lemma towerBasisSum_eq (steps a e : ℕ → ℤ) (h : ℤ) :
    ∀ k : ℕ, 1 ≤ k →
      towerBasisSum steps a e h k = steps 0 * a 0 * h - sumProd a e k
  | 0, hk => by omega
  | 1, _ => by
    simp only [towerBasisSum, towerH, sumProd, zero_add]
    ring
  | k + 2, _ => by
    have ih := towerBasisSum_eq steps a e h (k + 1) (by omega)
    change towerBasisSum steps a e h (k + 1) - a k * towerH steps e h (k + 1) +
        (a k - steps (k + 1) * a (k + 1)) * towerH steps e h (k + 1) +
        a (k + 1) * (steps (k + 1) * towerH steps e h (k + 1) - e (k + 1)) =
      steps 0 * a 0 * h - (sumProd a e (k + 1) + a (k + 1) * e (k + 1))
    rw [ih]
    ring

private lemma towerBasisSum_sub_top_nonneg (steps a e : ℕ → ℤ) (h : ℤ) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ r, r < k → 0 ≤ towerH steps e h r) →
      (∀ r, r + 1 < k → steps (r + 1) * a (r + 1) ≤ a r) →
      0 ≤ towerBasisSum steps a e h k - a (k - 1) * towerH steps e h k
  | 0, hk, _, _ => by omega
  | 1, _, _, _ => by
    simp [towerBasisSum]
  | k + 2, _, hH, ha => by
    have ih := towerBasisSum_sub_top_nonneg steps a e h (k + 1) (by omega)
      (fun r hr => hH r (by omega)) (fun r hr => ha r (by omega))
    have hcoeff : 0 ≤ a k - steps (k + 1) * a (k + 1) := by
      have := ha k (by omega)
      omega
    have hHk1 : 0 ≤ towerH steps e h (k + 1) := hH (k + 1) (by omega)
    have hterm : 0 ≤ (a k - steps (k + 1) * a (k + 1)) * towerH steps e h (k + 1) :=
      int_mul_nonneg_of_nonneg hcoeff hHk1
    change 0 ≤ (towerBasisSum steps a e h (k + 1) - a k * towerH steps e h (k + 1) +
        (a k - steps (k + 1) * a (k + 1)) * towerH steps e h (k + 1) +
        a (k + 1) * towerH steps e h (k + 2)) - a (k + 1) * towerH steps e h (k + 2)
    have hprev : 0 ≤ towerBasisSum steps a e h (k + 1) - a k * towerH steps e h (k + 1) := by
      simpa using ih
    omega

private lemma part3_kstep_tower (k : ℕ) (hk : 1 ≤ k)
    (steps a e : ℕ → ℤ) (n h : ℤ) :
    towerH steps e h k =
      tailProd steps 0 k * h - sumProd (fun r => tailProd steps (r + 1) k) e k ∧
    towerPair n a e h k = (n - steps 0 * a 0) * h + towerBasisSum steps a e h k ∧
    (0 < towerH steps e h k →
      (∀ r, r < k → 0 ≤ towerH steps e h r) →
      0 < a (k - 1) →
      (∀ r, r + 1 < k → steps (r + 1) * a (r + 1) ≤ a r) →
      steps 0 * a 0 ≤ n →
      0 < towerPair n a e h k) := by
  have hpair : towerPair n a e h k = (n - steps 0 * a 0) * h + towerBasisSum steps a e h k := by
    unfold towerPair
    rw [towerBasisSum_eq steps a e h k hk]
    ring
  refine ⟨towerH_eq_tailProd steps e h k, hpair, ?_⟩
  intro hHk hHprev ha_top ha_step hn
  rw [hpair]
  have hh0 : 0 ≤ h := hHprev 0 (by omega)
  have ht0 : 0 ≤ (n - steps 0 * a 0) * h := int_mul_nonneg_of_nonneg (by omega) hh0
  have hsub := towerBasisSum_sub_top_nonneg steps a e h k hk hHprev ha_step
  have htop : 0 < a (k - 1) * towerH steps e h k := int_mul_pos_of_pos ha_top hHk
  omega

end OMA.P_mo_260631

theorem OMA.solution : type_of% @OMA.S_mo_260631.main := by
  exact ⟨OMA.P_mo_260631.part1_necessary_cone,
    OMA.P_mo_260631.part2_hartshorne_x2,
    OMA.P_mo_260631.part3_kstep_tower⟩
