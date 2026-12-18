import OMAStatements.S_mo_352043

/-!
# Proof for MathOverflow 352043: Relations between rational algebraic K-theory and Chow groups

Pure `Mathlib.Init` first-principles proof of `OMA.S_mo_352043.main`:
1. Exact localization $\mathbb{Z}[1/N]$ unit criterion and $d!$ invertibility characterization.
2. Truncated exponential–logarithm isomorphism via binomial theorem and formal differentiation.
3. Projective space $\mathbb{P}^d$ Chern character ring isomorphism and sharp prime-denominator bound.
4. Classifying stack $B(\mathbb{Z}/m\mathbb{Z})$ zero-divisor obstruction ($m \ge 2$).
-/

namespace OMA.P_mo_352043

open OMA.S_mo_352043

/-! ### Section 1: Commutative ring algebra for `ZLoc N hN` and `zlocSum` -/

private theorem zlocAdd_comm (N : Nat) (hN : 1 ≤ N) (x y : ZLoc N hN) :
    zlocAdd N hN x y = zlocAdd N hN y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change zlocRel N (zlocAddRaw N a b) (zlocAddRaw N b a)
  unfold zlocRel zlocAddRaw
  dsimp only
  rw [Int.add_comm, Nat.add_comm]

private theorem zlocAdd_assoc (N : Nat) (hN : 1 ≤ N) (x y z : ZLoc N hN) :
    zlocAdd N hN (zlocAdd N hN x y) z = zlocAdd N hN x (zlocAdd N hN y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change zlocRel N (zlocAddRaw N (zlocAddRaw N a b) c) (zlocAddRaw N a (zlocAddRaw N b c))
  unfold zlocRel zlocAddRaw
  dsimp only
  simp only [Nat.pow_add, Int.natCast_mul, Int.add_mul, Nat.add_assoc]
  have h1 : a.num * ((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int) *
      (((N ^ a.exp : Nat) : Int) * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) =
      a.num * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int)) *
      (((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int)) := by
    ac_rfl
  have h2 : b.num * ((N ^ a.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int) *
      (((N ^ a.exp : Nat) : Int) * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) =
      b.num * ((N ^ c.exp : Nat) : Int) * ((N ^ a.exp : Nat) : Int) *
      (((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int)) := by
    ac_rfl
  have h3 : c.num * (((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int)) *
      (((N ^ a.exp : Nat) : Int) * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) =
      c.num * ((N ^ b.exp : Nat) : Int) * ((N ^ a.exp : Nat) : Int) *
      (((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int)) := by
    ac_rfl
  rw [Int.add_assoc, h1, h2, h3]
  have hpow : (((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int)) =
      (((N ^ a.exp : Nat) : Int) * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) :=
    Int.mul_assoc _ _ _
  rw [hpow]

private theorem zlocAdd_zero (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocAdd N hN x (zlocZero N hN) = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change zlocRel N (zlocAddRaw N a ⟨0, 0⟩) a
  unfold zlocRel zlocAddRaw
  dsimp only
  simp only [Nat.pow_zero, Nat.add_zero, Int.natCast_one, Int.zero_mul, Int.add_zero, Int.mul_one]

private theorem zlocZero_add (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocAdd N hN (zlocZero N hN) x = x := by
  rw [zlocAdd_comm, zlocAdd_zero]

private theorem zlocAdd_neg (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocAdd N hN x (zlocNeg N hN x) = zlocZero N hN := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change zlocRel N (zlocAddRaw N a (zlocNegRaw a)) ⟨0, 0⟩
  unfold zlocRel zlocAddRaw zlocNegRaw
  dsimp only
  simp only [Nat.pow_zero, Int.zero_mul, Int.neg_mul]
  omega

private theorem zlocNeg_add (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocAdd N hN (zlocNeg N hN x) x = zlocZero N hN := by
  rw [zlocAdd_comm, zlocAdd_neg]

private theorem zlocMul_comm (N : Nat) (hN : 1 ≤ N) (x y : ZLoc N hN) :
    zlocMul N hN x y = zlocMul N hN y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change zlocRel N (zlocMulRaw a b) (zlocMulRaw b a)
  unfold zlocRel zlocMulRaw
  dsimp only
  rw [Int.mul_comm a.num b.num, Nat.add_comm a.exp b.exp]

private theorem zlocMul_assoc (N : Nat) (hN : 1 ≤ N) (x y z : ZLoc N hN) :
    zlocMul N hN (zlocMul N hN x y) z = zlocMul N hN x (zlocMul N hN y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change zlocRel N (zlocMulRaw (zlocMulRaw a b) c) (zlocMulRaw a (zlocMulRaw b c))
  unfold zlocRel zlocMulRaw
  dsimp only
  rw [Int.mul_assoc a.num b.num c.num, Nat.add_assoc a.exp b.exp c.exp]

private theorem zlocMul_four_swap (N : Nat) (hN : 1 ≤ N) (a b c d : ZLoc N hN) :
    zlocMul N hN (zlocMul N hN a b) (zlocMul N hN c d) =
      zlocMul N hN (zlocMul N hN a c) (zlocMul N hN b d) := by
  rw [zlocMul_assoc, ← zlocMul_assoc N hN b c d, zlocMul_comm N hN b c,
      zlocMul_assoc N hN c b d, ← zlocMul_assoc]

private theorem zlocMul_one (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocMul N hN x (zlocOne N hN) = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change zlocRel N (zlocMulRaw a ⟨1, 0⟩) a
  unfold zlocRel zlocMulRaw
  dsimp only
  simp only [Nat.add_zero, Int.mul_one]

private theorem zlocOne_mul (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocMul N hN (zlocOne N hN) x = x := by
  rw [zlocMul_comm, zlocMul_one]

private theorem zlocMul_zero (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocMul N hN x (zlocZero N hN) = zlocZero N hN := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change zlocRel N (zlocMulRaw a ⟨0, 0⟩) ⟨0, 0⟩
  unfold zlocRel zlocMulRaw
  dsimp only
  simp only [Int.mul_zero, Int.zero_mul]

private theorem zlocZero_mul (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocMul N hN (zlocZero N hN) x = zlocZero N hN := by
  rw [zlocMul_comm, zlocMul_zero]

private theorem zlocMul_add (N : Nat) (hN : 1 ≤ N) (x y z : ZLoc N hN) :
    zlocMul N hN x (zlocAdd N hN y z) =
      zlocAdd N hN (zlocMul N hN x y) (zlocMul N hN x z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change zlocRel N (zlocMulRaw a (zlocAddRaw N b c))
    (zlocAddRaw N (zlocMulRaw a b) (zlocMulRaw a c))
  unfold zlocRel zlocMulRaw zlocAddRaw
  dsimp only
  simp only [Nat.pow_add, Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * ((N ^ c.exp : Nat) : Int)) *
      ((((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int)) *
       (((N ^ a.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) =
      a.num * b.num * (((N ^ a.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int)) *
      (((N ^ a.exp : Nat) : Int) * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) := by
    ac_rfl
  have h2 : a.num * (c.num * ((N ^ b.exp : Nat) : Int)) *
      ((((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int)) *
       (((N ^ a.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) =
      a.num * c.num * (((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int)) *
      (((N ^ a.exp : Nat) : Int) * (((N ^ b.exp : Nat) : Int) * ((N ^ c.exp : Nat) : Int))) := by
    ac_rfl
  rw [h1, h2]

private theorem zlocAdd_mul (N : Nat) (hN : 1 ≤ N) (x y z : ZLoc N hN) :
    zlocMul N hN (zlocAdd N hN x y) z =
      zlocAdd N hN (zlocMul N hN x z) (zlocMul N hN y z) := by
  rw [zlocMul_comm, zlocMul_add, zlocMul_comm N hN z x, zlocMul_comm N hN z y]

private theorem zlocNeg_mul (N : Nat) (hN : 1 ≤ N) (x y : ZLoc N hN) :
    zlocMul N hN (zlocNeg N hN x) y = zlocNeg N hN (zlocMul N hN x y) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change zlocRel N (zlocMulRaw (zlocNegRaw a) b) (zlocNegRaw (zlocMulRaw a b))
  unfold zlocRel zlocMulRaw zlocNegRaw
  dsimp only
  rw [Int.neg_mul]

private theorem zlocMul_neg (N : Nat) (hN : 1 ≤ N) (x y : ZLoc N hN) :
    zlocMul N hN x (zlocNeg N hN y) = zlocNeg N hN (zlocMul N hN x y) := by
  rw [zlocMul_comm, zlocNeg_mul, zlocMul_comm]

private theorem zlocNeg_neg (N : Nat) (hN : 1 ≤ N) (x : ZLoc N hN) :
    zlocNeg N hN (zlocNeg N hN x) = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change zlocRel N (zlocNegRaw (zlocNegRaw a)) a
  unfold zlocRel zlocNegRaw
  dsimp only
  rw [Int.neg_neg]

private theorem zlocNeg_zero (N : Nat) (hN : 1 ≤ N) :
    zlocNeg N hN (zlocZero N hN) = zlocZero N hN := by
  apply Quotient.sound
  change zlocRel N (zlocNegRaw ⟨0, 0⟩) ⟨0, 0⟩
  unfold zlocRel zlocNegRaw
  rfl

private theorem zlocNeg_add_distrib (N : Nat) (hN : 1 ≤ N) (x y : ZLoc N hN) :
    zlocNeg N hN (zlocAdd N hN x y) = zlocAdd N hN (zlocNeg N hN x) (zlocNeg N hN y) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change zlocRel N (zlocNegRaw (zlocAddRaw N a b)) (zlocAddRaw N (zlocNegRaw a) (zlocNegRaw b))
  unfold zlocRel zlocNegRaw zlocAddRaw
  dsimp only
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

private theorem zlocOfNat_zero (N : Nat) (hN : 1 ≤ N) :
    zlocOfNat N hN 0 = zlocZero N hN := rfl

private theorem zlocOfNat_one (N : Nat) (hN : 1 ≤ N) :
    zlocOfNat N hN 1 = zlocOne N hN := rfl

private theorem zlocOfNat_add (N : Nat) (hN : 1 ≤ N) (a b : Nat) :
    zlocOfNat N hN (a + b) = zlocAdd N hN (zlocOfNat N hN a) (zlocOfNat N hN b) := by
  apply Quotient.sound
  change zlocRel N ⟨((a + b : Nat) : Int), 0⟩ (zlocAddRaw N ⟨(a : Int), 0⟩ ⟨(b : Int), 0⟩)
  unfold zlocRel zlocAddRaw
  dsimp only
  simp only [Nat.pow_zero, Nat.add_zero, Int.natCast_one, Int.mul_one, Int.natCast_add]

private theorem zlocOfNat_mul (N : Nat) (hN : 1 ≤ N) (a b : Nat) :
    zlocOfNat N hN (a * b) = zlocMul N hN (zlocOfNat N hN a) (zlocOfNat N hN b) := by
  apply Quotient.sound
  change zlocRel N ⟨((a * b : Nat) : Int), 0⟩ (zlocMulRaw ⟨(a : Int), 0⟩ ⟨(b : Int), 0⟩)
  unfold zlocRel zlocMulRaw
  dsimp only
  simp only [Nat.add_zero, Int.natCast_mul]

private theorem zlocSum_congr (N : Nat) (hN : 1 ≤ N) (f g : Nat → ZLoc N hN) (n : Nat)
    (h : ∀ j, j < n → f j = g j) :
    zlocSum N hN f n = zlocSum N hN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zlocSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private theorem zlocSum_zero_fn (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN) (n : Nat)
    (h : ∀ j, j < n → f j = zlocZero N hN) :
    zlocSum N hN f n = zlocZero N hN := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zlocSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n), zlocAdd_zero]

private theorem zlocSum_add (N : Nat) (hN : 1 ≤ N) (f g : Nat → ZLoc N hN) (n : Nat) :
    zlocSum N hN (fun j => zlocAdd N hN (f j) (g j)) n =
      zlocAdd N hN (zlocSum N hN f n) (zlocSum N hN g n) := by
  induction n with
  | zero => simp only [zlocSum, zlocAdd_zero]
  | succ n ih =>
    simp only [zlocSum, ih]
    rw [zlocAdd_assoc, ← zlocAdd_assoc N hN (zlocSum N hN g n) (f n),
        zlocAdd_comm N hN (zlocSum N hN g n) (f n), zlocAdd_assoc, ← zlocAdd_assoc]

private theorem zlocSum_mul_left (N : Nat) (hN : 1 ≤ N) (c : ZLoc N hN)
    (f : Nat → ZLoc N hN) (n : Nat) :
    zlocMul N hN c (zlocSum N hN f n) = zlocSum N hN (fun j => zlocMul N hN c (f j)) n := by
  induction n with
  | zero => exact zlocMul_zero N hN c
  | succ n ih =>
    simp only [zlocSum, zlocMul_add, ih]

private theorem zlocSum_mul_right (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN)
    (c : ZLoc N hN) (n : Nat) :
    zlocMul N hN (zlocSum N hN f n) c = zlocSum N hN (fun j => zlocMul N hN (f j) c) n := by
  induction n with
  | zero => exact zlocZero_mul N hN c
  | succ n ih =>
    simp only [zlocSum, zlocAdd_mul, ih]

private theorem zlocSum_swap (N : Nat) (hN : 1 ≤ N) (f : Nat → Nat → ZLoc N hN) (m n : Nat) :
    zlocSum N hN (fun i => zlocSum N hN (fun j => f i j) n) m =
      zlocSum N hN (fun j => zlocSum N hN (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [zlocSum]
    symm
    exact zlocSum_zero_fn N hN _ n (fun _ _ => rfl)
  | succ m ih =>
    simp only [zlocSum, ih]
    rw [← zlocSum_add]

private theorem zlocSum_single (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN) (n k : Nat)
    (hk : k < n) (h0 : ∀ j, j < n → j ≠ k → f j = zlocZero N hN) :
    zlocSum N hN f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [zlocSum]
    rcases Decidable.em (k = n) with hkn | hkn
    · subst hkn
      rw [zlocSum_zero_fn N hN f k (fun j hj => h0 j (Nat.lt_succ_of_lt hj) (by omega)),
          zlocZero_add]
    · have hklt : k < n := by omega
      rw [ih hklt (fun j hj hjk => h0 j (Nat.lt_succ_of_lt hj) hjk),
          h0 n (Nat.lt_succ_self n) (fun h => hkn h.symm), zlocAdd_zero]

private theorem zlocSum_shift (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN) (n : Nat) :
    zlocSum N hN f (n + 1) = zlocAdd N hN (f 0) (zlocSum N hN (fun j => f (j + 1)) n) := by
  induction n with
  | zero => simp only [zlocSum, zlocZero_add, zlocAdd_zero]
  | succ n ih =>
    change zlocAdd N hN (zlocSum N hN f (n + 1)) (f (n + 1)) =
      zlocAdd N hN (f 0) (zlocAdd N hN (zlocSum N hN (fun j => f (j + 1)) n) (f (n + 1)))
    rw [ih, zlocAdd_assoc]

private theorem zlocSum_rev (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN) (n : Nat) :
    zlocSum N hN (fun j => f (n - j)) (n + 1) = zlocSum N hN f (n + 1) := by
  induction n generalizing f with
  | zero =>
    simp only [zlocSum, Nat.sub_zero]
  | succ n ih =>
    calc zlocSum N hN (fun j => f (n + 1 - j)) (n + 1 + 1)
        = zlocAdd N hN (f (n + 1)) (zlocSum N hN (fun j => f (n - j)) (n + 1)) := by
          rw [zlocSum_shift N hN (fun j => f (n + 1 - j)) (n + 1)]
          simp only [Nat.sub_zero]
          congr 1
          apply zlocSum_congr
          intro j _
          congr 1
          omega
      _ = zlocAdd N hN (f (n + 1)) (zlocSum N hN f (n + 1)) := by rw [ih f]
      _ = zlocAdd N hN (zlocSum N hN f (n + 1)) (f (n + 1)) := zlocAdd_comm N hN _ _
      _ = zlocSum N hN f (n + 1 + 1) := rfl

/-! ### Section 2: Constructive arithmetic and Part 1 (`Part1LocalizationCriterion`) -/

private theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    unfold fact
    have h1 : 1 * 1 ≤ (n + 1) * fact n := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) ih
    simpa using h1

private theorem fact_dvd_fact {k d : Nat} (h : k ≤ d) : fact k ∣ fact d := by
  induction d with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact Nat.dvd_refl 1
  | succ d ih =>
    rcases Decidable.em (k ≤ d) with hkd | hkd
    · refine Nat.dvd_trans (ih hkd) ⟨d + 1, ?_⟩
      change (d + 1) * fact d = fact d * (d + 1)
      exact Nat.mul_comm _ _
    · have hk : k = d + 1 := by omega
      subst hk
      exact Nat.dvd_refl _

private theorem dvd_fact_of_le {m d : Nat} (hm : 1 ≤ m) (hmd : m ≤ d) : m ∣ fact d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Decidable.em (m ≤ d) with hle | hle
    · refine Nat.dvd_trans (ih hle) ⟨d + 1, ?_⟩
      change (d + 1) * fact d = fact d * (d + 1)
      exact Nat.mul_comm _ _
    · have hmeq : m = d + 1 := by omega
      subst hmeq
      exact ⟨fact d, rfl⟩

private theorem natPrime_dvd_mul {p a b : Nat} (hp : NatPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg1 | hgp
  · right
    exact Nat.Coprime.dvd_of_dvd_mul_left hg1 h
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a

private theorem natPrime_dvd_pow {p N k : Nat} (hp : NatPrime p) (h : p ∣ N ^ k) : p ∣ N := by
  induction k with
  | zero =>
    have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have h2 := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases natPrime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

private theorem natPrime_dvd_fact_le {p d : Nat} (hp : NatPrime p) (h : p ∣ fact d) : p ≤ d := by
  induction d with
  | zero =>
    have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have h2 := hp.1
    omega
  | succ d ih =>
    unfold fact at h
    rcases natPrime_dvd_mul hp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos d) h1
    · exact Nat.le_trans (ih h2) (Nat.le_succ d)

/-- Smallest divisor `≥ k` of `m`, searching upward while `fuel > 0`. -/
private def findDiv (m k : Nat) : Nat → Nat
  | 0 => m
  | fuel + 1 => if m % k = 0 then k else findDiv m (k + 1) fuel

private theorem findDiv_spec (m k fuel : Nat) (hk : 2 ≤ k) (hkm : k ≤ m)
    (hreach : m ≤ k + fuel) (hmin : ∀ d, 2 ≤ d → d < k → ¬ (d ∣ m)) :
    2 ≤ findDiv m k fuel ∧ findDiv m k fuel ∣ m ∧
      ∀ d, 2 ≤ d → d < findDiv m k fuel → ¬ (d ∣ m) := by
  induction fuel generalizing k with
  | zero =>
    have hkeq : k = m := by omega
    subst hkeq
    exact ⟨hk, Nat.dvd_refl k, hmin⟩
  | succ fuel ih =>
    unfold findDiv
    split
    · next hmod =>
      exact ⟨hk, Nat.dvd_of_mod_eq_zero hmod, hmin⟩
    · next hmod =>
      have hne : k ≠ m := by
        intro heq
        subst heq
        exact hmod (Nat.mod_self k)
      have hk1m : k + 1 ≤ m := by omega
      refine ih (k + 1) (by omega) hk1m (by omega) ?_
      intro d hd2 hdk
      rcases Decidable.em (d < k) with hdk' | hdk'
      · exact hmin d hd2 hdk'
      · have hdeq : d = k := by omega
        subst hdeq
        intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem exists_natPrime_dvd (m : Nat) (hm : 2 ≤ m) :
    ∃ p : Nat, NatPrime p ∧ p ∣ m := by
  let p := findDiv m 2 m
  have hspec := findDiv_spec m 2 m (by omega) hm (by omega) (fun d hd2 hdlt => by omega)
  refine ⟨p, ⟨hspec.1, ?_⟩, hspec.2.1⟩
  intro d hdp
  have hd_pos : 1 ≤ d := by
    rcases Decidable.em (d = 0) with h0 | h0
    · subst h0
      rcases hdp with ⟨q, hq⟩
      have := hspec.1
      omega
    · omega
  rcases Decidable.em (d = 1) with hd1 | hd1
  · left; exact hd1
  · right
    have hd2 : 2 ≤ d := by omega
    have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdp
    rcases Decidable.em (d < p) with hdlt | hdlt
    · exfalso
      exact hspec.2.2 d hd2 hdlt (Nat.dvd_trans hdp hspec.2.1)
    · omega

private theorem dvd_pow_of_prime_dvd (N : Nat) :
    ∀ m : Nat, 1 ≤ m → (∀ p : Nat, NatPrime p → p ∣ m → p ∣ N) → ∃ k : Nat, m ∣ N ^ k := by
  intro m
  refine Nat.strongRecOn (motive := fun m =>
    1 ≤ m → (∀ p : Nat, NatPrime p → p ∣ m → p ∣ N) → ∃ k : Nat, m ∣ N ^ k) m ?_
  intro m ih hm hprimes
  rcases Decidable.em (m = 1) with hm1 | hm1
  · subst hm1
    exact ⟨0, Nat.one_dvd _⟩
  · have hm2 : 2 ≤ m := by omega
    rcases exists_natPrime_dvd m hm2 with ⟨p, hp, hpm⟩
    rcases hpm with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      rcases Decidable.em (q = 0) with hq0 | hq0
      · subst hq0; omega
      · omega
    have hqlt : q < m := by
      have hp2 := hp.1
      have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
      omega
    have hqprimes : ∀ r : Nat, NatPrime r → r ∣ q → r ∣ N :=
      fun r hr hrq => hprimes r hr (Nat.dvd_trans hrq ⟨p, by rw [hq, Nat.mul_comm]⟩)
    rcases ih q hqlt hq1 hqprimes with ⟨k, hk⟩
    have hpN : p ∣ N := hprimes p hp ⟨q, hq⟩
    refine ⟨k + 1, ?_⟩
    rw [hq, Nat.pow_succ, Nat.mul_comm (N ^ k) N]
    exact Nat.mul_dvd_mul hpN hk

private theorem zloc_unit_iff_dvd_pow (N m : Nat) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (∃ u : ZLoc N hN, zlocMul N hN (zlocOfNat N hN m) u = zlocOne N hN) ↔
      ∃ k : Nat, m ∣ N ^ k := by
  constructor
  · rintro ⟨u, hu⟩
    refine Quotient.inductionOn u (fun a ha => ?_) hu
    have hrel : zlocRel N (zlocMulRaw ⟨(m : Int), 0⟩ a) ⟨1, 0⟩ := Quotient.exact ha
    unfold zlocRel zlocMulRaw at hrel
    dsimp only at hrel
    simp only [Nat.pow_zero, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul] at hrel
    have hpow_pos : 0 < N ^ a.exp := Nat.pow_pos (by omega)
    have ha_nonneg : 0 ≤ a.num := by
      rcases Decidable.em (a.num < 0) with hlt | hlt
      · have hprod : (m : Int) * a.num < 0 := by
          have h1 : (1 : Int) ≤ (m : Int) := by omega
          have h2 : 0 ≤ -a.num := by omega
          have h3 := Int.mul_le_mul_of_nonneg_right h1 h2
          rw [Int.mul_neg, Int.mul_neg] at h3
          omega
        omega
      · omega
    refine ⟨a.exp, ⟨a.num.toNat, ?_⟩⟩
    have hcast : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg ha_nonneg
    have hmul : ((m * a.num.toNat : Nat) : Int) = ((N ^ a.exp : Nat) : Int) := by
      rw [Int.natCast_mul, hcast, hrel]
    exact (Int.ofNat.inj hmul).symm
  · rintro ⟨k, q, hq⟩
    refine ⟨Quotient.mk (zlocSetoid N hN) ⟨(q : Int), k⟩, ?_⟩
    apply Quotient.sound
    change zlocRel N (zlocMulRaw ⟨(m : Int), 0⟩ ⟨(q : Int), k⟩) ⟨1, 0⟩
    unfold zlocRel zlocMulRaw
    dsimp only
    simp only [Nat.pow_zero, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]
    rw [← Int.natCast_mul, ← hq]

private theorem part1_proof : Part1LocalizationCriterion := by
  refine ⟨zloc_unit_iff_dvd_pow, ?_, ?_⟩
  · intro N d hN
    rw [zloc_unit_iff_dvd_pow N (fact d) hN (fact_pos d)]
    constructor
    · rintro ⟨k, hk⟩ p hp hpd
      exact natPrime_dvd_pow hp (Nat.dvd_trans (dvd_fact_of_le (by have := hp.1; omega) hpd) hk)
    · intro hprimes
      refine dvd_pow_of_prime_dvd N (fact d) (fact_pos d) ?_
      intro p hp hpf
      exact hprimes p hp (natPrime_dvd_fact_le hp hpf)
  · intro d
    refine ⟨fact d, fact_pos d, ⟨⟨Quotient.mk (zlocSetoid (fact d) (fact_pos d)) ⟨1, 1⟩, ?_⟩⟩⟩
    apply Quotient.sound
    change zlocRel (fact d) (zlocMulRaw ⟨(fact d : Int), 0⟩ ⟨1, 1⟩) ⟨1, 0⟩
    unfold zlocRel zlocMulRaw
    dsimp only
    simp only [Nat.pow_zero, Nat.pow_one, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]

/-! ### Section 3: Commutative ring algebra for `TruncPoly N hN d` -/

private theorem tpAdd_comm (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpAdd N hN d f g = tpAdd N hN d g f := by
  funext i; exact zlocAdd_comm N hN (f i) (g i)

private theorem tpAdd_assoc (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpAdd N hN d (tpAdd N hN d f g) h = tpAdd N hN d f (tpAdd N hN d g h) := by
  funext i; exact zlocAdd_assoc N hN (f i) (g i) (h i)

private theorem tpAdd_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d f (tpZero N hN d) = f := by
  funext i; exact zlocAdd_zero N hN (f i)

private theorem tpZero_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d (tpZero N hN d) f = f := by
  funext i; exact zlocZero_add N hN (f i)

private theorem tpAdd_neg (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d f (tpNeg N hN d f) = tpZero N hN d := by
  funext i; exact zlocAdd_neg N hN (f i)

private theorem tpNeg_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d (tpNeg N hN d f) f = tpZero N hN d := by
  funext i; exact zlocNeg_add N hN (f i)

private theorem tpNeg_neg (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpNeg N hN d (tpNeg N hN d f) = f := by
  funext i; exact zlocNeg_neg N hN (f i)

private theorem tpNeg_add_distrib (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpNeg N hN d (tpAdd N hN d f g) = tpAdd N hN d (tpNeg N hN d f) (tpNeg N hN d g) := by
  funext i; exact zlocNeg_add_distrib N hN (f i) (g i)

private theorem tpAdd_rearrange (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (a b c e : TruncPoly N hN d) :
    tpAdd N hN d (tpAdd N hN d a e) (tpAdd N hN d c b) =
      tpAdd N hN d (tpAdd N hN d c (tpAdd N hN d a b)) e := by
  rw [tpAdd_assoc, ← tpAdd_assoc N hN d e c b, tpAdd_comm N hN d e c,
      tpAdd_assoc N hN d c e b, tpAdd_comm N hN d e b, ← tpAdd_assoc N hN d c b e,
      ← tpAdd_assoc N hN d a (tpAdd N hN d c b) e,
      ← tpAdd_assoc N hN d a c b, tpAdd_comm N hN d a c, tpAdd_assoc N hN d c a b]

private theorem tpScale_one (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpScale N hN d (zlocOne N hN) f = f := by
  funext i; exact zlocOne_mul N hN (f i)

private theorem tpScale_zero_left (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpScale N hN d (zlocZero N hN) f = tpZero N hN d := by
  funext i; exact zlocZero_mul N hN (f i)

private theorem tpScale_zero_right (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN) :
    tpScale N hN d c (tpZero N hN d) = tpZero N hN d := by
  funext i; exact zlocMul_zero N hN c

private theorem tpScale_add_left (N : Nat) (hN : 1 ≤ N) (d : Nat) (a b : ZLoc N hN)
    (f : TruncPoly N hN d) :
    tpScale N hN d (zlocAdd N hN a b) f =
      tpAdd N hN d (tpScale N hN d a f) (tpScale N hN d b f) := by
  funext i; exact zlocAdd_mul N hN a b (f i)

private theorem tpScale_scale (N : Nat) (hN : 1 ≤ N) (d : Nat) (a b : ZLoc N hN)
    (f : TruncPoly N hN d) :
    tpScale N hN d a (tpScale N hN d b f) = tpScale N hN d (zlocMul N hN a b) f := by
  funext i; exact (zlocMul_assoc N hN a b (f i)).symm

private theorem tpScale_neg_left (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN)
    (f : TruncPoly N hN d) :
    tpScale N hN d (zlocNeg N hN c) f = tpNeg N hN d (tpScale N hN d c f) := by
  funext i; exact zlocNeg_mul N hN c (f i)

private theorem tpMul_comm (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpMul N hN d f g = tpMul N hN d g f := by
  funext i
  unfold tpMul
  rw [← zlocSum_rev N hN _ i.val]
  apply zlocSum_congr
  intro j hj
  have hle1 : i.val - j ≤ i.val := Nat.sub_le _ _
  have hle2 : j ≤ i.val := by omega
  simp only [hle1, hle2, dite_true]
  have hsub : i.val - (i.val - j) = j := by omega
  rw [zlocMul_comm]
  congr 2
  exact Fin.ext hsub

private theorem tpMul_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpMul N hN d f (tpAdd N hN d g h) =
      tpAdd N hN d (tpMul N hN d f g) (tpMul N hN d f h) := by
  funext i
  unfold tpMul tpAdd
  rw [← zlocSum_add]
  apply zlocSum_congr
  intro j hj
  have hle : j ≤ i.val := by omega
  simp only [hle, dite_true]
  exact zlocMul_add N hN _ _ _

private theorem tpAdd_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpMul N hN d (tpAdd N hN d f g) h =
      tpAdd N hN d (tpMul N hN d f h) (tpMul N hN d g h) := by
  rw [tpMul_comm, tpMul_add, tpMul_comm N hN d h f, tpMul_comm N hN d h g]

private theorem tpMul_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d f (tpZero N hN d) = tpZero N hN d := by
  funext i
  unfold tpMul tpZero
  apply zlocSum_zero_fn
  intro j hj
  have hle : j ≤ i.val := by omega
  simp only [hle, dite_true]
  exact zlocMul_zero N hN _

private theorem tpZero_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d (tpZero N hN d) f = tpZero N hN d := by
  rw [tpMul_comm, tpMul_zero]

private theorem tpMul_one (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d f (tpOne N hN d) = f := by
  funext i
  unfold tpMul tpOne
  rw [zlocSum_single N hN _ (i.val + 1) i.val (Nat.lt_succ_self i.val)]
  · simp only [Nat.le_refl, dite_true, Nat.sub_self, ite_true, zlocMul_one]
  · intro j hj hne
    have hle : j ≤ i.val := by omega
    have hsub : i.val - j ≠ 0 := by omega
    simp only [hle, dite_true, hsub, ite_false, zlocMul_zero]

private theorem tpOne_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d (tpOne N hN d) f = f := by
  rw [tpMul_comm, tpMul_one]

private theorem tpMul_scale_left (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN)
    (f g : TruncPoly N hN d) :
    tpMul N hN d (tpScale N hN d c f) g = tpScale N hN d c (tpMul N hN d f g) := by
  funext i
  unfold tpMul tpScale
  rw [zlocSum_mul_left]
  apply zlocSum_congr
  intro j hj
  have hle : j ≤ i.val := by omega
  simp only [hle, dite_true, zlocMul_assoc]

private theorem tpMul_scale_right (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN)
    (f g : TruncPoly N hN d) :
    tpMul N hN d f (tpScale N hN d c g) = tpScale N hN d c (tpMul N hN d f g) := by
  rw [tpMul_comm, tpMul_scale_left, tpMul_comm]

private theorem tpNeg_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpMul N hN d (tpNeg N hN d f) g = tpNeg N hN d (tpMul N hN d f g) := by
  have h1 : tpNeg N hN d f = tpScale N hN d (zlocNeg N hN (zlocOne N hN)) f := by
    funext i; unfold tpScale tpNeg; rw [zlocNeg_mul, zlocOne_mul]
  have h2 : tpNeg N hN d (tpMul N hN d f g) =
      tpScale N hN d (zlocNeg N hN (zlocOne N hN)) (tpMul N hN d f g) := by
    funext i; unfold tpScale tpNeg; rw [zlocNeg_mul, zlocOne_mul]
  rw [h1, h2, tpMul_scale_left]

private theorem tpMul_neg (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpMul N hN d f (tpNeg N hN d g) = tpNeg N hN d (tpMul N hN d f g) := by
  rw [tpMul_comm, tpNeg_mul, tpMul_comm]

private theorem tpMul_assoc (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpMul N hN d (tpMul N hN d f g) h = tpMul N hN d f (tpMul N hN d g h) := by
  funext i
  unfold tpMul
  have hL : zlocSum N hN (fun j =>
      if hj : j ≤ i.val then
        zlocMul N hN
          (zlocSum N hN (fun a =>
            if ha : a ≤ j then
              zlocMul N hN
                (f ⟨a, Nat.lt_of_le_of_lt (Nat.le_trans ha hj) i.isLt⟩)
                (g ⟨j - a, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hj) i.isLt⟩)
            else zlocZero N hN) (j + 1))
          (h ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
      else zlocZero N hN) (i.val + 1) =
    zlocSum N hN (fun j =>
      zlocSum N hN (fun a =>
        if hcond : a ≤ j ∧ j ≤ i.val then
          zlocMul N hN
            (zlocMul N hN
              (f ⟨a, Nat.lt_of_le_of_lt (Nat.le_trans hcond.1 hcond.2) i.isLt⟩)
              (g ⟨j - a, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hcond.2) i.isLt⟩))
            (h ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        else zlocZero N hN) (i.val + 1)) (i.val + 1) := by
    apply zlocSum_congr
    intro j hj
    have hjle : j ≤ i.val := by omega
    simp only [hjle, dite_true]
    rw [zlocSum_mul_right]
    have hext : ∀ (F : Nat → ZLoc N hN) (m n : Nat), m ≤ n →
        (∀ k, m ≤ k → k < n → F k = zlocZero N hN) →
        zlocSum N hN F m = zlocSum N hN F n := by
      intro F m n hmn h0
      induction n with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; rfl
      | succ n ihn =>
        rcases Decidable.em (m ≤ n) with hle | hle
        · simp only [zlocSum]
          rw [← ihn hle (fun k hkm hkn => h0 k hkm (Nat.lt_succ_of_lt hkn)),
              h0 n hle (Nat.lt_succ_self n), zlocAdd_zero]
        · have hmn' : m = n + 1 := by omega
          subst hmn'; rfl
    rw [hext _ (j + 1) (i.val + 1) (by omega)]
    · apply zlocSum_congr
      intro a _
      rcases Decidable.em (a ≤ j) with ha | ha
      · simp only [ha, and_self, dite_true]
      · simp only [ha, false_and, dite_false, zlocZero_mul]
    · intro a ha1 _
      have ha : ¬ a ≤ j := by omega
      simp only [ha, dite_false, zlocZero_mul]
  rw [hL, zlocSum_swap]
  apply zlocSum_congr
  intro a ha
  have hale : a ≤ i.val := by omega
  simp only [hale, dite_true]
  rw [zlocSum_mul_left]
  have hshift : ∀ (G : Nat → ZLoc N hN) (m : Nat),
      zlocSum N hN (fun j => if a ≤ j then G (j - a) else zlocZero N hN) (a + m) =
        zlocSum N hN G m := by
    intro G m
    induction m with
    | zero =>
      rw [Nat.add_zero]
      refine zlocSum_zero_fn N hN _ a (fun j hj => ?_)
      have hna : ¬ a ≤ j := by omega
      simp only [hna, ite_false]
    | succ m ihm =>
      rw [← Nat.add_assoc]
      simp only [zlocSum, ihm]
      have hge : a ≤ a + m := Nat.le_add_right a m
      simp only [hge, ite_true, Nat.add_sub_cancel_left]
  let G : Nat → ZLoc N hN := fun b =>
    if hb : b ≤ i.val - a then
      zlocMul N hN
        (f ⟨a, Nat.lt_of_le_of_lt hale i.isLt⟩)
        (zlocMul N hN
          (g ⟨b, Nat.lt_of_le_of_lt (Nat.le_trans hb (Nat.sub_le _ _)) i.isLt⟩)
          (h ⟨i.val - a - b, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) i.isLt⟩))
    else zlocZero N hN
  have hlen : i.val + 1 = a + (i.val - a + 1) := by omega
  rw [hlen]
  have hrew : zlocSum N hN (fun j =>
      if hcond : a ≤ j ∧ j ≤ i.val then
        zlocMul N hN
          (zlocMul N hN
            (f ⟨a, Nat.lt_of_le_of_lt (Nat.le_trans hcond.1 hcond.2) i.isLt⟩)
            (g ⟨j - a, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hcond.2) i.isLt⟩))
          (h ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
      else zlocZero N hN) (a + (i.val - a + 1)) =
    zlocSum N hN (fun j => if a ≤ j then G (j - a) else zlocZero N hN) (a + (i.val - a + 1)) := by
    apply zlocSum_congr
    intro j hj
    dsimp only [G]
    rcases Decidable.em (a ≤ j) with haj | haj
    · have hji : j ≤ i.val := by omega
      have hsub : j - a ≤ i.val - a := by omega
      simp only [haj, hji, and_self, hsub, ite_true, dite_true, zlocMul_assoc]
      have hfin : (⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin (d + 1)) =
          ⟨i.val - a - (j - a), Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) i.isLt⟩ :=
        Fin.ext (by show i.val - j = i.val - a - (j - a); omega)
      rw [hfin]
    · simp only [haj, false_and, dite_false, ite_false]
  rw [hrew, hshift G (i.val - a + 1)]
  apply zlocSum_congr
  intro b hb
  dsimp only [G]
  have hble : b ≤ i.val - a := by omega
  simp only [hble, dite_true]

private theorem tpSum_eval (N : Nat) (hN : 1 ≤ N) (d : Nat) (F : Nat → TruncPoly N hN d)
    (n : Nat) (i : Fin (d + 1)) :
    tpSum N hN d F n i = zlocSum N hN (fun k => F k i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tpSum, tpAdd, zlocSum, ih]

private theorem tpSum_congr (N : Nat) (hN : 1 ≤ N) (d : Nat) (F G : Nat → TruncPoly N hN d)
    (n : Nat) (h : ∀ k, k < n → F k = G k) :
    tpSum N hN d F n = tpSum N hN d G n := by
  funext i
  rw [tpSum_eval, tpSum_eval]
  exact zlocSum_congr N hN _ _ n (fun k hk => by rw [h k hk])

private theorem tpSum_zero_fn (N : Nat) (hN : 1 ≤ N) (d : Nat) (F : Nat → TruncPoly N hN d)
    (n : Nat) (h : ∀ k, k < n → F k = tpZero N hN d) :
    tpSum N hN d F n = tpZero N hN d := by
  funext i
  rw [tpSum_eval]
  exact zlocSum_zero_fn N hN _ n (fun k hk => by rw [h k hk]; rfl)

private theorem tpSum_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (F G : Nat → TruncPoly N hN d)
    (n : Nat) :
    tpSum N hN d (fun k => tpAdd N hN d (F k) (G k)) n =
      tpAdd N hN d (tpSum N hN d F n) (tpSum N hN d G n) := by
  funext i
  simp only [tpAdd, tpSum_eval]
  exact zlocSum_add N hN _ _ n

private theorem tpSum_scale (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN)
    (F : Nat → TruncPoly N hN d) (n : Nat) :
    tpScale N hN d c (tpSum N hN d F n) =
      tpSum N hN d (fun k => tpScale N hN d c (F k)) n := by
  funext i
  simp only [tpScale, tpSum_eval]
  exact zlocSum_mul_left N hN c _ n

private theorem tpSum_mul_left (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d)
    (F : Nat → TruncPoly N hN d) (n : Nat) :
    tpMul N hN d f (tpSum N hN d F n) = tpSum N hN d (fun k => tpMul N hN d f (F k)) n := by
  induction n with
  | zero => exact tpMul_zero N hN d f
  | succ n ih =>
    simp only [tpSum, tpMul_add, ih]

private theorem tpSum_mul_right (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (F : Nat → TruncPoly N hN d) (f : TruncPoly N hN d) (n : Nat) :
    tpMul N hN d (tpSum N hN d F n) f = tpSum N hN d (fun k => tpMul N hN d (F k) f) n := by
  induction n with
  | zero => exact tpZero_mul N hN d f
  | succ n ih =>
    simp only [tpSum, tpAdd_mul, ih]

private theorem tpSum_swap (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (F : Nat → Nat → TruncPoly N hN d) (m n : Nat) :
    tpSum N hN d (fun i => tpSum N hN d (fun j => F i j) n) m =
      tpSum N hN d (fun j => tpSum N hN d (fun i => F i j) m) n := by
  funext idx
  simp only [tpSum_eval]
  exact zlocSum_swap N hN (fun i j => F i j idx) m n

private theorem tpSum_extend (N : Nat) (hN : 1 ≤ N) (d : Nat) (G : Nat → TruncPoly N hN d)
    (m k : Nat) (hmk : m ≤ k) (h0 : ∀ j, m ≤ j → j < k → G j = tpZero N hN d) :
    tpSum N hN d G m = tpSum N hN d G k := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ihk =>
    rcases Decidable.em (m ≤ k) with hle | hle
    · simp only [tpSum]
      rw [← ihk hle (fun j hjm hjk => h0 j hjm (Nat.lt_succ_of_lt hjk)),
          h0 k hle (Nat.lt_succ_self k), tpAdd_zero]
    · have hmk' : m = k + 1 := by omega
      subst hmk'; rfl

private theorem tpSum_tri_eq_square (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (F : Nat → Nat → TruncPoly N hN d)
    (hvanish : ∀ a b, d < a + b → F a b = tpZero N hN d) :
    tpSum N hN d (fun n => tpSum N hN d (fun a => F a (n - a)) (n + 1)) (d + 1) =
      tpSum N hN d (fun a => tpSum N hN d (fun b => F a b) (d + 1)) (d + 1) := by
  have h1 : tpSum N hN d (fun n => tpSum N hN d (fun a => F a (n - a)) (n + 1)) (d + 1) =
      tpSum N hN d (fun n => tpSum N hN d (fun a => if a ≤ n then F a (n - a) else tpZero N hN d) (d + 1)) (d + 1) := by
    apply tpSum_congr
    intro n hn
    rw [tpSum_congr N hN d (fun a => F a (n - a))
          (fun a => if a ≤ n then F a (n - a) else tpZero N hN d) (n + 1)
          (fun a ha => by
            have hle : a ≤ n := by omega
            simp only [hle, ite_true])]
    exact tpSum_extend N hN d _ (n + 1) (d + 1) (by omega)
      (fun a ha _ => by
        have hgt : ¬ a ≤ n := by omega
        simp only [hgt, ite_false])
  rw [h1, tpSum_swap]
  apply tpSum_congr
  intro a ha
  have hshift : ∀ (G : Nat → TruncPoly N hN d) (m : Nat),
      tpSum N hN d (fun n => if a ≤ n then G (n - a) else tpZero N hN d) (a + m) =
        tpSum N hN d G m := by
    intro G m
    induction m with
    | zero =>
      rw [Nat.add_zero]
      refine tpSum_zero_fn N hN d _ a (fun n hn => ?_)
      have hna : ¬ a ≤ n := by omega
      simp only [hna, ite_false]
    | succ m ihm =>
      rw [← Nat.add_assoc]
      simp only [tpSum, ihm]
      have hge : a ≤ a + m := Nat.le_add_right a m
      simp only [hge, ite_true, Nat.add_sub_cancel_left]
  have hlen : d + 1 = a + (d - a + 1) := by omega
  rw [hlen, hshift (fun b => F a b) (d - a + 1)]
  rw [← hlen]
  exact tpSum_extend N hN d (fun b => F a b) (d - a + 1) (d + 1) (by omega)
    (fun b hb _ => hvanish a b (by omega))

private theorem tpPow_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) (a b : Nat) :
    tpPow N hN d f (a + b) = tpMul N hN d (tpPow N hN d f a) (tpPow N hN d f b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact (tpOne_mul N hN d _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [tpPow, ih, tpMul_assoc]

private theorem tpPow_nilp_coeff (N : Nat) (hN : 1 ≤ N) (d : Nat) (x : TruncPoly N hN d)
    (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    ∀ (k : Nat) (i : Fin (d + 1)), i.val < k → tpPow N hN d x k i = zlocZero N hN := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [tpPow, tpMul]
    apply zlocSum_zero_fn
    intro j hj
    have hle : j ≤ i.val := by omega
    simp only [hle, dite_true]
    rcases Decidable.em (j = 0) with hj0 | hj0
    · subst hj0
      have hEq : (⟨0, Nat.lt_of_le_of_lt hle i.isLt⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ := rfl
      rw [hEq, hx0, zlocZero_mul]
    · have hsub : i.val - j < k := by omega
      rw [ih ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ hsub, zlocMul_zero]

private theorem tpPow_nilp_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (x : TruncPoly N hN d)
    (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) (k : Nat) (hk : d < k) :
    tpPow N hN d x k = tpZero N hN d := by
  funext i
  exact tpPow_nilp_coeff N hN d x hx0 k i (by omega)

private theorem tpMul_nilp_pow_zero (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (x y : TruncPoly N hN d)
    (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (hy0 : y ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (a b : Nat) (hab : d < a + b) :
    tpMul N hN d (tpPow N hN d x a) (tpPow N hN d y b) = tpZero N hN d := by
  funext i
  unfold tpMul
  apply zlocSum_zero_fn
  intro j hj
  have hle : j ≤ i.val := by omega
  simp only [hle, dite_true]
  rcases Decidable.em (j < a) with hja | hja
  · rw [tpPow_nilp_coeff N hN d x hx0 a ⟨j, Nat.lt_of_le_of_lt hle i.isLt⟩ hja, zlocZero_mul]
  · have hsub : i.val - j < b := by omega
    rw [tpPow_nilp_coeff N hN d y hy0 b ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ hsub,
        zlocMul_zero]

/-! ### Section 4: `invFact`, `invNat`, Binomial Theorem, and `tpExp_add` -/

private theorem invFact_mul_fact (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (k : Nat) (hk : k ≤ d) :
    zlocMul N hN (zlocOfNat N hN (fact k)) (invFact N hN d fi k) = zlocOne N hN := by
  unfold invFact
  rw [← zlocMul_assoc, ← zlocOfNat_mul, Nat.mul_div_cancel' (fact_dvd_fact hk)]
  exact fi.hinv

private theorem invFact_step (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (k : Nat) (hk : k + 1 ≤ d) :
    zlocMul N hN (zlocOfNat N hN (k + 1)) (invFact N hN d fi (k + 1)) =
      invFact N hN d fi k := by
  have h1 : zlocMul N hN (zlocOfNat N hN (fact k))
      (zlocMul N hN (zlocOfNat N hN (k + 1)) (invFact N hN d fi (k + 1))) = zlocOne N hN := by
    rw [← zlocMul_assoc, ← zlocOfNat_mul, Nat.mul_comm (fact k) (k + 1)]
    exact invFact_mul_fact N hN d fi (k + 1) hk
  calc zlocMul N hN (zlocOfNat N hN (k + 1)) (invFact N hN d fi (k + 1))
      = zlocMul N hN (zlocOne N hN)
          (zlocMul N hN (zlocOfNat N hN (k + 1)) (invFact N hN d fi (k + 1))) :=
        (zlocOne_mul N hN _).symm
    _ = zlocMul N hN (zlocMul N hN (invFact N hN d fi k) (zlocOfNat N hN (fact k)))
          (zlocMul N hN (zlocOfNat N hN (k + 1)) (invFact N hN d fi (k + 1))) := by
        rw [zlocMul_comm N hN (invFact N hN d fi k), invFact_mul_fact N hN d fi k (by omega)]
    _ = zlocMul N hN (invFact N hN d fi k)
          (zlocMul N hN (zlocOfNat N hN (fact k))
            (zlocMul N hN (zlocOfNat N hN (k + 1)) (invFact N hN d fi (k + 1)))) :=
        zlocMul_assoc N hN _ _ _
    _ = zlocMul N hN (invFact N hN d fi k) (zlocOne N hN) := by rw [h1]
    _ = invFact N hN d fi k := zlocMul_one N hN _

private theorem invNat_mul_nat (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (k : Nat) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    zlocMul N hN (zlocOfNat N hN k) (invNat N hN d fi k) = zlocOne N hN := by
  unfold invNat
  rw [← zlocMul_assoc, ← zlocOfNat_mul]
  have hfact : k * fact (k - 1) = fact k := by
    cases k with
    | zero => omega
    | succ m => rfl
  rw [hfact]
  exact invFact_mul_fact N hN d fi k hkd

private theorem invFact_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d) :
    invFact N hN d fi 0 = zlocOne N hN := by
  have h := invFact_mul_fact N hN d fi 0 (Nat.zero_le d)
  change zlocMul N hN (zlocOne N hN) (invFact N hN d fi 0) = zlocOne N hN at h
  rw [zlocOne_mul] at h
  exact h

/-- Binomial coefficients $\binom{n}{k}$. -/
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binom
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
      | succ m ihm =>
        intro r hr
        cases r with
        | zero => omega
        | succ r =>
          unfold binom
          rw [ihm r (by omega), ihm (r + 1) (by omega)]
    rw [ih, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem binom_fact_identity (n : Nat) :
    ∀ k, k ≤ n → binom n k * (fact k * fact (n - k)) = fact n := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [binom, Nat.sub_zero, fact, Nat.one_mul]
    | succ k =>
      rcases Decidable.em (k + 1 = n + 1) with hkn | hkn
      · have hkeq : k = n := by omega
        subst hkeq
        rw [binom_self, Nat.sub_self]
        simp only [fact, Nat.one_mul, Nat.mul_one]
      · have hkle : k ≤ n := by omega
        have hk1le : k + 1 ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        unfold binom
        rw [Nat.add_mul, hsub1]
        have term1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          have hfk : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hfk]
          calc binom n k * ((k + 1) * fact k * fact (n - k))
              = (k + 1) * (binom n k * (fact k * fact (n - k))) := by ac_rfl
            _ = (k + 1) * fact n := by rw [ih k hkle]
        have term2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            have hstep : fact (n - k) = fact ((n - (k + 1)) + 1) := congrArg fact hsub2
            rw [hstep]
            change ((n - (k + 1)) + 1) * fact (n - (k + 1)) = _
            rw [← hsub2]
          rw [hfnk]
          calc binom n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1))))
              = (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by ac_rfl
            _ = (n - k) * fact n := by rw [ih (k + 1) hk1le]
        rw [term1, term2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]
        rfl

private theorem invFact_binom (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (n k : Nat) (hkn : k ≤ n) (hnd : n ≤ d) :
    zlocMul N hN (invFact N hN d fi n) (zlocOfNat N hN (binom n k)) =
      zlocMul N hN (invFact N hN d fi k) (invFact N hN d fi (n - k)) := by
  have hbi : zlocMul N hN (zlocOfNat N hN (binom n k))
      (zlocMul N hN (zlocOfNat N hN (fact k)) (zlocOfNat N hN (fact (n - k)))) =
      zlocOfNat N hN (fact n) := by
    rw [← zlocOfNat_mul, ← zlocOfNat_mul, binom_fact_identity n k hkn]
  have hstep : zlocMul N hN (invFact N hN d fi n) (zlocOfNat N hN (fact n)) = zlocOne N hN := by
    rw [zlocMul_comm, invFact_mul_fact N hN d fi n hnd]
  calc zlocMul N hN (invFact N hN d fi n) (zlocOfNat N hN (binom n k))
      = zlocMul N hN (zlocMul N hN (invFact N hN d fi n) (zlocOfNat N hN (binom n k)))
          (zlocMul N hN (zlocOne N hN) (zlocOne N hN)) := by
        rw [zlocMul_one, zlocMul_one]
    _ = zlocMul N hN (zlocMul N hN (invFact N hN d fi n) (zlocOfNat N hN (binom n k)))
          (zlocMul N hN
            (zlocMul N hN (zlocOfNat N hN (fact k)) (invFact N hN d fi k))
            (zlocMul N hN (zlocOfNat N hN (fact (n - k))) (invFact N hN d fi (n - k)))) := by
        rw [invFact_mul_fact N hN d fi k (by omega), invFact_mul_fact N hN d fi (n - k) (by omega)]
    _ = zlocMul N hN (zlocMul N hN (invFact N hN d fi n) (zlocOfNat N hN (binom n k)))
          (zlocMul N hN
            (zlocMul N hN (zlocOfNat N hN (fact k)) (zlocOfNat N hN (fact (n - k))))
            (zlocMul N hN (invFact N hN d fi k) (invFact N hN d fi (n - k)))) := by
        rw [zlocMul_four_swap N hN (zlocOfNat N hN (fact k))]
    _ = zlocMul N hN
          (zlocMul N hN (invFact N hN d fi n)
            (zlocMul N hN (zlocOfNat N hN (binom n k))
              (zlocMul N hN (zlocOfNat N hN (fact k)) (zlocOfNat N hN (fact (n - k))))))
          (zlocMul N hN (invFact N hN d fi k) (invFact N hN d fi (n - k))) := by
        rw [← zlocMul_assoc, zlocMul_assoc N hN (invFact N hN d fi n)]
    _ = zlocMul N hN (zlocOne N hN)
          (zlocMul N hN (invFact N hN d fi k) (invFact N hN d fi (n - k))) := by
        rw [hbi, hstep]
    _ = zlocMul N hN (invFact N hN d fi k) (invFact N hN d fi (n - k)) := zlocOne_mul N hN _

private theorem tpPow_binomial (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (x y : TruncPoly N hN d) (n : Nat) :
    tpPow N hN d (tpAdd N hN d x y) n =
      tpSum N hN d (fun k =>
        tpScale N hN d (zlocOfNat N hN (binom n k))
          (tpMul N hN d (tpPow N hN d x k) (tpPow N hN d y (n - k)))) (n + 1) := by
  induction n with
  | zero =>
    simp only [tpPow, tpSum, tpZero_add, binom, zlocOfNat_one, tpScale_one, Nat.sub_self, tpMul_one]
  | succ n ih =>
    rw [tpPow, ih, tpAdd_mul, tpSum_mul_left, tpSum_mul_left]
    have hshiftSum : ∀ (F : Nat → TruncPoly N hN d) (m : Nat),
        tpSum N hN d F (m + 1) =
          tpAdd N hN d (F 0) (tpSum N hN d (fun k => F (k + 1)) m) := by
      intro F m
      funext i
      simp only [tpAdd, tpSum_eval]
      exact zlocSum_shift N hN (fun k => F k i) m
    have hX : tpSum N hN d (fun k =>
        tpMul N hN d x (tpScale N hN d (zlocOfNat N hN (binom n k))
          (tpMul N hN d (tpPow N hN d x k) (tpPow N hN d y (n - k))))) (n + 1) =
        tpAdd N hN d
          (tpSum N hN d (fun k =>
            tpScale N hN d (zlocOfNat N hN (binom n k))
              (tpMul N hN d (tpPow N hN d x (k + 1)) (tpPow N hN d y (n - k)))) n)
          (tpScale N hN d (zlocOfNat N hN (binom n n))
            (tpMul N hN d (tpPow N hN d x (n + 1)) (tpPow N hN d y 0))) := by
      simp only [tpSum, Nat.sub_self]
      congr 1
      · apply tpSum_congr
        intro k _
        rw [tpMul_scale_right, ← tpMul_assoc]; rfl
      · rw [tpMul_scale_right, ← tpMul_assoc]; rfl
    have hY : tpSum N hN d (fun k =>
        tpMul N hN d y (tpScale N hN d (zlocOfNat N hN (binom n k))
          (tpMul N hN d (tpPow N hN d x k) (tpPow N hN d y (n - k))))) (n + 1) =
        tpAdd N hN d
          (tpScale N hN d (zlocOfNat N hN (binom n 0))
            (tpMul N hN d (tpPow N hN d x 0) (tpPow N hN d y (n + 1))))
          (tpSum N hN d (fun k =>
            tpScale N hN d (zlocOfNat N hN (binom n (k + 1)))
              (tpMul N hN d (tpPow N hN d x (k + 1)) (tpPow N hN d y (n - k)))) n) := by
      rw [hshiftSum]
      congr 1
      · rw [tpMul_scale_right, Nat.sub_zero, tpPow, tpOne_mul]
        symm
        rw [tpPow, tpOne_mul]
      · apply tpSum_congr
        intro k hk
        rw [tpMul_scale_right]
        congr 1
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        calc tpMul N hN d y (tpMul N hN d (tpPow N hN d x (k + 1)) (tpPow N hN d y (n - (k + 1))))
            = tpMul N hN d (tpPow N hN d x (k + 1))
                (tpMul N hN d y (tpPow N hN d y (n - (k + 1)))) := by
              rw [← tpMul_assoc, tpMul_comm N hN d y (tpPow N hN d x (k + 1)), tpMul_assoc]
          _ = tpMul N hN d (tpPow N hN d x (k + 1)) (tpPow N hN d y (n - k)) := by
              rw [hsub]; rfl
    rw [hX, hY]
    have hRHS : tpSum N hN d (fun k =>
        tpScale N hN d (zlocOfNat N hN (binom (n + 1) k))
          (tpMul N hN d (tpPow N hN d x k) (tpPow N hN d y (n + 1 - k)))) (n + 1 + 1) =
        tpAdd N hN d
          (tpAdd N hN d
            (tpScale N hN d (zlocOfNat N hN (binom n 0))
              (tpMul N hN d (tpPow N hN d x 0) (tpPow N hN d y (n + 1))))
            (tpSum N hN d (fun k =>
              tpAdd N hN d
                (tpScale N hN d (zlocOfNat N hN (binom n k))
                  (tpMul N hN d (tpPow N hN d x (k + 1)) (tpPow N hN d y (n - k))))
                (tpScale N hN d (zlocOfNat N hN (binom n (k + 1)))
                  (tpMul N hN d (tpPow N hN d x (k + 1)) (tpPow N hN d y (n - k))))) n))
          (tpScale N hN d (zlocOfNat N hN (binom n n))
            (tpMul N hN d (tpPow N hN d x (n + 1)) (tpPow N hN d y 0))) := by
      change tpAdd N hN d (tpSum N hN d (fun k => tpScale N hN d (zlocOfNat N hN (binom (n + 1) k)) (tpMul N hN d (tpPow N hN d x k) (tpPow N hN d y (n + 1 - k)))) (n + 1)) _ = _
      rw [hshiftSum]
      congr 1
      · congr 1
        · simp only [binom, Nat.sub_zero]
        · apply tpSum_congr
          intro k _
          have hsub : n + 1 - (k + 1) = n - k := by omega
          simp only [binom, hsub, zlocOfNat_add, tpScale_add_left]
      · dsimp only
        rw [Nat.sub_self, binom_self, binom_self]
    rw [hRHS, tpSum_add]
    exact tpAdd_rearrange N hN d _ _ _ _

private theorem tpExp_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (x y : TruncPoly N hN d)
    (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (hy0 : y ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpExp N hN d fi (tpAdd N hN d x y) =
      tpMul N hN d (tpExp N hN d fi x) (tpExp N hN d fi y) := by
  unfold tpExp
  rw [tpSum_mul_right]
  have hR : tpSum N hN d (fun a =>
      tpMul N hN d (tpScale N hN d (invFact N hN d fi a) (tpPow N hN d x a))
        (tpSum N hN d (fun b => tpScale N hN d (invFact N hN d fi b) (tpPow N hN d y b)) (d + 1))) (d + 1) =
    tpSum N hN d (fun a => tpSum N hN d (fun b =>
      tpScale N hN d (zlocMul N hN (invFact N hN d fi a) (invFact N hN d fi b))
        (tpMul N hN d (tpPow N hN d x a) (tpPow N hN d y b))) (d + 1)) (d + 1) := by
    apply tpSum_congr
    intro a _
    rw [tpSum_mul_left]
    apply tpSum_congr
    intro b _
    rw [tpMul_scale_left, tpMul_scale_right, tpScale_scale]
  rw [hR]
  rw [← tpSum_tri_eq_square N hN d
        (fun a b => tpScale N hN d (zlocMul N hN (invFact N hN d fi a) (invFact N hN d fi b))
          (tpMul N hN d (tpPow N hN d x a) (tpPow N hN d y b)))]
  · apply tpSum_congr
    intro n hn
    rw [tpPow_binomial, tpSum_scale]
    apply tpSum_congr
    intro a ha
    rw [tpScale_scale, invFact_binom N hN d fi n a (by omega) (by omega)]
  · intro a b hab
    rw [tpMul_nilp_pow_zero N hN d x y hx0 hy0 a b hab, tpScale_zero_right]

/-! ### Section 5: Truncated Formal Derivative and `log`/`exp` Inverse Identities -/

/-- Formal derivative on `TruncPoly N hN d` (top coefficient set to `0`). -/
private def tpDeriv (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) : TruncPoly N hN d :=
  fun i =>
    if h : i.val + 1 < d + 1 then
      zlocMul N hN (zlocOfNat N hN (i.val + 1)) (f ⟨i.val + 1, h⟩)
    else zlocZero N hN

/-- Equality on all indices strictly below the top degree `d`. -/
private def EqModTop (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) : Prop :=
  ∀ i : Fin (d + 1), i.val < d → f i = g i

private theorem eqModTop_trans (N : Nat) (hN : 1 ≤ N) (d : Nat) {f g h : TruncPoly N hN d}
    (h1 : EqModTop N hN d f g) (h2 : EqModTop N hN d g h) : EqModTop N hN d f h :=
  fun i hi => (h1 i hi).trans (h2 i hi)

private theorem eqModTop_mul_left (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : TruncPoly N hN d)
    {f g : TruncPoly N hN d} (h : EqModTop N hN d f g) :
    EqModTop N hN d (tpMul N hN d c f) (tpMul N hN d c g) := by
  intro i hi
  unfold tpMul
  apply zlocSum_congr
  intro j hj
  have hle : j ≤ i.val := by omega
  simp only [hle, dite_true]
  rw [h ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (by show i.val - j < d; omega)]

private theorem eqModTop_mul_right (N : Nat) (hN : 1 ≤ N) (d : Nat) {f g : TruncPoly N hN d}
    (c : TruncPoly N hN d) (h : EqModTop N hN d f g) :
    EqModTop N hN d (tpMul N hN d f c) (tpMul N hN d g c) := by
  intro i hi
  rw [tpMul_comm N hN d f c, tpMul_comm N hN d g c]
  exact eqModTop_mul_left N hN d c h i hi

private theorem tp_eq_of_deriv (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (f g : TruncPoly N hN d)
    (h0 : f ⟨0, Nat.zero_lt_succ d⟩ = g ⟨0, Nat.zero_lt_succ d⟩)
    (hd : EqModTop N hN d (tpDeriv N hN d f) (tpDeriv N hN d g)) :
    f = g := by
  funext i
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => exact h0
  | succ k =>
    have hkd : k < d := by omega
    have hder := hd ⟨k, by omega⟩ hkd
    unfold tpDeriv at hder
    simp only [Nat.succ_lt_succ hkd, dite_true] at hder
    have hinv := invNat_mul_nat N hN d fi (k + 1) (Nat.succ_pos k) (by omega)
    calc f ⟨k + 1, hiv⟩
        = zlocMul N hN (zlocOne N hN) (f ⟨k + 1, hiv⟩) := (zlocOne_mul N hN _).symm
      _ = zlocMul N hN (zlocMul N hN (invNat N hN d fi (k + 1)) (zlocOfNat N hN (k + 1)))
            (f ⟨k + 1, hiv⟩) := by rw [zlocMul_comm N hN (invNat N hN d fi (k + 1)), hinv]
      _ = zlocMul N hN (invNat N hN d fi (k + 1))
            (zlocMul N hN (zlocOfNat N hN (k + 1)) (f ⟨k + 1, hiv⟩)) := zlocMul_assoc N hN _ _ _
      _ = zlocMul N hN (invNat N hN d fi (k + 1))
            (zlocMul N hN (zlocOfNat N hN (k + 1)) (g ⟨k + 1, hiv⟩)) := by rw [hder]
      _ = zlocMul N hN (zlocMul N hN (invNat N hN d fi (k + 1)) (zlocOfNat N hN (k + 1)))
            (g ⟨k + 1, hiv⟩) := (zlocMul_assoc N hN _ _ _).symm
      _ = zlocMul N hN (zlocOne N hN) (g ⟨k + 1, hiv⟩) := by
          rw [zlocMul_comm N hN (invNat N hN d fi (k + 1)), hinv]
      _ = g ⟨k + 1, hiv⟩ := zlocOne_mul N hN _

private theorem tpDeriv_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) :
    tpDeriv N hN d (tpZero N hN d) = tpZero N hN d := by
  funext i; unfold tpDeriv tpZero
  split
  · exact zlocMul_zero N hN _
  · rfl

private theorem tpDeriv_one (N : Nat) (hN : 1 ≤ N) (d : Nat) :
    tpDeriv N hN d (tpOne N hN d) = tpZero N hN d := by
  funext i; unfold tpDeriv tpOne tpZero; dsimp only
  split
  · simp only [Nat.succ_ne_zero, ite_false, zlocMul_zero]
  · rfl

private theorem tpDeriv_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpDeriv N hN d (tpAdd N hN d f g) =
      tpAdd N hN d (tpDeriv N hN d f) (tpDeriv N hN d g) := by
  funext i; unfold tpDeriv tpAdd; dsimp only
  rcases Decidable.em (i.val + 1 < d + 1) with h | h
  · simp only [h, dite_true, zlocMul_add]
  · simp only [h, dite_false, zlocAdd_zero]

private theorem tpDeriv_neg (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpDeriv N hN d (tpNeg N hN d f) = tpNeg N hN d (tpDeriv N hN d f) := by
  funext i; unfold tpDeriv tpNeg; dsimp only
  rcases Decidable.em (i.val + 1 < d + 1) with h | h
  · simp only [h, dite_true, zlocMul_neg]
  · simp only [h, dite_false, zlocNeg_zero]

private theorem tpDeriv_scale (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN)
    (f : TruncPoly N hN d) :
    tpDeriv N hN d (tpScale N hN d c f) = tpScale N hN d c (tpDeriv N hN d f) := by
  funext i; unfold tpDeriv tpScale; dsimp only
  rcases Decidable.em (i.val + 1 < d + 1) with h | h
  · simp only [h, dite_true]
    rw [← zlocMul_assoc, zlocMul_comm N hN (zlocOfNat N hN (i.val + 1)) c, zlocMul_assoc]
  · simp only [h, dite_false, zlocMul_zero]

private theorem tpDeriv_sum (N : Nat) (hN : 1 ≤ N) (d : Nat)
    (F : Nat → TruncPoly N hN d) (n : Nat) :
    tpDeriv N hN d (tpSum N hN d F n) = tpSum N hN d (fun k => tpDeriv N hN d (F k)) n := by
  induction n with
  | zero => exact tpDeriv_zero N hN d
  | succ n ih =>
    simp only [tpSum, tpDeriv_add, ih]

private theorem tpDeriv_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    EqModTop N hN d (tpDeriv N hN d (tpMul N hN d f g))
      (tpAdd N hN d (tpMul N hN d (tpDeriv N hN d f) g) (tpMul N hN d f (tpDeriv N hN d g))) := by
  intro i hi
  unfold tpDeriv tpAdd tpMul
  dsimp only
  have hi1 : i.val + 1 < d + 1 := Nat.succ_lt_succ hi
  simp only [hi1, dite_true]
  rw [zlocSum_mul_left]
  have hsplit : zlocSum N hN (fun j =>
      zlocMul N hN (zlocOfNat N hN (i.val + 1))
        (if hj : j ≤ i.val + 1 then
          zlocMul N hN
            (f ⟨j, Nat.lt_of_le_of_lt hj hi1⟩)
            (g ⟨i.val + 1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩)
        else zlocZero N hN)) (i.val + 1 + 1) =
    zlocAdd N hN
      (zlocSum N hN (fun j =>
        if hj : j ≤ i.val + 1 then
          zlocMul N hN
            (zlocMul N hN (zlocOfNat N hN j) (f ⟨j, Nat.lt_of_le_of_lt hj hi1⟩))
            (g ⟨i.val + 1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩)
        else zlocZero N hN) (i.val + 1 + 1))
      (zlocSum N hN (fun j =>
        if hj : j ≤ i.val + 1 then
          zlocMul N hN
            (f ⟨j, Nat.lt_of_le_of_lt hj hi1⟩)
            (zlocMul N hN (zlocOfNat N hN (i.val + 1 - j))
              (g ⟨i.val + 1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩))
        else zlocZero N hN) (i.val + 1 + 1)) := by
    rw [← zlocSum_add]
    apply zlocSum_congr
    intro j hj
    have hle : j ≤ i.val + 1 := by omega
    simp only [hle, dite_true]
    have hsum : i.val + 1 = j + (i.val + 1 - j) := by omega
    have hnat : zlocOfNat N hN (i.val + 1) =
        zlocAdd N hN (zlocOfNat N hN j) (zlocOfNat N hN (i.val + 1 - j)) := by
      rw [← zlocOfNat_add, ← hsum]
    rw [hnat, zlocAdd_mul, zlocMul_assoc]
    congr 1
    rw [← zlocMul_assoc, zlocMul_comm N hN (zlocOfNat N hN (i.val + 1 - j)), zlocMul_assoc]
  rw [hsplit]
  congr 1
  · rw [zlocSum_shift]
    have hj0 : (if hj : 0 ≤ i.val + 1 then
        zlocMul N hN (zlocMul N hN (zlocOfNat N hN 0) (f ⟨0, Nat.lt_of_le_of_lt hj hi1⟩))
          (g ⟨i.val + 1 - 0, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩)
      else zlocZero N hN) = zlocZero N hN := by
      simp only [Nat.zero_le, dite_true, zlocOfNat_zero, zlocZero_mul]
    rw [hj0, zlocZero_add]
    apply zlocSum_congr
    intro r hr
    have hle1 : r + 1 ≤ i.val + 1 := by omega
    have hle2 : r ≤ i.val := by omega
    have hr1 : r + 1 < d + 1 := by omega
    simp only [hle1, hle2, hr1, dite_true]
    have hfin : (⟨i.val + 1 - (r + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩ : Fin (d + 1)) =
        ⟨i.val - r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :=
      Fin.ext (by show i.val + 1 - (r + 1) = i.val - r; omega)
    rw [hfin]
  · change zlocAdd N hN (zlocSum N hN (fun j => if hj : j ≤ i.val + 1 then zlocMul N hN (f ⟨j, Nat.lt_of_le_of_lt hj hi1⟩) (zlocMul N hN (zlocOfNat N hN (i.val + 1 - j)) (g ⟨i.val + 1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩)) else zlocZero N hN) (i.val + 1)) _ = _
    have hlast : (if hj : i.val + 1 ≤ i.val + 1 then
        zlocMul N hN (f ⟨i.val + 1, Nat.lt_of_le_of_lt hj hi1⟩)
          (zlocMul N hN (zlocOfNat N hN (i.val + 1 - (i.val + 1)))
            (g ⟨i.val + 1 - (i.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩))
      else zlocZero N hN) = zlocZero N hN := by
      simp only [Nat.le_refl, dite_true, Nat.sub_self, zlocOfNat_zero, zlocZero_mul, zlocMul_zero]
    dsimp only
    rw [hlast, zlocAdd_zero]
    apply zlocSum_congr
    intro j hj
    have hle1 : j ≤ i.val + 1 := by omega
    have hle2 : j ≤ i.val := by omega
    have hsub1 : i.val - j + 1 < d + 1 := by omega
    have hsubeq : i.val + 1 - j = i.val - j + 1 := by omega
    simp only [hle1, hle2, hsub1, dite_true]
    have hfin : (⟨i.val + 1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi1⟩ : Fin (d + 1)) =
        ⟨i.val - j + 1, hsub1⟩ := Fin.ext hsubeq
    rw [hfin, hsubeq]

private theorem tpDeriv_pow (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    ∀ k : Nat, EqModTop N hN d (tpDeriv N hN d (tpPow N hN d f (k + 1)))
      (tpScale N hN d (zlocOfNat N hN (k + 1))
        (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f k))) := by
  intro k
  induction k with
  | zero =>
    intro i _
    change tpDeriv N hN d (tpMul N hN d f (tpOne N hN d)) i =
      tpScale N hN d (zlocOne N hN) (tpMul N hN d (tpDeriv N hN d f) (tpOne N hN d)) i
    rw [tpMul_one, tpMul_one, tpScale_one]
  | succ k ih =>
    intro i hi
    have hmul := tpDeriv_mul N hN d f (tpPow N hN d f (k + 1)) i hi
    rw [tpPow, hmul]
    unfold tpAdd
    have h2 : tpMul N hN d f (tpDeriv N hN d (tpPow N hN d f (k + 1))) i =
        tpMul N hN d f (tpScale N hN d (zlocOfNat N hN (k + 1))
          (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f k))) i :=
      eqModTop_mul_left N hN d f ih i hi
    rw [h2]
    have h3 : tpMul N hN d f (tpScale N hN d (zlocOfNat N hN (k + 1))
        (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f k))) =
      tpScale N hN d (zlocOfNat N hN (k + 1))
        (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f (k + 1))) := by
      rw [tpMul_scale_right, ← tpMul_assoc, tpMul_comm N hN d f (tpDeriv N hN d f), tpMul_assoc]
      rfl
    rw [h3]
    have h4 : tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f (k + 1)) i =
        tpScale N hN d (zlocOfNat N hN 1)
          (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f (k + 1))) i := by
      rw [zlocOfNat_one, tpScale_one]
    rw [h4]
    change (tpAdd N hN d
      (tpScale N hN d (zlocOfNat N hN 1) (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f (k + 1))))
      (tpScale N hN d (zlocOfNat N hN (k + 1)) (tpMul N hN d (tpDeriv N hN d f) (tpPow N hN d f (k + 1))))) i = _
    rw [← tpScale_add_left, ← zlocOfNat_add, Nat.add_comm 1 (k + 1)]

private theorem tpDeriv_tpExp (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (x : TruncPoly N hN d) (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    EqModTop N hN d (tpDeriv N hN d (tpExp N hN d fi x))
      (tpMul N hN d (tpDeriv N hN d x) (tpExp N hN d fi x)) := by
  intro i hi
  unfold tpExp
  rw [tpDeriv_sum]
  have hshiftSum : ∀ (F : Nat → TruncPoly N hN d) (m : Nat),
      tpSum N hN d F (m + 1) =
        tpAdd N hN d (F 0) (tpSum N hN d (fun k => F (k + 1)) m) := by
    intro F m
    funext idx
    simp only [tpAdd, tpSum_eval]
    exact zlocSum_shift N hN (fun k => F k idx) m
  rw [hshiftSum]
  have hk0 : tpDeriv N hN d (tpScale N hN d (invFact N hN d fi 0) (tpPow N hN d x 0)) =
      tpZero N hN d := by
    rw [tpDeriv_scale, tpPow, tpDeriv_one, tpScale_zero_right]
  rw [hk0, tpZero_add, tpSum_mul_left]
  simp only [tpSum, tpAdd]
  have hlast : tpMul N hN d (tpDeriv N hN d x)
      (tpScale N hN d (invFact N hN d fi d) (tpPow N hN d x d)) i = zlocZero N hN := by
    rw [tpMul_scale_right]
    unfold tpScale tpMul
    rw [zlocSum_zero_fn N hN _ (i.val + 1)]
    · exact zlocMul_zero N hN _
    · intro j hj
      have hle : j ≤ i.val := by omega
      simp only [hle, dite_true]
      rw [tpPow_nilp_coeff N hN d x hx0 d ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            (by show i.val - j < d; omega),
          zlocMul_zero]
  rw [hlast, zlocAdd_zero]
  rw [tpSum_eval, tpSum_eval]
  apply zlocSum_congr
  intro k hk
  rw [tpDeriv_scale]
  have hpow := tpDeriv_pow N hN d x k i hi
  unfold tpScale
  rw [hpow]
  change zlocMul N hN (invFact N hN d fi (k + 1))
      (zlocMul N hN (zlocOfNat N hN (k + 1)) (tpMul N hN d (tpDeriv N hN d x) (tpPow N hN d x k) i)) =
    tpMul N hN d (tpDeriv N hN d x) (tpScale N hN d (invFact N hN d fi k) (tpPow N hN d x k)) i
  rw [← zlocMul_assoc, zlocMul_comm N hN (invFact N hN d fi (k + 1)),
      invFact_step N hN d fi k (by omega), tpMul_scale_right]
  rfl

private theorem tpDeriv_tpLog (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (u : TruncPoly N hN d) (hu0 : u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    EqModTop N hN d
      (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d (tpLog N hN d fi u)))
      (tpDeriv N hN d u) := by
  let alt : Nat → TruncPoly N hN d := fun r =>
    let s := if r % 2 = 0 then zlocOne N hN else zlocNeg N hN (zlocOne N hN)
    tpScale N hN d s (tpPow N hN d u r)
  have hlogDeriv : EqModTop N hN d (tpDeriv N hN d (tpLog N hN d fi u))
      (tpMul N hN d (tpDeriv N hN d u) (tpSum N hN d alt d)) := by
    intro i hi
    unfold tpLog
    rw [tpDeriv_sum]
    have hshiftSum : ∀ (F : Nat → TruncPoly N hN d) (m : Nat),
        tpSum N hN d F (m + 1) =
          tpAdd N hN d (F 0) (tpSum N hN d (fun k => F (k + 1)) m) := by
      intro F m
      funext idx
      simp only [tpAdd, tpSum_eval]
      exact zlocSum_shift N hN (fun k => F k idx) m
    rw [hshiftSum]
    simp only [ite_true, tpDeriv_zero, tpZero_add, tpSum_mul_left, tpSum_eval]
    apply zlocSum_congr
    intro r hr
    have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
    simp only [hne, ite_false, Nat.add_sub_cancel]
    rw [tpDeriv_scale]
    have hpow := tpDeriv_pow N hN d u r i hi
    unfold tpScale
    rw [hpow]
    change zlocMul N hN
      (zlocMul N hN (if r % 2 = 0 then zlocOne N hN else zlocNeg N hN (zlocOne N hN))
        (invNat N hN d fi (r + 1)))
      (zlocMul N hN (zlocOfNat N hN (r + 1))
        (tpMul N hN d (tpDeriv N hN d u) (tpPow N hN d u r) i)) =
      tpMul N hN d (tpDeriv N hN d u) (alt r) i
    rw [zlocMul_assoc, ← zlocMul_assoc N hN (invNat N hN d fi (r + 1)),
        zlocMul_comm N hN (invNat N hN d fi (r + 1)) (zlocOfNat N hN (r + 1)),
        invNat_mul_nat N hN d fi (r + 1) (Nat.succ_pos r) (by omega),
        zlocOne_mul]
    dsimp only [alt]
    rw [tpMul_scale_right]
    rfl
  have htel : ∀ m : Nat,
      tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpSum N hN d alt m) =
        tpAdd N hN d (tpOne N hN d) (tpNeg N hN d (alt m)) := by
    intro m
    induction m with
    | zero =>
      simp only [tpSum, tpMul_zero]
      dsimp only [alt]
      simp only [Nat.zero_mod, ite_true, tpPow, tpScale_one, tpAdd_neg]
    | succ m ihm =>
      simp only [tpSum, tpMul_add, ihm]
      have hterm : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (alt m) =
          tpAdd N hN d (alt m) (tpNeg N hN d (alt (m + 1))) := by
        rw [tpAdd_mul, tpOne_mul]
        congr 1
        dsimp only [alt]
        rw [tpMul_scale_right]
        have hpowEq : tpMul N hN d u (tpPow N hN d u m) = tpPow N hN d u (m + 1) := rfl
        rw [hpowEq, ← tpScale_neg_left]
        congr 1
        rcases Decidable.em (m % 2 = 0) with hpar | hpar
        · have hpar1 : (m + 1) % 2 ≠ 0 := by omega
          simp only [hpar, hpar1, ite_true, ite_false, zlocNeg_neg]
        · have hpar1 : (m + 1) % 2 = 0 := by omega
          simp only [hpar, hpar1, ite_true, ite_false]
      rw [hterm, tpAdd_assoc, ← tpAdd_assoc N hN d (tpNeg N hN d (alt m)) (alt m),
          tpNeg_add, tpZero_add]
  intro i hi
  rw [eqModTop_mul_left N hN d (tpAdd N hN d (tpOne N hN d) u) hlogDeriv i hi]
  rw [← tpMul_assoc, tpMul_comm N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d u),
      tpMul_assoc, htel d, tpMul_add, tpMul_one]
  unfold tpAdd
  have hlast : tpMul N hN d (tpDeriv N hN d u) (tpNeg N hN d (alt d)) i = zlocZero N hN := by
    rw [tpMul_neg]
    dsimp only [alt]
    rw [tpMul_scale_right]
    unfold tpNeg tpScale tpMul
    rw [zlocSum_zero_fn N hN _ (i.val + 1)]
    · rw [zlocMul_zero, zlocNeg_zero]
    · intro j hj
      have hle : j ≤ i.val := by omega
      simp only [hle, dite_true]
      rw [tpPow_nilp_coeff N hN d u hu0 d ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            (by show i.val - j < d; omega),
          zlocMul_zero]
  rw [hlast, zlocAdd_zero]

private theorem tpExp_const (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (x : TruncPoly N hN d) (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpExp N hN d fi x ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN := by
  unfold tpExp
  rw [tpSum_eval]
  rw [zlocSum_single N hN _ (d + 1) 0 (Nat.zero_lt_succ d)]
  · unfold tpScale tpPow tpOne
    simp only [ite_true, zlocMul_one]
    exact invFact_zero N hN d fi
  · intro k hk hne
    unfold tpScale
    rw [tpPow_nilp_coeff N hN d x hx0 k ⟨0, Nat.zero_lt_succ d⟩ (by show 0 < k; omega), zlocMul_zero]

private theorem tpLog_const (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (u : TruncPoly N hN d) (hu0 : u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpLog N hN d fi u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
  unfold tpLog
  rw [tpSum_eval]
  apply zlocSum_zero_fn
  intro k _
  rcases Decidable.em (k = 0) with hk0 | hk0
  · subst hk0; rfl
  · simp only [hk0, ite_false]
    unfold tpScale
    rw [tpPow_nilp_coeff N hN d u hu0 k ⟨0, Nat.zero_lt_succ d⟩ (by show 0 < k; omega), zlocMul_zero]

private theorem tpExp_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d) :
    tpExp N hN d fi (tpZero N hN d) = tpOne N hN d := by
  unfold tpExp
  funext i
  rw [tpSum_eval]
  rw [zlocSum_single N hN _ (d + 1) 0 (Nat.zero_lt_succ d)]
  · rw [invFact_zero, tpPow, tpScale_one]
  · intro k _ hne
    cases k with
    | zero => contradiction
    | succ k =>
      rw [tpPow, tpZero_mul, tpScale_zero_right]; rfl

private theorem tpLog_tpExp (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (x : TruncPoly N hN d) (hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpLog N hN d fi (tpSub N hN d (tpExp N hN d fi x) (tpOne N hN d)) = x := by
  let E := tpExp N hN d fi x
  let u := tpSub N hN d E (tpOne N hN d)
  let L := tpLog N hN d fi u
  have hu0 : u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
    dsimp only [u, E]; unfold tpSub tpAdd tpNeg tpOne
    simp only [ite_true]
    rw [tpExp_const N hN d fi x hx0, zlocAdd_neg]
  have h1u : tpAdd N hN d (tpOne N hN d) u = E := by
    dsimp only [u]; unfold tpSub
    rw [tpAdd_comm N hN d (tpOne N hN d), tpAdd_assoc, tpNeg_add, tpAdd_zero]
  have hu' : tpDeriv N hN d u = tpDeriv N hN d E := by
    dsimp only [u]; unfold tpSub
    rw [tpDeriv_add, tpDeriv_neg, tpDeriv_one]
    have hnz : tpNeg N hN d (tpZero N hN d) = tpZero N hN d := by
      funext i; exact zlocNeg_zero N hN
    rw [hnz, tpAdd_zero]
  have hEL' : EqModTop N hN d (tpMul N hN d E (tpDeriv N hN d L))
      (tpMul N hN d (tpDeriv N hN d x) E) := by
    refine eqModTop_trans N hN d ?_ (tpDeriv_tpExp N hN d fi x hx0)
    have h := tpDeriv_tpLog N hN d fi u hu0
    rw [h1u, hu'] at h
    exact h
  have hnegx0 : tpNeg N hN d x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
    unfold tpNeg; rw [hx0, zlocNeg_zero]
  have hEinv : tpMul N hN d (tpExp N hN d fi (tpNeg N hN d x)) E = tpOne N hN d := by
    dsimp only [E]
    rw [← tpExp_add N hN d fi (tpNeg N hN d x) x hnegx0 hx0, tpNeg_add, tpExp_zero]
  apply tp_eq_of_deriv N hN d fi L x
  · dsimp only [L]; rw [tpLog_const N hN d fi u hu0, hx0]
  · intro i hi
    have hmul := eqModTop_mul_left N hN d (tpExp N hN d fi (tpNeg N hN d x)) hEL' i hi
    rw [← tpMul_assoc, hEinv, tpOne_mul] at hmul
    rw [← tpMul_assoc, tpMul_comm N hN d (tpExp N hN d fi (tpNeg N hN d x)) (tpDeriv N hN d x),
        tpMul_assoc, hEinv, tpMul_one] at hmul
    exact hmul

private theorem tpExp_tpLog (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (u : TruncPoly N hN d) (hu0 : u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpExp N hN d fi (tpLog N hN d fi u) = tpAdd N hN d (tpOne N hN d) u := by
  let L := tpLog N hN d fi u
  let E := tpExp N hN d fi L
  let alt : Nat → TruncPoly N hN d := fun r =>
    let s := if r % 2 = 0 then zlocOne N hN else zlocNeg N hN (zlocOne N hN)
    tpScale N hN d s (tpPow N hN d u r)
  let inv := tpSum N hN d alt (d + 1)
  have hL0 : L ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := tpLog_const N hN d fi u hu0
  have h1u_inv : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) inv = tpOne N hN d := by
    have htel : ∀ m : Nat,
        tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpSum N hN d alt m) =
          tpAdd N hN d (tpOne N hN d) (tpNeg N hN d (alt m)) := by
      intro m
      induction m with
      | zero =>
        simp only [tpSum, tpMul_zero]
        dsimp only [alt]
        simp only [Nat.zero_mod, ite_true, tpPow, tpScale_one, tpAdd_neg]
      | succ m ihm =>
        simp only [tpSum, tpMul_add, ihm]
        have hterm : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (alt m) =
            tpAdd N hN d (alt m) (tpNeg N hN d (alt (m + 1))) := by
          rw [tpAdd_mul, tpOne_mul]
          congr 1
          dsimp only [alt]
          rw [tpMul_scale_right]
          have hpowEq : tpMul N hN d u (tpPow N hN d u m) = tpPow N hN d u (m + 1) := rfl
          rw [hpowEq, ← tpScale_neg_left]
          congr 1
          rcases Decidable.em (m % 2 = 0) with hpar | hpar
          · have hpar1 : (m + 1) % 2 ≠ 0 := by omega
            simp only [hpar, hpar1, ite_true, ite_false, zlocNeg_neg]
          · have hpar1 : (m + 1) % 2 = 0 := by omega
            simp only [hpar, hpar1, ite_true, ite_false]
        rw [hterm, tpAdd_assoc, ← tpAdd_assoc N hN d (tpNeg N hN d (alt m)) (alt m),
            tpNeg_add, tpZero_add]
    dsimp only [inv]
    rw [htel (d + 1)]
    have hvan : alt (d + 1) = tpZero N hN d := by
      dsimp only [alt]
      rw [tpPow_nilp_zero N hN d u hu0 (d + 1) (Nat.lt_succ_self d), tpScale_zero_right]
    have hnz : tpNeg N hN d (tpZero N hN d) = tpZero N hN d := by
      funext i; exact zlocNeg_zero N hN
    rw [hvan, hnz, tpAdd_zero]
  let G := tpMul N hN d E inv
  have hinvDeriv : EqModTop N hN d
      (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv))
      (tpNeg N hN d (tpMul N hN d (tpDeriv N hN d u) inv)) := by
    intro i hi
    have hprod := tpDeriv_mul N hN d (tpAdd N hN d (tpOne N hN d) u) inv i hi
    rw [h1u_inv, tpDeriv_one] at hprod
    have h1u' : tpDeriv N hN d (tpAdd N hN d (tpOne N hN d) u) = tpDeriv N hN d u := by
      rw [tpDeriv_add, tpDeriv_one, tpZero_add]
    rw [h1u'] at hprod
    have hsum : zlocAdd N hN (tpMul N hN d (tpDeriv N hN d u) inv i)
        (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv) i) =
        zlocZero N hN := hprod.symm
    calc tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv) i
        = zlocAdd N hN (zlocZero N hN)
            (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv) i) :=
          (zlocZero_add N hN _).symm
      _ = zlocAdd N hN
            (zlocAdd N hN (zlocNeg N hN (tpMul N hN d (tpDeriv N hN d u) inv i))
              (tpMul N hN d (tpDeriv N hN d u) inv i))
            (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv) i) := by
          rw [zlocNeg_add]
      _ = zlocAdd N hN (zlocNeg N hN (tpMul N hN d (tpDeriv N hN d u) inv i))
            (zlocAdd N hN (tpMul N hN d (tpDeriv N hN d u) inv i)
              (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv) i)) :=
          zlocAdd_assoc N hN _ _ _
      _ = zlocNeg N hN (tpMul N hN d (tpDeriv N hN d u) inv i) := by
          rw [hsum, zlocAdd_zero]
  have hG'1u : EqModTop N hN d
      (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d G))
      (tpZero N hN d) := by
    intro i hi
    have hGprod := eqModTop_mul_left N hN d (tpAdd N hN d (tpOne N hN d) u)
      (tpDeriv_mul N hN d E inv) i hi
    rw [hGprod, tpMul_add]
    have hT1 : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u)
        (tpMul N hN d (tpDeriv N hN d E) inv) i =
        tpMul N hN d (tpDeriv N hN d u) (tpMul N hN d E inv) i := by
      have ha := eqModTop_mul_left N hN d (tpAdd N hN d (tpOne N hN d) u)
        (eqModTop_mul_right N hN d inv (tpDeriv_tpExp N hN d fi L hL0)) i hi
      rw [ha]
      have hre : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u)
          (tpMul N hN d (tpMul N hN d (tpDeriv N hN d L) E) inv) =
        tpMul N hN d (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d L))
          (tpMul N hN d E inv) := by
        simp only [tpMul_assoc]
      rw [hre]
      exact eqModTop_mul_right N hN d (tpMul N hN d E inv) (tpDeriv_tpLog N hN d fi u hu0) i hi
    have hT2 : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u)
        (tpMul N hN d E (tpDeriv N hN d inv)) i =
        tpNeg N hN d (tpMul N hN d (tpDeriv N hN d u) (tpMul N hN d E inv)) i := by
      have hre : tpMul N hN d (tpAdd N hN d (tpOne N hN d) u)
          (tpMul N hN d E (tpDeriv N hN d inv)) =
        tpMul N hN d E (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpDeriv N hN d inv)) := by
        rw [← tpMul_assoc, tpMul_comm N hN d (tpAdd N hN d (tpOne N hN d) u) E, tpMul_assoc]
      rw [hre]
      rw [eqModTop_mul_left N hN d E hinvDeriv i hi, tpMul_neg]
      congr 1
      rw [← tpMul_assoc, tpMul_comm N hN d E (tpDeriv N hN d u), tpMul_assoc]
    change zlocAdd N hN
      (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpMul N hN d (tpDeriv N hN d E) inv) i)
      (tpMul N hN d (tpAdd N hN d (tpOne N hN d) u) (tpMul N hN d E (tpDeriv N hN d inv)) i) =
      zlocZero N hN
    rw [hT1, hT2]
    exact zlocAdd_neg N hN _
  have hG' : EqModTop N hN d (tpDeriv N hN d G) (tpDeriv N hN d (tpOne N hN d)) := by
    intro i hi
    rw [tpDeriv_one]
    have h := eqModTop_mul_left N hN d inv hG'1u i hi
    rw [tpMul_zero] at h
    rw [← tpMul_assoc, tpMul_comm N hN d inv (tpAdd N hN d (tpOne N hN d) u),
        h1u_inv, tpOne_mul] at h
    exact h
  have hG0 : G ⟨0, Nat.zero_lt_succ d⟩ = tpOne N hN d ⟨0, Nat.zero_lt_succ d⟩ := by
    have hinv0 : inv ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN := by
      dsimp only [inv]
      rw [tpSum_eval, zlocSum_single N hN _ (d + 1) 0 (Nat.zero_lt_succ d)]
      · dsimp only [alt]; simp only [Nat.zero_mod, ite_true, tpPow, tpScale_one, tpOne]
      · intro r _ hne
        dsimp only [alt]
        unfold tpScale
        rw [tpPow_nilp_coeff N hN d u hu0 r ⟨0, Nat.zero_lt_succ d⟩ (by show 0 < r; omega), zlocMul_zero]
    dsimp only [G]; unfold tpMul tpOne
    simp only [zlocSum, Nat.le_refl, dite_true, Nat.sub_self, zlocZero_add, ite_true]
    dsimp only [E]; rw [tpExp_const N hN d fi L hL0, hinv0, zlocMul_one]
  have hGone : G = tpOne N hN d := tp_eq_of_deriv N hN d fi G (tpOne N hN d) hG0 hG'
  calc E = tpMul N hN d E (tpOne N hN d) := (tpMul_one N hN d E).symm
    _ = tpMul N hN d E (tpMul N hN d inv (tpAdd N hN d (tpOne N hN d) u)) := by
        rw [tpMul_comm N hN d inv, h1u_inv]
    _ = tpMul N hN d G (tpAdd N hN d (tpOne N hN d) u) := (tpMul_assoc N hN d E inv _).symm
    _ = tpAdd N hN d (tpOne N hN d) u := by rw [hGone, tpOne_mul]

private theorem part2_proof : Part2TruncExpLogIso := by
  intro N d hN fi
  exact ⟨tpExp_add N hN d fi, tpLog_tpExp N hN d fi, tpExp_tpLog N hN d fi⟩

/-! ### Section 6: Composition Homomorphism and Part 3 (`Part3ProjSpaceChernIso`) -/

private theorem tpComp_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f₁ f₂ g : TruncPoly N hN d) :
    tpComp N hN d (tpAdd N hN d f₁ f₂) g =
      tpAdd N hN d (tpComp N hN d f₁ g) (tpComp N hN d f₂ g) := by
  unfold tpComp
  rw [← tpSum_add]
  apply tpSum_congr
  intro k hk
  simp only [hk, dite_true, tpAdd, tpScale_add_left]

private theorem tpComp_scale (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN)
    (f g : TruncPoly N hN d) :
    tpComp N hN d (tpScale N hN d c f) g = tpScale N hN d c (tpComp N hN d f g) := by
  unfold tpComp
  rw [tpSum_scale]
  apply tpSum_congr
  intro k hk
  simp only [hk, dite_true, tpScale, tpScale_scale]

private theorem tpComp_neg (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpComp N hN d (tpNeg N hN d f) g = tpNeg N hN d (tpComp N hN d f g) := by
  have h1 : tpNeg N hN d f = tpScale N hN d (zlocNeg N hN (zlocOne N hN)) f := by
    funext i; unfold tpScale tpNeg; rw [zlocNeg_mul, zlocOne_mul]
  have h2 : tpNeg N hN d (tpComp N hN d f g) =
      tpScale N hN d (zlocNeg N hN (zlocOne N hN)) (tpComp N hN d f g) := by
    funext i; unfold tpScale tpNeg; rw [zlocNeg_mul, zlocOne_mul]
  rw [h1, h2, tpComp_scale]

private theorem tpComp_one (N : Nat) (hN : 1 ≤ N) (d : Nat) (g : TruncPoly N hN d) :
    tpComp N hN d (tpOne N hN d) g = tpOne N hN d := by
  unfold tpComp
  funext i
  rw [tpSum_eval, zlocSum_single N hN _ (d + 1) 0 (Nat.zero_lt_succ d)]
  · simp only [Nat.zero_lt_succ, dite_true, tpOne, ite_true, tpPow, tpScale_one]
  · intro k hk hne
    simp only [hk, dite_true, tpOne, hne, ite_false, tpScale_zero_left]; rfl

private theorem tpComp_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (g : TruncPoly N hN d) :
    tpComp N hN d (tpZero N hN d) g = tpZero N hN d := by
  unfold tpComp
  apply tpSum_zero_fn
  intro k hk
  simp only [hk, dite_true, tpZero, tpScale_zero_left]

private theorem tpComp_var (N : Nat) (hN : 1 ≤ N) (d : Nat) (g : TruncPoly N hN d)
    (hg0 : g ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpComp N hN d (tpVar N hN d) g = g := by
  cases d with
  | zero =>
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    rw [hg0]
    unfold tpComp
    rw [tpSum_eval]
    simp only [zlocSum, Nat.zero_lt_succ, dite_true, tpScale, tpVar]
    change zlocAdd N hN (zlocZero N hN) (zlocMul N hN (zlocZero N hN) (tpPow N hN 0 g 0 ⟨0, Nat.zero_lt_succ 0⟩)) =
      zlocZero N hN
    rw [zlocZero_mul, zlocAdd_zero]
  | succ d =>
    unfold tpComp
    funext i
    rw [tpSum_eval, zlocSum_single N hN _ (d + 2) 1 (by omega)]
    · simp only [show 1 < d + 2 by omega, dite_true, tpVar, ite_true,
                 tpPow, tpMul_one, tpScale_one]
    · intro k hk hne
      simp only [hk, dite_true, tpVar, hne, ite_false, tpScale_zero_left]; rfl

private theorem tpComp_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f₁ f₂ g : TruncPoly N hN d)
    (hg0 : g ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpComp N hN d (tpMul N hN d f₁ f₂) g =
      tpMul N hN d (tpComp N hN d f₁ g) (tpComp N hN d f₂ g) := by
  unfold tpComp
  rw [tpSum_mul_right]
  have hR : tpSum N hN d (fun a =>
      tpMul N hN d (if ha : a < d + 1 then tpScale N hN d (f₁ ⟨a, ha⟩) (tpPow N hN d g a) else tpZero N hN d)
        (tpSum N hN d (fun b => if hb : b < d + 1 then tpScale N hN d (f₂ ⟨b, hb⟩) (tpPow N hN d g b) else tpZero N hN d) (d + 1))) (d + 1) =
    tpSum N hN d (fun a => tpSum N hN d (fun b =>
      if hcond : a < d + 1 ∧ b < d + 1 then
        tpScale N hN d (zlocMul N hN (f₁ ⟨a, hcond.1⟩) (f₂ ⟨b, hcond.2⟩))
          (tpPow N hN d g (a + b))
      else tpZero N hN d) (d + 1)) (d + 1) := by
    apply tpSum_congr
    intro a ha
    simp only [ha, dite_true, tpSum_mul_left]
    apply tpSum_congr
    intro b hb
    simp only [hb, and_self, dite_true, tpMul_scale_left, tpMul_scale_right,
               tpScale_scale, tpPow_add]
    rw [zlocMul_comm N hN (f₂ ⟨b, hb⟩) (f₁ ⟨a, ha⟩)]
  rw [hR]
  rw [← tpSum_tri_eq_square N hN d
        (fun a b =>
          if hcond : a < d + 1 ∧ b < d + 1 then
            tpScale N hN d (zlocMul N hN (f₁ ⟨a, hcond.1⟩) (f₂ ⟨b, hcond.2⟩))
              (tpPow N hN d g (a + b))
          else tpZero N hN d)]
  · apply tpSum_congr
    intro n hn
    simp only [hn, dite_true]
    have hcoeff : ∀ (c : Nat → ZLoc N hN) (m : Nat) (p : TruncPoly N hN d),
        tpScale N hN d (zlocSum N hN c m) p =
          tpSum N hN d (fun a => tpScale N hN d (c a) p) m := by
      intro c m p
      induction m with
      | zero => exact tpScale_zero_left N hN d p
      | succ m ihm =>
        simp only [zlocSum, tpSum, tpScale_add_left, ihm]
    unfold tpMul
    rw [hcoeff]
    apply tpSum_congr
    intro a ha
    have hale : a ≤ n := Nat.lt_succ_iff.mp ha
    have ha1 : a < d + 1 := by omega
    have hb1 : n - a < d + 1 := by omega
    have hsum : a + (n - a) = n := by omega
    simp only [hale, ha1, hb1, and_self, dite_true, hsum]
  · intro a b hab
    split
    · rw [tpPow_nilp_zero N hN d g hg0 (a + b) hab, tpScale_zero_right]
    · rfl

private theorem tpComp_pow (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d)
    (hg0 : g ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) (k : Nat) :
    tpComp N hN d (tpPow N hN d f k) g = tpPow N hN d (tpComp N hN d f g) k := by
  induction k with
  | zero => exact tpComp_one N hN d g
  | succ k ih =>
    simp only [tpPow, tpComp_mul N hN d _ _ g hg0, ih]

private theorem tpComp_sum (N : Nat) (hN : 1 ≤ N) (d : Nat) (F : Nat → TruncPoly N hN d)
    (g : TruncPoly N hN d) (n : Nat) :
    tpComp N hN d (tpSum N hN d F n) g = tpSum N hN d (fun k => tpComp N hN d (F k) g) n := by
  induction n with
  | zero => exact tpComp_zero N hN d g
  | succ n ih =>
    simp only [tpSum, tpComp_add, ih]

private theorem tpComp_right_var (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpComp N hN d f (tpVar N hN d) = f := by
  have hvarPow : ∀ (k : Nat) (i : Fin (d + 1)),
      tpPow N hN d (tpVar N hN d) k i =
        if i.val = k then zlocOne N hN else zlocZero N hN := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        simp only [tpPow, tpMul, zlocSum, Nat.le_refl, dite_true, tpVar]
        change zlocAdd N hN (zlocZero N hN)
          (zlocMul N hN (zlocZero N hN) (tpPow N hN d (tpVar N hN d) k ⟨0, hiv⟩)) =
          zlocZero N hN
        rw [zlocZero_mul, zlocAdd_zero]
      | succ m =>
        simp only [tpPow, tpMul]
        rw [zlocSum_single N hN _ (m + 1 + 1) 1 (by omega)]
        · have hle : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
          simp only [hle, dite_true, tpVar, ite_true, zlocOne_mul]
          rw [ih ⟨m + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiv⟩]
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rcases Decidable.em (m = k) with heq | heq
          · subst heq
            simp only [hsub, ite_true]
          · have hne : m + 1 ≠ k + 1 := by omega
            simp only [hsub, heq, hne, ite_false]
        · intro j hj hne
          have hle : j ≤ m + 1 := by omega
          simp only [hle, dite_true, tpVar, hne, ite_false, zlocZero_mul]
  funext i
  unfold tpComp
  rw [tpSum_eval, zlocSum_single N hN _ (d + 1) i.val i.isLt]
  · simp only [i.isLt, dite_true]
    unfold tpScale
    rw [hvarPow i.val i]
    simp only [ite_true, zlocMul_one]
  · intro k hk hne
    simp only [hk, dite_true]
    unfold tpScale
    rw [hvarPow k i]
    have hne' : i.val ≠ k := fun h => hne h.symm
    simp only [hne', ite_false, zlocMul_zero]

private theorem tpComp_assoc (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d)
    (hh0 : h ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpComp N hN d (tpComp N hN d f g) h = tpComp N hN d f (tpComp N hN d g h) := by
  change tpComp N hN d
    (tpSum N hN d (fun k => if hk : k < d + 1 then tpScale N hN d (f ⟨k, hk⟩) (tpPow N hN d g k) else tpZero N hN d) (d + 1)) h =
    tpSum N hN d (fun k => if hk : k < d + 1 then tpScale N hN d (f ⟨k, hk⟩) (tpPow N hN d (tpComp N hN d g h) k) else tpZero N hN d) (d + 1)
  rw [tpComp_sum]
  apply tpSum_congr
  intro k hk
  simp only [hk, dite_true, tpComp_scale, tpComp_pow N hN d g h hh0]

private theorem tpComp_tpExp (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (f g : TruncPoly N hN d) (hg0 : g ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpComp N hN d (tpExp N hN d fi f) g = tpExp N hN d fi (tpComp N hN d f g) := by
  unfold tpExp
  rw [tpComp_sum]
  apply tpSum_congr
  intro k _
  rw [tpComp_scale, tpComp_pow N hN d f g hg0]

private theorem tpComp_tpLog (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (f g : TruncPoly N hN d) (hg0 : g ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpComp N hN d (tpLog N hN d fi f) g = tpLog N hN d fi (tpComp N hN d f g) := by
  unfold tpLog
  rw [tpComp_sum]
  apply tpSum_congr
  intro k _
  rcases Decidable.em (k = 0) with hk0 | hk0
  · subst hk0; simp only [ite_true, tpComp_zero]
  · simp only [hk0, ite_false, tpComp_scale, tpComp_pow N hN d f g hg0]

private theorem part3_proof : Part3ProjSpaceChernIso := by
  constructor
  · intro N d hN fi
    let g₁ := tpSub N hN d (tpOne N hN d) (tpExp N hN d fi (tpNeg N hN d (tpVar N hN d)))
    let g₂ := tpNeg N hN d (tpLog N hN d fi (tpNeg N hN d (tpVar N hN d)))
    have hvar0 : tpVar N hN d ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := rfl
    have hnegVar0 : tpNeg N hN d (tpVar N hN d) ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
      unfold tpNeg; rw [hvar0, zlocNeg_zero]
    have hg1_0 : g₁ ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
      change zlocAdd N hN (zlocOne N hN)
        (zlocNeg N hN (tpExp N hN d fi (tpNeg N hN d (tpVar N hN d)) ⟨0, Nat.zero_lt_succ d⟩)) =
        zlocZero N hN
      rw [tpExp_const N hN d fi _ hnegVar0, zlocAdd_neg]
    have hg2_0 : g₂ ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
      change zlocNeg N hN (tpLog N hN d fi (tpNeg N hN d (tpVar N hN d)) ⟨0, Nat.zero_lt_succ d⟩) =
        zlocZero N hN
      rw [tpLog_const N hN d fi _ hnegVar0, zlocNeg_zero]
    have hcomp12 : tpComp N hN d g₁ g₂ = tpVar N hN d := by
      dsimp only [g₁]
      unfold tpSub
      rw [tpComp_add, tpComp_one, tpComp_neg, tpComp_tpExp N hN d fi _ g₂ hg2_0,
          tpComp_neg, tpComp_var N hN d g₂ hg2_0]
      dsimp only [g₂]
      rw [tpNeg_neg, tpExp_tpLog N hN d fi _ hnegVar0]
      rw [tpNeg_add_distrib, tpNeg_neg, ← tpAdd_assoc, tpAdd_neg, tpZero_add]
    have hcomp21 : tpComp N hN d g₂ g₁ = tpVar N hN d := by
      dsimp only [g₂]
      rw [tpComp_neg, tpComp_tpLog N hN d fi _ g₁ hg1_0,
          tpComp_neg, tpComp_var N hN d g₁ hg1_0]
      have hnegg1 : tpNeg N hN d g₁ =
          tpSub N hN d (tpExp N hN d fi (tpNeg N hN d (tpVar N hN d))) (tpOne N hN d) := by
        dsimp only [g₁]; unfold tpSub
        rw [tpNeg_add_distrib, tpNeg_neg, tpAdd_comm]
      rw [hnegg1, tpLog_tpExp N hN d fi _ hnegVar0, tpNeg_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g; exact tpComp_add N hN d f g g₁
    · intro f g; exact tpComp_mul N hN d f g g₁ hg1_0
    · intro f
      unfold chProjSpaceInv chProjSpace
      change tpComp N hN d (tpComp N hN d f g₁) g₂ = f
      rw [tpComp_assoc N hN d f g₁ g₂ hg2_0, hcomp12, tpComp_right_var]
    · intro g
      unfold chProjSpace chProjSpaceInv
      change tpComp N hN d (tpComp N hN d g g₂) g₁ = g
      rw [tpComp_assoc N hN d g g₂ g₁ hg1_0, hcomp21, tpComp_right_var]
  · intro N d p hN hp _ hpN u hu
    have h1 : ∃ k : Nat, p ∣ N ^ k :=
      (zloc_unit_iff_dvd_pow N p hN (by have := hp.1; omega)).mp ⟨u, hu⟩
    rcases h1 with ⟨k, hk⟩
    exact hpN (natPrime_dvd_pow hp hk)

/-! ### Section 7: Classifying Stack $B(\mathbb{Z}/m\mathbb{Z})$ Obstruction (Part 4) -/

private theorem cycSum_zero_from (f : Nat → Int) (k n : Nat) (hkn : k ≤ n)
    (h0 : ∀ j, k ≤ j → j < n → f j = 0) :
    cycSum f n = cycSum f k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    rcases Decidable.em (k ≤ n) with hle | hle
    · simp only [cycSum]
      rw [ih hle (fun j hjk hjn => h0 j hjk (Nat.lt_succ_of_lt hjn)),
          h0 n hle (Nat.lt_succ_self n), Int.add_zero]
    · have hkn' : k = n + 1 := by omega
      subst hkn'; rfl

private theorem part4_proof : Part4ClassifyingStackObstruction := by
  intro m hm
  have hm1 : 1 ≤ m := Nat.le_trans (by decide) hm
  have hx_ne : cycXMinusOne m ≠ cycZero m := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    unfold cycXMinusOne cycZero at h0
    simp only [ite_true] at h0
    omega
  have hn_ne : cycNorm m ≠ cycZero m := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    unfold cycNorm cycZero at h0
    omega
  have hmul : cycMul m hm1 (cycXMinusOne m) (cycNorm m) = cycZero m := by
    funext i
    unfold cycMul cycZero
    rw [cycSum_zero_from _ 2 m hm]
    · simp only [cycSum, cycXMinusOne, cycNorm]
      have h0lt : 0 < m := by omega
      have h1lt : 1 < m := by omega
      simp only [h0lt, h1lt, dite_true, ite_true, Int.mul_one]
      omega
    · intro j hj2 hjm
      simp only [hjm, dite_true, cycXMinusOne, cycNorm]
      have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      simp only [hj0, hj1, ite_false, Int.zero_mul]
  refine ⟨hx_ne, hn_ne, hmul, ?_⟩
  intro D zeroD mulD hdom φ hφ0 hφmul hinj
  have hprod : mulD (φ (cycXMinusOne m)) (φ (cycNorm m)) = zeroD := by
    rw [← hφmul, hmul, hφ0]
  rcases hdom _ _ hprod with hx0 | hn0
  · exact hx_ne (hinj _ _ (hx0.trans hφ0.symm))
  · exact hn_ne (hinj _ _ (hn0.trans hφ0.symm))

end OMA.P_mo_352043

theorem OMA.solution : type_of% @OMA.S_mo_352043.main :=
  ⟨OMA.P_mo_352043.part1_proof,
   OMA.P_mo_352043.part2_proof,
   OMA.P_mo_352043.part3_proof,
   OMA.P_mo_352043.part4_proof⟩
