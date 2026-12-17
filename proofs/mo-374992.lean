import OMAStatements.S_mo_374992

open OMA.S_mo_374992

namespace OMA.P_mo_374992

-- ============================================================================
-- 1. Elementary Number Theory: Euclid's Lemma and Fermat's Little Theorem
-- ============================================================================

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private theorem natSum_add (f g : Nat → Nat) :
    ∀ n : Nat, natSum n (fun k => f k + g k) = natSum n f + natSum n g
  | 0 => rfl
  | n + 1 => by
      simp only [natSum, natSum_add f g n]
      omega

private theorem natSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n : Nat, natSum n (fun k => c * f k) = c * natSum n f
  | 0 => by simp [natSum]
  | n + 1 => by
      simp only [natSum, natSum_mul_left c f n, Nat.mul_add]

private theorem natSum_succ_front (f : Nat → Nat) :
    ∀ n : Nat, natSum (n + 1) f = f 0 + natSum n (fun k => f (k + 1))
  | 0 => by simp [natSum]
  | n + 1 => by
      change natSum (n + 1) f + f (n + 1) = f 0 + (natSum n (fun k => f (k + 1)) + f (n + 1))
      rw [natSum_succ_front f n, Nat.add_assoc]

private theorem natSum_dvd (p : Nat) (f : Nat → Nat) :
    ∀ n : Nat, (∀ k, k < n → p ∣ f k) → p ∣ natSum n f
  | 0, _ => ⟨0, by simp [natSum]⟩
  | n + 1, h => by
      simp only [natSum]
      exact Nat.dvd_add (natSum_dvd p f n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [binom]
      rw [binom_eq_zero_of_lt n k (Nat.lt_of_succ_lt_succ h),
          binom_eq_zero_of_lt n (k + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

private theorem binom_fact : ∀ n k : Nat, k ≤ n →
    fact k * fact (n - k) * binom n k = fact n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => by simp [fact, binom]
  | n + 1, k + 1, hk => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · simp only [Nat.sub_self, binom_self, fact, Nat.mul_one]
      · have ih1 := binom_fact n k (Nat.le_of_lt hlt)
        have ih2 := binom_fact n (k + 1) hlt
        have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have hsum : (k + 1) + (n - (k + 1) + 1) = n + 1 := by omega
        rw [hsub1, binom, Nat.mul_add]
        have t1 : fact (k + 1) * fact (n - k) * binom n k = (k + 1) * fact n := by
          calc
            fact (k + 1) * fact (n - k) * binom n k
                = (k + 1) * (fact k * fact (n - k) * binom n k) := by
                  simp only [fact, Nat.mul_assoc]
            _ = (k + 1) * fact n := by rw [ih1]
        have t2 : fact (k + 1) * fact (n - k) * binom n (k + 1) =
            (n - (k + 1) + 1) * fact n := by
          calc
            fact (k + 1) * fact (n - k) * binom n (k + 1)
                = fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1))) * binom n (k + 1) := by
                  rw [hsub2]; rfl
            _ = (n - (k + 1) + 1) * (fact (k + 1) * fact (n - (k + 1)) * binom n (k + 1)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - (k + 1) + 1) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul, hsum]
        rfl

private theorem prime_dvd_right_of_lt (p b : Nat) (hp : IsPrime p) :
    ∀ a : Nat, 0 < a → a < p → p ∣ a * b → p ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha_pos ha_lt hdvd
    rcases Nat.eq_or_lt_of_le ha_pos with rfl | ha_gt1
    · simpa using hdvd
    · have hndvd : ¬ a ∣ p := by
        intro h
        rcases hp.2 a h with h1 | h2 <;> omega
      have hr_pos : 0 < p % a := by
        have h0 : p % a ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hr_lt_a : p % a < a := Nat.mod_lt p ha_pos
      have hr_lt_p : p % a < p := Nat.lt_trans hr_lt_a ha_lt
      have hr_dvd : p ∣ (p % a) * b := by
        rcases hdvd with ⟨k, hk⟩
        have hdiv : a * (p / a) + p % a = p := Nat.div_add_mod p a
        have hmul : (p % a) * b + (p / a) * (a * b) = p * b := by
          calc
            (p % a) * b + (p / a) * (a * b)
                = (a * (p / a) + p % a) * b := by
                  rw [Nat.add_mul, Nat.mul_comm a (p / a), Nat.mul_assoc, Nat.add_comm]
            _ = p * b := by rw [hdiv]
        rw [hk] at hmul
        have hcomm : (p / a) * (p * k) = p * ((p / a) * k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (p / a) p, Nat.mul_assoc]
        rw [hcomm] at hmul
        refine ⟨b - (p / a) * k, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ih (p % a) hr_lt_a hr_pos hr_lt_p hr_dvd

private theorem prime_dvd_mul (p a b : Nat) (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases Nat.eq_zero_or_pos (a % p) with h0 | hpos
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
  · right
    have hr_lt : a % p < p := Nat.mod_lt a (by have := hp.1; omega)
    have hr_dvd : p ∣ (a % p) * b := by
      rcases hdvd with ⟨k, hk⟩
      have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
      have hmul : p * ((a / p) * b) + (a % p) * b = p * k := by
        calc
          p * ((a / p) * b) + (a % p) * b
              = (p * (a / p) + a % p) * b := by rw [Nat.add_mul, Nat.mul_assoc]
          _ = a * b := by rw [hdiv]
          _ = p * k := hk
      refine ⟨k - (a / p) * b, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    exact prime_dvd_right_of_lt p b hp (a % p) hpos hr_lt hr_dvd

private theorem prime_not_dvd_fact (p : Nat) (hp : IsPrime p) :
    ∀ m : Nat, m < p → ¬ (p ∣ fact m)
  | 0, _, h => by
      have hp2 := hp.1
      have hle := Nat.le_of_dvd (by decide) h
      dsimp [fact] at hle
      omega
  | m + 1, hm, h => by
      rcases prime_dvd_mul p (m + 1) (fact m) hp h with h1 | h2
      · have hle := Nat.le_of_dvd (Nat.succ_pos m) h1
        omega
      · exact prime_not_dvd_fact p hp m (Nat.lt_of_succ_lt hm) h2

private theorem prime_dvd_binom (p k : Nat) (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have hbf := binom_fact p k (Nat.le_of_lt hkp)
  have hp_fact : p ∣ fact p := by
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    refine ⟨fact (p - 1), ?_⟩
    calc
      fact p = fact ((p - 1) + 1) := by rw [← hp1]
      _ = ((p - 1) + 1) * fact (p - 1) := rfl
      _ = p * fact (p - 1) := by rw [← hp1]
  rw [← hbf] at hp_fact
  rcases prime_dvd_mul p (fact k * fact (p - k)) (binom p k) hp hp_fact with h1 | h2
  · rcases prime_dvd_mul p (fact k) (fact (p - k)) hp h1 with ha | hb
    · exact absurd ha (prime_not_dvd_fact p hp k hkp)
    · exact absurd hb (prime_not_dvd_fact p hp (p - k) (by omega))
  · exact h2

private theorem add_one_pow (a : Nat) :
    ∀ n : Nat, (a + 1) ^ n = natSum (n + 1) (fun k => binom n k * a ^ k)
  | 0 => by simp [natSum, binom]
  | n + 1 => by
      rw [Nat.pow_succ, add_one_pow a n, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ a]
      rw [← natSum_mul_left a]
      have h1 : natSum (n + 1) (fun k => a * (binom n k * a ^ k)) =
          natSum n (fun k => binom n k * a ^ (k + 1)) + binom n n * a ^ (n + 1) := by
        simp only [natSum]
        have heq : ∀ m, natSum m (fun k => a * (binom n k * a ^ k)) =
            natSum m (fun k => binom n k * a ^ (k + 1)) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              simp only [natSum, ih, Nat.pow_succ]
              have hterm : a * (binom n m * a ^ m) = binom n m * (a ^ m * a) := by
                simp only [Nat.mul_assoc, Nat.mul_comm]
              rw [hterm]
        rw [heq n, Nat.pow_succ]
        have hlast : a * (binom n n * a ^ n) = binom n n * (a ^ n * a) := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
        rw [hlast]
      rw [h1, natSum_succ_front (fun k => binom n k * a ^ k) n]
      have hfront : binom n 0 * a ^ 0 = binom (n + 1) 0 * a ^ 0 := by simp [binom]
      have hback : binom n n * a ^ (n + 1) = binom (n + 1) (n + 1) * a ^ (n + 1) := by
        simp [binom_self]
      have hmid : natSum n (fun k => binom n k * a ^ (k + 1)) +
          natSum n (fun k => binom n (k + 1) * a ^ (k + 1)) =
          natSum n (fun k => binom (n + 1) (k + 1) * a ^ (k + 1)) := by
        rw [← natSum_add]
        have heq : ∀ m, natSum m (fun k => binom n k * a ^ (k + 1) + binom n (k + 1) * a ^ (k + 1)) =
            natSum m (fun k => binom (n + 1) (k + 1) * a ^ (k + 1)) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              simp only [natSum, ih, binom, Nat.add_mul]
        exact heq n
      rw [natSum_succ_front (fun k => binom (n + 1) k * a ^ k) (n + 1)]
      simp only [natSum]
      rw [← hfront, ← hback, ← hmid]
      omega

private theorem fermat_pow_p (p : Nat) (hp : IsPrime p) :
    ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
      have hp2 := hp.1
      rw [Nat.zero_pow (by omega)]
  | a + 1 => by
      rw [add_one_pow a p]
      have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
      have hsplit : natSum (p + 1) (fun k => binom p k * a ^ k) =
          1 + natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) + a ^ p := by
        rw [natSum_succ_front]
        have hstep : natSum p (fun k => binom p (k + 1) * a ^ (k + 1)) =
            natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) + binom p p * a ^ p := by
          calc
            natSum p (fun k => binom p (k + 1) * a ^ (k + 1))
                = natSum ((p - 1) + 1) (fun k => binom p (k + 1) * a ^ (k + 1)) := by rw [← hp1]
            _ = natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) +
                  binom p ((p - 1) + 1) * a ^ ((p - 1) + 1) := rfl
            _ = natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) + binom p p * a ^ p := by
                  rw [← hp1]
        rw [hstep, binom_self, Nat.one_mul]
        simp only [binom, Nat.pow_zero, Nat.mul_one, Nat.add_assoc]
      rw [hsplit]
      have hdvd : p ∣ natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) := by
        apply natSum_dvd
        intro k hk
        exact Nat.dvd_mul_right_of_dvd (prime_dvd_binom p (k + 1) hp (Nat.succ_pos k) (by omega)) _
      rcases hdvd with ⟨q, hq⟩
      rw [hq]
      have hmod1 : (1 + p * q + a ^ p) % p = (1 + a ^ p) % p := by
        have : 1 + p * q + a ^ p = (1 + a ^ p) + p * q := by omega
        rw [this, Nat.add_mul_mod_self_left]
      rw [hmod1, Nat.add_mod, fermat_pow_p p hp a, ← Nat.add_mod, Nat.add_comm]

private theorem fermat_little (p a : Nat) (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have hfp := fermat_pow_p p hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    calc
      a ^ p = a ^ ((p - 1) + 1) := by rw [← hp1]
      _ = a ^ (p - 1) * a := Nat.pow_succ a (p - 1)
      _ = a * a ^ (p - 1) := Nat.mul_comm _ _
  rw [hpow, Nat.mod_eq_of_lt hap] at hfp
  have hpos : 1 ≤ a ^ (p - 1) := Nat.pow_pos (by omega)
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hmul : a * (a ^ (p - 1) - 1) = a * a ^ (p - 1) - a := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hmul]
    have hdiv := Nat.div_add_mod (a * a ^ (p - 1)) p
    rw [hfp] at hdiv
    have hsub : a * a ^ (p - 1) - a = p * (a * a ^ (p - 1) / p) := by omega
    rw [hsub]
    exact ⟨a * a ^ (p - 1) / p, rfl⟩
  rcases prime_dvd_mul p a (a ^ (p - 1) - 1) hp hdvd with ha | hb
  · have hle := Nat.le_of_dvd (by omega) ha
    omega
  · rcases hb with ⟨q, hq⟩
    have heq : a ^ (p - 1) = p * q + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]

-- ============================================================================
-- 2. Finite-Field & Vector-Space Arithmetic Helpers
-- ============================================================================

private theorem fpPow_val (p : Nat) (hp : p ≥ 2) (a : Nat) :
    ∀ k : Nat, (fpPow p hp a k).val = a ^ k % p
  | 0 => rfl
  | k + 1 => by
      simp only [fpPow, fpPow_val p hp a k, Nat.pow_succ, Nat.mul_comm (a ^ k) a, Nat.mul_mod,
        Nat.mod_mod]

private theorem fpAdd_zero_left (p : Nat) (hp : p ≥ 2) (x : Fin p) :
    fpAdd p hp ⟨0, by omega⟩ x = x := by
  apply Fin.ext
  simp [fpAdd, Nat.mod_eq_of_lt x.isLt]

private theorem fpAdd_comm (p : Nat) (hp : p ≥ 2) (x y : Fin p) :
    fpAdd p hp x y = fpAdd p hp y x := by
  apply Fin.ext
  simp [fpAdd, Nat.add_comm]

private theorem fpAdd_assoc (p : Nat) (hp : p ≥ 2) (x y z : Fin p) :
    fpAdd p hp (fpAdd p hp x y) z = fpAdd p hp x (fpAdd p hp y z) := by
  apply Fin.ext
  simp only [fpAdd]
  calc
    ((x.val + y.val) % p + z.val) % p
        = ((x.val + y.val) % p % p + z.val % p) % p := Nat.add_mod _ _ _
    _ = ((x.val + y.val) % p + z.val % p) % p := by rw [Nat.mod_mod]
    _ = (x.val + y.val + z.val) % p := (Nat.add_mod (x.val + y.val) z.val p).symm
    _ = (x.val + (y.val + z.val)) % p := by rw [Nat.add_assoc]
    _ = (x.val % p + (y.val + z.val) % p) % p := Nat.add_mod _ _ _
    _ = (x.val % p + (y.val + z.val) % p % p) % p := by rw [Nat.mod_mod]
    _ = (x.val + (y.val + z.val) % p) % p := (Nat.add_mod x.val ((y.val + z.val) % p) p).symm

private theorem fpMul_one_left (p : Nat) (hp : p ≥ 2) (x : Fin p) :
    fpMul p hp ⟨1 % p, Nat.mod_lt _ (by omega)⟩ x = x := by
  apply Fin.ext
  simp [fpMul, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt x.isLt]

private theorem fpMul_zero_right (p : Nat) (hp : p ≥ 2) (x : Fin p) :
    fpMul p hp x ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [fpMul]

private theorem fpMul_assoc (p : Nat) (hp : p ≥ 2) (x y z : Fin p) :
    fpMul p hp (fpMul p hp x y) z = fpMul p hp x (fpMul p hp y z) := by
  apply Fin.ext
  simp only [fpMul]
  calc
    (x.val * y.val % p * z.val) % p
        = (x.val * y.val % p % p * (z.val % p)) % p := Nat.mul_mod _ _ _
    _ = (x.val * y.val % p * (z.val % p)) % p := by rw [Nat.mod_mod]
    _ = (x.val * y.val * z.val) % p := (Nat.mul_mod (x.val * y.val) z.val p).symm
    _ = (x.val * (y.val * z.val)) % p := by rw [Nat.mul_assoc]
    _ = (x.val % p * ((y.val * z.val) % p)) % p := Nat.mul_mod _ _ _
    _ = (x.val % p * ((y.val * z.val) % p % p)) % p := by rw [Nat.mod_mod]
    _ = (x.val * ((y.val * z.val) % p)) % p := (Nat.mul_mod x.val ((y.val * z.val) % p) p).symm

private theorem fpMul_add (p : Nat) (hp : p ≥ 2) (c x y : Fin p) :
    fpMul p hp c (fpAdd p hp x y) = fpAdd p hp (fpMul p hp c x) (fpMul p hp c y) := by
  apply Fin.ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

private theorem vecAdd_zero_left (p : Nat) (hp : p ≥ 2) {n : Nat} (v : Fin n → Fin p) :
    vecAdd p hp (vecZero n p hp) v = v := by
  funext i
  exact fpAdd_zero_left p hp (v i)

private theorem vecAdd_comm (p : Nat) (hp : p ≥ 2) {n : Nat} (v w : Fin n → Fin p) :
    vecAdd p hp v w = vecAdd p hp w v := by
  funext i
  exact fpAdd_comm p hp (v i) (w i)

private theorem vecAdd_assoc (p : Nat) (hp : p ≥ 2) {n : Nat} (u v w : Fin n → Fin p) :
    vecAdd p hp (vecAdd p hp u v) w = vecAdd p hp u (vecAdd p hp v w) := by
  funext i
  exact fpAdd_assoc p hp (u i) (v i) (w i)

private theorem vecSmul_one (p : Nat) (hp : p ≥ 2) {n : Nat} (v : Fin n → Fin p) :
    vecSmul p hp ⟨1 % p, Nat.mod_lt _ (by omega)⟩ v = v := by
  funext i
  exact fpMul_one_left p hp (v i)

private theorem vecSmul_zero_vec (p : Nat) (hp : p ≥ 2) {n : Nat} (c : Fin p) :
    vecSmul p hp c (vecZero n p hp) = vecZero n p hp := by
  funext i
  exact fpMul_zero_right p hp c

private theorem vecSmul_smul (p : Nat) (hp : p ≥ 2) {n : Nat} (c d : Fin p) (v : Fin n → Fin p) :
    vecSmul p hp c (vecSmul p hp d v) = vecSmul p hp (fpMul p hp c d) v := by
  funext i
  exact (fpMul_assoc p hp c d (v i)).symm

private theorem vecSmul_add (p : Nat) (hp : p ≥ 2) {n : Nat} (c : Fin p) (v w : Fin n → Fin p) :
    vecSmul p hp c (vecAdd p hp v w) = vecAdd p hp (vecSmul p hp c v) (vecSmul p hp c w) := by
  funext i
  exact fpMul_add p hp c (v i) (w i)

private theorem vecSum_congr (p : Nat) (hp : p ≥ 2) {n : Nat} (f g : Nat → Fin n → Fin p) :
    ∀ k : Nat, (∀ j, j < k → f j = g j) → vecSum p hp k f = vecSum p hp k g
  | 0, _ => rfl
  | k + 1, h => by
      simp only [vecSum,
        vecSum_congr p hp f g k (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h k (Nat.lt_succ_self k)]

private theorem vecSum_smul (p : Nat) (hp : p ≥ 2) {n : Nat} (c : Fin p) (f : Nat → Fin n → Fin p) :
    ∀ k : Nat, vecSmul p hp c (vecSum p hp k f) = vecSum p hp k (fun j => vecSmul p hp c (f j))
  | 0 => vecSmul_zero_vec p hp c
  | k + 1 => by
      simp only [vecSum, vecSmul_add, vecSum_smul p hp c f k]

private theorem vecSum_const (p : Nat) (hp : p ≥ 2) {n : Nat} (v : Fin n → Fin p) :
    ∀ k : Nat, vecSum p hp k (fun _ => v) = vecSmul p hp ⟨k % p, Nat.mod_lt _ (by omega)⟩ v
  | 0 => by
      funext i
      apply Fin.ext
      simp [vecSum, vecZero, vecSmul, fpMul]
  | k + 1 => by
      simp only [vecSum, vecSum_const p hp v k]
      funext i
      apply Fin.ext
      simp only [vecAdd, fpAdd, vecSmul, fpMul]
      calc
        (k % p * (v i).val % p + (v i).val) % p
            = (k % p * (v i).val % p % p + (v i).val % p) % p := Nat.add_mod _ _ _
        _ = (k % p * (v i).val % p + (v i).val % p) % p := by rw [Nat.mod_mod]
        _ = (k * (v i).val % p + (v i).val % p) % p := by
              rw [Nat.mul_mod k, Nat.mul_mod (k % p), Nat.mod_mod]
        _ = (k * (v i).val + (v i).val) % p := (Nat.add_mod _ _ _).symm
        _ = ((k + 1) * (v i).val) % p := by rw [Nat.add_mul, Nat.one_mul]
        _ = ((k + 1) % p * ((v i).val % p)) % p := Nat.mul_mod _ _ _
        _ = ((k + 1) % p % p * ((v i).val % p)) % p := by rw [Nat.mod_mod]
        _ = ((k + 1) % p * (v i).val) % p := (Nat.mul_mod _ _ _).symm

private theorem vecSum_act {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp)
    (a : Nat) (ha1 : 1 ≤ a) (hap : a < p) (f : Nat → Fin n → Fin p) :
    ∀ k : Nat, M.act a ha1 hap (vecSum p hp.1 k f) =
      vecSum p hp.1 k (fun j => M.act a ha1 hap (f j))
  | 0 => by
      have h0 : vecZero n p hp.1 = vecSmul p hp.1 ⟨0, by have := hp.1; omega⟩ (vecZero n p hp.1) := by
        funext i; apply Fin.ext; simp [vecZero, vecSmul, fpMul]
      calc
        M.act a ha1 hap (vecSum p hp.1 0 f)
            = M.act a ha1 hap (vecSmul p hp.1 ⟨0, by have := hp.1; omega⟩ (vecZero n p hp.1)) := by
              rw [vecSum, ← h0]
        _ = vecSmul p hp.1 ⟨0, by have := hp.1; omega⟩ (M.act a ha1 hap (vecZero n p hp.1)) :=
              M.act_smul a ha1 hap _ _
        _ = vecZero n p hp.1 := by
              funext i; apply Fin.ext; simp [vecZero, vecSmul, fpMul]
  | k + 1 => by
      simp only [vecSum, M.act_add, vecSum_act M a ha1 hap f k]

private theorem vecSum_update (p : Nat) (hp : p ≥ 2) {n : Nat} (f : Nat → Fin n → Fin p)
    (idx : Nat) (v : Fin n → Fin p) :
    ∀ k : Nat, idx < k →
      vecAdd p hp (vecSum p hp k (fun j => if j = idx then v else f j)) (f idx) =
      vecAdd p hp (vecSum p hp k f) v
  | 0, hlt => False.elim (Nat.not_lt_zero idx hlt)
  | k + 1, hlt => by
      simp only [vecSum]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · have hcongr : vecSum p hp idx (fun j => if j = idx then v else f j) = vecSum p hp idx f := by
          apply vecSum_congr
          intro j hj
          have hne : j ≠ idx := Nat.ne_of_lt hj
          simp [hne]
        simp only [↓reduceIte, hcongr]
        rw [vecAdd_assoc, vecAdd_comm p hp v (f idx), ← vecAdd_assoc]
      · have hne : k ≠ idx := Nat.ne_of_gt hlt'
        simp only [hne, ↓reduceIte]
        rw [vecAdd_assoc, vecAdd_comm p hp (f k) (f idx), ← vecAdd_assoc,
            vecSum_update p hp f idx v k hlt',
            vecAdd_assoc, vecAdd_comm p hp v (f k), ← vecAdd_assoc]

private theorem vecSum_bijection (p : Nat) (hp : p ≥ 2) {n : Nat} :
    ∀ m : Nat, ∀ (f g : Nat → Nat) (F : Nat → Fin n → Fin p),
      (∀ j, j < m → f j < m) →
      (∀ j, j < m → g j < m) →
      (∀ j, j < m → g (f j) = j) →
      (∀ j, j < m → f (g j) = j) →
      vecSum p hp m (fun j => F (f j)) = vecSum p hp m F
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, f, g, F, hflt, hglt, hgf, hfg => by
      let idx := g m
      have hidx_lt : idx < m + 1 := hglt m (Nat.lt_succ_self m)
      have hfidx : f idx = m := hfg m (Nat.lt_succ_self m)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hidx_lt) with hidx_eq | hidx_lt_m
      · have hfm : f m = m := by rw [hidx_eq] at hfidx; exact hfidx
        simp only [vecSum, hfm]
        have hflt' : ∀ j, j < m → f j < m := by
          intro j hj
          have h1 := hflt j (Nat.lt_succ_of_lt hj)
          have hne : f j ≠ m := by
            intro h
            have := hgf j (Nat.lt_succ_of_lt hj)
            rw [h] at this
            omega
          omega
        have hglt' : ∀ j, j < m → g j < m := by
          intro j hj
          have h1 := hglt j (Nat.lt_succ_of_lt hj)
          have hne : g j ≠ m := by
            intro h
            have := hfg j (Nat.lt_succ_of_lt hj)
            rw [h, hfm] at this
            omega
          omega
        rw [vecSum_bijection p hp m f g F hflt' hglt'
          (fun j hj => hgf j (Nat.lt_succ_of_lt hj))
          (fun j hj => hfg j (Nat.lt_succ_of_lt hj))]
      · let f' : Nat → Nat := fun j => if j = idx then f m else f j
        let g' : Nat → Nat := fun j => if j = f m then idx else g j
        have hfm_ne : f m ≠ m := by
          intro h
          have := hgf m (Nat.lt_succ_self m)
          rw [h] at this
          omega
        have hfm_lt : f m < m := by
          have := hflt m (Nat.lt_succ_self m)
          omega
        have hflt' : ∀ j, j < m → f' j < m := by
          intro j hj
          dsimp only [f']
          rcases Decidable.em (j = idx) with rfl | hne
          · simp [hfm_lt]
          · simp only [hne, ↓reduceIte]
            have h1 := hflt j (Nat.lt_succ_of_lt hj)
            have h2 : f j ≠ m := by
              intro h
              have := hgf j (Nat.lt_succ_of_lt hj)
              rw [h] at this
              exact hne this.symm
            omega
        have hglt' : ∀ j, j < m → g' j < m := by
          intro j hj
          dsimp only [g']
          rcases Decidable.em (j = f m) with rfl | hne
          · simp [hidx_lt_m]
          · simp only [hne, ↓reduceIte]
            have h1 := hglt j (Nat.lt_succ_of_lt hj)
            have h2 : g j ≠ m := by
              intro h
              have := hfg j (Nat.lt_succ_of_lt hj)
              rw [h] at this
              exact hne this.symm
            omega
        have hgf' : ∀ j, j < m → g' (f' j) = j := by
          intro j hj
          dsimp only [f', g']
          rcases Decidable.em (j = idx) with rfl | hne
          · simp
          · simp only [hne, ↓reduceIte]
            have hne2 : f j ≠ f m := by
              intro h
              have h1 := hgf j (Nat.lt_succ_of_lt hj)
              have h2 := hgf m (Nat.lt_succ_self m)
              rw [h, h2] at h1
              omega
            simp [hne2, hgf j (Nat.lt_succ_of_lt hj)]
        have hfg' : ∀ j, j < m → f' (g' j) = j := by
          intro j hj
          dsimp only [f', g']
          rcases Decidable.em (j = f m) with rfl | hne
          · simp
          · simp only [hne, ↓reduceIte]
            have hne2 : g j ≠ idx := by
              intro h
              have h1 := hfg j (Nat.lt_succ_of_lt hj)
              rw [h, hfidx] at h1
              omega
            simp [hne2, hfg j (Nat.lt_succ_of_lt hj)]
        have hih := vecSum_bijection p hp m f' g' F hflt' hglt' hgf' hfg'
        simp only [vecSum]
        have hupd := vecSum_update p hp (fun j => F (f j)) idx (F (f m)) m hidx_lt_m
        have hfun : (fun j => if j = idx then F (f m) else F (f j)) = (fun j => F (f' j)) := by
          funext j
          dsimp only [f']
          split <;> rfl
        rw [hfun, hih, hfidx] at hupd
        exact hupd.symm

-- ============================================================================
-- 3. Character Idempotent Properties
-- ============================================================================

private theorem negOne_sq_mod (p : Nat) (hp2 : p ≥ 2) :
    ((p - 1) * (p - 1)) % p = 1 % p := by
  have hp1' : p - 1 = (p - 2) + 1 := by omega
  have hp2' : p = (p - 2) + 2 := by omega
  have hident : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
    calc
      (p - 1) * (p - 1) = ((p - 2) + 1) * ((p - 2) + 1) := by rw [hp1']
      _ = (p - 2) * (p - 2) + 2 * (p - 2) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
      _ = ((p - 2) + 2) * (p - 2) + 1 := by rw [Nat.add_mul]
      _ = p * (p - 2) + 1 := by rw [← hp2']
  rw [hident, Nat.mul_add_mod]

private theorem charProj_mem_eigenspace {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (v : Fin n → Fin p) :
    InEigenspace M r (charProj M r v) := by
  intro b hb1 hbp
  have hp2 := hp.1
  let s := (p - 1) - r % (p - 1)
  have hpow_b_pred : b * b ^ (p - 2) = b ^ (p - 1) := by
    have h1 : p - 1 = (p - 2) + 1 := by omega
    calc
      b * b ^ (p - 2) = b ^ (p - 2) * b := Nat.mul_comm _ _
      _ = b ^ ((p - 2) + 1) := (Nat.pow_succ b (p - 2)).symm
      _ = b ^ (p - 1) := by rw [← h1]
  have hmul_inv : (b * (b ^ (p - 2) % p)) % p = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hpow_b_pred]
    exact fermat_little p b hp hb1 hbp
  have hbinv_pos : 1 ≤ b ^ (p - 2) % p := by
    have hne : b ^ (p - 2) % p ≠ 0 := by
      intro h0
      rw [h0] at hmul_inv
      simp at hmul_inv
    omega
  have hbinv_lt : b ^ (p - 2) % p < p := Nat.mod_lt _ (by omega)
  have hmul_nonzero : ∀ j, j < p - 1 → 1 ≤ (b * (j + 1)) % p := by
    intro j hj
    have hne : (b * (j + 1)) % p ≠ 0 := by
      intro h0
      have hdvd := Nat.dvd_of_mod_eq_zero h0
      rcases prime_dvd_mul p b (j + 1) hp hdvd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have := Nat.le_of_dvd (Nat.succ_pos j) h2; omega
    omega
  have hinv_nonzero : ∀ j, j < p - 1 → 1 ≤ ((b ^ (p - 2) % p) * (j + 1)) % p := by
    intro j hj
    have hne : ((b ^ (p - 2) % p) * (j + 1)) % p ≠ 0 := by
      intro h0
      have hdvd := Nat.dvd_of_mod_eq_zero h0
      rcases prime_dvd_mul p (b ^ (p - 2) % p) (j + 1) hp hdvd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have := Nat.le_of_dvd (Nat.succ_pos j) h2; omega
    omega
  let f : Nat → Nat := fun j => (b * (j + 1)) % p - 1
  let g : Nat → Nat := fun j => ((b ^ (p - 2) % p) * (j + 1)) % p - 1
  have hflt : ∀ j, j < p - 1 → f j < p - 1 := by
    intro j hj
    have h1 := Nat.mod_lt (b * (j + 1)) (by omega : 0 < p)
    have h2 := hmul_nonzero j hj
    dsimp only [f]; omega
  have hglt : ∀ j, j < p - 1 → g j < p - 1 := by
    intro j hj
    have h1 := Nat.mod_lt ((b ^ (p - 2) % p) * (j + 1)) (by omega : 0 < p)
    have h2 := hinv_nonzero j hj
    dsimp only [g]; omega
  have hgf : ∀ j, j < p - 1 → g (f j) = j := by
    intro j hj
    have hpos := hmul_nonzero j hj
    have hf1 : f j + 1 = (b * (j + 1)) % p := by dsimp only [f]; omega
    have hmod : ((b ^ (p - 2) % p) * ((b * (j + 1)) % p)) % p = j + 1 := by
      calc
        ((b ^ (p - 2) % p) * ((b * (j + 1)) % p)) % p
            = (b ^ (p - 2) * (b * (j + 1))) % p := (Nat.mul_mod _ _ _).symm
        _ = ((b ^ (p - 2) * b) * (j + 1)) % p := by rw [← Nat.mul_assoc]
        _ = ((b * b ^ (p - 2)) * (j + 1)) % p := by rw [Nat.mul_comm (b ^ (p - 2)) b]
        _ = (b ^ (p - 1) * (j + 1)) % p := by rw [hpow_b_pred]
        _ = (b ^ (p - 1) % p * ((j + 1) % p)) % p := Nat.mul_mod _ _ _
        _ = (1 * ((j + 1) % p)) % p := by rw [fermat_little p b hp hb1 hbp]
        _ = (j + 1) % p := by rw [Nat.one_mul, Nat.mod_mod]
        _ = j + 1 := Nat.mod_eq_of_lt (by omega)
    dsimp only [g]
    rw [hf1, hmod]
    omega
  have hfg : ∀ j, j < p - 1 → f (g j) = j := by
    intro j hj
    have hpos := hinv_nonzero j hj
    have hg1 : g j + 1 = ((b ^ (p - 2) % p) * (j + 1)) % p := by dsimp only [g]; omega
    dsimp only [f]
    rw [hg1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
    rw [Nat.mul_mod, hmul_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  let F : Nat → Fin n → Fin p := fun j =>
    if hj : j < p - 1 then
      vecSmul p hp.1 (fpPow p hp.1 (j + 1) s) (M.act (j + 1) (Nat.succ_pos j) (by omega) v)
    else
      vecZero n p hp.1
  have hstep : M.act b hb1 hbp (vecSum p hp.1 (p - 1) F) =
      vecSmul p hp.1 (fpPow p hp.1 b r) (vecSum p hp.1 (p - 1) F) := by
    rw [vecSum_act M b hb1 hbp F (p - 1), vecSum_smul p hp.1 (fpPow p hp.1 b r) F (p - 1)]
    rw [← vecSum_bijection p hp.1 (p - 1) f g (fun j => vecSmul p hp.1 (fpPow p hp.1 b r) (F j))
      hflt hglt hgf hfg]
    apply vecSum_congr
    intro j hj
    have hfj := hflt j hj
    have hpos := hmul_nonzero j hj
    have hf1 : f j + 1 = (b * (j + 1)) % p := by dsimp only [f]; omega
    dsimp only [F]
    rw [dif_pos hj, dif_pos hfj, M.act_smul, vecSmul_smul]
    have hact : M.act b hb1 hbp (M.act (j + 1) (Nat.succ_pos j) (by omega) v) =
        M.act (f j + 1) (Nat.succ_pos (f j)) (by omega) v := by
      have hm := M.act_mul b (j + 1) hb1 hbp (Nat.succ_pos j) (by omega)
        hpos (Nat.mod_lt _ (by omega)) v
      rw [← hm]
      congr 1
      exact hf1.symm
    rw [hact]
    congr 1
    apply Fin.ext
    simp only [fpMul, fpPow_val]
    have hrs : r + s = (p - 1) * (r / (p - 1) + 1) := by
      have hdiv := Nat.div_add_mod r (p - 1)
      have hmod_lt : r % (p - 1) < p - 1 := Nat.mod_lt r (by omega)
      dsimp only [s]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hbrs : b ^ (r + s) % p = 1 := by
      rw [hrs, Nat.pow_mul, Nat.pow_mod, fermat_little p b hp hb1 hbp, Nat.one_pow,
          Nat.mod_eq_of_lt hp2]
    rw [hf1]
    symm
    calc
      (b ^ r % p * ((b * (j + 1) % p) ^ s % p)) % p
          = (b ^ r % p * ((b * (j + 1)) ^ s % p)) % p := by rw [← Nat.pow_mod]
      _ = (b ^ r * (b * (j + 1)) ^ s) % p := (Nat.mul_mod _ _ _).symm
      _ = (b ^ r * (b ^ s * (j + 1) ^ s)) % p := by rw [Nat.mul_pow]
      _ = (b ^ (r + s) * (j + 1) ^ s) % p := by rw [← Nat.mul_assoc, ← Nat.pow_add]
      _ = (b ^ (r + s) % p * ((j + 1) ^ s % p)) % p := Nat.mul_mod _ _ _
      _ = (1 * ((j + 1) ^ s % p)) % p := by rw [hbrs]
      _ = (j + 1) ^ s % p := by rw [Nat.one_mul, Nat.mod_mod]
  dsimp only [charProj]
  rw [M.act_smul, hstep, vecSmul_smul, vecSmul_smul]
  congr 1
  apply Fin.ext
  simp [fpMul, Nat.mul_comm]

private theorem charProj_fix {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (v : Fin n → Fin p) (hv : InEigenspace M r v) :
    charProj M r v = v := by
  have hp2 := hp.1
  let s := (p - 1) - r % (p - 1)
  dsimp only [charProj]
  have hcongr :
      vecSum p hp.1 (p - 1) (fun j =>
        if hj : j < p - 1 then
          vecSmul p hp.1 (fpPow p hp.1 (j + 1) s) (M.act (j + 1) (Nat.succ_pos j) (by omega) v)
        else
          vecZero n p hp.1) =
      vecSum p hp.1 (p - 1) (fun _ => v) := by
    apply vecSum_congr
    intro j hj
    rw [dif_pos hj, hv (j + 1) (Nat.succ_pos j) (by omega), vecSmul_smul]
    have h1 : fpMul p hp.1 (fpPow p hp.1 (j + 1) s) (fpPow p hp.1 (j + 1) r) =
        ⟨1 % p, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp only [fpMul, fpPow_val]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
      have hsr : s + r = (p - 1) * (r / (p - 1) + 1) := by
        have hdiv := Nat.div_add_mod r (p - 1)
        have hmod_lt : r % (p - 1) < p - 1 := Nat.mod_lt r (by omega)
        dsimp only [s]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hsr, Nat.pow_mul, Nat.pow_mod, fermat_little p (j + 1) hp (Nat.succ_pos j) (by omega),
          Nat.one_pow]
    rw [h1, vecSmul_one]
  rw [hcongr, vecSum_const p hp.1 v (p - 1), vecSmul_smul]
  have hsq : fpMul p hp.1 ⟨p - 1, by omega⟩ ⟨(p - 1) % p, Nat.mod_lt _ (by omega)⟩ =
      ⟨1 % p, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [fpMul]
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    exact negOne_sq_mod p hp2
  rw [hsq, vecSmul_one]

-- ============================================================================
-- 4. Equivalence of Ribet's Theorem 1.1 and Theorem 1.2 via Artin Iso
-- ============================================================================

private theorem exists_coord_ne_zero (p : Nat) (hp : p ≥ 2) :
    ∀ (n : Nat) (w : Fin n → Fin p), w ≠ vecZero n p hp → ∃ i : Fin n, (w i).val ≠ 0
  | 0, w, hne => by
      exfalso
      apply hne
      funext i
      exact Fin.elim0 i
  | n + 1, w, hne => by
      rcases Decidable.em ((w ⟨n, Nat.lt_succ_self n⟩).val = 0) with h0 | hne0
      · have hne' : (fun i : Fin n => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≠ vecZero n p hp := by
          intro heq
          apply hne
          funext ⟨k, hk⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
          · apply Fin.ext; exact h0
          · exact congrFun heq ⟨k, hlt⟩
        rcases exists_coord_ne_zero p hp n _ hne' with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hne0⟩

private theorem charProj_add {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (v w : Fin n → Fin p) :
    charProj M r (vecAdd p hp.1 v w) = vecAdd p hp.1 (charProj M r v) (charProj M r w) := by
  dsimp only [charProj]
  rw [← vecSmul_add]
  congr 1
  have hsum : ∀ k (f g : Nat → Fin n → Fin p),
      vecSum p hp.1 k (fun j => vecAdd p hp.1 (f j) (g j)) =
      vecAdd p hp.1 (vecSum p hp.1 k f) (vecSum p hp.1 k g) := by
    intro k f g
    induction k with
    | zero => exact (vecAdd_zero_left p hp.1 _).symm
    | succ k ih =>
        simp only [vecSum, ih]
        rw [vecAdd_assoc, ← vecAdd_assoc p hp.1 (vecSum p hp.1 k g),
            vecAdd_comm p hp.1 (vecSum p hp.1 k g) (f k),
            vecAdd_assoc, ← vecAdd_assoc]
  rw [← hsum]
  apply vecSum_congr
  intro j hj
  simp only [dif_pos hj, M.act_add, vecSmul_add]

private theorem charProj_smul {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (c : Fin p) (v : Fin n → Fin p) :
    charProj M r (vecSmul p hp.1 c v) = vecSmul p hp.1 c (charProj M r v) := by
  dsimp only [charProj]
  rw [vecSmul_smul]
  have hcomm : fpMul p hp.1 c ⟨p - 1, by have := hp.1; omega⟩ =
      fpMul p hp.1 ⟨p - 1, by have := hp.1; omega⟩ c := by
    apply Fin.ext; simp [fpMul, Nat.mul_comm]
  rw [hcomm, ← vecSmul_smul]
  congr 1
  rw [vecSum_smul]
  apply vecSum_congr
  intro j hj
  simp only [dif_pos hj]
  rw [M.act_smul, vecSmul_smul, vecSmul_smul]
  congr 1
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

private theorem ribet_equiv :
    ∀ (p m n : Nat) (hp : IsPrime p)
      (A : DeltaModule p m hp) (G : DeltaModule p n hp) (r : Nat),
      ArtinIso A G → (HasNonzeroEigenspace A r ↔ HasDegreePQuotient G r) := by
  intro p m n hp A G r θ
  have hp2 := hp.1
  have htoZero : θ.toFun (vecZero m p hp2) = vecZero n p hp2 := by
    have h0 : vecZero m p hp2 = vecSmul p hp2 ⟨0, by omega⟩ (vecZero m p hp2) := by
      funext i; apply Fin.ext; simp [vecZero, vecSmul, fpMul]
    calc
      θ.toFun (vecZero m p hp2)
          = θ.toFun (vecSmul p hp2 ⟨0, by omega⟩ (vecZero m p hp2)) := by rw [← h0]
      _ = vecSmul p hp2 ⟨0, by omega⟩ (θ.toFun (vecZero m p hp2)) := θ.map_smul _ _
      _ = vecZero n p hp2 := by funext i; apply Fin.ext; simp [vecZero, vecSmul, fpMul]
  constructor
  · rintro ⟨v, hvne, hveig⟩
    let w := θ.toFun v
    have hwne : w ≠ vecZero n p hp2 := by
      intro hwz
      apply hvne
      have := congrArg θ.invFun hwz
      rw [θ.left_inv] at this
      have hinv0 : θ.invFun (vecZero n p hp2) = vecZero m p hp2 := by
        rw [← htoZero, θ.left_inv]
      exact this.trans hinv0
    have hweig : InEigenspace G r w := by
      intro a ha1 hap
      dsimp only [w]
      rw [← θ.map_act, hveig a ha1 hap, θ.map_smul]
    rcases exists_coord_ne_zero p hp2 n w hwne with ⟨i₀, hi₀⟩
    refine ⟨fun g => (charProj G r g) i₀, ?_, ?_, ?_, ?_⟩
    · intro g₁ g₂
      dsimp only
      rw [charProj_add]
      rfl
    · intro c g
      dsimp only
      rw [charProj_smul]
      rfl
    · intro y
      have hwi_pos : 1 ≤ (w i₀).val := by omega
      have hwi_lt : (w i₀).val < p := (w i₀).isLt
      let invW : Fin p := fpPow p hp2 (w i₀).val (p - 2)
      let c : Fin p := fpMul p hp2 y invW
      refine ⟨vecSmul p hp2 c w, ?_⟩
      dsimp only
      rw [charProj_smul, charProj_fix G r w hweig]
      change fpMul p hp2 (fpMul p hp2 y invW) (w i₀) = y
      rw [fpMul_assoc]
      have hinv : fpMul p hp2 invW (w i₀) = ⟨1 % p, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        simp only [fpMul, invW, fpPow_val]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hpow : (w i₀).val ^ (p - 2) * (w i₀).val = (w i₀).val ^ (p - 1) := by
          have h1 : p - 1 = (p - 2) + 1 := by omega
          calc
            (w i₀).val ^ (p - 2) * (w i₀).val
                = (w i₀).val ^ ((p - 2) + 1) := (Nat.pow_succ _ _).symm
            _ = (w i₀).val ^ (p - 1) := by rw [← h1]
        rw [hpow, fermat_little p (w i₀).val hp hwi_pos hwi_lt, Nat.mod_eq_of_lt hp2]
      rw [hinv]
      apply Fin.ext
      simp [fpMul, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt y.isLt]
    · intro a ha1 hap g
      have heig := charProj_mem_eigenspace G r g a ha1 hap
      have hcomm : charProj G r (G.act a ha1 hap g) = G.act a ha1 hap (charProj G r g) := by
        have hact_comm : ∀ b (hb1 : 1 ≤ b) (hbp : b < p) u,
            G.act b hb1 hbp (G.act a ha1 hap u) = G.act a ha1 hap (G.act b hb1 hbp u) := by
          intro b hb1 hbp u
          have hnz : 1 ≤ (b * a) % p := by
            have hne : (b * a) % p ≠ 0 := by
              intro h0
              rcases prime_dvd_mul p b a hp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
              · have := Nat.le_of_dvd (by omega) h1; omega
              · have := Nat.le_of_dvd (by omega) h2; omega
            omega
          have hnz' : 1 ≤ (a * b) % p := by rw [Nat.mul_comm]; exact hnz
          rw [← G.act_mul b a hb1 hbp ha1 hap hnz (Nat.mod_lt _ (by omega)) u,
              ← G.act_mul a b ha1 hap hb1 hbp hnz' (Nat.mod_lt _ (by omega)) u]
          congr 1
          rw [Nat.mul_comm]
        dsimp only [charProj]
        rw [G.act_smul, vecSum_act]
        congr 1
        apply vecSum_congr
        intro j hj
        simp only [dif_pos hj]
        rw [G.act_smul, hact_comm (j + 1) (Nat.succ_pos j) (by omega) g]
      dsimp only
      rw [hcomm, heig]
      rfl
  · rintro ⟨ψ, hψ_add, hψ_smul, hψ_surj, hψ_act⟩
    rcases hψ_surj ⟨1 % p, Nat.mod_lt _ (by omega)⟩ with ⟨g, hg⟩
    let w := charProj G r g
    have hweig : InEigenspace G r w := charProj_mem_eigenspace G r g
    have hψ_zero : ψ (vecZero n p hp2) = ⟨0, by omega⟩ := by
      have h0 : vecZero n p hp2 = vecSmul p hp2 ⟨0, by omega⟩ (vecZero n p hp2) := by
        funext i; apply Fin.ext; simp [vecZero, vecSmul, fpMul]
      calc
        ψ (vecZero n p hp2)
            = ψ (vecSmul p hp2 ⟨0, by omega⟩ (vecZero n p hp2)) := by rw [← h0]
        _ = fpMul p hp2 ⟨0, by omega⟩ (ψ (vecZero n p hp2)) := hψ_smul _ _
        _ = ⟨0, by omega⟩ := by apply Fin.ext; simp [fpMul]
    have hψ_w : ψ w = ⟨1 % p, Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [w, charProj]
      rw [hψ_smul]
      have hψ_sum : ∀ k (f : Nat → Fin n → Fin p),
          (∀ j, j < k → ψ (f j) = ψ g) →
          ψ (vecSum p hp2 k f) = fpMul p hp2 ⟨k % p, Nat.mod_lt _ (by omega)⟩ (ψ g) := by
        intro k f hf
        induction k with
        | zero =>
            rw [vecSum, hψ_zero]
            apply Fin.ext; simp [fpMul]
        | succ k ih =>
            rw [vecSum, hψ_add, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)),
                hf k (Nat.lt_succ_self k)]
            apply Fin.ext
            simp only [fpAdd, fpMul]
            calc
              (k % p * (ψ g).val % p + (ψ g).val) % p
                  = (k % p * (ψ g).val % p % p + (ψ g).val % p) % p := Nat.add_mod _ _ _
              _ = (k % p * (ψ g).val % p + (ψ g).val % p) % p := by rw [Nat.mod_mod]
              _ = (k * (ψ g).val % p + (ψ g).val % p) % p := by
                    rw [Nat.mul_mod k, Nat.mul_mod (k % p), Nat.mod_mod]
              _ = (k * (ψ g).val + (ψ g).val) % p := (Nat.add_mod _ _ _).symm
              _ = ((k + 1) * (ψ g).val) % p := by rw [Nat.add_mul, Nat.one_mul]
              _ = ((k + 1) % p * ((ψ g).val % p)) % p := Nat.mul_mod _ _ _
              _ = ((k + 1) % p % p * ((ψ g).val % p)) % p := by rw [Nat.mod_mod]
              _ = ((k + 1) % p * (ψ g).val) % p := (Nat.mul_mod _ _ _).symm
      rw [hψ_sum (p - 1)]
      · rw [hg, ← fpMul_assoc]
        have hsq : fpMul p hp2 ⟨p - 1, by omega⟩ ⟨(p - 1) % p, Nat.mod_lt _ (by omega)⟩ =
            ⟨1 % p, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          simp only [fpMul]
          rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
          exact negOne_sq_mod p hp2
        rw [hsq, fpMul_one_left]
      · intro j hj
        rw [dif_pos hj, hψ_smul, hψ_act (j + 1) (Nat.succ_pos j) (by omega) g, ← fpMul_assoc]
        have h1 : fpMul p hp2 (fpPow p hp2 (j + 1) ((p - 1) - r % (p - 1)))
            (fpPow p hp2 (j + 1) r) = ⟨1 % p, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          simp only [fpMul, fpPow_val]
          rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
          have hsr : (p - 1) - r % (p - 1) + r = (p - 1) * (r / (p - 1) + 1) := by
            have hdiv := Nat.div_add_mod r (p - 1)
            have hmod_lt : r % (p - 1) < p - 1 := Nat.mod_lt r (by omega)
            rw [Nat.mul_add, Nat.mul_one]
            omega
          rw [hsr, Nat.pow_mul, Nat.pow_mod, fermat_little p (j + 1) hp (Nat.succ_pos j) (by omega),
              Nat.one_pow]
        rw [h1, fpMul_one_left]
    have hwne : w ≠ vecZero n p hp2 := by
      intro hwz
      rw [hwz, hψ_zero] at hψ_w
      have hval := congrArg Fin.val hψ_w
      simp [Nat.mod_eq_of_lt hp2] at hval
    let v := θ.invFun w
    refine ⟨v, ?_, ?_⟩
    · intro hvz
      apply hwne
      have := congrArg θ.toFun hvz
      rw [θ.right_inv] at this
      exact this.trans htoZero
    · intro a ha1 hap
      have hact : θ.toFun (A.act a ha1 hap v) = θ.toFun (vecSmul p hp2 (fpPow p hp2 a r) v) := by
        rw [θ.map_act, θ.map_smul, θ.right_inv, hweig a ha1 hap]
      have := congrArg θ.invFun hact
      simpa only [θ.left_inv] using this

end OMA.P_mo_374992

theorem OMA.solution : type_of% @OMA.S_mo_374992.main :=
  ⟨fun _ _ _ M r v =>
    ⟨OMA.P_mo_374992.charProj_mem_eigenspace M r v,
     OMA.P_mo_374992.charProj_fix M r v⟩,
   OMA.P_mo_374992.ribet_equiv⟩
