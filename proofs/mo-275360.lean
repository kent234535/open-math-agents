import OMAStatements.S_mo_275360

open OMA.S_mo_275360

namespace OMA.P_mo_275360

/-! ## Section 1: Elementary Number Theory — Fermat's Little Theorem & Euler's Theorem Mod `p^k` -/

private def phiPow (p k : ℕ) : ℕ :=
  if k = 0 then 1 else (p - 1) * p ^ (k - 1)

private theorem phiPow_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < phiPow p k := by
  unfold phiPow
  split
  · omega
  · have h1 : 0 < p - 1 := by have := hp.two_le; omega
    exact Nat.mul_pos h1 (Nat.pow_pos hp.pos)

private theorem phiPow_dvd_succ (p k : ℕ) : phiPow p k ∣ phiPow p (k + 1) := by
  cases k with
  | zero =>
    simp [phiPow]
  | succ k =>
    unfold phiPow
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    refine ⟨p, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc]

private def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private def natSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private theorem natSum_add (n : ℕ) (f g : ℕ → ℕ) :
    natSum n (fun k => f k + g k) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih]
    omega

private theorem natSum_mul_left (c n : ℕ) (f : ℕ → ℕ) :
    c * natSum n f = natSum n (fun k => c * f k) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, Nat.mul_add, ih]

private theorem natSum_succ_shift (n : ℕ) (f : ℕ → ℕ) :
    natSum (n + 1) f = f 0 + natSum n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    conv_lhs => unfold natSum
    rw [ih]
    conv_rhs => unfold natSum
    dsimp only
    omega

private theorem natSum_dvd {d n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, d ∣ f k) :
    d ∣ natSum n f := by
  induction n with
  | zero => exact Nat.dvd_zero d
  | succ n ih =>
    unfold natSum
    exact Nat.dvd_add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

private theorem binom_self (n : ℕ) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ m k, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          unfold binom
          rw [ihm k (by omega), ihm (k + 1) (by omega)]
    unfold binom
    rw [ih, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem binom_one (n : ℕ) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binom
    rw [ih]
    have h0 : binom n 0 = 1 := by cases n <;> rfl
    rw [h0]
    omega

private theorem binom_expand (a n : ℕ) :
    (a + 1) ^ n = natSum (n + 1) (fun k => binom n k * a ^ k) := by
  induction n with
  | zero => simp [natSum, binom]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hmul : natSum (n + 1) (fun k => binom n k * a ^ k) * a =
        natSum (n + 1) (fun k => binom n k * a ^ (k + 1)) := by
      rw [Nat.mul_comm, natSum_mul_left]
      congr 1; funext k
      rw [Nat.pow_succ, Nat.mul_comm a (binom n k * a ^ k), Nat.mul_assoc]
    rw [hmul]
    conv_rhs => rw [natSum_succ_shift]
    have h0 : binom (n + 1) 0 * a ^ 0 = 1 := rfl
    rw [h0]
    have hsplit : natSum (n + 1) (fun k => binom (n + 1) (k + 1) * a ^ (k + 1)) =
        natSum n (fun k => binom (n + 1) (k + 1) * a ^ (k + 1)) +
          binom (n + 1) (n + 1) * a ^ (n + 1) := rfl
    rw [hsplit, binom_self, Nat.one_mul]
    have hmid : natSum n (fun k => binom (n + 1) (k + 1) * a ^ (k + 1)) =
        natSum n (fun k => binom n k * a ^ (k + 1)) +
        natSum n (fun k => binom n (k + 1) * a ^ (k + 1)) := by
      rw [← natSum_add]
      congr 1; funext k
      exact Nat.add_mul (binom n k) (binom n (k + 1)) (a ^ (k + 1))
    rw [hmid]
    have hL1 : natSum (n + 1) (fun k => binom n k * a ^ (k + 1)) =
        natSum n (fun k => binom n k * a ^ (k + 1)) + binom n n * a ^ (n + 1) := rfl
    have hL2 : natSum (n + 1) (fun k => binom n k * a ^ k) =
        binom n 0 * a ^ 0 + natSum n (fun k => binom n (k + 1) * a ^ (k + 1)) :=
      natSum_succ_shift n (fun k => binom n k * a ^ k)
    rw [hL1, hL2, binom_self, Nat.one_mul]
    have hb0 : binom n 0 * a ^ 0 = 1 := by cases n <;> rfl
    rw [hb0]
    omega

private theorem fact_mul_binom (n k : ℕ) (hk : k ≤ n) :
    fact k * fact (n - k) * binom n k = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [fact, binom]
    | succ k =>
      rcases Decidable.em (k + 1 = n + 1) with hlt | hlt
      · have hkn : k = n := by omega
        subst hkn
        simp [Nat.sub_self, fact, binom_self]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        unfold binom
        rw [Nat.mul_add]
        have hA : fact (k + 1) * fact (n - k) * binom n k = (k + 1) * fact n := by
          have := ih k hk1
          calc fact (k + 1) * fact (n - k) * binom n k
              = (k + 1) * (fact k * fact (n - k) * binom n k) := by
                conv_lhs => rw [fact]
                rw [Nat.mul_assoc (k + 1) (fact k) (fact (n - k)), Nat.mul_assoc (k + 1)]
            _ = (k + 1) * fact n := by rw [this]
        have hB : fact (k + 1) * fact (n - k) * binom n (k + 1) = (n - k) * fact n := by
          have := ih (k + 1) hk2
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv_lhs => rw [hsub2, fact]
            rw [← hsub2]
          calc fact (k + 1) * fact (n - k) * binom n (k + 1)
              = fact (k + 1) * ((n - k) * fact (n - (k + 1))) * binom n (k + 1) := by rw [hf]
            _ = (n - k) * (fact (k + 1) * fact (n - (k + 1)) * binom n (k + 1)) := by
                rw [Nat.mul_left_comm (fact (k + 1)) (n - k), Nat.mul_assoc]
            _ = (n - k) * fact n := by rw [this]
        rw [hA, hB, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]
        rfl

private theorem prime_not_dvd_fact {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m < p) :
    ¬ (p ∣ fact m) := by
  induction m with
  | zero =>
    intro h
    change p ∣ 1 at h
    have hle := Nat.le_of_dvd (by decide) h
    have h2 := hp.two_le
    omega
  | succ m ih =>
    intro h
    unfold fact at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

private theorem prime_dvd_binom {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have heq := fact_mul_binom p k (by omega)
  have hdvd : p ∣ fact k * fact (p - k) * binom p k := by
    rw [heq]
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    conv_rhs => rw [hp1, fact]
    rw [← hp1]
    exact Nat.dvd_mul_right p (fact (p - 1))
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exfalso
    rcases hp.dvd_mul.mp h1 with h1a | h1b
    · exact prime_not_dvd_fact hp k hkp h1a
    · exact prime_not_dvd_fact hp (p - k) (by omega) h1b
  · exact h2

private theorem add_pow_mod_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [binom_expand, natSum_succ_shift]
  have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
  have h0 : binom p 0 * a ^ 0 = 1 := by rw [hp1]; rfl
  rw [h0]
  have hsplit : natSum p (fun k => binom p (k + 1) * a ^ (k + 1)) =
      natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) +
        binom p p * a ^ p := by
    conv_lhs => rw [hp1, natSum]
    rw [← hp1]
  rw [hsplit, binom_self, Nat.one_mul]
  have hdvd : p ∣ natSum (p - 1) (fun k => binom p (k + 1) * a ^ (k + 1)) := by
    refine natSum_dvd fun k hk => ?_
    exact dvd_mul_of_dvd_left (prime_dvd_binom hp (by omega) (by omega)) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  have hre : 1 + (p * q + a ^ p) = (a ^ p + 1) + p * q := by omega
  rw [hre, Nat.add_mul_mod_self_left]

private theorem fermat_little {p : ℕ} (hp : p.Prime) (a : ℕ) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    rw [Nat.zero_pow hp.pos]
  | succ a ih =>
    rw [add_pow_mod_prime hp a, Nat.add_mod, ih, ← Nat.add_mod]

private theorem fermat_unit {p : ℕ} (hp : p.Prime) {a : ℕ} (hcop : Nat.Coprime a p) :
    a ^ (p - 1) % p = 1 := by
  have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
  have hfl := fermat_little hp a
  have ha_pos : 0 < a ^ (p - 1) := by
    apply Nat.pow_pos
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have : p = 1 := by simpa [Nat.Coprime] using hcop
      have := hp.two_le
      omega
    · exact hpos
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hmul : a * a ^ (p - 1) = a ^ p := by
      conv_rhs => rw [hp1, Nat.pow_succ, Nat.mul_comm]
    have hdiff : a * (a ^ (p - 1) - 1) + a = a ^ p := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmul]
      have : a ≤ a * a ^ (p - 1) := Nat.le_mul_of_pos_right a ha_pos
      omega
    have hmod : (a * (a ^ (p - 1) - 1) + a) % p = a % p := by
      rw [hdiff, hfl]
    rw [Nat.add_mod] at hmod
    have hlt1 : (a * (a ^ (p - 1) - 1)) % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : a % p < p := Nat.mod_lt _ hp.pos
    have hrem : (a * (a ^ (p - 1) - 1)) % p = 0 := by
      rcases Nat.lt_or_ge ((a * (a ^ (p - 1) - 1)) % p + a % p) p with hsum | hsum
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · have hsub : ((a * (a ^ (p - 1) - 1)) % p + a % p) % p =
            (a * (a ^ (p - 1) - 1)) % p + a % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod; omega
    exact Nat.dvd_of_mod_eq_zero hrem
  have hdvd2 : p ∣ a ^ (p - 1) - 1 := (hcop.symm.dvd_of_dvd_mul_left hdvd)
  obtain ⟨q, hq⟩ := hdvd2
  have heq : a ^ (p - 1) = 1 + p * q := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]

private theorem euler_pow_lift {p k a : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (h1 : a % p ^ k = 1) : a ^ p % p ^ (k + 1) = 1 := by
  have hpk : 1 < p ^ k := by
    have h1lt : 1 < p := hp.one_lt
    have : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    rw [Nat.pow_one] at this
    omega
  have ha : a = (a / p ^ k) * p ^ k + 1 := by
    have := Nat.div_add_mod a (p ^ k)
    rw [h1, Nat.mul_comm] at this
    exact this.symm
  let q := a / p ^ k
  have hqp : a = q * p ^ k + 1 := ha
  rw [hqp, binom_expand, natSum_succ_shift]
  have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
  have h0 : binom p 0 * (q * p ^ k) ^ 0 = 1 := by rw [hp1]; rfl
  rw [h0]
  have hdvd : p ^ (k + 1) ∣ natSum p (fun j => binom p (j + 1) * (q * p ^ k) ^ (j + 1)) := by
    refine natSum_dvd fun j _ => ?_
    cases j with
    | zero =>
      rw [binom_one, Nat.pow_one]
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ]
      calc p * (q * p ^ k) = p ^ k * p * q := by
            rw [Nat.mul_comm p (q * p ^ k), Nat.mul_assoc, Nat.mul_comm (p ^ k) p,
              Nat.mul_comm q (p * p ^ k), Nat.mul_comm p (p ^ k)]
    | succ j =>
      have hpow_dvd : p ^ (k + 1) ∣ (p ^ k) ^ (j + 2) := by
        rw [← Nat.pow_mul]
        exact Nat.pow_dvd_pow p (by
          have : k + 1 ≤ k * 2 := by omega
          have : k * 2 ≤ k * (j + 2) := Nat.mul_le_mul_left k (by omega)
          omega)
      rw [Nat.mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpow_dvd _) _
  obtain ⟨r, hr⟩ := hdvd
  rw [hr, Nat.add_mul_mod_self_left]
  have hpk1 : 1 < p ^ (k + 1) := by
    have : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ k)
    omega
  exact Nat.mod_eq_of_lt hpk1

private theorem euler_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) (hcop : Nat.Coprime a p) :
    a ^ phiPow p k % p ^ k = 1 % p ^ k := by
  induction k with
  | zero => simp [phiPow, Nat.mod_one]
  | succ k ih =>
    cases k with
    | zero =>
      simpa [phiPow, Nat.pow_one, Nat.mod_eq_of_lt hp.one_lt] using fermat_unit hp hcop
    | succ k =>
      have h1 : a ^ phiPow p (k + 1) % p ^ (k + 1) = 1 := by
        rw [ih]
        have hgt : 1 < p ^ (k + 1) := by
          have hle : p ^ 1 ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
          have h1lt := hp.one_lt
          rw [Nat.pow_one] at hle
          omega
        exact Nat.mod_eq_of_lt hgt
      have hphi : phiPow p (k + 2) = phiPow p (k + 1) * p := by
        simp only [phiPow, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have h21 : k + 2 - 1 = k + 1 := rfl
        rw [h21, Nat.pow_succ, Nat.mul_assoc]
      rw [hphi, Nat.pow_mul]
      have hlift := euler_pow_lift hp (by omega) h1
      rw [hlift]
      have hgt : 1 < p ^ (k + 2) := by
        have hle : p ^ 1 ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
        have h1lt := hp.one_lt
        rw [Nat.pow_one] at hle
        omega
      exact (Nat.mod_eq_of_lt hgt).symm

private theorem pow_mod_eq_of_mod_eq {a b m e : ℕ} (h : a % m = b % m) :
    a ^ e % m = b ^ e % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]

private theorem pow_mod_congr_exp {p k a e₁ e₂ : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime a p) (he : e₁ % phiPow p k = e₂ % phiPow p k) :
    a ^ e₁ % p ^ k = a ^ e₂ % p ^ k := by
  have hred : ∀ e : ℕ, a ^ e % p ^ k = a ^ (e % phiPow p k) % p ^ k := by
    intro e
    have hdiv := Nat.div_add_mod e (phiPow p k)
    conv_lhs => rw [← hdiv, Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
    have h1 : (a ^ phiPow p k) ^ (e / phiPow p k) % p ^ k = 1 % p ^ k := by
      have hbase := euler_prime_pow hp k a hcop
      have := pow_mod_eq_of_mod_eq (e := e / phiPow p k) hbase
      rw [Nat.one_pow] at this
      exact this
    rw [h1, ← Nat.mul_mod, Nat.one_mul]
  rw [hred e₁, hred e₂, he]

/-! ## Section 2: Group Operations on `ZHat`, `PadicUnit`, and `PadicRatNz` -/

private theorem zhat_ext {x y : ZHat} (h : ∀ n hn, x.val n hn = y.val n hn) : x = y := by
  cases x; cases y
  simp only [ZHat.mk.injEq]
  funext n hn
  exact h n hn

private def zhatSub (x y : ZHat) : ZHat where
  val n hn := (x.val n hn + (n - y.val n hn)) % n
  lt n hn := Nat.mod_lt _ hn
  compat m n hm hn hdiv := by
    obtain ⟨q, rfl⟩ := hdiv
    have hylt : y.val (m * q) hn < m * q := y.lt (m * q) hn
    have hsub : m * q - y.val (m * q) hn + y.val (m * q) hn = m * q := by omega
    have hmod_y : y.val (m * q) hn % m = y.val m hm := y.compat m (m * q) hm hn ⟨q, rfl⟩
    have hmod_x : x.val (m * q) hn % m = x.val m hm := x.compat m (m * q) hm hn ⟨q, rfl⟩
    have hylt_m : y.val m hm < m := y.lt m hm
    have h1 : (m * q - y.val (m * q) hn) % m = (m - y.val m hm) % m := by
      have hsum1 : ((m * q - y.val (m * q) hn) + y.val (m * q) hn) % m = 0 := by
        rw [hsub, Nat.mul_mod_right]
      have hsum2 : ((m - y.val m hm) + y.val m hm) % m = 0 := by
        have : m - y.val m hm + y.val m hm = m := by omega
        rw [this, Nat.mod_self]
      rw [Nat.add_mod, hmod_y] at hsum1
      rw [Nat.add_mod] at hsum2
      have hlt1 : (m * q - y.val (m * q) hn) % m < m := Nat.mod_lt _ hm
      have hlt2 : (m - y.val m hm) % m < m := Nat.mod_lt _ hm
      rw [Nat.mod_eq_of_lt hylt_m] at hsum2
      have hcase : ∀ a : ℕ, a < m → (a + y.val m hm) % m = 0 →
          a = if y.val m hm = 0 then 0 else m - y.val m hm := by
        intro a ha h0
        rcases Decidable.em (y.val m hm = 0) with hy0 | hy0
        · rw [hy0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h0
          simp [hy0, h0]
        · simp only [hy0, ite_false]
          have hge : m ≤ a + y.val m hm := by
            rcases Nat.lt_or_ge (a + y.val m hm) m with hlt | hlt
            · rw [Nat.mod_eq_of_lt hlt] at h0
              omega
            · exact hlt
          have hsub' : (a + y.val m hm) % m = a + y.val m hm - m := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hsub'] at h0
          omega
      rw [hcase _ hlt1 hsum1, hcase _ hlt2 hsum2]
    rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.add_mod, hmod_x, h1]
    conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt (x.lt m hm)]

private theorem zhatAdd_sub_cancel (x y : ZHat) : zhatAdd y (zhatSub x y) = x := by
  apply zhat_ext
  intro n hn
  change (y.val n hn + (x.val n hn + (n - y.val n hn)) % n) % n = x.val n hn
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hylt : y.val n hn < n := y.lt n hn
  have hxlt : x.val n hn < n := x.lt n hn
  have hre : y.val n hn + (x.val n hn + (n - y.val n hn)) = x.val n hn + n := by omega
  rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]

private theorem zhatIntCast_zero : zhatIntCast 0 = zhatZero := by
  apply zhat_ext
  intro n _
  simp [zhatIntCast, zhatZero]

private theorem zhatIntCast_add (a b : ℤ) :
    zhatIntCast (a + b) = zhatAdd (zhatIntCast a) (zhatIntCast b) := by
  apply zhat_ext
  intro n hn
  change ((a + b) % (n : ℤ)).toNat = ((a % (n : ℤ)).toNat + (b % (n : ℤ)).toNat) % n
  have ha : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by omega)
  have hb : 0 ≤ b % (n : ℤ) := Int.emod_nonneg b (by omega)
  have hab : 0 ≤ (a + b) % (n : ℤ) := Int.emod_nonneg (a + b) (by omega)
  have hcast : ((((a % (n : ℤ)).toNat + (b % (n : ℤ)).toNat) % n : ℕ) : ℤ) =
      (a + b) % (n : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      ← Int.add_emod]
  omega

private theorem padicUnit_ext {p : ℕ} {u v : PadicUnit p}
    (h : ∀ k, u.digit k = v.digit k) : u = v := by
  cases u; cases v
  simp only [PadicUnit.mk.injEq]
  funext k
  exact h k

private theorem padicUnit_compat_le {p : ℕ} (u : PadicUnit p) {j k : ℕ} (hjk : j ≤ k) :
    u.digit k % p ^ j = u.digit j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact Nat.mod_eq_of_lt (u.lt 0)
  | succ k ih =>
    rcases Decidable.em (j = k + 1) with h | h
    · subst h
      exact Nat.mod_eq_of_lt (u.lt (k + 1))
    · have hjle : j ≤ k := by omega
      rw [← Nat.mod_mod_of_dvd (u.digit (k + 1)) (Nat.pow_dvd_pow p hjle),
        u.compat k, ih hjle]

private theorem padicUnit_coprime_digit {p : ℕ} (u : PadicUnit p) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (u.digit k) p := by
  have h1 : u.digit k % p = u.digit 1 := by
    have := padicUnit_compat_le u hk
    rwa [Nat.pow_one] at this
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h1]
  exact u.coprime

private theorem padicUnitMul_one_left {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    padicUnitMul hp (padicUnitOne hp) u = u := by
  apply padicUnit_ext
  intro k
  change (1 % p ^ k * u.digit k) % p ^ k = u.digit k
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (u.lt k)]

private theorem padicUnitMul_one_right {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    padicUnitMul hp u (padicUnitOne hp) = u := by
  apply padicUnit_ext
  intro k
  change (u.digit k * (1 % p ^ k)) % p ^ k = u.digit k
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one, Nat.mod_eq_of_lt (u.lt k)]

private theorem padicUnitMul_assoc {p : ℕ} (hp : p.Prime) (u v w : PadicUnit p) :
    padicUnitMul hp (padicUnitMul hp u v) w = padicUnitMul hp u (padicUnitMul hp v w) := by
  apply padicUnit_ext
  intro k
  change ((u.digit k * v.digit k) % p ^ k * w.digit k) % p ^ k =
    (u.digit k * ((v.digit k * w.digit k) % p ^ k)) % p ^ k
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem padicUnitMul_comm {p : ℕ} (hp : p.Prime) (u v : PadicUnit p) :
    padicUnitMul hp u v = padicUnitMul hp v u := by
  apply padicUnit_ext
  intro k
  change (u.digit k * v.digit k) % p ^ k = (v.digit k * u.digit k) % p ^ k
  rw [Nat.mul_comm]

private def padicUnitInv {p : ℕ} (hp : p.Prime) (u : PadicUnit p) : PadicUnit p where
  digit k := if k = 0 then 0 else u.digit k ^ (phiPow p k - 1) % p ^ k
  lt k := by
    split
    · subst_vars; simp
    · exact Nat.mod_lt _ (Nat.pow_pos hp.pos)
  compat k := by
    cases k with
    | zero => simp [Nat.mod_one]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hcop1 : Nat.Coprime (u.digit (k + 1)) p := padicUnit_coprime_digit u (by omega)
      have hcop2 : Nat.Coprime (u.digit (k + 2)) p := padicUnit_coprime_digit u (by omega)
      have hpos1 : 1 ≤ phiPow p (k + 1) := phiPow_pos hp (k + 1)
      have hpos2 : 1 ≤ phiPow p (k + 2) := phiPow_pos hp (k + 2)
      have heul2 : u.digit (k + 2) ^ phiPow p (k + 2) % p ^ (k + 2) = 1 % p ^ (k + 2) :=
        euler_prime_pow hp (k + 2) (u.digit (k + 2)) hcop2
      have hprod2 : (u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * u.digit (k + 2)) % p ^ (k + 1) =
          1 % p ^ (k + 1) := by
        have hpow : u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * u.digit (k + 2) =
            u.digit (k + 2) ^ phiPow p (k + 2) := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos2]
        rw [hpow, ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ (k + 1))), heul2,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ (k + 1)))]
      have hprod1 : (u.digit (k + 1) ^ (phiPow p (k + 1) - 1) * u.digit (k + 1)) % p ^ (k + 1) =
          1 % p ^ (k + 1) := by
        have hpow : u.digit (k + 1) ^ (phiPow p (k + 1) - 1) * u.digit (k + 1) =
            u.digit (k + 1) ^ phiPow p (k + 1) := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos1]
        rw [hpow]
        exact euler_prime_pow hp (k + 1) (u.digit (k + 1)) hcop1
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ (k + 1)))]
      calc u.digit (k + 2) ^ (phiPow p (k + 2) - 1) % p ^ (k + 1)
          = (u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * (1 % p ^ (k + 1))) % p ^ (k + 1) := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
        _ = (u.digit (k + 2) ^ (phiPow p (k + 2) - 1) *
              ((u.digit (k + 1) ^ (phiPow p (k + 1) - 1) * u.digit (k + 1)) % p ^ (k + 1))) % p ^ (k + 1) := by
            rw [hprod1]
        _ = (u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * u.digit (k + 1) *
              u.digit (k + 1) ^ (phiPow p (k + 1) - 1)) % p ^ (k + 1) := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            congr 1
            rw [Nat.mul_comm (u.digit (k + 1) ^ (phiPow p (k + 1) - 1)) (u.digit (k + 1)),
              Nat.mul_assoc]
        _ = ((u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * u.digit (k + 2)) % p ^ (k + 1) *
              u.digit (k + 1) ^ (phiPow p (k + 1) - 1)) % p ^ (k + 1) := by
            have hc : (u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * u.digit (k + 1)) % p ^ (k + 1) =
                (u.digit (k + 2) ^ (phiPow p (k + 2) - 1) * u.digit (k + 2)) % p ^ (k + 1) := by
              rw [Nat.mul_mod, ← u.compat (k + 1), Nat.mod_mod, ← Nat.mul_mod]
            rw [Nat.mul_mod, hc]
            conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
        _ = (1 % p ^ (k + 1) * u.digit (k + 1) ^ (phiPow p (k + 1) - 1)) % p ^ (k + 1) := by
            rw [hprod2]
        _ = u.digit (k + 1) ^ (phiPow p (k + 1) - 1) % p ^ (k + 1) := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
  coprime := by
    simp only [Nat.one_ne_zero, ite_false, Nat.pow_one]
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact u.coprime.pow_left _

private theorem padicUnitMul_inv_right {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    padicUnitMul hp u (padicUnitInv hp u) = padicUnitOne hp := by
  apply padicUnit_ext
  intro k
  cases k with
  | zero => simp [padicUnitMul, padicUnitOne, Nat.mod_one]
  | succ k =>
    change (u.digit (k + 1) * (u.digit (k + 1) ^ (phiPow p (k + 1) - 1) % p ^ (k + 1))) % p ^ (k + 1) =
      1 % p ^ (k + 1)
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, ← Nat.pow_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (phiPow_pos hp (k + 1))]
    exact euler_prime_pow hp (k + 1) (u.digit (k + 1)) (padicUnit_coprime_digit u (by omega))

private theorem padicUnitMul_inv_left {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    padicUnitMul hp (padicUnitInv hp u) u = padicUnitOne hp := by
  rw [padicUnitMul_comm, padicUnitMul_inv_right]

private theorem padicRatMul_one_left {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) :
    padicRatMul hp (padicRatOne hp) x = x := by
  cases x
  simp only [padicRatMul, padicRatOne, Int.zero_add, padicUnitMul_one_left]

private theorem padicRatMul_one_right {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) :
    padicRatMul hp x (padicRatOne hp) = x := by
  cases x
  simp only [padicRatMul, padicRatOne, Int.add_zero, padicUnitMul_one_right]

private theorem padicRatMul_assoc {p : ℕ} (hp : p.Prime) (x y z : PadicRatNz p) :
    padicRatMul hp (padicRatMul hp x y) z = padicRatMul hp x (padicRatMul hp y z) := by
  cases x; cases y; cases z
  simp only [padicRatMul, Int.add_assoc, padicUnitMul_assoc]

private theorem padicRatMul_comm {p : ℕ} (hp : p.Prime) (x y : PadicRatNz p) :
    padicRatMul hp x y = padicRatMul hp y x := by
  cases x; cases y
  simp only [padicRatMul, Int.add_comm, padicUnitMul_comm]

private def padicRatInv {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : PadicRatNz p :=
  ⟨-x.val, padicUnitInv hp x.unit⟩

private theorem padicRatMul_inv_right {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) :
    padicRatMul hp x (padicRatInv hp x) = padicRatOne hp := by
  cases x
  simp only [padicRatMul, padicRatInv, padicRatOne, Int.add_right_neg, padicUnitMul_inv_right]

private theorem padicRatMul_inv_left {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) :
    padicRatMul hp (padicRatInv hp x) x = padicRatOne hp := by
  cases x
  simp only [padicRatMul, padicRatInv, padicRatOne, Int.add_left_neg, padicUnitMul_inv_left]

private theorem padicRatMul_cancel_left {p : ℕ} (hp : p.Prime) {x y z : PadicRatNz p}
    (h : padicRatMul hp x y = padicRatMul hp x z) : y = z := by
  have h1 := congrArg (padicRatMul hp (padicRatInv hp x)) h
  rw [← padicRatMul_assoc, ← padicRatMul_assoc, padicRatMul_inv_left,
    padicRatMul_one_left, padicRatMul_one_left] at h1
  exact h1

private def padicRatNPow {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : ℕ → PadicRatNz p
  | 0 => padicRatOne hp
  | n + 1 => padicRatMul hp (padicRatNPow hp x n) x

private theorem padicRatNPow_add {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) (m n : ℕ) :
    padicRatNPow hp x (m + n) = padicRatMul hp (padicRatNPow hp x m) (padicRatNPow hp x n) := by
  induction n with
  | zero => simp [padicRatNPow, padicRatMul_one_right]
  | succ n ih =>
    rw [← Nat.add_assoc, padicRatNPow, ih, padicRatNPow, padicRatMul_assoc]

private theorem padicRatNPow_inv_cancel {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) (n : ℕ) :
    padicRatMul hp (padicRatNPow hp x n) (padicRatNPow hp (padicRatInv hp x) n) = padicRatOne hp := by
  induction n with
  | zero => exact padicRatMul_one_left hp _
  | succ n ih =>
    simp only [padicRatNPow]
    rw [padicRatMul_assoc, ← padicRatMul_assoc hp x (padicRatNPow hp (padicRatInv hp x) n),
      padicRatMul_comm hp x _, padicRatMul_assoc, padicRatMul_inv_right, padicRatMul_one_right, ih]

private def padicRatZPow {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : ℤ → PadicRatNz p
  | Int.ofNat n => padicRatNPow hp x n
  | Int.negSucc n => padicRatNPow hp (padicRatInv hp x) (n + 1)

private theorem padicRatZPow_add {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) (a b : ℤ) :
    padicRatZPow hp x (a + b) = padicRatMul hp (padicRatZPow hp x a) (padicRatZPow hp x b) := by
  have hcancel_nat : ∀ m n : ℕ,
      padicRatZPow hp x ((m : ℤ) - (n : ℤ)) =
        padicRatMul hp (padicRatNPow hp x m) (padicRatNPow hp (padicRatInv hp x) n) := by
    intro m n
    rcases Decidable.em (n ≤ m) with h | h
    · have hsub : (m : ℤ) - (n : ℤ) = Int.ofNat (m - n) := by
        change (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ); omega
      rw [hsub, padicRatZPow]
      have hm : m = (m - n) + n := by omega
      conv_rhs => rw [hm, padicRatNPow_add, padicRatMul_assoc, padicRatNPow_inv_cancel, padicRatMul_one_right]
    · have hsub : (m : ℤ) - (n : ℤ) = Int.negSucc (n - m - 1) := by omega
      rw [hsub, padicRatZPow]
      have hn : n = m + (n - m - 1 + 1) := by omega
      conv_rhs => rw [hn, padicRatNPow_add, ← padicRatMul_assoc, padicRatNPow_inv_cancel, padicRatMul_one_left]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact padicRatNPow_add hp x m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        change (m : ℤ) + Int.negSucc n = _; omega
      rw [heq]
      exact hcancel_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        change Int.negSucc m + (n : ℤ) = _; omega
      rw [heq, hcancel_nat n (m + 1)]
      exact padicRatMul_comm hp _ _
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq, padicRatZPow, padicRatZPow, padicRatZPow]
      have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hidx, padicRatNPow_add]

/-! ## Section 3: Part 1 — Continuous Unramified Galois Characters `ℤ̂ → ℚ_p^×` -/

private theorem contUnramChar_val_zero {p : ℕ} (hp : p.Prime) (χ : ContUnramChar p hp) :
    (χ.toFun frobGeom).val = 0 := by
  obtain ⟨m, hm, hcont⟩ := χ.cont 0
  have hmul : ∀ k : ℕ, (χ.toFun (zhatIntCast (-(k : ℤ)))).val = (k : ℤ) * (χ.toFun frobGeom).val := by
    intro k
    induction k with
    | zero =>
      change (χ.toFun (zhatIntCast 0)).val = 0 * (χ.toFun frobGeom).val
      rw [zhatIntCast_zero, χ.map_zero, Int.zero_mul]
      rfl
    | succ k ih =>
      have hsplit : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) := by omega
      rw [hsplit, zhatIntCast_add, χ.map_add]
      change (χ.toFun (zhatIntCast (-(k : ℤ)))).val + (χ.toFun frobGeom).val =
        ((k + 1 : ℕ) : ℤ) * (χ.toFun frobGeom).val
      rw [ih]
      have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
  have hz0 : (zhatIntCast (-(m : ℤ))).val m hm = 0 := by
    change ((-(m : ℤ)) % (m : ℤ)).toNat = 0
    have hmod : (-(m : ℤ)) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩
    rw [hmod]
    rfl
  have hval0 : (χ.toFun (zhatIntCast (-(m : ℤ)))).val = 0 := (hcont _ hz0).1
  rw [hmul m] at hval0
  have hmZ : (m : ℤ) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hval0 with h | h
  · exact absurd h hmZ
  · exact h

private def mkUnramChar {p : ℕ} (hp : p.Prime) (u : PadicUnit p) : ContUnramChar p hp :=
  let v := padicUnitInv hp u
  { toFun := fun z =>
      ⟨0,
        { digit := fun k => v.digit k ^ (z.val (phiPow p k) (phiPow_pos hp k)) % p ^ k
          lt := fun k => Nat.mod_lt _ (Nat.pow_pos hp.pos)
          compat := fun k => by
            cases k with
            | zero => simp [Nat.mod_one]
            | succ k =>
              have hdiv : phiPow p (k + 1) ∣ phiPow p (k + 2) := phiPow_dvd_succ p (k + 1)
              have hzeq : z.val (phiPow p (k + 2)) (phiPow_pos hp (k + 2)) % phiPow p (k + 1) =
                  z.val (phiPow p (k + 1)) (phiPow_pos hp (k + 1)) :=
                z.compat (phiPow p (k + 1)) (phiPow p (k + 2))
                  (phiPow_pos hp (k + 1)) (phiPow_pos hp (k + 2)) hdiv
              rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ (k + 1)))]
              have hbase : v.digit (k + 2) % p ^ (k + 1) = v.digit (k + 1) % p ^ (k + 1) := by
                rw [v.compat (k + 1), Nat.mod_eq_of_lt (v.lt (k + 1))]
              rw [pow_mod_eq_of_mod_eq hbase]
              exact pow_mod_congr_exp hp (padicUnit_coprime_digit v (by omega))
                (by rw [hzeq, Nat.mod_eq_of_lt (z.lt _ _)])
          coprime := by
            rw [Nat.pow_one, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
            exact v.coprime.pow_left _ }⟩
    map_zero := by
      change (⟨0, _⟩ : PadicRatNz p) = ⟨0, padicUnitOne hp⟩
      congr 1
    map_add := fun x y => by
      change (⟨0, _⟩ : PadicRatNz p) = ⟨0 + 0, _⟩
      congr 1
      apply padicUnit_ext
      intro k
      change v.digit k ^ ((x.val (phiPow p k) (phiPow_pos hp k) +
          y.val (phiPow p k) (phiPow_pos hp k)) % phiPow p k) % p ^ k =
        (v.digit k ^ x.val (phiPow p k) (phiPow_pos hp k) % p ^ k *
          (v.digit k ^ y.val (phiPow p k) (phiPow_pos hp k) % p ^ k)) % p ^ k
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
      cases k with
      | zero => simp [Nat.mod_one]
      | succ k =>
        exact pow_mod_congr_exp hp (padicUnit_coprime_digit v (by omega)) (Nat.mod_mod _ _)
    cont := fun k => by
      refine ⟨phiPow p k, phiPow_pos hp k, fun x hx => ⟨rfl, ?_⟩⟩
      change v.digit k ^ x.val (phiPow p k) (phiPow_pos hp k) % p ^ k = 1 % p ^ k
      rw [hx, Nat.pow_zero] }

private theorem mkUnramChar_frobGeom {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    (mkUnramChar hp u).toFun frobGeom = ⟨0, u⟩ := by
  change (⟨0, _⟩ : PadicRatNz p) = ⟨0, u⟩
  congr 1
  apply padicUnit_ext
  intro k
  let v := padicUnitInv hp u
  have hv_inv : padicUnitMul hp v u = padicUnitOne hp := padicUnitMul_inv_left hp u
  cases k with
  | zero =>
    have hu0 : u.digit 0 = 0 := by have := u.lt 0; simp at this; exact this
    simp [hu0, Nat.mod_one]
  | succ k =>
    have hpos : 0 < phiPow p (k + 1) := phiPow_pos hp (k + 1)
    have hfrob : frobGeom.val (phiPow p (k + 1)) hpos = phiPow p (k + 1) - 1 := by
      change ((-1 : ℤ) % (phiPow p (k + 1) : ℤ)).toNat = phiPow p (k + 1) - 1
      have hmod : (-1 : ℤ) % (phiPow p (k + 1) : ℤ) = (phiPow p (k + 1) : ℤ) - 1 := by
        have h1 : (-1 : ℤ) = (phiPow p (k + 1) : ℤ) * (-1) + ((phiPow p (k + 1) : ℤ) - 1) := by omega
        conv_lhs => rw [h1, Int.mul_add_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      omega
    change v.digit (k + 1) ^ frobGeom.val (phiPow p (k + 1)) hpos % p ^ (k + 1) = u.digit (k + 1)
    rw [hfrob]
    have hvu : (v.digit (k + 1) * u.digit (k + 1)) % p ^ (k + 1) = 1 % p ^ (k + 1) :=
      congrArg (fun w => w.digit (k + 1)) hv_inv
    have hveul : (v.digit (k + 1) ^ (phiPow p (k + 1) - 1) * v.digit (k + 1)) % p ^ (k + 1) =
        1 % p ^ (k + 1) := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact euler_prime_pow hp (k + 1) (v.digit (k + 1)) (padicUnit_coprime_digit v (by omega))
    calc v.digit (k + 1) ^ (phiPow p (k + 1) - 1) % p ^ (k + 1)
        = (v.digit (k + 1) ^ (phiPow p (k + 1) - 1) * (1 % p ^ (k + 1))) % p ^ (k + 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
      _ = (v.digit (k + 1) ^ (phiPow p (k + 1) - 1) *
            ((v.digit (k + 1) * u.digit (k + 1)) % p ^ (k + 1))) % p ^ (k + 1) := by
          rw [hvu]
      _ = ((v.digit (k + 1) ^ (phiPow p (k + 1) - 1) * v.digit (k + 1)) % p ^ (k + 1) *
            u.digit (k + 1)) % p ^ (k + 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
          conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (1 % p ^ (k + 1) * u.digit (k + 1)) % p ^ (k + 1) := by
          rw [hveul]
      _ = u.digit (k + 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (u.lt (k + 1))]

private theorem contUnramChar_eq_on_int {p : ℕ} (hp : p.Prime)
    (χ₁ χ₂ : ContUnramChar p hp) (hfrob : χ₁.toFun frobGeom = χ₂.toFun frobGeom) (n : ℤ) :
    χ₁.toFun (zhatIntCast n) = χ₂.toFun (zhatIntCast n) := by
  have hneg : ∀ k : ℕ, χ₁.toFun (zhatIntCast (-(k : ℤ))) = χ₂.toFun (zhatIntCast (-(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      change χ₁.toFun (zhatIntCast 0) = χ₂.toFun (zhatIntCast 0)
      rw [zhatIntCast_zero, χ₁.map_zero, χ₂.map_zero]
    | succ k ih =>
      have hsplit : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) := by omega
      rw [hsplit, zhatIntCast_add, χ₁.map_add, χ₂.map_add, ih]
      change padicRatMul hp (χ₂.toFun (zhatIntCast (-(k : ℤ)))) (χ₁.toFun frobGeom) =
        padicRatMul hp (χ₂.toFun (zhatIntCast (-(k : ℤ)))) (χ₂.toFun frobGeom)
      rw [hfrob]
  cases n with
  | ofNat k =>
    have hsum : padicRatMul hp (χ₁.toFun (zhatIntCast (-(k : ℤ)))) (χ₁.toFun (zhatIntCast (k : ℤ))) =
        padicRatMul hp (χ₁.toFun (zhatIntCast (-(k : ℤ)))) (χ₂.toFun (zhatIntCast (k : ℤ))) := by
      have h1 : padicRatMul hp (χ₁.toFun (zhatIntCast (-(k : ℤ)))) (χ₁.toFun (zhatIntCast (k : ℤ))) =
          padicRatOne hp := by
        rw [← χ₁.map_add, ← zhatIntCast_add, Int.add_left_neg, zhatIntCast_zero, χ₁.map_zero]
      have h2 : padicRatMul hp (χ₂.toFun (zhatIntCast (-(k : ℤ)))) (χ₂.toFun (zhatIntCast (k : ℤ))) =
          padicRatOne hp := by
        rw [← χ₂.map_add, ← zhatIntCast_add, Int.add_left_neg, zhatIntCast_zero, χ₂.map_zero]
      rw [h1, hneg k, h2]
    exact padicRatMul_cancel_left hp hsum
  | negSucc k =>
    have heq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [heq]
    exact hneg (k + 1)

private theorem contUnramChar_unique {p : ℕ} (hp : p.Prime)
    (χ₁ χ₂ : ContUnramChar p hp) (hfrob : χ₁.toFun frobGeom = χ₂.toFun frobGeom) (z : ZHat) :
    χ₁.toFun z = χ₂.toFun z := by
  have hval_and_digit : ∀ k : ℕ,
      (χ₁.toFun z).val = (χ₂.toFun z).val ∧
      (χ₁.toFun z).unit.digit k = (χ₂.toFun z).unit.digit k := by
    intro k
    obtain ⟨m₁, hm₁, hcont₁⟩ := χ₁.cont k
    obtain ⟨m₂, hm₂, hcont₂⟩ := χ₂.cont k
    let m := m₁ * m₂
    have hm : 0 < m := Nat.mul_pos hm₁ hm₂
    let r : ℕ := z.val m hm
    let y : ZHat := zhatSub z (zhatIntCast (r : ℤ))
    have hym : y.val m hm = 0 := by
      change (z.val m hm + (m - (((r : ℤ) % (m : ℤ)).toNat))) % m = 0
      have hrlt : r < m := z.lt m hm
      have hrmod : ((r : ℤ) % (m : ℤ)).toNat = r := by
        have h1 : (r : ℤ) % (m : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1]; rfl
      rw [hrmod]
      have hsum : r + (m - r) = m := by omega
      change (r + (m - r)) % m = 0
      rw [hsum, Nat.mod_self]
    have hy1 : y.val m₁ hm₁ = 0 := by
      rw [← y.compat m₁ m hm₁ hm ⟨m₂, rfl⟩, hym, Nat.zero_mod]
    have hy2 : y.val m₂ hm₂ = 0 := by
      rw [← y.compat m₂ m hm₂ hm ⟨m₁, Nat.mul_comm m₁ m₂⟩, hym, Nat.zero_mod]
    have hc1 := hcont₁ y hy1
    have hc2 := hcont₂ y hy2
    have hsplit : z = zhatAdd (zhatIntCast (r : ℤ)) y := (zhatAdd_sub_cancel z (zhatIntCast (r : ℤ))).symm
    have hint : χ₁.toFun (zhatIntCast (r : ℤ)) = χ₂.toFun (zhatIntCast (r : ℤ)) :=
      contUnramChar_eq_on_int hp χ₁ χ₂ hfrob (r : ℤ)
    rw [hsplit, χ₁.map_add, χ₂.map_add, hint]
    constructor
    · change (χ₂.toFun (zhatIntCast (r : ℤ))).val + (χ₁.toFun y).val =
        (χ₂.toFun (zhatIntCast (r : ℤ))).val + (χ₂.toFun y).val
      rw [hc1.1, hc2.1]
    · change ((χ₂.toFun (zhatIntCast (r : ℤ))).unit.digit k * (χ₁.toFun y).unit.digit k) % p ^ k =
        ((χ₂.toFun (zhatIntCast (r : ℤ))).unit.digit k * (χ₂.toFun y).unit.digit k) % p ^ k
      rw [hc1.2, hc2.2]
  have hv : (χ₁.toFun z).val = (χ₂.toFun z).val := (hval_and_digit 0).1
  have hu : (χ₁.toFun z).unit = (χ₂.toFun z).unit :=
    padicUnit_ext fun k => (hval_and_digit k).2
  cases h1 : χ₁.toFun z
  cases h2 : χ₂.toFun z
  rw [h1, h2] at hv hu
  dsimp only at hv hu
  rw [hv, hu]

/-! ## Section 4: Parts 2 & 3 — Unramified Weil Characters & Continuous Extension Criterion -/

private def mkWeilChar {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : WeilUnramChar p hp where
  toFun n := padicRatZPow hp x (-n)
  map_zero := rfl
  map_add a b := by
    have hneg : -(a + b) = -a + -b := by omega
    rw [hneg, padicRatZPow_add]

private theorem mkWeilChar_neg_one {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) :
    (mkWeilChar hp x).toFun (-1) = x := by
  change padicRatNPow hp x 1 = x
  exact padicRatMul_one_left hp x

private theorem weilUnramChar_unique {p : ℕ} (hp : p.Prime)
    (χ₁ χ₂ : WeilUnramChar p hp) (hneg1 : χ₁.toFun (-1) = χ₂.toFun (-1)) (n : ℤ) :
    χ₁.toFun n = χ₂.toFun n := by
  have hneg : ∀ k : ℕ, χ₁.toFun (-(k : ℤ)) = χ₂.toFun (-(k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      change χ₁.toFun 0 = χ₂.toFun 0
      rw [χ₁.map_zero, χ₂.map_zero]
    | succ k ih =>
      have hsplit : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) := by omega
      rw [hsplit, χ₁.map_add, χ₂.map_add, ih, hneg1]
  cases n with
  | ofNat k =>
    have hsum : padicRatMul hp (χ₁.toFun (-(k : ℤ))) (χ₁.toFun (k : ℤ)) =
        padicRatMul hp (χ₁.toFun (-(k : ℤ))) (χ₂.toFun (k : ℤ)) := by
      have h1 : padicRatMul hp (χ₁.toFun (-(k : ℤ))) (χ₁.toFun (k : ℤ)) = padicRatOne hp := by
        rw [← χ₁.map_add, Int.add_left_neg, χ₁.map_zero]
      have h2 : padicRatMul hp (χ₂.toFun (-(k : ℤ))) (χ₂.toFun (k : ℤ)) = padicRatOne hp := by
        rw [← χ₂.map_add, Int.add_left_neg, χ₂.map_zero]
      rw [h1, hneg k, h2]
    exact padicRatMul_cancel_left hp hsum
  | negSucc k =>
    have heq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [heq]
    exact hneg (k + 1)

private theorem part1 (p : ℕ) (hp : p.Prime) :
    (∀ χ : ContUnramChar p hp, (χ.toFun frobGeom).val = 0) ∧
    (∀ u : PadicUnit p,
      ∃ χ : ContUnramChar p hp,
        χ.toFun frobGeom = ⟨0, u⟩ ∧
        ∀ χ' : ContUnramChar p hp,
          χ'.toFun frobGeom = ⟨0, u⟩ → ∀ z : ZHat, χ'.toFun z = χ.toFun z) := by
  refine ⟨fun χ => contUnramChar_val_zero hp χ, fun u => ?_⟩
  refine ⟨mkUnramChar hp u, mkUnramChar_frobGeom hp u, fun χ' hχ' z => ?_⟩
  exact contUnramChar_unique hp χ' (mkUnramChar hp u) (by rw [hχ', mkUnramChar_frobGeom]) z

private theorem part2 (p : ℕ) (hp : p.Prime) (x : PadicRatNz p) :
    (∃ χW : WeilUnramChar p hp,
      χW.toFun (-1) = x ∧
      ∀ χW' : WeilUnramChar p hp,
        χW'.toFun (-1) = x → ∀ n : ℤ, χW'.toFun n = χW.toFun n) ∧
    (∀ χW : WeilUnramChar p hp, χW.toFun (-1) = x →
      ((∃ χ : ContUnramChar p hp, ∀ n : ℤ, χ.toFun (zhatIntCast n) = χW.toFun n) ↔
        x.val = 0)) := by
  refine ⟨⟨mkWeilChar hp x, mkWeilChar_neg_one hp x, fun χW' hχW' n =>
      weilUnramChar_unique hp χW' (mkWeilChar hp x) (by rw [hχW', mkWeilChar_neg_one]) n⟩, ?_⟩
  intro χW hχW
  constructor
  · rintro ⟨χ, hχ⟩
    have hfrob : χ.toFun frobGeom = x := by
      change χ.toFun (zhatIntCast (-1)) = x
      rw [hχ (-1), hχW]
    rw [← hfrob]
    exact contUnramChar_val_zero hp χ
  · intro hx0
    let χ : ContUnramChar p hp := mkUnramChar hp x.unit
    refine ⟨χ, fun n => ?_⟩
    let χRestr : WeilUnramChar p hp :=
      { toFun := fun k => χ.toFun (zhatIntCast k)
        map_zero := by rw [zhatIntCast_zero, χ.map_zero]
        map_add := fun a b => by rw [zhatIntCast_add, χ.map_add] }
    have hneg1 : χRestr.toFun (-1) = χW.toFun (-1) := by
      change χ.toFun frobGeom = χW.toFun (-1)
      rw [mkUnramChar_frobGeom hp x.unit, hχW]
      cases x
      dsimp only at hx0
      rw [hx0]
    exact weilUnramChar_unique hp χRestr χW hneg1 n

private theorem part3 (p : ℕ) (hp : p.Prime) :
    (∃ χW : WeilUnramChar p hp, χW.toFun (-1) = ⟨1, padicUnitOne hp⟩) ∧
    ¬ ∃ χ : ContUnramChar p hp, χ.toFun frobGeom = ⟨1, padicUnitOne hp⟩ := by
  refine ⟨⟨mkWeilChar hp ⟨1, padicUnitOne hp⟩, mkWeilChar_neg_one hp _⟩, ?_⟩
  rintro ⟨χ, hχ⟩
  have h0 := contUnramChar_val_zero hp χ
  rw [hχ] at h0
  dsimp only at h0
  omega

end OMA.P_mo_275360

theorem OMA.solution : type_of% @OMA.S_mo_275360.main :=
  ⟨OMA.P_mo_275360.part1, OMA.P_mo_275360.part2, OMA.P_mo_275360.part3⟩
