import OMAStatements.S_mo_340152

/-!
# Proof of `OMA.S_mo_340152.main`

Complete constructive proof in pure `Mathlib.Init` (zero `Classical.choice`):
1. Elementary prime divisibility, Pascal binomial identity, Fermat's Little
   Theorem, and Euler's theorem modulo prime powers `p^n`.
2. Concrete `p`-adic unit inverse, power homomorphism, and profinite continuity
   of unramified Galois characters `χ_α : ℤ̂ → ℤ_p^×`.
3. Rational non-Weil counterexample (`α = ℓ ∈ ℤ_p^×` for any prime `ℓ ≠ p`).
4. Full first-principles proof of the `p`-adic Liouville transcendence theorem
   for `α_p = 1 + ∑_{k=1}^∞ p^{k!} ∈ ℤ_p^×`.
-/

namespace OMA.S_mo_340152

/-! ### Part 1: Prime Divisibility, Binomial Identity, and Euler's Theorem mod `p^n` -/

private theorem pow_pos_two_le {p : Nat} (hp : 2 ≤ p) (n : Nat) : 0 < p ^ n :=
  Nat.pow_pos (by omega : 0 < p)

private theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrimeNat p) (hnd : ¬ p ∣ a) :
    Nat.gcd a p = 1 := by
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hdvd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_left a p

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime a p := prime_coprime_of_not_dvd hp ha
    exact hcop.symm.dvd_of_dvd_mul_left h

private theorem prime_dvd_pow {p a m : Nat} (hp : IsPrimeNat p) (h : p ∣ a ^ m) :
    p ∣ a := by
  induction m with
  | zero =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have hp2 := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with hk | ha
    · exact ih hk
    · exact ha

private theorem prime_not_dvd_other {p l : Nat} (hp : IsPrimeNat p) (hl : IsPrimeNat l)
    (hne : p ≠ l) : ¬ p ∣ l := by
  intro hd
  rcases hl.2 p hd with h1 | heq
  · have := hp.1; omega
  · exact hne heq

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m
      induction m with
      | zero =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' => rfl
      | succ m' ihm =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' =>
          simp only [binom]
          rw [ihm r' (by omega), ihm (r' + 1) (by omega)]
    simp only [binom, ih, hgt k (k + 1) (Nat.lt_succ_self k)]

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change binom k 0 + binom k 1 = k + 1
    rw [binom, ih]
    omega

private theorem binom_mul_identity (m k : Nat) :
    (m + 1) * binom m k = (k + 1) * binom (m + 1) (k + 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' => simp [binom]
  | succ m ih =>
    cases k with
    | zero =>
      change (m + 2) * binom (m + 1) 0 = 1 * binom (m + 2) 1
      rw [binom, binom_one]
      omega
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have hrec : binom (m + 2) (k' + 2) = binom (m + 1) (k' + 1) + binom (m + 1) (k' + 2) := rfl
      have hrec2 : binom (m + 1) (k' + 1) = binom m k' + binom m (k' + 1) := rfl
      rw [hrec, Nat.mul_add]
      have hstep : (k' + 2) * binom (m + 1) (k' + 1) =
          (k' + 1) * binom (m + 1) (k' + 1) + binom (m + 1) (k' + 1) := by
        exact Nat.succ_mul (k' + 1) (binom (m + 1) (k' + 1))
      rw [hstep, ← h1, ← h2, hrec2]
      have ha : (m + 1 + 1) * (binom m k' + binom m (k' + 1)) =
          (m + 1) * binom m k' + binom m k' + ((m + 1) * binom m (k' + 1) + binom m (k' + 1)) := by
        rw [Nat.mul_add, Nat.succ_mul (m + 1), Nat.succ_mul (m + 1)]
      omega

private theorem prime_dvd_binom {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      have hid := binom_mul_identity m j
      have hdvd : m + 1 ∣ (j + 1) * binom (m + 1) (j + 1) := ⟨binom m j, hid.symm⟩
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · exfalso
        have hle : m + 1 ≤ j + 1 := Nat.le_of_dvd (by omega) h1
        omega
      · exact h2

private def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    c * sumRange n f = sumRange n (fun k => c * f k) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    change sumRange (m + 1) f + f (m + 1) = f 0 + (sumRange m (fun k => f (k + 1)) + f (m + 1))
    rw [ih]
    omega

private theorem sumRange_dvd {d n : Nat} {f : Nat → Nat} (h : ∀ k, k < n → d ∣ f k) :
    d ∣ sumRange n f := by
  induction n with
  | zero => exact Nat.dvd_zero d
  | succ m ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

private theorem add_pow_eq_binom_sum (a b n : Nat) :
    (a + b) ^ n = sumRange (n + 1) (fun k => binom n k * a ^ k * b ^ (n - k)) := by
  induction n with
  | zero => simp [sumRange, binom]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_comm _ (a + b), Nat.add_mul,
      sumRange_mul_left a (m + 1), sumRange_mul_left b (m + 1)]
    rw [sumRange_shift (m + 1) (fun k => binom (m + 1) k * a ^ k * b ^ (m + 1 - k))]
    have h0r : binom (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0) = b ^ (m + 1) := by
      simp [binom]
    rw [h0r]
    rw [sumRange_shift m (fun k => b * (binom m k * a ^ k * b ^ (m - k)))]
    have h0l : b * (binom m 0 * a ^ 0 * b ^ (m - 0)) = b ^ (m + 1) := by
      simp only [binom, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h0l]
    have hsplit : sumRange (m + 1)
        (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
        sumRange m (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m - k)) +
        a ^ (m + 1) := by
      change sumRange m (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) +
          binom (m + 1) (m + 1) * a ^ (m + 1) * b ^ (m + 1 - (m + 1)) = _
      rw [binom_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      have hsubeq : (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
          (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m - k)) := by
        funext k
        rw [Nat.add_sub_add_right]
      rw [hsubeq]
    rw [hsplit]
    have hleft : sumRange (m + 1) (fun k => a * (binom m k * a ^ k * b ^ (m - k))) =
        sumRange m (fun k => a * (binom m k * a ^ k * b ^ (m - k))) + a ^ (m + 1) := by
      change sumRange m (fun k => a * (binom m k * a ^ k * b ^ (m - k))) +
          a * (binom m m * a ^ m * b ^ (m - m)) = _
      rw [binom_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.pow_succ,
        Nat.mul_comm]
    rw [hleft]
    have hmid : sumRange m (fun k => a * (binom m k * a ^ k * b ^ (m - k))) +
        sumRange m (fun k => b * (binom m (k + 1) * a ^ (k + 1) * b ^ (m - (k + 1)))) =
        sumRange m (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m - k)) := by
      rw [← sumRange_add]
      have hterm : ∀ k, k < m →
          a * (binom m k * a ^ k * b ^ (m - k)) +
          b * (binom m (k + 1) * a ^ (k + 1) * b ^ (m - (k + 1))) =
          binom (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m - k) := by
        intro k hk
        have h1 : a * (binom m k * a ^ k * b ^ (m - k)) =
            binom m k * a ^ (k + 1) * b ^ (m - k) := by
          rw [Nat.pow_succ]
          have : a * (binom m k * a ^ k) = binom m k * (a ^ k * a) := by
            rw [Nat.mul_comm a (binom m k * a ^ k), Nat.mul_assoc]
          rw [← Nat.mul_assoc, this]
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        have h2 : b * (binom m (k + 1) * a ^ (k + 1) * b ^ (m - (k + 1))) =
            binom m (k + 1) * a ^ (k + 1) * b ^ (m - k) := by
          rw [hsub, Nat.mul_comm b _, Nat.mul_assoc, ← Nat.pow_succ]
        rw [h1, h2, binom, Nat.add_mul, Nat.add_mul]
      have hcong : ∀ r (f g : Nat → Nat), (∀ k, k < r → f k = g k) →
          sumRange r f = sumRange r g := by
        intro r f g hfg
        induction r with
        | zero => rfl
        | succ r' ihr =>
          simp only [sumRange]
          rw [ihr (fun k hk => hfg k (Nat.lt_succ_of_lt hk)), hfg r' (Nat.lt_succ_self r')]
      exact hcong m _ _ hterm
    omega

private theorem freshmans_dream {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [add_pow_eq_binom_sum a 1 p]
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    rw [sumRange_shift (m + 1)]
    have h0 : binom (m + 1) 0 * a ^ 0 * 1 ^ (m + 1 - 0) = 1 := by simp [binom]
    rw [h0]
    change (1 + (sumRange m (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * 1 ^ (m + 1 - (k + 1))) +
        binom (m + 1) (m + 1) * a ^ (m + 1) * 1 ^ (m + 1 - (m + 1)))) % (m + 1) = _
    rw [binom_self, Nat.one_mul, Nat.one_pow, Nat.mul_one]
    have hdvd : m + 1 ∣
        sumRange m (fun k => binom (m + 1) (k + 1) * a ^ (k + 1) * 1 ^ (m + 1 - (k + 1))) := by
      apply sumRange_dvd
      intro k hk
      have hdb : m + 1 ∣ binom (m + 1) (k + 1) := prime_dvd_binom hp (by omega) (by omega)
      exact Nat.dvd_trans hdb (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    have hrearr : 1 + ((m + 1) * q + a ^ (m + 1)) = (a ^ (m + 1) + 1) + (m + 1) * q := by omega
    rw [hrearr, Nat.add_mul_mod_self_left]

private theorem pow_prime_mod_eq {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have := hp.1
    rw [Nat.zero_pow (by omega : 0 < p)]
  | succ n ih =>
    rw [freshmans_dream hp n, Nat.add_mod, ih, ← Nat.add_mod]

private theorem fermat_little {p a : Nat} (hp : IsPrimeNat p) (hcop : Nat.gcd a p = 1) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Nat.gcd_zero_left] at hcop
    omega
  have hpow1 : 1 ≤ a ^ (p - 1) := Nat.pow_pos (by omega : 0 < a)
  have hmod : a ^ p % p = a % p := pow_prime_mod_eq hp a
  have hsplit : a ^ p = a * a ^ (p - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.pow_succ, Nat.mul_comm]
  have hge : a ≤ a ^ p := by
    rw [hsplit]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm) (Nat.mul_le_mul_left a hpow1)
  have hdvd : p ∣ a ^ p - a := by
    have hsub : (a ^ p - a) % p = 0 := by
      have h1 : a ^ p = p * (a ^ p / p) + a ^ p % p := (Nat.div_add_mod (a ^ p) p).symm
      have h2 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
      have hdiv : a / p ≤ a ^ p / p := Nat.div_le_div_right hge
      have heq : a ^ p - a = p * (a ^ p / p - a / p) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [heq, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub
  have hfact : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfact] at hdvd
  have hcop' : Nat.Coprime p a := (Nat.gcd_comm p a).trans hcop
  have hdvd2 : p ∣ a ^ (p - 1) - 1 := hcop'.dvd_of_dvd_mul_left hdvd
  rcases hdvd2 with ⟨q, hq⟩
  have heq : a ^ (p - 1) = 1 + p * q := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < p)]

private theorem lift_pow_prime {p n q : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (q * p ^ n + 1) ^ p % p ^ (n + 1) = 1 := by
  rw [add_pow_eq_binom_sum (q * p ^ n) 1 p]
  cases p with
  | zero => omega
  | succ m =>
    rw [sumRange_shift (m + 1)]
    have h0 : binom (m + 1) 0 * (q * (m + 1) ^ n) ^ 0 * 1 ^ (m + 1 - 0) = 1 := by simp [binom]
    rw [h0]
    have hdvd : (m + 1) ^ (n + 1) ∣
        sumRange (m + 1) (fun k => binom (m + 1) (k + 1) * (q * (m + 1) ^ n) ^ (k + 1) *
          1 ^ (m + 1 - (k + 1))) := by
      apply sumRange_dvd
      intro k _
      cases k with
      | zero =>
        change (m + 1) ^ (n + 1) ∣ binom (m + 1) 1 * (q * (m + 1) ^ n) ^ 1 * 1 ^ (m + 1 - 1)
        rw [binom_one, Nat.pow_one, Nat.one_pow, Nat.mul_one]
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm q ((m + 1) ^ n), ← Nat.mul_assoc,
          Nat.mul_comm (m + 1) ((m + 1) ^ n), Nat.mul_assoc, Nat.mul_comm (m + 1) q,
          ← Nat.mul_assoc]
      | succ j =>
        simp only [Nat.one_pow, Nat.mul_one, Nat.mul_pow, ← Nat.pow_mul]
        have hle : n + 1 ≤ n * (j + 2) := by
          have : n * 2 ≤ n * (j + 2) := Nat.mul_le_mul_left n (by omega)
          omega
        have hpd : (m + 1) ^ (n + 1) ∣ (m + 1) ^ (n * (j + 2)) := Nat.pow_dvd_pow (m + 1) hle
        exact Nat.dvd_trans (Nat.dvd_trans hpd (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_left _ _)
    rcases hdvd with ⟨r, hr⟩
    rw [hr, Nat.add_mul_mod_self_left]
    have hlt : 1 < (m + 1) ^ (n + 1) := by
      have h1 : 2 ≤ (m + 1) ^ 1 := by rw [Nat.pow_one]; omega
      have h2 : (m + 1) ^ 1 ≤ (m + 1) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.mod_eq_of_lt hlt

private theorem euler_prime_pow {p a n : Nat} (hp : IsPrimeNat p) (hcop : Nat.gcd a p = 1)
    (hn : 1 ≤ n) : a ^ totientPow p n % p ^ n = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have htot1 : totientPow p 1 = p - 1 := by
        simp [totientPow]
      rw [htot1, Nat.pow_one]
      exact fermat_little hp hcop
    | succ r =>
      have hm : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have hprev := ih hm
      have htot : totientPow p (r + 2) = totientPow p (r + 1) * p := by
        simp only [totientPow, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change (p - 1) * p ^ (r + 1) = (p - 1) * p ^ r * p
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [htot, Nat.pow_mul]
      have hdiv : a ^ totientPow p (r + 1) =
          (a ^ totientPow p (r + 1) / p ^ (r + 1)) * p ^ (r + 1) + 1 := by
        have h := (Nat.div_add_mod (a ^ totientPow p (r + 1)) (p ^ (r + 1))).symm
        rw [hprev, Nat.mul_comm] at h
        exact h
      rw [hdiv]
      exact lift_pow_prime hp.1 hm

/-! ### Part 2: `PadicInt` Power Homomorphism, Constructive Inverse, and Continuity -/

private theorem padic_ext {p : Nat} {x y : PadicInt p} (h : ∀ n, x.digit n = y.digit n) :
    x = y := by
  cases x; cases y
  simp only [PadicInt.mk.injEq]
  exact funext h

private theorem pow_of_mod_one {a k m : Nat} (h : a % m = 1) : a ^ k % m = 1 % m := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h, Nat.mul_one, Nat.mod_mod]

private theorem zPow_digit {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) (k n : Nat) :
    (zPow hp x k).digit n = (x.digit n) ^ k % p ^ n := by
  induction k with
  | zero => simp [zPow, zOne, zOfNat]
  | succ j ih =>
    simp only [zPow, zMul, ih, Nat.pow_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem zPow_add {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) (a b : Nat) :
    zPow hp x (a + b) = zMul hp (zPow hp x a) (zPow hp x b) := by
  apply padic_ext
  intro n
  simp only [zMul, zPow_digit, Nat.pow_add]
  rw [← Nat.mul_mod]

private theorem padic_digit_mod_p {p : Nat} (x : PadicInt p) (n : Nat) (hn : 1 ≤ n) :
    x.digit n % p = x.digit 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hlt : x.digit 1 < p ^ 1 := x.lt_pow 1
      rw [Nat.pow_one] at hlt
      exact Nat.mod_eq_of_lt hlt
    | succ r =>
      have hdvd : p ∣ p ^ (r + 1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left p (p ^ r)
      rcases hdvd with ⟨q, hq⟩
      have hmod : (x.digit (r + 2) % p ^ (r + 1)) % p = x.digit (r + 2) % p := by
        rw [hq]
        exact Nat.mod_mul_right_mod (x.digit (r + 2)) p q
      rw [← hmod, x.compat (r + 1)]
      exact ih (Nat.succ_le_succ (Nat.zero_le r))

private theorem padic_unit_gcd_digit {p : Nat} (x : PadicInt p) (hx : IsPadicUnit p x)
    (n : Nat) (hn : 1 ≤ n) : Nat.gcd (x.digit n) p = 1 := by
  have h1 : Nat.gcd (x.digit n % p) p = Nat.gcd (x.digit n) p := by
    rw [← Nat.gcd_rec p (x.digit n), Nat.gcd_comm]
  rw [← h1, padic_digit_mod_p x n hn]
  exact hx

private theorem totientPow_pos {p : Nat} (hp : 2 ≤ p) (n : Nat) : 0 < totientPow p n := by
  cases n with
  | zero => simp [totientPow]
  | succ m =>
    simp only [totientPow, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact Nat.mul_pos (by omega) (pow_pos_two_le hp m)

private theorem zPow_periodic {p : Nat} (hp : IsPrimeNat p) (x : PadicInt p)
    (hx : IsPadicUnit p x) (n : Nat) (hn : 1 ≤ n) (a b : Nat)
    (hab : a % totientPow p n = b % totientPow p n) :
    (zPow hp.1 x a).digit n = (zPow hp.1 x b).digit n := by
  have hred : ∀ k : Nat, (zPow hp.1 x k).digit n =
      (x.digit n) ^ (k % totientPow p n) % p ^ n := by
    intro k
    rw [zPow_digit]
    have hdiv : k = totientPow p n * (k / totientPow p n) + k % totientPow p n :=
      (Nat.div_add_mod k (totientPow p n)).symm
    conv => lhs; rw [hdiv]
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
    have heul : (x.digit n) ^ totientPow p n % p ^ n = 1 :=
      euler_prime_pow hp (padic_unit_gcd_digit x hx n hn) hn
    rw [pow_of_mod_one heul, ← Nat.mul_mod, Nat.one_mul]
  rw [hred a, hred b, hab]

private def zInv {p : Nat} (hp : IsPrimeNat p) (x : PadicInt p) (hx : IsPadicUnit p x) :
    PadicInt p where
  digit := fun n => if n = 0 then 0 else (x.digit n) ^ (totientPow p n - 1) % p ^ n
  lt_pow := fun n => by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact Nat.mod_lt _ (pow_pos_two_le hp.1 (m + 1))
  compat := fun n => by
    cases n with
    | zero => simp [Nat.mod_one]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Nat.pow_succ, Nat.mod_mul_right_mod]
      have hbase : (x.digit (m + 2)) ^ (totientPow p (m + 2) - 1) % p ^ (m + 1) =
          (x.digit (m + 1)) ^ (totientPow p (m + 2) - 1) % p ^ (m + 1) := by
        have hmodpow : ∀ a b k d : Nat, a % d = b % d → a ^ k % d = b ^ k % d := by
          intro a b k d hab
          induction k with
          | zero => rfl
          | succ j ihj => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihj, hab, ← Nat.mul_mod]
        exact hmodpow _ _ _ _ (by rw [x.compat (m + 1), Nat.mod_eq_of_lt (x.lt_pow (m + 1))])
      rw [hbase]
      have htot : totientPow p (m + 2) = totientPow p (m + 1) * p := by
        simp only [totientPow, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change (p - 1) * p ^ (m + 1) = (p - 1) * p ^ m * p
        rw [Nat.pow_succ, Nat.mul_assoc]
      have htp : 1 ≤ totientPow p (m + 1) := totientPow_pos hp.1 (m + 1)
      have hp2 := hp.1
      have hsplit : totientPow p (m + 2) - 1 =
          totientPow p (m + 1) * (p - 1) + (totientPow p (m + 1) - 1) := by
        rw [htot]
        have h1 : totientPow p (m + 1) * p =
            totientPow p (m + 1) * (p - 1) + totientPow p (m + 1) := by
          calc totientPow p (m + 1) * p
              = totientPow p (m + 1) * ((p - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
            _ = totientPow p (m + 1) * (p - 1) + totientPow p (m + 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hsplit, Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
      have heul : (x.digit (m + 1)) ^ totientPow p (m + 1) % p ^ (m + 1) = 1 :=
        euler_prime_pow hp (padic_unit_gcd_digit x hx (m + 1) (by omega)) (by omega)
      rw [pow_of_mod_one heul, ← Nat.mul_mod, Nat.one_mul]

private theorem zMul_zInv {p : Nat} (hp : IsPrimeNat p) (x : PadicInt p)
    (hx : IsPadicUnit p x) :
    zMul hp.1 x (zInv hp x hx) = zOne p hp.1 ∧
    zMul hp.1 (zInv hp x hx) x = zOne p hp.1 := by
  have hleft : zMul hp.1 x (zInv hp x hx) = zOne p hp.1 := by
    apply padic_ext
    intro n
    cases n with
    | zero =>
      simp only [zMul, zOne, zOfNat, Nat.pow_zero, Nat.mod_one]
    | succ m =>
      simp only [zMul, zInv, zOne, zOfNat, Nat.succ_ne_zero, ↓reduceIte]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have htp : 1 ≤ totientPow p (m + 1) := totientPow_pos hp.1 (m + 1)
      have hpow : x.digit (m + 1) * (x.digit (m + 1)) ^ (totientPow p (m + 1) - 1) =
          (x.digit (m + 1)) ^ totientPow p (m + 1) := by
        conv => rhs; rw [← Nat.sub_add_cancel htp, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, euler_prime_pow hp (padic_unit_gcd_digit x hx (m + 1) (by omega)) (by omega)]
      have hlt : 1 < p ^ (m + 1) := by
        have hp2 := hp.1
        have h1 : p ^ 1 ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_one] at h1
        omega
      exact (Nat.mod_eq_of_lt hlt).symm
  have hcomm : zMul hp.1 (zInv hp x hx) x = zMul hp.1 x (zInv hp x hx) := by
    apply padic_ext
    intro n
    simp only [zMul, Nat.mul_comm]
  exact ⟨hleft, hcomm.trans hleft⟩

private theorem part1_unit_continuous {p : Nat} (hp : IsPrimeNat p) (x : PadicInt p)
    (hx : IsPadicUnit p x) :
    IsWeaklyAdmissibleUnit p x ∧ IsContinuousUnramChar hp.1 x := by
  refine ⟨hx, ?_, ?_, ?_⟩
  · exact zPow_add hp.1 x
  · exact ⟨zInv hp x hx, zMul_zInv hp x hx⟩
  · exact zPow_periodic hp x hx

/-! ### Part 3: Concrete Rational Counterexample (`ℓ ≠ p`) -/

private theorem part2_rational_counterexample {p l : Nat} (hp : IsPrimeNat p) (hl : IsPrimeNat l)
    (hne : p ≠ l) :
    IsWeaklyAdmissibleUnit p (zOfNat p hp.1 l) ∧
    IsContinuousUnramChar hp.1 (zOfNat p hp.1 l) ∧
    ¬ IsRationalWeilNumber p l := by
  have hunit : IsPadicUnit p (zOfNat p hp.1 l) := by
    simp only [IsPadicUnit, zOfNat, Nat.pow_one]
    have h1 : Nat.gcd (l % p) p = Nat.gcd l p := by
      rw [← Nat.gcd_rec p l, Nat.gcd_comm]
    rw [h1]
    exact prime_coprime_of_not_dvd hp (prime_not_dvd_other hp hl hne)
  have hcont := part1_unit_continuous hp (zOfNat p hp.1 l) hunit
  refine ⟨hcont.1, hcont.2, ?_⟩
  intro ⟨m, hm⟩
  rcases hm with h1 | h2
  · have hdvd : l ∣ p ^ m := ⟨l, h1.symm⟩
    have hlp : l ∣ p := prime_dvd_pow hl hdvd
    exact prime_not_dvd_other hl hp hne.symm hlp
  · have hl2 := hl.1
    have hp0 : 1 ≤ p ^ m := pow_pos_two_le hp.1 m
    have hge : 4 ≤ l * l * p ^ m := by
      have hll : 4 ≤ l * l := Nat.mul_le_mul hl2 hl2
      exact Nat.le_trans hll (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left (l * l) hp0))
    omega

/-! ### Part 4: `p`-adic Liouville Unit & Full Transcendence Proof -/

private def evalPolyInt : List Int → Int → Int
  | [], _ => 0
  | c :: rest, x => c + x * evalPolyInt rest x

private def coeffBound : List Int → Nat
  | [] => 0
  | c :: rest => c.natAbs + coeffBound rest

private def trimZeros : List Int → List Int
  | [] => []
  | c :: rest =>
    match trimZeros rest with
    | [] => if c = 0 then [] else [c]
    | r :: rs => c :: r :: rs

private def LastNonZero : List Int → Prop
  | [] => False
  | [c] => c ≠ 0
  | _ :: r :: rs => LastNonZero (r :: rs)

private theorem trimZeros_lastNonZero {cs : List Int} (h : IsNonZeroPoly cs) :
    LastNonZero (trimZeros cs) := by
  induction cs with
  | nil =>
    rcases h with ⟨c, hc, _⟩
    cases hc
  | cons a rest ih =>
    simp only [trimZeros]
    cases htr : trimZeros rest with
    | nil =>
      have hrest_zero : ∀ c, c ∈ rest → c = 0 := by
        intro c hc
        by_cases hc0 : c = 0
        · exact hc0
        · exfalso
          have hlnz := ih ⟨c, hc, hc0⟩
          rw [htr] at hlnz
          exact hlnz
      have ha : a ≠ 0 := by
        rcases h with ⟨c, hc, hc0⟩
        cases hc with
        | head => exact hc0
        | tail _ hmem => exact absurd (hrest_zero c hmem) hc0
      simp only [ha, ↓reduceIte, LastNonZero]
      exact ha
    | cons r rs =>
      have hrest_nz : IsNonZeroPoly rest := by
        by_cases hnz : IsNonZeroPoly rest
        · exact hnz
        · exfalso
          have htr_nil : ∀ l : List Int, ¬ IsNonZeroPoly l → trimZeros l = [] := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ihx =>
              have hxs : ¬ IsNonZeroPoly xs := fun ⟨c, hc, hc0⟩ => hl ⟨c, List.mem_cons_of_mem x hc, hc0⟩
              have hx0 : x = 0 := by
                by_cases h0 : x = 0
                · exact h0
                · exact absurd ⟨x, List.mem_cons_self, h0⟩ hl
              simp [trimZeros, ihx hxs, hx0]
          rw [htr_nil rest hnz] at htr
          cases htr
      have hlnz := ih hrest_nz
      rw [htr] at hlnz
      exact hlnz

private theorem zAdd_zero_right {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) :
    zAdd hp x (zZero p hp) = x := by
  apply padic_ext
  intro n
  simp only [zAdd, zZero, Nat.add_zero]
  exact Nat.mod_eq_of_lt (x.lt_pow n)

private theorem zMul_zero_right {p : Nat} (hp : 2 ≤ p) (x : PadicInt p) :
    zMul hp x (zZero p hp) = zZero p hp := by
  apply padic_ext
  intro n
  simp [zMul, zZero]

private theorem zOfInt_zero {p : Nat} (hp : 2 ≤ p) :
    zOfInt p hp 0 = zZero p hp := by
  apply padic_ext
  intro n
  simp [zOfInt, zZero]

private theorem evalPolyPadic_trimZeros {p : Nat} (hp : 2 ≤ p) (cs : List Int) (x : PadicInt p) :
    evalPolyPadic hp (trimZeros cs) x = evalPolyPadic hp cs x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [trimZeros]
    cases htr : trimZeros rest with
    | nil =>
      rw [htr] at ih
      simp only [evalPolyPadic] at ih
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte, evalPolyPadic]
        rw [← ih, zMul_zero_right, zOfInt_zero, zAdd_zero_right]
      · simp only [hc, ↓reduceIte, evalPolyPadic]
        rw [← ih]
    | cons r rs =>
      rw [htr] at ih
      change zAdd hp (zOfInt p hp c) (zMul hp x (evalPolyPadic hp (r :: rs) x)) =
        zAdd hp (zOfInt p hp c) (zMul hp x (evalPolyPadic hp rest x))
      rw [ih]

private theorem evalPolyPadic_digit {p : Nat} (hp : 2 ≤ p) (cs : List Int) (x : PadicInt p)
    (n : Nat) :
    (evalPolyPadic hp cs x).digit n =
      (evalPolyInt cs (x.digit n : Int) % ((p ^ n : Nat) : Int)).toNat := by
  have hposN : 0 < p ^ n := pow_pos_two_le hp n
  have hpos : (0 : Int) < ((p ^ n : Nat) : Int) := by omega
  induction cs with
  | nil => simp [evalPolyPadic, zZero, evalPolyInt]
  | cons c rest ih =>
    simp only [evalPolyPadic, zAdd, zOfInt, zMul, evalPolyInt, ih]
    let m : Int := ((p ^ n : Nat) : Int)
    let r : Int := evalPolyInt rest (x.digit n : Int)
    have hnn_c : 0 ≤ c % m := Int.emod_nonneg c (Int.ne_of_gt hpos)
    have hnn_r : 0 ≤ r % m := Int.emod_nonneg r (Int.ne_of_gt hpos)
    have hnn_tot : 0 ≤ (c + (x.digit n : Int) * r) % m := Int.emod_nonneg _ (Int.ne_of_gt hpos)
    have hlhs : ((((c % m).toNat + (x.digit n * (r % m).toNat) % p ^ n) % p ^ n : Nat) : Int) =
        (c + (x.digit n : Int) * r) % m := by
      rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg hnn_c,
        Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn_r]
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod]
      have hmul : ((x.digit n : Int) * (r % m)) % m = ((x.digit n : Int) * r) % m := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [hmul, ← Int.add_emod]
    change (((c % m).toNat + x.digit n * (r % m).toNat % p ^ n) % p ^ n) =
      ((c + (x.digit n : Int) * r) % m).toNat
    omega

private theorem evalPolyInt_ne_zero_of_gt_bound {cs : List Int} (h : LastNonZero cs)
    {x : Nat} (hx : coeffBound cs < x) :
    1 ≤ (evalPolyInt cs (x : Int)).natAbs := by
  induction cs with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [evalPolyInt, Int.mul_zero, Int.add_zero]
      have ha : a ≠ 0 := h
      omega
    | cons b bs =>
      have hsub : coeffBound (b :: bs) < x := by
        simp only [coeffBound] at hx ⊢
        omega
      have hrec : 1 ≤ (evalPolyInt (b :: bs) (x : Int)).natAbs := ih h hsub
      change 1 ≤ (a + (x : Int) * evalPolyInt (b :: bs) (x : Int)).natAbs
      have hmul : x ≤ ((x : Int) * evalPolyInt (b :: bs) (x : Int)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one x).symm) (Nat.mul_le_mul_left x hrec)
      have ha_lt : a.natAbs < x := by
        simp only [coeffBound] at hx
        omega
      omega

private theorem evalPolyInt_abs_le (cs : List Int) {x : Nat} (hx : 1 ≤ x) :
    (evalPolyInt cs (x : Int)).natAbs ≤ coeffBound cs * x ^ cs.length := by
  induction cs with
  | nil => simp [evalPolyInt, coeffBound]
  | cons a rest ih =>
    simp only [evalPolyInt, coeffBound, List.length_cons]
    have htri : (a + (x : Int) * evalPolyInt rest (x : Int)).natAbs ≤
        a.natAbs + x * (evalPolyInt rest (x : Int)).natAbs := by
      have h1 := Int.natAbs_add_le a ((x : Int) * evalPolyInt rest (x : Int))
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    have hpow1 : 1 ≤ x ^ (rest.length + 1) := Nat.pow_pos (by omega)
    have ha_le : a.natAbs ≤ a.natAbs * x ^ (rest.length + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left a.natAbs hpow1)
    have hr_le : x * (evalPolyInt rest (x : Int)).natAbs ≤
        coeffBound rest * x ^ (rest.length + 1) := by
      have h1 := Nat.mul_le_mul_left x ih
      have h2 : x * (coeffBound rest * x ^ rest.length) =
          coeffBound rest * x ^ (rest.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm x _, Nat.mul_assoc, Nat.mul_comm (x ^ rest.length) x,
          Nat.mul_comm x (x ^ rest.length)]
      omega
    rw [Nat.add_mul]
    omega

private theorem fact_pos (k : Nat) : 1 ≤ fact k := by
  induction k with
  | zero => decide
  | succ m ih =>
    simp only [fact]
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right (fact m) (by omega)))

private theorem le_fact_of_pos {k : Nat} (hk : 1 ≤ k) : k ≤ fact k := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [fact]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (m + 1)).symm)
      (Nat.mul_le_mul_left (m + 1) (fact_pos m))

private theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [fact]
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (by omega)))

private theorem liouvillePartial_lt {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    liouvillePartial p k < p ^ (fact k + 1) := by
  induction k with
  | zero =>
    change 1 < p ^ 2
    have h : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    omega
  | succ m ih =>
    cases m with
    | zero =>
      change 1 + p ^ 1 < p ^ 2
      rw [Nat.pow_one]
      have h : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp
      have hp2 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    | succ r =>
      change liouvillePartial p (r + 1) + p ^ fact (r + 2) < p ^ (fact (r + 2) + 1)
      have hfle : fact (r + 1) + 1 ≤ fact (r + 2) := by
        have hpos : 1 ≤ fact (r + 1) := fact_pos (r + 1)
        change fact (r + 1) + 1 ≤ (r + 2) * fact (r + 1)
        have h2 : 2 * fact (r + 1) ≤ (r + 2) * fact (r + 1) :=
          Nat.mul_le_mul_right (fact (r + 1)) (by omega)
        omega
      have hpow_le : p ^ (fact (r + 1) + 1) ≤ p ^ fact (r + 2) :=
        Nat.pow_le_pow_right (by omega) hfle
      have hsum : liouvillePartial p (r + 1) + p ^ fact (r + 2) < 2 * p ^ fact (r + 2) := by
        omega
      have hmul : 2 * p ^ fact (r + 2) ≤ p ^ (fact (r + 2) + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left (p ^ fact (r + 2)) hp
      omega

private theorem liouvillePartial_mod_eq {p : Nat} (k m : Nat) (hkm : k ≤ m) :
    liouvillePartial p m % p ^ fact (k + 1) = liouvillePartial p k % p ^ fact (k + 1) := by
  induction hkm with
  | refl => rfl
  | step hle ih =>
    rename_i n
    simp only [liouvillePartial]
    have hfle : fact (k + 1) ≤ fact (n + 1) := fact_mono (Nat.succ_le_succ hle)
    rcases Nat.pow_dvd_pow p hfle with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left, ih]

private theorem padicLiouville_digit_fact {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    (padicLiouville p hp).digit (fact (k + 1)) = liouvillePartial p k % p ^ fact (k + 1) := by
  simp only [padicLiouville]
  have hle : k ≤ fact (k + 1) := by
    have := le_fact_of_pos (by omega : 1 ≤ k + 1)
    omega
  exact liouvillePartial_mod_eq k (fact (k + 1)) hle

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem padicLiouville_unit {p : Nat} (hp : 2 ≤ p) :
    IsPadicUnit p (padicLiouville p hp) := by
  simp only [IsPadicUnit, padicLiouville, liouvillePartial, fact, Nat.mul_one, Nat.zero_add,
    Nat.pow_one]
  have hmod : (1 + p) % p = 1 := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < p)]
  rw [hmod]
  exact Nat.gcd_one_left p

private theorem padicLiouville_transcendental {p : Nat} (hp : 2 ≤ p) :
    ¬ IsAlgebraicOverQ hp (padicLiouville p hp) := by
  intro ⟨cs, hnz, heval⟩
  let cs' := trimZeros cs
  have hlnz : LastNonZero cs' := trimZeros_lastNonZero hnz
  have heval' : evalPolyPadic hp cs' (padicLiouville p hp) = zZero p hp := by
    rw [evalPolyPadic_trimZeros hp cs (padicLiouville p hp)]
    exact heval
  let d := cs'.length
  let M := coeffBound cs'
  let k := d + M + 2
  let N := fact (k + 1)
  let s := liouvillePartial p k
  have hk1 : 1 ≤ k := by omega
  have hfk_ge_k : k ≤ fact k := le_fact_of_pos hk1
  have hs_ge : p ^ fact k ≤ s := by
    change p ^ fact ((d + M + 1) + 1) ≤ liouvillePartial p ((d + M + 1) + 1)
    simp only [liouvillePartial]
    omega
  have hM_lt_s : M < s := by
    have h1 : M < 2 ^ M := lt_two_pow M
    have h2 : 2 ^ M ≤ 2 ^ fact k := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ fact k ≤ p ^ fact k := Nat.pow_le_pow_left hp (fact k)
    omega
  have hs_pos : 1 ≤ s := by omega
  have habs_pos : 1 ≤ (evalPolyInt cs' (s : Int)).natAbs :=
    evalPolyInt_ne_zero_of_gt_bound hlnz hM_lt_s
  have hs_lt : s < p ^ (fact k + 1) := liouvillePartial_lt hp k
  have habs_ub : (evalPolyInt cs' (s : Int)).natAbs < p ^ N := by
    have h1 : (evalPolyInt cs' (s : Int)).natAbs ≤ M * s ^ d := evalPolyInt_abs_le cs' hs_pos
    have h2 : s ^ d ≤ (p ^ (fact k + 1)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hs_lt) d
    have h3 : M < p ^ M := Nat.lt_of_lt_of_le (lt_two_pow M) (Nat.pow_le_pow_left hp M)
    have hpow_pos : 0 < (p ^ (fact k + 1)) ^ d := Nat.pow_pos (pow_pos_two_le hp (fact k + 1))
    have h4 : M * s ^ d < p ^ M * (p ^ (fact k + 1)) ^ d :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M h2) (Nat.mul_lt_mul_of_pos_right h3 hpow_pos)
    have h5 : p ^ M * (p ^ (fact k + 1)) ^ d = p ^ (M + (fact k + 1) * d) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
    have hexp : M + (fact k + 1) * d ≤ N := by
      have hN : N = (d + M + 3) * fact k := rfl
      rw [hN, Nat.add_mul, Nat.one_mul, Nat.mul_comm (fact k) d]
      have hsplit : (d + M + 3) * fact k = d * fact k + (M + 3) * fact k := by
        rw [Nat.add_assoc d M 3, Nat.add_mul]
      rw [hsplit]
      have hbig : M + d ≤ (M + 3) * fact k := by
        have h3k : 3 * k ≤ (M + 3) * fact k := by
          have h1' : 3 * k ≤ 3 * fact k := Nat.mul_le_mul_left 3 hfk_ge_k
          have h2' : 3 * fact k ≤ (M + 3) * fact k := Nat.mul_le_mul_right (fact k) (by omega)
          exact Nat.le_trans h1' h2'
        omega
      omega
    have h6 : p ^ (M + (fact k + 1) * d) ≤ p ^ N := Nat.pow_le_pow_right (by omega) hexp
    omega
  have hdig0 : (evalPolyPadic hp cs' (padicLiouville p hp)).digit N = 0 := by
    rw [heval']
    rfl
  rw [evalPolyPadic_digit hp cs' (padicLiouville p hp) N, padicLiouville_digit_fact hp k] at hdig0
  have hmod_poly : ∀ (l : List Int) (a b : Nat) (m : Nat), 0 < m →
      a % m = b % m → evalPolyInt l (a : Int) % (m : Int) = evalPolyInt l (b : Int) % (m : Int) := by
    intro l a b m _ hab
    induction l with
    | nil => rfl
    | cons c rest ihr =>
      simp only [evalPolyInt]
      have habI : (a : Int) % (m : Int) = (b : Int) % (m : Int) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, hab]
      rw [Int.add_emod, Int.mul_emod, habI, ihr, ← Int.mul_emod, ← Int.add_emod]
  have hposN : 0 < p ^ N := pow_pos_two_le hp N
  have hrem_eq : evalPolyInt cs' ((s % p ^ N : Nat) : Int) % ((p ^ N : Nat) : Int) =
      evalPolyInt cs' (s : Int) % ((p ^ N : Nat) : Int) :=
    hmod_poly cs' (s % p ^ N) s (p ^ N) hposN (Nat.mod_mod s (p ^ N))
  rw [hrem_eq] at hdig0
  have hposI : (0 : Int) < ((p ^ N : Nat) : Int) := by omega
  have hnn : 0 ≤ evalPolyInt cs' (s : Int) % ((p ^ N : Nat) : Int) :=
    Int.emod_nonneg _ (Int.ne_of_gt hposI)
  have hmod0 : evalPolyInt cs' (s : Int) % ((p ^ N : Nat) : Int) = 0 := by omega
  have hdvdI : ((p ^ N : Nat) : Int) ∣ evalPolyInt cs' (s : Int) := Int.dvd_of_emod_eq_zero hmod0
  rcases hdvdI with ⟨q, hq⟩
  have habs_dvd : p ^ N ∣ (evalPolyInt cs' (s : Int)).natAbs := by
    refine ⟨q.natAbs, ?_⟩
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
  have hle : p ^ N ≤ (evalPolyInt cs' (s : Int)).natAbs := Nat.le_of_dvd habs_pos habs_dvd
  omega

private theorem part3_transcendental_counterexample {p : Nat} (hp : IsPrimeNat p) :
    IsWeaklyAdmissibleUnit p (padicLiouville p hp.1) ∧
    IsContinuousUnramChar hp.1 (padicLiouville p hp.1) ∧
    ¬ IsAlgebraicOverQ hp.1 (padicLiouville p hp.1) := by
  have hunit := padicLiouville_unit hp.1
  have hcont := part1_unit_continuous hp (padicLiouville p hp.1) hunit
  exact ⟨hcont.1, hcont.2, padicLiouville_transcendental hp.1⟩

end OMA.S_mo_340152

theorem OMA.solution : type_of% @OMA.S_mo_340152.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp x hx
    exact OMA.S_mo_340152.part1_unit_continuous hp x hx
  · intro p l hp hl hne
    exact OMA.S_mo_340152.part2_rational_counterexample hp hl hne
  · intro p hp
    exact OMA.S_mo_340152.part3_transcendental_counterexample hp
