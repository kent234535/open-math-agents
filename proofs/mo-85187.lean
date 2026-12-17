import OMAStatements.S_mo_85187

open OMA.S_mo_85187

private lemma bezout_disc (A B x : Int) :
    (27 * B - 18 * A * x) * cubicVal A B x +
    (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B := by
  dsimp [cubicVal, cubicDeriv, redDisc]
  ring

private lemma singular_divides_disc (A B x m : Int)
    (h1 : m ∣ cubicVal A B x) (h2 : m ∣ cubicDeriv A x) : m ∣ redDisc A B := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨(27 * B - 18 * A * x) * k1 + (6 * A * x * x - 9 * B * x + 4 * A * A) * k2, ?_⟩
  rw [← bezout_disc A B x, hk1, hk2]
  ring

private lemma weierstrass_scaling (A B u : Int) :
    weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
    (weierstrassC4 (u ^ 4 * A)) ^ 3 * weierstrassDisc A B =
      (weierstrassC4 A) ^ 3 * weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) := by
  dsimp [weierstrassDisc, redDisc, weierstrassC4]
  constructor <;> ring

private lemma stripPrimeAux_dvd (p : Nat) :
    ∀ fuel n : Nat, stripPrimeAux p fuel n ∣ n
  | 0, n => Nat.dvd_refl n
  | fuel + 1, n => by
    dsimp [stripPrimeAux]
    split
    · rename_i h
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h.2.2
      have hdiv_dvd : n / p ∣ n := ⟨p, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm⟩
      exact Nat.dvd_trans (stripPrimeAux_dvd p fuel (n / p)) hdiv_dvd
    · exact Nat.dvd_refl n

private lemma stripPrime_dvd (p n : Nat) : stripPrime p n ∣ n :=
  stripPrimeAux_dvd p n n

private lemma stripPrimes_dvd :
    ∀ (S : List Nat) (n : Nat), stripPrimes S n ∣ n
  | [], n => Nat.dvd_refl n
  | p :: t, n => Nat.dvd_trans (stripPrimes_dvd t (stripPrime p n)) (stripPrime_dvd p n)

private lemma stripPrimeAux_spec (p : Nat) (hp : 2 ≤ p) :
    ∀ fuel n : Nat, n ≠ 0 → n ≤ fuel →
      ∃ k : Nat, p ^ k * stripPrimeAux p fuel n = n ∧ ¬ (p ∣ stripPrimeAux p fuel n)
  | 0, n, hn, hf => absurd (Nat.eq_zero_of_le_zero hf) hn
  | fuel + 1, n, hn, hf => by
    dsimp [stripPrimeAux]
    split
    · rename_i h
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h.2.2
      have hdiv_ne : n / p ≠ 0 := by
        intro hz
        have hmul := Nat.mul_div_cancel' hdvd
        rw [hz, Nat.mul_zero] at hmul
        exact hn hmul.symm
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
      have hle : n / p ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hf)
      obtain ⟨k, hk, hnd⟩ := stripPrimeAux_spec p hp fuel (n / p) hdiv_ne hle
      refine ⟨k + 1, ?_, hnd⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc, hk, Nat.mul_div_cancel' hdvd]
    · rename_i h
      refine ⟨0, Nat.one_mul n, ?_⟩
      intro hdvd
      exact h ⟨hp, hn, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma stripPrime_spec (p n : Nat) (hp : 2 ≤ p) (hn : n ≠ 0) :
    ∃ k : Nat, p ^ k * stripPrime p n = n ∧ ¬ (p ∣ stripPrime p n) :=
  stripPrimeAux_spec p hp n n hn (Nat.le_refl n)

private lemma stripPrime_ne_zero (p n : Nat) (hp : 2 ≤ p) (hn : n ≠ 0) :
    stripPrime p n ≠ 0 := by
  obtain ⟨k, hk, _⟩ := stripPrime_spec p n hp hn
  intro hz
  rw [hz, Nat.mul_zero] at hk
  exact hn hk.symm

private lemma stripPrimes_not_dvd :
    ∀ (S : List Nat) (n : Nat), n ≠ 0 → (∀ p ∈ S, 2 ≤ p) →
      ∀ p ∈ S, ¬ (p ∣ stripPrimes S n)
  | [], _, _, _, _, hp => nomatch hp
  | a :: t, n, hn, hge, p, hp => by
    have ha : 2 ≤ a := hge a (List.Mem.head t)
    have hgt : ∀ r ∈ t, 2 ≤ r := fun r hr => hge r (List.Mem.tail a hr)
    cases hp with
    | head =>
      obtain ⟨_, _, hnd⟩ := stripPrime_spec a n ha hn
      intro hdvd
      exact hnd (Nat.dvd_trans hdvd (stripPrimes_dvd t (stripPrime a n)))
    | tail _ hpt =>
      exact stripPrimes_not_dvd t (stripPrime a n) (stripPrime_ne_zero a n ha hn) hgt p hpt

private lemma prime_dvd_pow {q p : Nat} (hq : IsPrimeNat q) :
    ∀ k : Nat, q ∣ p ^ k → q ∣ p
  | 0, h => by
    have hle : q ≤ 1 := Nat.le_of_dvd (by decide) h
    exact absurd (Nat.le_trans hq.1 hle) (by decide)
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hq.2 (p ^ k) p h with h1 | h2
    · exact prime_dvd_pow hq k h1
    · exact h2

private lemma prime_dvd_prime_eq {q p : Nat} (hq : IsPrimeNat q) (hp : IsPrimeNat p)
    (hdvd : q ∣ p) : q = p := by
  rcases hdvd with ⟨m, hm⟩
  have hpm : p ∣ q * m := ⟨1, by rw [Nat.mul_one, hm]⟩
  rcases hp.2 q m hpm with hpq | hpm2
  · exact Nat.dvd_antisymm ⟨m, hm⟩ hpq
  · have hm_pos : 0 < m := by
      cases m with
      | zero =>
        rw [Nat.mul_zero] at hm
        rw [hm] at hp
        exact absurd hp.1 (by decide)
      | succ k => exact Nat.succ_pos k
    have hpm_le : p ≤ m := Nat.le_of_dvd hm_pos hpm2
    have hqm_le : q * m ≤ 1 * m := by
      rw [Nat.one_mul, ← hm]
      exact hpm_le
    have hq_le : q ≤ 1 := Nat.le_of_mul_le_mul_right hqm_le hm_pos
    exact absurd (Nat.le_trans hq.1 hq_le) (by decide)

private lemma stripPrimes_zero :
    ∀ S : List Nat, stripPrimes S 0 = 0
  | [] => rfl
  | _ :: t => stripPrimes_zero t

private lemma stripPrimes_sound :
    ∀ (S : List Nat) (n q : Nat),
      (∀ p ∈ S, IsPrimeNat p) →
      IsPrimeNat q →
      q ∣ n →
      stripPrimes S n = 1 →
      q ∈ S
  | [], n, q, _, hq, hqn, h1 => by
    dsimp [stripPrimes] at h1
    rw [h1] at hqn
    have hle : q ≤ 1 := Nat.le_of_dvd (by decide) hqn
    exact absurd (Nat.le_trans hq.1 hle) (by decide)
  | p :: t, n, q, hS, hq, hqn, h1 => by
    have hp : IsPrimeNat p := hS p (List.Mem.head t)
    have hSt : ∀ r ∈ t, IsPrimeNat r := fun r hr => hS r (List.Mem.tail p hr)
    have hn : n ≠ 0 := by
      intro hz
      rw [hz, stripPrimes_zero] at h1
      exact absurd h1 (by decide)
    obtain ⟨k, hk, _⟩ := stripPrime_spec p n hp.1 hn
    rw [← hk] at hqn
    rcases hq.2 (p ^ k) (stripPrime p n) hqn with hqp | hqr
    · have hdvd : q ∣ p := prime_dvd_pow hq k hqp
      rw [prime_dvd_prime_eq hq hp hdvd]
      exact List.Mem.head t
    · exact List.Mem.tail p (stripPrimes_sound t (stripPrime p n) q hSt hq hqr h1)

private lemma stripPrime_one (p : Nat) : stripPrime p 1 = 1 := by
  dsimp [stripPrime, stripPrimeAux]
  split
  · rename_i h
    have hlt : 1 < p := h.1
    have hmod : 1 % p = 1 := Nat.mod_eq_of_lt hlt
    rw [hmod] at h
    exact absurd h.2.2 (by decide)
  · rfl

private lemma stripPrimes_one : ∀ S : List Nat, stripPrimes S 1 = 1
  | [] => rfl
  | p :: t => by
    change stripPrimes t (stripPrime p 1) = 1
    rw [stripPrime_one]
    exact stripPrimes_one t

private lemma stripPrime_unique {a k1 k2 r1 r2 : Nat} (ha : 2 ≤ a)
    (heq : a ^ k1 * r1 = a ^ k2 * r2) (h1 : ¬ (a ∣ r1)) (h2 : ¬ (a ∣ r2)) : r1 = r2 := by
  have ha_pos : 0 < a := Nat.lt_of_lt_of_le (by decide) ha
  rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ha_pos) heq
    have hdvd : a ∣ r1 := ⟨a ^ d * r2, by rw [hcancel]; ring⟩
    exact absurd hdvd h1
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ha_pos) heq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ha_pos) heq
    have hdvd : a ∣ r2 := ⟨a ^ d * r1, by rw [← hcancel]; ring⟩
    exact absurd hdvd h2

private lemma stripPrime_mul_eq (a n : Nat) (ha : 2 ≤ a) (hn : n ≠ 0) :
    stripPrime a (a * n) = stripPrime a n := by
  have han : a * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) ha)) hn
  obtain ⟨k1, hk1, hnd1⟩ := stripPrime_spec a (a * n) ha han
  obtain ⟨k2, hk2, hnd2⟩ := stripPrime_spec a n ha hn
  have heq : a ^ k1 * stripPrime a (a * n) = a ^ (k2 + 1) * stripPrime a n := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm (a ^ k2) a, Nat.mul_assoc, hk2]
  exact stripPrime_unique ha heq hnd1 hnd2

private lemma stripPrime_mul_ne (a p n : Nat) (ha : IsPrimeNat a) (hp : IsPrimeNat p)
    (hne : a ≠ p) (hn : n ≠ 0) :
    stripPrime a (p * n) = p * stripPrime a n := by
  have hpn : p * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hp.1)) hn
  obtain ⟨k1, hk1, hnd1⟩ := stripPrime_spec a (p * n) ha.1 hpn
  obtain ⟨k2, hk2, hnd2⟩ := stripPrime_spec a n ha.1 hn
  have hnd_pr : ¬ (a ∣ p * stripPrime a n) := by
    intro hdvd
    rcases ha.2 p (stripPrime a n) hdvd with hap | har
    · exact hne (prime_dvd_prime_eq ha hp hap)
    · exact hnd2 har
  have heq : a ^ k1 * stripPrime a (p * n) = a ^ k2 * (p * stripPrime a n) := by
    rw [hk1, ← Nat.mul_assoc, Nat.mul_comm (a ^ k2) p, Nat.mul_assoc, hk2]
  exact stripPrime_unique ha.1 heq hnd1 hnd_pr

private lemma stripPrimes_mul_eq_one :
    ∀ (S : List Nat) (p n : Nat),
      p ∈ S → (∀ r ∈ S, IsPrimeNat r) → stripPrimes S n = 1 → stripPrimes S (p * n) = 1
  | [], _, _, hmem, _, _ => nomatch hmem
  | a :: t, p, n, hmem, hS, h1 => by
    have ha : IsPrimeNat a := hS a (List.Mem.head t)
    have hSt : ∀ r ∈ t, IsPrimeNat r := fun r hr => hS r (List.Mem.tail a hr)
    have hn : n ≠ 0 := by
      intro hz
      rw [hz, stripPrimes_zero] at h1
      exact absurd h1 (by decide)
    change stripPrimes t (stripPrime a (p * n)) = 1
    by_cases hap : a = p
    · subst hap
      rw [stripPrime_mul_eq a n ha.1 hn]
      exact h1
    · have hp_t : p ∈ t := by
        cases hmem with
        | head => exact absurd rfl hap
        | tail _ ht => exact ht
      have hp : IsPrimeNat p := hSt p hp_t
      rw [stripPrime_mul_ne a p n ha hp hap hn]
      exact stripPrimes_mul_eq_one t p (stripPrime a n) hp_t hSt h1

theorem OMA.solution : type_of% @OMA.S_mo_85187.main :=
  ⟨bezout_disc, singular_divides_disc, weierstrass_scaling, stripPrimes_dvd,
   stripPrimes_not_dvd, stripPrimes_sound, stripPrimes_one, stripPrimes_mul_eq_one,
   ⟨rfl, rfl, rfl⟩⟩
