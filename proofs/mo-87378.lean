import OMAStatements.S_mo_87378
import Mathlib.Init

/-!
# Proof of `mo-87378`: Division Field Bounds for Abelian Varieties over `ℚ`

Complete first-principles proof of `OMA.S_mo_87378.main` in pure `Mathlib.Init`.
-/

open OMA.S_mo_87378

/-! ### Part 1: Elementary Number Theory, Primality, and Euclid's Infinitude of Primes -/

private theorem coprime_dvd_of_dvd_mul_left {p a b : Nat}
    (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) : p ∣ b := by
  have h1 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq
  · exact Or.inr (coprime_dvd_of_dvd_mul_left h1 hdvd)
  · left
    have h2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp_eq] at h2
    exact h2

private theorem coprime_mul_right_iff {x a b : Nat} :
    Nat.gcd x (a * b) = 1 ↔ Nat.gcd x a = 1 ∧ Nat.gcd x b = 1 := by
  constructor
  · intro h
    constructor
    · have hd : Nat.gcd x a ∣ Nat.gcd x (a * b) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left x a) (Nat.dvd_trans (Nat.gcd_dvd_right x a) (Nat.dvd_mul_right a b))
      rw [h] at hd
      exact Nat.eq_one_of_dvd_one hd
    · have hd : Nat.gcd x b ∣ Nat.gcd x (a * b) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left x b) (Nat.dvd_trans (Nat.gcd_dvd_right x b) (Nat.dvd_mul_left b a))
      rw [h] at hd
      exact Nat.eq_one_of_dvd_one hd
  · rintro ⟨ha, hb⟩
    have h1 : Nat.gcd x (a * b) ∣ x := Nat.gcd_dvd_left x (a * b)
    have h2 : Nat.gcd x (a * b) ∣ a * b := Nat.gcd_dvd_right x (a * b)
    have hca : Nat.gcd (Nat.gcd x (a * b)) a = 1 := by
      have hd : Nat.gcd (Nat.gcd x (a * b)) a ∣ Nat.gcd x a :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
      rw [ha] at hd
      exact Nat.eq_one_of_dvd_one hd
    have hdb : Nat.gcd x (a * b) ∣ b := coprime_dvd_of_dvd_mul_left hca h2
    have hfin : Nat.gcd x (a * b) ∣ Nat.gcd x b := Nat.dvd_gcd h1 hdb
    rw [hb] at hfin
    exact Nat.eq_one_of_dvd_one hfin

private theorem coprime_mul_left_iff {a b m : Nat} :
    Nat.gcd (a * b) m = 1 ↔ Nat.gcd a m = 1 ∧ Nat.gcd b m = 1 := by
  rw [Nat.gcd_comm (a * b) m, Nat.gcd_comm a m, Nat.gcd_comm b m]
  exact coprime_mul_right_iff

private theorem gcd_mod_left (x m : Nat) : Nat.gcd (x % m) m = Nat.gcd x m := by
  rw [← Nat.gcd_rec m x, Nat.gcd_comm]

private theorem gcd_prime_eq_one_iff {p x : Nat} (hp : IsPrime p) :
    Nat.gcd x p = 1 ↔ ¬ (p ∣ x) := by
  constructor
  · intro h hdvd
    have hdp : p ∣ Nat.gcd x p := Nat.dvd_gcd hdvd (Nat.dvd_refl p)
    rw [h] at hdp
    have hle := Nat.le_of_dvd (by omega) hdp
    have := hp.1
    omega
  · intro hndvd
    rcases hp.2 (Nat.gcd x p) (Nat.gcd_dvd_right x p) with h1 | hp_eq
    · exact h1
    · exfalso
      have h2 := Nat.gcd_dvd_left x p
      rw [hp_eq] at h2
      exact hndvd h2

private theorem noDivUpTo_iff (n : Nat) :
    ∀ k : Nat, noDivUpTo n k = true ↔ ∀ d : Nat, 2 ≤ d → d ≤ k → ¬ (d ∣ n)
  | 0 => ⟨fun _ _ h2 h0 => by omega, fun _ => rfl⟩
  | 1 => ⟨fun _ _ h2 h1 => by omega, fun _ => rfl⟩
  | k + 1 => by
      cases k with
      | zero => exact ⟨fun _ _ h2 h1 => by omega, fun _ => rfl⟩
      | succ k' =>
        simp only [noDivUpTo, Bool.and_eq_true, bne_iff_ne, ne_eq]
        rw [noDivUpTo_iff n (k' + 1)]
        constructor
        · rintro ⟨hneq, hrest⟩ d h2 hle hdvd
          by_cases htop : d = k' + 2
          · rw [htop] at hdvd; exact hneq (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hrest d h2 (by omega) hdvd
        · intro hall
          refine ⟨fun hmod => hall (k' + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod),
                  fun d h2 hle => hall d h2 (by omega)⟩

private theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool IsPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [noDivUpTo_iff n (n - 1)]
  constructor
  · rintro ⟨h2, hno⟩
    refine ⟨h2, fun d hdvd => ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    if h1 : d = 1 then exact Or.inl h1
    else if hn : d = n then exact Or.inr hn
    else exact absurd hdvd (hno d (by omega) (by omega))
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, fun d h2d hle hdvd => ?_⟩
    rcases hdiv d hdvd with h1 | hn <;> omega

private theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    if hpr : isPrimeBool n = true then
      exact ⟨n, (isPrimeBool_iff n).mp hpr, Nat.dvd_refl n⟩
    else
      have hnotp : ¬ IsPrime n := fun hp => hpr ((isPrimeBool_iff n).mpr hp)
      have hno : ¬ (∀ d, 2 ≤ d → d ≤ n - 1 → ¬ (d ∣ n)) := by
        intro hall
        apply hnotp
        refine ⟨hn, fun d hdvd => ?_⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        if h1 : d = 1 then exact Or.inl h1
        else if heq : d = n then exact Or.inr heq
        else exact absurd hdvd (hall d (by omega) (by omega))
      have hfind : ∀ k : Nat, (∃ d, 2 ≤ d ∧ d ≤ k ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d ≤ k → ¬ (d ∣ n)) := by
        intro k
        induction k with
        | zero => exact Or.inr (fun _ h2 h0 => by omega)
        | succ k' ihk =>
          rcases ihk with ⟨d, h2, hle, hd⟩ | hnone
          · exact Or.inl ⟨d, h2, by omega, hd⟩
          · if h2 : 2 ≤ k' + 1 then
              if hd : n % (k' + 1) = 0 then
                exact Or.inl ⟨k' + 1, h2, Nat.le_refl _, Nat.dvd_of_mod_eq_zero hd⟩
              else
                refine Or.inr (fun d hd2 hdle hdvd => ?_)
                by_cases htop : d = k' + 1
                · rw [htop] at hdvd; exact hd (Nat.mod_eq_zero_of_dvd hdvd)
                · exact hnone d hd2 (by omega) hdvd
            else
              exact Or.inr (fun d hd2 hdle => by omega)
      rcases hfind (n - 1) with ⟨d, h2d, hdle, hdvd⟩ | hall
      · rcases ih d (by omega) h2d with ⟨p, hp, hpd⟩
        exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩
      · exact absurd hall hno

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n : Nat, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem dvd_fact : ∀ {n k : Nat}, 1 ≤ k → k ≤ n → k ∣ fact n
  | 0, _, h1, h0 => by omega
  | n + 1, k, h1, hle => by
      by_cases htop : k = n + 1
      · rw [htop]; exact Nat.dvd_mul_right (n + 1) (fact n)
      · exact Nat.dvd_trans (dvd_fact h1 (by omega)) (Nat.dvd_mul_left (fact n) (n + 1))

private theorem exists_prime_gt (N : Nat) : ∃ p : Nat, IsPrime p ∧ N < p := by
  have hge : 2 ≤ fact N + 1 := by have := fact_pos N; omega
  rcases exists_prime_dvd (fact N + 1) hge with ⟨p, hp, hdvd⟩
  refine ⟨p, hp, ?_⟩
  by_cases hle : p ≤ N
  · exfalso
    have h1 : p ∣ fact N := dvd_fact (by have := hp.1; omega) hle
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    have hle1 := Nat.le_of_dvd (by omega) h2
    have := hp.1
    omega
  · omega

/-! ### Part 2: `omega` and `totient` Multiplicativity and Bounds -/

private theorem countPrimeDivsUpTo_eq_of_ge (n : Nat) (hn : 1 ≤ n) :
    ∀ k : Nat, n ≤ k → countPrimeDivsUpTo n k = omega n
  | 0, hk => by omega
  | k + 1, hk => by
      by_cases heq : k + 1 = n
      · rw [heq]; rfl
      · unfold countPrimeDivsUpTo
        have hndvd : ¬ (k + 1 ∣ n) := fun h => by
          have := Nat.le_of_dvd hn h; omega
        have hmod : (n % (k + 1) == 0) = false := by
          cases hm : (n % (k + 1) == 0) with
          | false => rfl
          | true =>
            exfalso
            exact hndvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm))
        rw [hmod, Bool.and_false]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact countPrimeDivsUpTo_eq_of_ge n hn k (by omega)

private theorem omega_one : omega 1 = 0 := rfl

private theorem countPrimeDivsUpTo_prime_lt (p : Nat) (hp : IsPrime p) :
    ∀ k : Nat, k < p → countPrimeDivsUpTo p k = 0
  | 0, _ => rfl
  | k + 1, hk => by
      unfold countPrimeDivsUpTo
      rw [countPrimeDivsUpTo_prime_lt p hp k (by omega)]
      have hfalse : (isPrimeBool (k + 1) && (p % (k + 1) == 0)) = false := by
        cases hpr : isPrimeBool (k + 1) with
        | false => rfl
        | true =>
          cases hm : (p % (k + 1) == 0) with
          | false => rfl
          | true =>
            exfalso
            have hq := (isPrimeBool_iff (k + 1)).mp hpr
            have hd := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
            rcases hp.2 (k + 1) hd with h1 | heq
            · have := hq.1; omega
            · omega
      rw [hfalse]
      rfl

private theorem omega_prime (p : Nat) (hp : IsPrime p) : omega p = 1 := by
  unfold omega
  cases h : p with
  | zero => have := hp.1; omega
  | succ k =>
    unfold countPrimeDivsUpTo
    rw [← h, countPrimeDivsUpTo_prime_lt p hp k (by omega)]
    have h1 : isPrimeBool p = true := (isPrimeBool_iff p).mpr hp
    have h2 : (p % p == 0) = true := by rw [Nat.mod_self]; rfl
    rw [h1, h2]
    rfl

private theorem countPrimeDivsUpTo_mul_coprime (a b : Nat) (hcop : Nat.gcd a b = 1) :
    ∀ k : Nat, countPrimeDivsUpTo (a * b) k = countPrimeDivsUpTo a k + countPrimeDivsUpTo b k
  | 0 => rfl
  | k + 1 => by
      unfold countPrimeDivsUpTo
      rw [countPrimeDivsUpTo_mul_coprime a b hcop k]
      cases hpr : isPrimeBool (k + 1) with
      | false => simp
      | true =>
        have hq : IsPrime (k + 1) := (isPrimeBool_iff (k + 1)).mp hpr
        simp only [Bool.true_and]
        cases ha : (a % (k + 1) == 0) with
        | true =>
          have hda : k + 1 ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ha)
          have hnb : ¬ (k + 1 ∣ b) := fun hdb => by
            have hd := Nat.dvd_gcd hda hdb
            rw [hcop] at hd
            have := Nat.le_of_dvd (by omega) hd
            have := hq.1; omega
          have hb : (b % (k + 1) == 0) = false := by
            cases hm : (b % (k + 1) == 0) with
            | false => rfl
            | true => exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)) hnb
          have hab : ((a * b) % (k + 1) == 0) = true := by
            exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hda (Nat.dvd_mul_right a b)))
          rw [hb, hab]; simp; omega
        | false =>
          have hna : ¬ (k + 1 ∣ a) := fun hda => by
            have h1 : (a % (k + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hda)
            rw [ha] at h1; cases h1
          cases hb : (b % (k + 1) == 0) with
          | true =>
            have hdb : k + 1 ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb)
            have hab : ((a * b) % (k + 1) == 0) = true := by
              exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdb (Nat.dvd_mul_left b a)))
            rw [hab]; simp; omega
          | false =>
            have hnb : ¬ (k + 1 ∣ b) := fun hdb => by
              have h1 : (b % (k + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdb)
              rw [hb] at h1; cases h1
            have hnab : ¬ (k + 1 ∣ a * b) := fun hdab =>
              Or.elim (prime_dvd_mul hq hdab) hna hnb
            have hab : ((a * b) % (k + 1) == 0) = false := by
              cases hm : ((a * b) % (k + 1) == 0) with
              | false => rfl
              | true => exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)) hnab
            rw [hab]; simp

private theorem omega_mul_coprime (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    omega (a * b) = omega a + omega b := by
  have h1 : a ≤ a * b := Nat.le_mul_of_pos_right a hb
  have h2 : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  change countPrimeDivsUpTo (a * b) (a * b) = omega a + omega b
  rw [countPrimeDivsUpTo_mul_coprime a b hcop (a * b),
      countPrimeDivsUpTo_eq_of_ge a ha (a * b) h1,
      countPrimeDivsUpTo_eq_of_ge b hb (a * b) h2]

/-! ### Part 3: Finite Summation, Constructive Pigeonhole, and CRT Multiplicativity of `totient` -/

private theorem sumUpTo_congr {f g : Nat → Nat} :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → sumUpTo f n = sumUpTo g n
  | 0, _ => rfl
  | n + 1, h => by
      unfold sumUpTo
      rw [sumUpTo_congr n (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumUpTo_add (f g : Nat → Nat) :
    ∀ n : Nat, sumUpTo (fun i => f i + g i) n = sumUpTo f n + sumUpTo g n
  | 0 => rfl
  | n + 1 => by
      unfold sumUpTo
      rw [sumUpTo_add f g n]
      omega

private theorem sumUpTo_const (c : Nat) : ∀ n : Nat, sumUpTo (fun _ => c) n = n * c
  | 0 => by simp [sumUpTo]
  | n + 1 => by
      unfold sumUpTo
      rw [sumUpTo_const c n, Nat.add_mul, Nat.one_mul]

private theorem sumUpTo_mul_const (f : Nat → Nat) (c : Nat) :
    ∀ n : Nat, sumUpTo (fun i => f i * c) n = sumUpTo f n * c
  | 0 => by simp [sumUpTo]
  | n + 1 => by
      unfold sumUpTo
      rw [sumUpTo_mul_const f c n, Nat.add_mul]

private theorem sumUpTo_zero : ∀ n : Nat, sumUpTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by unfold sumUpTo; rw [sumUpTo_zero n]

private theorem sumUpTo_single (n k v : Nat) (hk : k < n) :
    sumUpTo (fun i => if i = k then v else 0) n = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold sumUpTo
    by_cases htop : m = k
    · subst htop
      have h0 : sumUpTo (fun i => if i = m then v else 0) m = 0 := by
        rw [sumUpTo_congr m (fun i hi => if_neg (by omega)), sumUpTo_zero]
      rw [h0, if_pos rfl, Nat.zero_add]
    · rw [if_neg htop, Nat.add_zero]
      exact ih (by omega)

private theorem sumUpTo_mul_split (f : Nat → Nat) (b : Nat) :
    ∀ a : Nat, sumUpTo f (a * b) = sumUpTo (fun q => sumUpTo (fun r => f (q * b + r)) b) a
  | 0 => by simp [sumUpTo]
  | a + 1 => by
      have hstep : ∀ k : Nat, sumUpTo f (a * b + k) = sumUpTo f (a * b) + sumUpTo (fun r => f (a * b + r)) k := by
        intro k
        induction k with
        | zero => simp [sumUpTo]
        | succ k' ihk =>
          change sumUpTo f ((a * b + k') + 1) = sumUpTo f (a * b) + (sumUpTo (fun r => f (a * b + r)) k' + f (a * b + k'))
          change sumUpTo f (a * b + k') + f (a * b + k') = _
          rw [ihk, Nat.add_assoc]
      rw [Nat.add_mul, Nat.one_mul, hstep b, sumUpTo_mul_split f b a]
      rfl

private theorem sumUpTo_swap (f : Nat → Nat → Nat) (a : Nat) :
    ∀ b : Nat, sumUpTo (fun i => sumUpTo (fun j => f i j) b) a =
      sumUpTo (fun j => sumUpTo (fun i => f i j) a) b
  | 0 => by simp [sumUpTo, sumUpTo_zero]
  | b + 1 => by
      have h1 : sumUpTo (fun i => sumUpTo (fun j => f i j) (b + 1)) a =
          sumUpTo (fun i => sumUpTo (fun j => f i j) b + f i b) a := rfl
      rw [h1, sumUpTo_add, sumUpTo_swap f a b]
      rfl

private theorem sumUpTo_le_of_inj {n m : Nat} (f : Nat → Nat)
    (hbound : ∀ x, x < n → f x < m)
    (hinj : ∀ x y, x < n → y < n → f x = f y → x = y)
    (P : Nat → Nat) :
    sumUpTo (fun x => P (f x)) n ≤ sumUpTo P m := by
  induction n generalizing m f P with
  | zero => exact Nat.zero_le _
  | succ n' ih =>
    let t := f n'
    have ht : t < m := hbound n' (by omega)
    let P' : Nat → Nat := fun z => if z = t then 0 else P z
    have hle1 : sumUpTo (fun x => P' (f x)) n' ≤ sumUpTo P' m :=
      ih f (fun x hx => hbound x (by omega)) (fun x y hx hy => hinj x y (by omega) (by omega)) P'
    have heq1 : sumUpTo (fun x => P' (f x)) n' = sumUpTo (fun x => P (f x)) n' := by
      apply sumUpTo_congr n'
      intro x hx
      have hne : f x ≠ t := fun heq => by
        have := hinj x n' (by omega) (by omega) heq; omega
      exact if_neg hne
    have hsplit : sumUpTo P m = sumUpTo P' m + P t := by
      have hadd : sumUpTo P m = sumUpTo (fun z => P' z + (if z = t then P t else 0)) m := by
        apply sumUpTo_congr m
        intro z _
        dsimp only [P']
        by_cases hzt : z = t
        · subst hzt; simp
        · simp [hzt]
      rw [hadd, sumUpTo_add, sumUpTo_single m t (P t) ht]
    change sumUpTo (fun x => P (f x)) n' + P t ≤ sumUpTo P m
    rw [hsplit, ← heq1]
    exact Nat.add_le_add_right hle1 (P t)

private theorem sumUpTo_eq_of_inj_self {n : Nat} (f : Nat → Nat)
    (hbound : ∀ x, x < n → f x < n)
    (hinj : ∀ x y, x < n → y < n → f x = f y → x = y)
    (P : Nat → Bool) :
    sumUpTo (fun x => if P (f x) then 1 else 0) n = sumUpTo (fun z => if P z then 1 else 0) n := by
  have h1 := sumUpTo_le_of_inj f hbound hinj (fun z => if P z then 1 else 0)
  have h2 := sumUpTo_le_of_inj f hbound hinj (fun z => if P z then 0 else 1)
  have htot1 : sumUpTo (fun x => (if P (f x) then 1 else 0) + (if P (f x) then 0 else 1)) n = n := by
    have hc : sumUpTo (fun x => (if P (f x) then 1 else 0) + (if P (f x) then 0 else 1)) n =
        sumUpTo (fun _ => 1) n :=
      sumUpTo_congr n (fun x _ => by cases P (f x) <;> rfl)
    rw [hc, sumUpTo_const, Nat.mul_one]
  have htot2 : sumUpTo (fun z => (if P z then 1 else 0) + (if P z then 0 else 1)) n = n := by
    have hc : sumUpTo (fun z => (if P z then 1 else 0) + (if P z then 0 else 1)) n =
        sumUpTo (fun _ => 1) n :=
      sumUpTo_congr n (fun z _ => by cases P z <;> rfl)
    rw [hc, sumUpTo_const, Nat.mul_one]
  rw [sumUpTo_add] at htot1 htot2
  omega

private theorem surj_of_inj_self {n : Nat} (f : Nat → Nat)
    (hbound : ∀ x, x < n → f x < n)
    (hinj : ∀ x y, x < n → y < n → f x = f y → x = y) :
    ∀ y, y < n → ∃ x, x < n ∧ f x = y := by
  intro y hy
  have hsum := sumUpTo_eq_of_inj_self f hbound hinj (fun z => decide (z = y))
  have hrhs : sumUpTo (fun z => if decide (z = y) then 1 else 0) n = 1 := by
    have hc : sumUpTo (fun z => if decide (z = y) then 1 else 0) n =
        sumUpTo (fun z => if z = y then 1 else 0) n :=
      sumUpTo_congr n (fun z _ => by by_cases h : z = y <;> simp [h])
    rw [hc, sumUpTo_single n y 1 hy]
  rw [hrhs] at hsum
  have hex : ∀ k, sumUpTo (fun x => if decide (f x = y) then 1 else 0) k ≥ 1 → ∃ x, x < k ∧ f x = y := by
    intro k
    induction k with
    | zero => intro h0; simp [sumUpTo] at h0
    | succ k' ih =>
      intro hge
      unfold sumUpTo at hge
      by_cases htop : f k' = y
      · exact ⟨k', by omega, htop⟩
      · rw [decide_eq_false htop] at hge
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hge
        rcases ih hge with ⟨x, hx, hfx⟩
        exact ⟨x, by omega, hfx⟩
  exact hex n (by omega)

private theorem countCoprimeUpTo_eq_sumUpTo (n : Nat) :
    ∀ k : Nat, countCoprimeUpTo n k = sumUpTo (fun x => if Nat.gcd x n == 1 then 1 else 0) k
  | 0 => rfl
  | k + 1 => by
      unfold countCoprimeUpTo sumUpTo
      rw [countCoprimeUpTo_eq_sumUpTo n k]

private theorem totient_eq_sumUpTo (n : Nat) :
    totient n = sumUpTo (fun x => if Nat.gcd x n == 1 then 1 else 0) n :=
  countCoprimeUpTo_eq_sumUpTo n n

private theorem dvd_sub_of_mod_eq {m u v : Nat} (hm : 1 ≤ m) (huv : u ≤ v) (hmod : u % m = v % m) :
    m ∣ v - u := by
  have hdivu := Nat.div_add_mod u m
  have hdivv := Nat.div_add_mod v m
  have hqle : u / m ≤ v / m := by
    by_cases hgt : v / m < u / m
    · have : m * (v / m + 1) ≤ m * (u / m) := Nat.mul_le_mul_left m hgt
      have hrm : v % m < m := Nat.mod_lt v (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · omega
  have hsub : v - u = m * (v / m - u / m) := by
    rw [Nat.mul_sub]
    omega
  exact ⟨v / m - u / m, hsub⟩

private theorem totient_mul_coprime (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    totient (a * b) = totient a * totient b := by
  rw [totient_eq_sumUpTo (a * b), totient_eq_sumUpTo a, totient_eq_sumUpTo b]
  let enc : Nat → Nat := fun x => (x % a) * b + (x % b)
  have hbound : ∀ x, x < a * b → enc x < a * b := by
    intro x _
    have h1 : x % a < a := Nat.mod_lt x (by omega)
    have h2 : x % b < b := Nat.mod_lt x (by omega)
    have h3 : (x % a) * b + b ≤ a * b := by
      have : (x % a + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    dsimp only [enc]
    omega
  have hinj : ∀ x y, x < a * b → y < a * b → enc x = enc y → x = y := by
    intro x y hx hy heq
    have hxmb : x % b < b := Nat.mod_lt x (by omega)
    have hymb : y % b < b := Nat.mod_lt y (by omega)
    have hq : x % a = y % a := by
      have h1 : enc x / b = x % a := by
        dsimp only [enc]
        rw [Nat.mul_comm (x % a) b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxmb, Nat.add_zero]
      have h2 : enc y / b = y % a := by
        dsimp only [enc]
        rw [Nat.mul_comm (y % a) b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hymb, Nat.add_zero]
      rw [← h1, ← h2, heq]
    have hr : x % b = y % b := by
      have h1 : enc x % b = x % b := by
        dsimp only [enc]
        rw [Nat.mul_comm (x % a) b, Nat.mul_add_mod, Nat.mod_eq_of_lt hxmb]
      have h2 : enc y % b = y % b := by
        dsimp only [enc]
        rw [Nat.mul_comm (y % a) b, Nat.mul_add_mod, Nat.mod_eq_of_lt hymb]
      rw [← h1, ← h2, heq]
    have hdiff : ∀ u v, u ≤ v → v < a * b → u % a = v % a → u % b = v % b → u = v := by
      intro u v huv hv hae hbe
      have hda : a ∣ v - u := dvd_sub_of_mod_eq ha huv hae
      have hdb : b ∣ v - u := dvd_sub_of_mod_eq hb huv hbe
      rcases hda with ⟨k, hk⟩
      rw [hk] at hdb
      have hkb : b ∣ k := coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop) hdb
      rcases hkb with ⟨t, ht⟩
      rw [ht, ← Nat.mul_assoc] at hk
      cases t with
      | zero => simp at hk; omega
      | succ t' =>
        have hge : a * b ≤ v - u := by rw [hk]; exact Nat.le_mul_of_pos_right (a * b) (Nat.succ_pos t')
        omega
    by_cases hxy : x ≤ y
    · exact hdiff x y hxy hy hq hr
    · exact (hdiff y x (by omega) hx hq.symm hr.symm).symm
  let Q : Nat → Bool := fun z => (Nat.gcd (z / b) a == 1) && (Nat.gcd (z % b) b == 1)
  have hQenc : ∀ x, x < a * b → Q (enc x) = (Nat.gcd x (a * b) == 1) := by
    intro x _
    have hxmb : x % b < b := Nat.mod_lt x (by omega)
    have hdiv : enc x / b = x % a := by
      dsimp only [enc]
      rw [Nat.mul_comm (x % a) b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxmb, Nat.add_zero]
    have hmod : enc x % b = x % b := by
      dsimp only [enc]
      rw [Nat.mul_comm (x % a) b, Nat.mul_add_mod, Nat.mod_eq_of_lt hxmb]
    dsimp only [Q]
    rw [hdiv, hmod, gcd_mod_left x a, gcd_mod_left x b]
    cases h1 : (Nat.gcd x a == 1) with
    | true =>
      cases h2 : (Nat.gcd x b == 1) with
      | true =>
        have hab : Nat.gcd x (a * b) = 1 :=
          coprime_mul_right_iff.mpr ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
        rw [hab]; rfl
      | false =>
        have hnab : Nat.gcd x (a * b) ≠ 1 := fun hab => by
          have h2' := (coprime_mul_right_iff.mp hab).2
          rw [h2'] at h2; cases h2
        simp [hnab]
    | false =>
      have hnab : Nat.gcd x (a * b) ≠ 1 := fun hab => by
        have h1' := (coprime_mul_right_iff.mp hab).1
        rw [h1'] at h1; cases h1
      simp [hnab]
  have hrewrite :
      sumUpTo (fun x => if Nat.gcd x (a * b) == 1 then 1 else 0) (a * b) =
      sumUpTo (fun x => if Q (enc x) then 1 else 0) (a * b) :=
    sumUpTo_congr (a * b) (fun x hx => by rw [hQenc x hx])
  rw [hrewrite, sumUpTo_eq_of_inj_self enc hbound hinj Q]
  rw [sumUpTo_mul_split (fun z => if Q z then 1 else 0) b a]
  have hinner : ∀ q, q < a →
      sumUpTo (fun r => if Q (q * b + r) then 1 else 0) b =
        (if Nat.gcd q a == 1 then 1 else 0) * sumUpTo (fun r => if Nat.gcd r b == 1 then 1 else 0) b := by
    intro q _
    have hstep : ∀ r, r < b → Q (q * b + r) = ((Nat.gcd q a == 1) && (Nat.gcd r b == 1)) := by
      intro r hr
      dsimp only [Q]
      have hd : (q * b + r) / b = q := by
        rw [Nat.mul_comm q b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hm : (q * b + r) % b = r := by
        rw [Nat.mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hd, hm]
    rw [sumUpTo_congr b (fun r hr => by rw [hstep r hr])]
    cases (Nat.gcd q a == 1) with
    | true => simp
    | false => simp [sumUpTo_zero]
  rw [sumUpTo_congr a hinner, sumUpTo_mul_const]

private theorem totient_prime_pow (p e : Nat) (hp : IsPrime p) (he : 1 ≤ e) :
    totient (p ^ e) = p ^ (e - 1) * (p - 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hpe : p ^ e = p ^ (e - 1) * p := by
    cases e with
    | zero => omega
    | succ e' => simp [Nat.pow_succ]
  rw [totient_eq_sumUpTo (p ^ e), hpe, sumUpTo_mul_split _ p (p ^ (e - 1))]
  have hcop : ∀ x : Nat, Nat.gcd x (p ^ (e - 1) * p) = 1 ↔ x % p ≠ 0 := by
    intro x
    rw [← hpe]
    constructor
    · intro h hmod
      have hdp : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hdpe : p ∣ p ^ e := by rw [hpe]; exact Nat.dvd_mul_left p (p ^ (e - 1))
      have hg := Nat.dvd_gcd hdp hdpe
      rw [h] at hg
      have := Nat.le_of_dvd (by omega) hg
      omega
    · intro hmod
      have hndvd : ¬ (p ∣ x) := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      have hgp : Nat.gcd x p = 1 := (gcd_prime_eq_one_iff hp).mpr hndvd
      have hpow : ∀ k : Nat, Nat.gcd x (p ^ k) = 1 := by
        intro k
        induction k with
        | zero => exact Nat.gcd_one_right x
        | succ k' ih => rw [Nat.pow_succ]; exact coprime_mul_right_iff.mpr ⟨ih, hgp⟩
      exact hpow e
  have hblock : ∀ q : Nat,
      sumUpTo (fun r => if Nat.gcd (q * p + r) (p ^ (e - 1) * p) == 1 then 1 else 0) p = p - 1 := by
    intro q
    have hcongr : ∀ r, r < p →
        (if Nat.gcd (q * p + r) (p ^ (e - 1) * p) == 1 then 1 else 0) = (if r = 0 then 0 else 1) := by
      intro r hr
      have hmod : (q * p + r) % p = r := by
        rw [Nat.mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      by_cases hr0 : r = 0
      · subst hr0
        have hne : Nat.gcd (q * p + 0) (p ^ (e - 1) * p) ≠ 1 := fun h =>
          (hcop (q * p + 0)).mp h hmod
        have hbf : (Nat.gcd (q * p + 0) (p ^ (e - 1) * p) == 1) = false := beq_false_of_ne hne
        rw [hbf]; rfl
      · have heq : Nat.gcd (q * p + r) (p ^ (e - 1) * p) = 1 :=
          (hcop (q * p + r)).mpr (by rw [hmod]; exact hr0)
        simp [heq, hr0]
    rw [sumUpTo_congr p hcongr]
    have hsum : sumUpTo (fun r => (if r = 0 then 0 else 1) + (if r = 0 then 1 else 0)) p = p := by
      have hc : sumUpTo (fun r => (if r = 0 then 0 else 1) + (if r = 0 then 1 else 0)) p =
          sumUpTo (fun _ => 1) p :=
        sumUpTo_congr p (fun r _ => by by_cases h : r = 0 <;> simp [h])
      rw [hc, sumUpTo_const, Nat.mul_one]
    rw [sumUpTo_add, sumUpTo_single p 0 1 (by omega)] at hsum
    omega
  rw [sumUpTo_congr (p ^ (e - 1)) (fun q _ => hblock q), sumUpTo_const]

private theorem totient_prime (p : Nat) (hp : IsPrime p) : totient p = p - 1 := by
  have h := totient_prime_pow p 1 hp (Nat.le_refl 1)
  simp at h
  exact h

private theorem omega_prime_pow (p e : Nat) (hp : IsPrime p) (he : 1 ≤ e) : omega (p ^ e) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hpe_ge : p ≤ p ^ e := by
    cases e with
    | zero => omega
    | succ e' =>
      rw [Nat.pow_succ]
      exact Nat.le_mul_of_pos_left p (Nat.pow_pos (by omega))
  have hdvd_pow : ∀ (q : Nat), IsPrime q → ∀ k : Nat, q ∣ p ^ k → q ∣ p := by
    intro q hq k
    induction k with
    | zero =>
      intro h1
      rw [Nat.pow_zero] at h1
      have := Nat.le_of_dvd (by omega) h1
      have := hq.1; omega
    | succ k' ih =>
      intro h
      rw [Nat.pow_succ] at h
      rcases prime_dvd_mul hq h with h1 | h2
      · exact ih h1
      · exact h2
  have hdvd_iff : ∀ q : Nat, IsPrime q → (q ∣ p ^ e ↔ q = p) := by
    intro q hq
    constructor
    · intro h
      have hqp : q ∣ p := hdvd_pow q hq e h
      rcases hp.2 q hqp with h1 | heq
      · have := hq.1; omega
      · exact heq
    · intro heq; rw [heq]
      cases e with
      | zero => omega
      | succ e' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ e')
  have hsame : ∀ k : Nat, countPrimeDivsUpTo (p ^ e) k = countPrimeDivsUpTo p k := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
      unfold countPrimeDivsUpTo
      rw [ih]
      cases hpr : isPrimeBool (k' + 1) with
      | false => simp
      | true =>
        have hq := (isPrimeBool_iff (k' + 1)).mp hpr
        simp only [Bool.true_and]
        have hiff : (p ^ e % (k' + 1) = 0) ↔ (p % (k' + 1) = 0) := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, hdvd_iff (k' + 1) hq]
          constructor
          · intro heq; rw [heq]; exact Nat.dvd_refl p
          · intro hdp
            rcases hp.2 (k' + 1) hdp with h1 | heq
            · have := hq.1; omega
            · exact heq
        by_cases h0 : p % (k' + 1) = 0
        · have h1 := hiff.mpr h0
          rw [beq_iff_eq.mpr h0, beq_iff_eq.mpr h1]
        · have h1 : p ^ e % (k' + 1) ≠ 0 := fun hx => h0 (hiff.mp hx)
          simp [h0, h1]
  unfold omega
  rw [hsame (p ^ e), countPrimeDivsUpTo_eq_of_ge p (by omega) (p ^ e) hpe_ge]
  exact omega_prime p hp

private theorem split_prime_pow (p : Nat) (hp : IsPrime p) :
    ∀ n : Nat, 1 ≤ n → p ∣ n → ∃ e m : Nat, 1 ≤ e ∧ 1 ≤ m ∧ n = p ^ e * m ∧ Nat.gcd (p ^ e) m = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hdvd
    have hp2 : 2 ≤ p := hp.1
    rcases hdvd with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    have hqlt : q < n := by
      have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
      omega
    if hmod : q % p = 0 then
      have hpdq : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
      rcases ih q hqlt hqpos hpdq with ⟨e, m, he, hm, hqm, hcop⟩
      refine ⟨e + 1, m, by omega, hm, ?_, ?_⟩
      · rw [hq, hqm, Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc]
      · rw [Nat.pow_succ]
        have hpm : Nat.gcd p m = 1 := by
          have : Nat.gcd p m ∣ Nat.gcd (p ^ e) m :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left p m) (by
              cases e with
              | zero => omega
              | succ e' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ e'))) (Nat.gcd_dvd_right p m)
          rw [hcop] at this
          exact Nat.eq_one_of_dvd_one this
        exact coprime_mul_left_iff.mpr ⟨hcop, hpm⟩
    else
      have hnpdq : ¬ (p ∣ q) := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      refine ⟨1, q, Nat.le_refl 1, hqpos, ?_, ?_⟩
      · rw [Nat.pow_one]; exact hq
      · rw [Nat.pow_one, Nat.gcd_comm]
        exact (gcd_prime_eq_one_iff hp).mpr hnpdq

private theorem totient_lower_omega : ∀ n : Nat, 1 ≤ n → n ≤ 2 ^ (omega n) * totient n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    if h1 : n = 1 then
      subst h1
      rw [omega_one]
      decide
    else
      rcases exists_prime_dvd n (by omega) with ⟨p, hp, hdp⟩
      rcases split_prime_pow p hp n hn hdp with ⟨e, m, he, hm, hnm, hcop⟩
      have hpe_pos : 1 ≤ p ^ e := Nat.pow_pos (by have := hp.1; omega)
      have hpe_ge2 : 2 ≤ p ^ e := by
        cases e with
        | zero => omega
        | succ e' =>
          rw [Nat.pow_succ]
          have hpow1 : 1 ≤ p ^ e' := Nat.pow_pos (by have := hp.1; omega)
          have hp2 := hp.1
          have hmul : 1 * p ≤ p ^ e' * p := Nat.mul_le_mul_right p hpow1
          omega
      have hmlt : m < n := by
        have : 2 * m ≤ p ^ e * m := Nat.mul_le_mul_right m hpe_ge2
        omega
      have ihm := ih m hmlt hm
      have hpe_bound : p ^ e ≤ 2 * totient (p ^ e) := by
        rw [totient_prime_pow p e hp he]
        cases e with
        | zero => omega
        | succ e' =>
          simp only [Nat.add_sub_cancel, Nat.pow_succ]
          have hp2 := hp.1
          have h2 : p ≤ 2 * (p - 1) := by omega
          calc
            p ^ e' * p ≤ p ^ e' * (2 * (p - 1)) := Nat.mul_le_mul_left (p ^ e') h2
            _ = 2 * (p ^ e' * (p - 1)) := by rw [Nat.mul_left_comm]
      rw [hnm, omega_mul_coprime (p ^ e) m hpe_pos hm hcop,
          totient_mul_coprime (p ^ e) m hpe_pos hm hcop,
          omega_prime_pow p e hp he, Nat.pow_add, Nat.pow_one]
      calc
        p ^ e * m ≤ (2 * totient (p ^ e)) * (2 ^ omega m * totient m) :=
          Nat.mul_le_mul hpe_bound ihm
        _ = 2 * 2 ^ omega m * (totient (p ^ e) * totient m) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (totient (p ^ e)), ← Nat.mul_assoc, ← Nat.mul_assoc]

/-! ### Part 4: Concrete `Mat2` Subgroups and Exact Cardinalities -/

private theorem mat2_pred_iff (m u : Nat) (M : Mat2 m) :
    (IsGL2 m M ↔ isGL2Raw m M.a.val M.b.val M.c.val M.d.val = true) ∧
    (IsSplitCartan m M ↔
      ((M.b.val == 0) && (M.c.val == 0) && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
    (IsNormSplitCartan m M ↔
      ((((M.b.val == 0) && (M.c.val == 0)) || ((M.a.val == 0) && (M.d.val == 0))) &&
        isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
    (IsNonsplitCartan m u M ↔
      ((M.d.val == M.a.val) && (M.c.val == (u * M.b.val) % m) &&
        isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) := by
  have hgl : IsGL2 m M ↔ isGL2Raw m M.a.val M.b.val M.c.val M.d.val = true := by
    unfold IsGL2 isGL2Raw mat2Det
    exact beq_iff_eq.symm
  refine ⟨hgl, ?_, ?_, ?_⟩
  · unfold IsSplitCartan
    simp only [Bool.and_eq_true, beq_iff_eq, hgl, and_assoc]
  · unfold IsNormSplitCartan
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hgl]
  · unfold IsNonsplitCartan
    simp only [Bool.and_eq_true, beq_iff_eq, hgl, and_assoc]

private theorem isGL2Raw_diag (m a d : Nat) :
    isGL2Raw m a 0 0 d = ((Nat.gcd a m == 1) && (Nat.gcd d m == 1)) := by
  unfold isGL2Raw
  have h0 : (m - 0 % m) % m = 0 := by simp
  rw [Nat.zero_mul, h0, Nat.add_zero, gcd_mod_left (a * d) m]
  cases ha : (Nat.gcd a m == 1) with
  | true =>
    cases hd : (Nat.gcd d m == 1) with
    | true =>
      have := coprime_mul_left_iff.mpr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hd⟩
      rw [this]; rfl
    | false =>
      have hne : Nat.gcd (a * d) m ≠ 1 := fun h => by
        have := (coprime_mul_left_iff.mp h).2
        rw [this] at hd; cases hd
      simp [hne]
  | false =>
    have hne : Nat.gcd (a * d) m ≠ 1 := fun h => by
      have := (coprime_mul_left_iff.mp h).1
      rw [this] at ha; cases ha
    simp [hne]

private theorem countSplitCartan_eq (m : Nat) (hm : 1 ≤ m) :
    countSplitCartan m = totient m * totient m := by
  unfold countSplitCartan count4
  rw [totient_eq_sumUpTo m]
  have hinner : ∀ a : Nat,
      sumUpTo (fun b =>
        sumUpTo (fun c =>
          sumUpTo (fun d =>
            if ((b == 0) && (c == 0) && isGL2Raw m a b c d) then 1 else 0) m) m) m =
      (if Nat.gcd a m == 1 then 1 else 0) * sumUpTo (fun d => if Nat.gcd d m == 1 then 1 else 0) m := by
    intro a
    have hb : ∀ b, b < m →
        sumUpTo (fun c =>
          sumUpTo (fun d =>
            if ((b == 0) && (c == 0) && isGL2Raw m a b c d) then 1 else 0) m) m =
        if b = 0 then (if Nat.gcd a m == 1 then 1 else 0) * sumUpTo (fun d => if Nat.gcd d m == 1 then 1 else 0) m
        else 0 := by
      intro b _
      by_cases hb0 : b = 0
      · subst hb0
        rw [if_pos rfl]
        have hc : ∀ c, c < m →
            sumUpTo (fun d =>
              if ((0 == 0) && (c == 0) && isGL2Raw m a 0 c d) then 1 else 0) m =
            if c = 0 then (if Nat.gcd a m == 1 then 1 else 0) * sumUpTo (fun d => if Nat.gcd d m == 1 then 1 else 0) m
            else 0 := by
          intro c _
          by_cases hc0 : c = 0
          · subst hc0
            rw [if_pos rfl]
            have hstep :
                sumUpTo (fun d => if ((0 == 0) && (0 == 0) && isGL2Raw m a 0 0 d) then 1 else 0) m =
                sumUpTo (fun d => if ((Nat.gcd a m == 1) && (Nat.gcd d m == 1)) then 1 else 0) m :=
              sumUpTo_congr m (fun d _ => by rw [isGL2Raw_diag m a d]; rfl)
            rw [hstep]
            cases (Nat.gcd a m == 1) with
            | true => simp
            | false =>
              have h0 : sumUpTo (fun d => if (false && (Nat.gcd d m == 1)) then 1 else 0) m =
                  sumUpTo (fun _ => 0) m :=
                sumUpTo_congr m (fun _ _ => rfl)
              rw [h0, sumUpTo_zero]; simp
          · rw [if_neg hc0]
            have hcf : (c == 0) = false := beq_false_of_ne hc0
            have h0 : sumUpTo (fun d => if ((0 == 0) && (c == 0) && isGL2Raw m a 0 c d) then 1 else 0) m =
                sumUpTo (fun _ => 0) m :=
              sumUpTo_congr m (fun d _ => by rw [hcf]; rfl)
            rw [h0, sumUpTo_zero]
        rw [sumUpTo_congr m hc, sumUpTo_single m 0 _ (by omega)]
      · rw [if_neg hb0]
        have hbf : (b == 0) = false := beq_false_of_ne hb0
        have h0 : sumUpTo (fun c => sumUpTo (fun d => if ((b == 0) && (c == 0) && isGL2Raw m a b c d) then 1 else 0) m) m =
            sumUpTo (fun _ => 0) m :=
          sumUpTo_congr m (fun c _ => by
            have h0' : sumUpTo (fun d => if ((b == 0) && (c == 0) && isGL2Raw m a b c d) then 1 else 0) m =
                sumUpTo (fun _ => 0) m :=
              sumUpTo_congr m (fun d _ => by rw [hbf]; rfl)
            rw [h0', sumUpTo_zero])
        rw [h0, sumUpTo_zero]
    rw [sumUpTo_congr m hb, sumUpTo_single m 0 _ (by omega)]
  rw [sumUpTo_congr m (fun a _ => hinner a), sumUpTo_mul_const]

private theorem isGL2Raw_prime_iff (p a b c d : Nat) (hp : IsPrime p) :
    isGL2Raw p a b c d = true ↔ (a * d + (p - (b * c) % p) % p) % p ≠ 0 := by
  unfold isGL2Raw
  rw [beq_iff_eq, gcd_prime_eq_one_iff hp, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]

private theorem mod_add_sub_eq_zero_iff (p u v : Nat) (hp : 1 ≤ p) :
    (u + (p - v % p) % p) % p = 0 ↔ u % p = v % p := by
  have hx : u % p < p := Nat.mod_lt u (by omega)
  have hy : v % p < p := Nat.mod_lt v (by omega)
  constructor
  · intro h0
    have h0' : (u % p + (p - v % p) % p) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod] at h0
      exact h0
    by_cases hy0 : v % p = 0
    · rw [hy0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hx] at h0'
      rw [h0', hy0]
    · rw [Nat.mod_eq_of_lt (by omega : p - v % p < p)] at h0'
      by_cases hlt : u % p + (p - v % p) < p
      · rw [Nat.mod_eq_of_lt hlt] at h0'; omega
      · have hsub : (u % p + (p - v % p)) % p = u % p + (p - v % p) - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ u % p + (p - v % p)), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h0'; omega
  · intro heq
    rw [Nat.add_mod, heq, Nat.mod_mod]
    by_cases hy0 : v % p = 0
    · rw [hy0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega : p - v % p < p), Nat.add_sub_of_le (by omega), Nat.mod_self]

private theorem isGL2Raw_anti_prime (p b c : Nat) (hp : IsPrime p) (hb : b < p) (hc : c < p) :
    isGL2Raw p 0 b c 0 = true ↔ b ≠ 0 ∧ c ≠ 0 := by
  have hp2 := hp.1
  rw [isGL2Raw_prime_iff p 0 b c 0 hp, Nat.zero_mul, ne_eq, mod_add_sub_eq_zero_iff p 0 (b * c) (by omega),
      Nat.zero_mod, eq_comm, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hndvd
    constructor
    · intro hb0; subst hb0; rw [Nat.zero_mul] at hndvd; exact hndvd (Nat.dvd_zero p)
    · intro hc0; subst hc0; rw [Nat.mul_zero] at hndvd; exact hndvd (Nat.dvd_zero p)
  · rintro ⟨hb0, hc0⟩ hdvd
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega

private theorem countNormSplitCartan_prime (p : Nat) (hp : IsPrime p) :
    countNormSplitCartan p = 2 * (p - 1) * (p - 1) := by
  have hp2 := hp.1
  unfold countNormSplitCartan count4
  have hdisj : ∀ a b c d, a < p → b < p → c < p → d < p →
      (if ((((b == 0) && (c == 0)) || ((a == 0) && (d == 0))) && isGL2Raw p a b c d) then 1 else 0) =
      (if ((b == 0) && (c == 0) && isGL2Raw p a b c d) then 1 else 0) +
      (if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) := by
    intro a b c d _ _ _ _
    by_cases h1 : (b == 0) && (c == 0)
    · by_cases h2 : (a == 0) && (d == 0)
      · have ha0 : a = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h2).1
        have hd0 : d = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h2).2
        have hb0 : b = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h1).1
        have hc0 : c = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h1).2
        subst ha0 hd0 hb0 hc0
        have hglf : isGL2Raw p 0 0 0 0 = false := by
          unfold isGL2Raw
          have h0 : (p - 0 % p) % p = 0 := by simp
          rw [Nat.zero_mul, h0, Nat.add_zero, Nat.zero_mod, Nat.gcd_zero_left]
          exact beq_false_of_ne (by omega)
        simp [hglf]
      · simp [h1, h2]
    · by_cases h2 : (a == 0) && (d == 0)
      · simp [h1, h2]
      · simp [h1, h2]
  have hsplit :
      sumUpTo (fun a => sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d =>
        if ((((b == 0) && (c == 0)) || ((a == 0) && (d == 0))) && isGL2Raw p a b c d) then 1 else 0) p) p) p) p =
      countSplitCartan p +
      sumUpTo (fun a => sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d =>
        if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) p) p) p) p := by
    unfold countSplitCartan count4
    rw [sumUpTo_congr p (fun a ha =>
          sumUpTo_congr p (fun b hb =>
            sumUpTo_congr p (fun c hc =>
              sumUpTo_congr p (fun d hd => hdisj a b c d ha hb hc hd))))]
    rw [sumUpTo_congr p (fun a _ =>
          sumUpTo_congr p (fun b _ =>
            sumUpTo_congr p (fun c _ => sumUpTo_add _ _ p)))]
    rw [sumUpTo_congr p (fun a _ =>
          sumUpTo_congr p (fun b _ => sumUpTo_add _ _ p))]
    rw [sumUpTo_congr p (fun a _ => sumUpTo_add _ _ p)]
    rw [sumUpTo_add]
  rw [hsplit, countSplitCartan_eq p (by omega), totient_prime p hp]
  have hanti :
      sumUpTo (fun a => sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d =>
        if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) p) p) p) p =
      (p - 1) * (p - 1) := by
    have ha : ∀ a, a < p →
        sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d =>
          if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) p) p) p =
        if a = 0 then (p - 1) * (p - 1) else 0 := by
      intro a _
      by_cases ha0 : a = 0
      · subst ha0
        rw [if_pos rfl]
        have hbc : ∀ b, b < p →
            sumUpTo (fun c => sumUpTo (fun d =>
              if ((0 == 0) && (d == 0) && isGL2Raw p 0 b c d) then 1 else 0) p) p =
            if b = 0 then 0 else p - 1 := by
          intro b hb
          have hc : ∀ c, c < p →
              sumUpTo (fun d =>
                if ((0 == 0) && (d == 0) && isGL2Raw p 0 b c d) then 1 else 0) p =
              if b ≠ 0 ∧ c ≠ 0 then 1 else 0 := by
            intro c hc
            have hd : ∀ d, d < p →
                (if ((0 == 0) && (d == 0) && isGL2Raw p 0 b c d) then 1 else 0) =
                if d = 0 then (if b ≠ 0 ∧ c ≠ 0 then 1 else 0) else 0 := by
              intro d _
              by_cases hd0 : d = 0
              · subst hd0
                simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
                by_cases hnz : b ≠ 0 ∧ c ≠ 0
                · rw [if_pos hnz, (isGL2Raw_anti_prime p b c hp hb hc).mpr hnz]; rfl
                · rw [if_neg hnz]
                  have hf : isGL2Raw p 0 b c 0 = false := by
                    cases hg : isGL2Raw p 0 b c 0 with
                    | false => rfl
                    | true => exact absurd ((isGL2Raw_anti_prime p b c hp hb hc).mp hg) hnz
                  rw [hf]; rfl
              · have hdf : (d == 0) = false := beq_false_of_ne hd0
                simp [hd0, hdf]
            rw [sumUpTo_congr p hd, sumUpTo_single p 0 _ (by omega)]
          rw [sumUpTo_congr p hc]
          by_cases hb0 : b = 0
          · subst hb0
            rw [if_pos rfl]
            have h0 : sumUpTo (fun c => if 0 ≠ 0 ∧ c ≠ 0 then 1 else 0) p = sumUpTo (fun _ => 0) p :=
              sumUpTo_congr p (fun _ _ => by simp)
            rw [h0, sumUpTo_zero]
          · rw [if_neg hb0]
            have hsum : sumUpTo (fun c => (if b ≠ 0 ∧ c ≠ 0 then 1 else 0) + (if c = 0 then 1 else 0)) p = p := by
              have hc' : sumUpTo (fun c => (if b ≠ 0 ∧ c ≠ 0 then 1 else 0) + (if c = 0 then 1 else 0)) p =
                  sumUpTo (fun _ => 1) p :=
                sumUpTo_congr p (fun c _ => by by_cases h : c = 0 <;> simp [h, hb0])
              rw [hc', sumUpTo_const, Nat.mul_one]
            rw [sumUpTo_add, sumUpTo_single p 0 1 (by omega)] at hsum
            omega
        rw [sumUpTo_congr p hbc]
        have hsum : sumUpTo (fun b => (if b = 0 then 0 else p - 1) + (if b = 0 then p - 1 else 0)) p = p * (p - 1) := by
          have hc' : sumUpTo (fun b => (if b = 0 then 0 else p - 1) + (if b = 0 then p - 1 else 0)) p =
              sumUpTo (fun _ => p - 1) p :=
            sumUpTo_congr p (fun b _ => by by_cases h : b = 0 <;> simp [h])
          rw [hc', sumUpTo_const]
        rw [sumUpTo_add, sumUpTo_single p 0 (p - 1) (by omega)] at hsum
        have hmul : p * (p - 1) = (p - 1) * (p - 1) + (p - 1) := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.add_mul]
        omega
      · rw [if_neg ha0]
        have haf : (a == 0) = false := beq_false_of_ne ha0
        have h0 : sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d =>
            if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) p) p) p = sumUpTo (fun _ => 0) p :=
          sumUpTo_congr p (fun b _ => by
            have h0c : sumUpTo (fun c => sumUpTo (fun d =>
                if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) p) p = sumUpTo (fun _ => 0) p :=
              sumUpTo_congr p (fun c _ => by
                have h0d : sumUpTo (fun d =>
                    if ((a == 0) && (d == 0) && isGL2Raw p a b c d) then 1 else 0) p = sumUpTo (fun _ => 0) p :=
                  sumUpTo_congr p (fun d _ => by rw [haf]; rfl)
                rw [h0d, sumUpTo_zero])
            rw [h0c, sumUpTo_zero])
        rw [h0, sumUpTo_zero]
    rw [sumUpTo_congr p ha, sumUpTo_single p 0 _ (by omega)]
  rw [hanti, Nat.two_mul, Nat.add_mul]

private theorem exists_mod_inv_prime {p a : Nat} (hp : IsPrime p) (ha0 : a ≠ 0) (hap : a < p) :
    ∃ inv : Nat, inv < p ∧ (a * inv) % p = 1 := by
  have hp2 := hp.1
  let f : Nat → Nat := fun x => (a * x) % p
  have hbound : ∀ x, x < p → f x < p := fun x _ => Nat.mod_lt _ (by omega)
  have hinj : ∀ x y, x < p → y < p → f x = f y → x = y := by
    intro x y hx hy heq
    have hdiff : ∀ u v, u ≤ v → v < p → (a * u) % p = (a * v) % p → u = v := by
      intro u v huv hv hmod
      have hdv : p ∣ a * (v - u) := by
        have hle : a * u ≤ a * v := Nat.mul_le_mul_left a huv
        have h1 : p ∣ a * v - a * u := dvd_sub_of_mod_eq (by omega) hle hmod
        rwa [← Nat.mul_sub] at h1
      rcases prime_dvd_mul hp hdv with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · by_cases h0 : v - u = 0
        · omega
        · have := Nat.le_of_dvd (by omega) h2; omega
    by_cases hxy : x ≤ y
    · exact hdiff x y hxy hy heq
    · exact (hdiff y x (by omega) hx heq.symm).symm
  exact surj_of_inj_self f hbound hinj 1 (by omega)

private theorem countNonsplitCartan_prime (p u : Nat) (hp : IsPrime p) (_hp3 : 3 ≤ p)
    (hns : IsNonSquareMod p u) :
    countNonsplitCartan p u = p * p - 1 := by
  have hp2 := hp.1
  unfold countNonsplitCartan count4
  have hgl_iff : ∀ a b, a < p → b < p →
      (isGL2Raw p a b ((u * b) % p) a = true ↔ ¬ (a = 0 ∧ b = 0)) := by
    intro a b ha hb
    rw [isGL2Raw_prime_iff p a b ((u * b) % p) a hp]
    constructor
    · intro hne ⟨ha0, hb0⟩
      subst ha0 hb0
      simp at hne
    · intro hnz h0
      by_cases hb0 : b = 0
      · subst hb0
        have ha0 : a ≠ 0 := fun h => hnz ⟨h, rfl⟩
        simp only [Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero] at h0
        rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;>
          (have := Nat.le_of_dvd (by omega) h1; omega)
      · rcases exists_mod_inv_prime hp hb0 hb with ⟨inv, _, hinv⟩
        have hcong : (a * a) % p = (b * (u * b)) % p := by
          have h1 : (b * ((u * b) % p)) % p = (b * (u * b)) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1] at h0
          exact (mod_add_sub_eq_zero_iff p (a * a) (b * (u * b)) (by omega)).mp h0
        have hsq : ((a * inv) * (a * inv)) % p = u % p := by
          calc
            ((a * inv) * (a * inv)) % p
                = ((a * a) * (inv * inv)) % p := by
                  congr 1
                  rw [Nat.mul_assoc, Nat.mul_left_comm inv a, ← Nat.mul_assoc, Nat.mul_assoc]
            _ = (((a * a) % p) * (inv * inv)) % p := by
                  rw [Nat.mul_mod ((a * a) % p), Nat.mod_mod, ← Nat.mul_mod]
            _ = (((b * (u * b)) % p) * (inv * inv)) % p := by rw [hcong]
            _ = ((b * (u * b)) * (inv * inv)) % p := by
                  rw [Nat.mul_mod ((b * (u * b)) % p), Nat.mod_mod, ← Nat.mul_mod]
            _ = (u * ((b * inv) * (b * inv))) % p := by
                  congr 1
                  rw [Nat.mul_left_comm b u b, Nat.mul_assoc u (b * b),
                      Nat.mul_assoc b b (inv * inv), Nat.mul_left_comm b inv inv,
                      ← Nat.mul_assoc b inv]
            _ = (u % p * (((b * inv) % p * ((b * inv) % p)) % p)) % p := by
                  rw [Nat.mul_mod u, Nat.mul_mod (b * inv)]
            _ = u % p := by
                  rw [hinv, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one, Nat.mod_mod]
        exact hns (a * inv) hsq
  have hinner : ∀ a, a < p →
      sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d =>
        if ((d == a) && (c == (u * b) % p) && isGL2Raw p a b c d) then 1 else 0) p) p) p =
      if a = 0 then p - 1 else p := by
    intro a ha
    have hb : ∀ b, b < p →
        sumUpTo (fun c => sumUpTo (fun d =>
          if ((d == a) && (c == (u * b) % p) && isGL2Raw p a b c d) then 1 else 0) p) p =
        if a = 0 ∧ b = 0 then 0 else 1 := by
      intro b hb
      have hc : ∀ c, c < p →
          sumUpTo (fun d =>
            if ((d == a) && (c == (u * b) % p) && isGL2Raw p a b c d) then 1 else 0) p =
          if c = (u * b) % p then (if a = 0 ∧ b = 0 then 0 else 1) else 0 := by
        intro c _
        by_cases hceq : c = (u * b) % p
        · subst hceq
          rw [if_pos rfl]
          have hd : ∀ d, d < p →
              (if ((d == a) && ((u * b) % p == (u * b) % p) && isGL2Raw p a b ((u * b) % p) d) then 1 else 0) =
              if d = a then (if a = 0 ∧ b = 0 then 0 else 1) else 0 := by
            intro d _
            by_cases hdeq : d = a
            · rw [hdeq]
              simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
              by_cases hab0 : a = 0 ∧ b = 0
              · rw [if_pos hab0]
                have hf : isGL2Raw p a b ((u * b) % p) a = false := by
                  cases hg : isGL2Raw p a b ((u * b) % p) a with
                  | false => rfl
                  | true => exact absurd hab0 ((hgl_iff a b ha hb).mp hg)
                rw [hf]; rfl
              · rw [if_neg hab0, (hgl_iff a b ha hb).mpr hab0]; rfl
            · have hdf : (d == a) = false := beq_false_of_ne hdeq
              simp [hdeq, hdf]
          rw [sumUpTo_congr p hd, sumUpTo_single p a _ ha]
        · rw [if_neg hceq]
          have hcf : (c == (u * b) % p) = false := beq_false_of_ne hceq
          have h0 : sumUpTo (fun d =>
              if ((d == a) && (c == (u * b) % p) && isGL2Raw p a b c d) then 1 else 0) p = sumUpTo (fun _ => 0) p :=
            sumUpTo_congr p (fun d _ => by rw [hcf, Bool.and_false]; rfl)
          rw [h0, sumUpTo_zero]
      rw [sumUpTo_congr p hc, sumUpTo_single p ((u * b) % p) _ (Nat.mod_lt _ (by omega))]
    rw [sumUpTo_congr p hb]
    by_cases ha0 : a = 0
    · subst ha0
      rw [if_pos rfl]
      have hsum : sumUpTo (fun b => (if 0 = 0 ∧ b = 0 then 0 else 1) + (if b = 0 then 1 else 0)) p = p := by
        have hc' : sumUpTo (fun b => (if 0 = 0 ∧ b = 0 then 0 else 1) + (if b = 0 then 1 else 0)) p =
            sumUpTo (fun _ => 1) p :=
          sumUpTo_congr p (fun b _ => by by_cases h : b = 0 <;> simp [h])
        rw [hc', sumUpTo_const, Nat.mul_one]
      rw [sumUpTo_add, sumUpTo_single p 0 1 (by omega)] at hsum
      omega
    · rw [if_neg ha0]
      have hc' : sumUpTo (fun b => if a = 0 ∧ b = 0 then 0 else 1) p = sumUpTo (fun _ => 1) p :=
        sumUpTo_congr p (fun _ _ => by simp [ha0])
      rw [hc', sumUpTo_const, Nat.mul_one]
  rw [sumUpTo_congr p hinner]
  have hsum : sumUpTo (fun a => (if a = 0 then p - 1 else p) + (if a = 0 then 1 else 0)) p = p * p := by
    have hc' : sumUpTo (fun a => (if a = 0 then p - 1 else p) + (if a = 0 then 1 else 0)) p =
        sumUpTo (fun _ => p) p :=
      sumUpTo_congr p (fun a _ => by by_cases h : a = 0 <;> simp [h]; omega)
    rw [hc', sumUpTo_const]
  rw [sumUpTo_add, sumUpTo_single p 0 1 (by omega)] at hsum
  omega

private theorem countGL2_prime (p : Nat) (hp : IsPrime p) :
    countGL2 p = p * (p - 1) * (p * p - 1) := by
  have hp2 := hp.1
  unfold countGL2 count4
  have hswap : ∀ a,
      sumUpTo (fun b => sumUpTo (fun c => sumUpTo (fun d => if isGL2Raw p a b c d then 1 else 0) p) p) p =
      sumUpTo (fun c => sumUpTo (fun b => sumUpTo (fun d => if isGL2Raw p a b c d then 1 else 0) p) p) p := by
    intro a
    exact sumUpTo_swap (fun b c => sumUpTo (fun d => if isGL2Raw p a b c d then 1 else 0) p) p p
  rw [sumUpTo_congr p (fun a _ => hswap a)]
  have hcol : ∀ a c, a < p → c < p →
      sumUpTo (fun b => sumUpTo (fun d => if isGL2Raw p a b c d then 1 else 0) p) p =
      if a = 0 ∧ c = 0 then 0 else p * (p - 1) := by
    intro a c ha hc
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hc0 : c = 0
      · subst hc0
        rw [if_pos ⟨rfl, rfl⟩]
        have hf : ∀ b d, isGL2Raw p 0 b 0 d = false := by
          intro b d
          unfold isGL2Raw
          have h0 : (p - 0 % p) % p = 0 := by simp
          rw [Nat.zero_mul, Nat.mul_zero, h0, Nat.add_zero, Nat.zero_mod, Nat.gcd_zero_left]
          exact beq_false_of_ne (by omega)
        have h0 : sumUpTo (fun b => sumUpTo (fun d => if isGL2Raw p 0 b 0 d then 1 else 0) p) p =
            sumUpTo (fun _ => 0) p :=
          sumUpTo_congr p (fun b _ => by
            have h0' : sumUpTo (fun d => if isGL2Raw p 0 b 0 d then 1 else 0) p = sumUpTo (fun _ => 0) p :=
              sumUpTo_congr p (fun d _ => by rw [hf b d]; rfl)
            rw [h0', sumUpTo_zero])
        rw [h0, sumUpTo_zero]
      · rw [if_neg (fun h => hc0 h.2)]
        have hb : ∀ b, b < p →
            sumUpTo (fun d => if isGL2Raw p 0 b c d then 1 else 0) p =
            if b = 0 then 0 else p := by
          intro b hb
          have hd : ∀ d, d < p → isGL2Raw p 0 b c d = decide (b ≠ 0) := by
            intro d _
            have hiff : isGL2Raw p 0 b c d = true ↔ b ≠ 0 := by
              have h1 : isGL2Raw p 0 b c d = isGL2Raw p 0 b c 0 := by
                unfold isGL2Raw; simp
              rw [h1, isGL2Raw_anti_prime p b c hp hb hc]
              exact ⟨fun h => h.1, fun h => ⟨h, hc0⟩⟩
            by_cases hbnz : b ≠ 0
            · rw [decide_eq_true hbnz, hiff.mpr hbnz]
            · rw [decide_eq_false hbnz]
              cases hg : isGL2Raw p 0 b c d with
              | false => rfl
              | true => exact absurd (hiff.mp hg) hbnz
          rw [sumUpTo_congr p (fun d hdl => by rw [hd d hdl])]
          by_cases hb0 : b = 0
          · subst hb0
            have h0 : sumUpTo (fun _ => if decide (0 ≠ 0) then 1 else 0) p = sumUpTo (fun _ => 0) p :=
              sumUpTo_congr p (fun _ _ => rfl)
            rw [h0, sumUpTo_zero]; rfl
          · rw [if_neg hb0]
            have hc1 : sumUpTo (fun _ => if decide (b ≠ 0) then 1 else 0) p = sumUpTo (fun _ => 1) p :=
              sumUpTo_congr p (fun _ _ => by simp [hb0])
            rw [hc1, sumUpTo_const, Nat.mul_one]
        rw [sumUpTo_congr p hb]
        have hsum : sumUpTo (fun b => (if b = 0 then 0 else p) + (if b = 0 then p else 0)) p = p * p := by
          have hc' : sumUpTo (fun b => (if b = 0 then 0 else p) + (if b = 0 then p else 0)) p =
              sumUpTo (fun _ => p) p :=
            sumUpTo_congr p (fun b _ => by by_cases h : b = 0 <;> simp [h])
          rw [hc', sumUpTo_const]
        rw [sumUpTo_add, sumUpTo_single p 0 p (by omega)] at hsum
        have hmul : p * (p - 1) + p = p * p := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.mul_add]
        omega
    · rw [if_neg (fun h => ha0 h.1)]
      rcases exists_mod_inv_prime hp ha0 ha with ⟨inv, _, hinv⟩
      have hb : ∀ b, b < p →
          sumUpTo (fun d => if isGL2Raw p a b c d then 1 else 0) p = p - 1 := by
        intro b _
        let d0 := (inv * (b * c)) % p
        have hd0_lt : d0 < p := Nat.mod_lt _ (by omega)
        have huniq : ∀ d, d < p → (isGL2Raw p a b c d = true ↔ d ≠ d0) := by
          intro d hd
          rw [isGL2Raw_prime_iff p a b c d hp]
          have hzero : (a * d + (p - (b * c) % p) % p) % p = 0 ↔ d = d0 := by
            rw [mod_add_sub_eq_zero_iff p (a * d) (b * c) (by omega)]
            constructor
            · intro heq
              have h1 : d = (inv * (a * d)) % p := by
                rw [← Nat.mul_assoc, Nat.mul_comm inv a, Nat.mul_mod, hinv, Nat.one_mul,
                    Nat.mod_mod, Nat.mod_eq_of_lt hd]
              rw [h1, Nat.mul_mod inv (a * d), heq, ← Nat.mul_mod]
            · intro heq
              rw [heq]
              dsimp only [d0]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                  Nat.mul_mod (a * inv), hinv, Nat.one_mul, Nat.mod_mod]
          rw [ne_eq, hzero]
        have hcongr : ∀ d, d < p → (if isGL2Raw p a b c d then 1 else 0) = (if d = d0 then 0 else 1) := by
          intro d hd
          by_cases hdeq : d = d0
          · rw [if_pos hdeq]
            have hf : isGL2Raw p a b c d = false := by
              cases hg : isGL2Raw p a b c d with
              | false => rfl
              | true => exact absurd hdeq ((huniq d hd).mp hg)
            rw [hf]; rfl
          · rw [if_neg hdeq, (huniq d hd).mpr hdeq]; rfl
        rw [sumUpTo_congr p hcongr]
        have hsum : sumUpTo (fun d => (if d = d0 then 0 else 1) + (if d = d0 then 1 else 0)) p = p := by
          have hc' : sumUpTo (fun d => (if d = d0 then 0 else 1) + (if d = d0 then 1 else 0)) p =
              sumUpTo (fun _ => 1) p :=
            sumUpTo_congr p (fun d _ => by by_cases h : d = d0 <;> simp [h])
          rw [hc', sumUpTo_const, Nat.mul_one]
        rw [sumUpTo_add, sumUpTo_single p d0 1 hd0_lt] at hsum
        omega
      rw [sumUpTo_congr p hb, sumUpTo_const]
  rw [sumUpTo_congr p (fun a ha => sumUpTo_congr p (fun c hc => hcol a c ha hc))]
  have ha_eval : ∀ a, a < p →
      sumUpTo (fun c => if a = 0 ∧ c = 0 then 0 else p * (p - 1)) p =
      if a = 0 then (p - 1) * (p * (p - 1)) else p * (p * (p - 1)) := by
    intro a _
    by_cases ha0 : a = 0
    · subst ha0
      rw [if_pos rfl]
      have hsum : sumUpTo (fun c => (if 0 = 0 ∧ c = 0 then 0 else p * (p - 1)) +
          (if c = 0 then p * (p - 1) else 0)) p = p * (p * (p - 1)) := by
        have hc' : sumUpTo (fun c => (if 0 = 0 ∧ c = 0 then 0 else p * (p - 1)) +
            (if c = 0 then p * (p - 1) else 0)) p = sumUpTo (fun _ => p * (p - 1)) p :=
          sumUpTo_congr p (fun c _ => by by_cases h : c = 0 <;> simp [h])
        rw [hc', sumUpTo_const]
      rw [sumUpTo_add, sumUpTo_single p 0 (p * (p - 1)) (by omega)] at hsum
      have hmul : (p - 1) * (p * (p - 1)) + p * (p - 1) = p * (p * (p - 1)) := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.add_mul]
      omega
    · rw [if_neg ha0]
      have hc' : sumUpTo (fun c => if a = 0 ∧ c = 0 then 0 else p * (p - 1)) p =
          sumUpTo (fun _ => p * (p - 1)) p :=
        sumUpTo_congr p (fun _ _ => by simp [ha0])
      rw [hc', sumUpTo_const]
  rw [sumUpTo_congr p ha_eval]
  have hsum : sumUpTo (fun a => (if a = 0 then (p - 1) * (p * (p - 1)) else p * (p * (p - 1))) +
      (if a = 0 then p * (p - 1) else 0)) p = p * (p * (p * (p - 1))) := by
    have hc' : sumUpTo (fun a => (if a = 0 then (p - 1) * (p * (p - 1)) else p * (p * (p - 1))) +
        (if a = 0 then p * (p - 1) else 0)) p = sumUpTo (fun _ => p * (p * (p - 1))) p :=
      sumUpTo_congr p (fun a _ => by
        by_cases h : a = 0
        · rw [if_pos h, if_pos h]
          cases p with
          | zero => omega
          | succ p' => simp [Nat.add_mul]
        · rw [if_neg h, if_neg h, Nat.add_zero])
    rw [hc', sumUpTo_const]
  rw [sumUpTo_add, sumUpTo_single p 0 (p * (p - 1)) (by omega)] at hsum
  have hfin : p * (p - 1) * (p * p - 1) + p * (p - 1) = p * (p * (p * (p - 1))) := by
    have h1 : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega)
    calc
      p * (p - 1) * (p * p - 1) + p * (p - 1)
          = p * (p - 1) * (p * p - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = p * (p - 1) * (p * p) := by rw [Nat.sub_add_cancel h1]
      _ = p * (p * (p * (p - 1))) := by rw [Nat.mul_comm (p * (p - 1)), Nat.mul_assoc]
  omega

private theorem gspOrderPrime_one (p : Nat) (hp : IsPrime p) :
    gspOrderPrime 1 p = countGL2 p := by
  rw [countGL2_prime p hp]
  change (p - 1) * p ^ (1 * 1) * (1 * (p ^ (2 * 1) - 1)) = p * (p - 1) * (p * p - 1)
  rw [Nat.mul_one, Nat.pow_one, Nat.one_mul, Nat.mul_one, Nat.pow_two, Nat.mul_comm (p - 1) p]

/-! ### Part 5: Positive Rank-2 Bounds and Disproof of Stronger `GSp_{2d}` Conjecture -/

private theorem spFactorProd_mono (p : Nat) (hp : 2 ≤ p) :
    ∀ {d1 d2 : Nat}, d1 ≤ d2 → spFactorProd p d1 ≤ spFactorProd p d2 := by
  intro d1 d2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    change spFactorProd p d1 ≤ spFactorProd p m * (p ^ (2 * (m + 1)) - 1)
    have hge : 1 ≤ p ^ (2 * (m + 1)) - 1 := by
      have h1 : 2 ≤ p ^ (2 * (m + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.pow_two]
        have hpos : 1 ≤ p ^ (2 * m) * p := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have hle1 : p ≤ (p ^ (2 * m) * p) * p := Nat.le_mul_of_pos_left p hpos
        rw [Nat.mul_assoc] at hle1
        omega
      omega
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hge)

private theorem pow_mono_right {p a b : Nat} (hp : 1 ≤ p) (hab : a ≤ b) : p ^ a ≤ p ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hp)

private theorem gspOrderPrime_ge_gl2 (d p : Nat) (hd : 1 ≤ d) (hp : IsPrime p) :
    p * (p - 1) * (p * p - 1) ≤ gspOrderPrime d p := by
  have hp2 := hp.1
  have h1 : gspOrderPrime 1 p = p * (p - 1) * (p * p - 1) := by
    rw [gspOrderPrime_one p hp, countGL2_prime p hp]
  rw [← h1]
  unfold gspOrderPrime
  have hpow : p ^ (1 * 1) ≤ p ^ (d * d) :=
    pow_mono_right (by omega) (Nat.mul_le_mul hd hd)
  have hsp : spFactorProd p 1 ≤ spFactorProd p d := spFactorProd_mono p hp2 hd
  exact Nat.mul_le_mul (Nat.mul_le_mul_left (p - 1) hpow) hsp

private theorem gspOrderPrime_ge_d2 (d p : Nat) (hd : 2 ≤ d) (hp : IsPrime p) :
    p * p * (p * (p - 1) * (p * p - 1)) ≤ gspOrderPrime d p := by
  have hp2 := hp.1
  unfold gspOrderPrime
  have hdd : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have hpow : p ^ 4 ≤ p ^ (d * d) := pow_mono_right (by omega) hdd
  have hsp : spFactorProd p 1 ≤ spFactorProd p d := spFactorProd_mono p hp2 (by omega)
  have hsp1 : spFactorProd p 1 = p * p - 1 := by
    change 1 * (p ^ (2 * 1) - 1) = p * p - 1
    rw [Nat.one_mul, Nat.mul_one, Nat.pow_two]
  rw [hsp1] at hsp
  have h4 : p ^ 4 = p * p * p * p := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  have hmid : (p - 1) * p ^ 4 * (p * p - 1) ≤ (p - 1) * p ^ (d * d) * spFactorProd p d :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (p - 1) hpow) hsp
  have hstep : p * p * (p * (p - 1) * (p * p - 1)) ≤ (p - 1) * p ^ 4 * (p * p - 1) := by
    have hle1 : p * p * p ≤ p ^ 4 := by
      rw [h4]
      exact Nat.le_mul_of_pos_right _ (by omega)
    calc
      p * p * (p * (p - 1) * (p * p - 1))
          = (p - 1) * (p * p * p) * (p * p - 1) := by
            rw [Nat.mul_comm p (p - 1), ← Nat.mul_assoc (p * p), Nat.mul_left_comm (p * p) (p - 1) p,
                ← Nat.mul_assoc]
      _ ≤ (p - 1) * p ^ 4 * (p * p - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (p - 1) hle1)
  exact Nat.le_trans hstep hmid

private theorem part1_arith_and_rank1 :
    (∀ p : Nat, IsPrime p → omega p = 1) ∧
    (∀ a b : Nat, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 → omega (a * b) = omega a + omega b) ∧
    (∀ a b : Nat, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 → totient (a * b) = totient a * totient b) ∧
    (∀ n : Nat, 1 ≤ n → n ≤ 2 ^ (omega n) * totient n) ∧
    (∀ a b : Nat, 1 ≤ a → 1 ≤ b → ∃ p : Nat, IsPrime p ∧
      b ^ (omega p) * totient p < a ^ (omega p) * (p * p)) := by
  refine ⟨omega_prime, omega_mul_coprime, totient_mul_coprime, totient_lower_omega, ?_⟩
  intro a b ha _
  rcases exists_prime_gt b with ⟨p, hp, hgt⟩
  refine ⟨p, hp, ?_⟩
  rw [omega_prime p hp, Nat.pow_one, Nat.pow_one, totient_prime p hp]
  have hp2 := hp.1
  have h1 : b * (p - 1) < p * p := by
    have hlt1 : b * (p - 1) < p * (p - 1) := Nat.mul_lt_mul_of_pos_right hgt (by omega)
    have hle2 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
    omega
  have h2 : p * p ≤ a * (p * p) := Nat.le_mul_of_pos_left (p * p) ha
  omega

private theorem part2_matrix_counts :
    (∀ (m u : Nat) (M : Mat2 m),
      (IsGL2 m M ↔ isGL2Raw m M.a.val M.b.val M.c.val M.d.val = true) ∧
      (IsSplitCartan m M ↔
        ((M.b.val == 0) && (M.c.val == 0) && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
      (IsNormSplitCartan m M ↔
        ((((M.b.val == 0) && (M.c.val == 0)) || ((M.a.val == 0) && (M.d.val == 0))) &&
          isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
      (IsNonsplitCartan m u M ↔
        ((M.d.val == M.a.val) && (M.c.val == (u * M.b.val) % m) &&
          isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true)) ∧
    (∀ m : Nat, 1 ≤ m → countSplitCartan m = totient m * totient m) ∧
    (∀ p : Nat, IsPrime p →
      countNormSplitCartan p = 2 * (p - 1) * (p - 1) ∧
      countGL2 p = p * (p - 1) * (p * p - 1) ∧
      gspOrderPrime 1 p = countGL2 p) ∧
    (∀ p u : Nat, IsPrime p → 3 ≤ p → IsNonSquareMod p u →
      countNonsplitCartan p u = p * p - 1) := by
  refine ⟨mat2_pred_iff, countSplitCartan_eq, ?_, countNonsplitCartan_prime⟩
  intro p hp
  exact ⟨countNormSplitCartan_prime p hp, countGL2_prime p hp, gspOrderPrime_one p hp⟩

private theorem part3_rank2_positive :
    (∀ n : Nat, 1 ≤ n → n * n ≤ 4 ^ (omega n) * (totient n * totient n)) ∧
    (∀ p e : Nat, IsPrime p → 1 ≤ e → p ^ (2 * e) ≤ 4 * (p ^ (2 * e - 2) * (p * p - 1))) ∧
    (∀ (D : Nat → Nat) (M : Nat), 1 ≤ M →
      (∀ n : Nat, 1 ≤ n → totient n * totient n ≤ M ^ (omega n) * D n) →
      ∀ n : Nat, 1 ≤ n → n * n ≤ (4 * M) ^ (omega n) * D n) := by
  have hsq : ∀ n : Nat, 1 ≤ n → n * n ≤ 4 ^ (omega n) * (totient n * totient n) := by
    intro n hn
    have h1 := totient_lower_omega n hn
    have hmul := Nat.mul_le_mul h1 h1
    have h4 : 2 ^ omega n * 2 ^ omega n = 4 ^ omega n := by
      rw [← Nat.mul_pow]
    calc
      n * n ≤ (2 ^ omega n * totient n) * (2 ^ omega n * totient n) := hmul
      _ = (2 ^ omega n * 2 ^ omega n) * (totient n * totient n) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (totient n), ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = 4 ^ omega n * (totient n * totient n) := by rw [h4]
  refine ⟨hsq, ?_, ?_⟩
  · intro p e hp he
    have hp2 := hp.1
    have hpp : p * p ≤ 4 * (p * p - 1) := by
      have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
      omega
    have hexp : p ^ (2 * e) = p ^ (2 * e - 2) * (p * p) := by
      have h2e : 2 * e - 2 + 2 = 2 * e := by omega
      calc
        p ^ (2 * e) = p ^ (2 * e - 2 + 2) := by rw [h2e]
        _ = p ^ (2 * e - 2) * p ^ 2 := Nat.pow_add p (2 * e - 2) 2
        _ = p ^ (2 * e - 2) * (p * p) := by rw [Nat.pow_two]
    rw [hexp]
    calc
      p ^ (2 * e - 2) * (p * p)
          ≤ p ^ (2 * e - 2) * (4 * (p * p - 1)) := Nat.mul_le_mul_left _ hpp
      _ = 4 * (p ^ (2 * e - 2) * (p * p - 1)) := by rw [Nat.mul_left_comm]
  · intro D M _ hD n hn
    have h1 := hsq n hn
    have h2 := hD n hn
    calc
      n * n ≤ 4 ^ omega n * (totient n * totient n) := h1
      _ ≤ 4 ^ omega n * (M ^ omega n * D n) := Nat.mul_le_mul_left _ h2
      _ = (4 ^ omega n * M ^ omega n) * D n := by rw [Nat.mul_assoc]
      _ = (4 * M) ^ omega n * D n := by rw [← Nat.mul_pow]

private theorem part4_gsp_disproof :
    (∀ d a b : Nat, 1 ≤ d → 1 ≤ a → 1 ≤ b →
      ∃ p : Nat, IsPrime p ∧
        b ^ (omega p) * (2 * (p * p - 1)) < a ^ (omega p) * gspOrderPrime d p) ∧
    (∀ d a b : Nat, 2 ≤ d → 1 ≤ a → 1 ≤ b →
      ∃ p : Nat, IsPrime p ∧
        b ^ (omega p) * countGL2 p < a ^ (omega p) * gspOrderPrime d p) := by
  constructor
  · intro d a b hd ha _
    rcases exists_prime_gt (2 * b + 2) with ⟨p, hp, hgt⟩
    refine ⟨p, hp, ?_⟩
    rw [omega_prime p hp, Nat.pow_one, Nat.pow_one]
    have hp2 := hp.1
    have hpp_pos : 0 < p * p - 1 := by
      have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2; omega
    have h2b : 2 * b < p * (p - 1) := by
      have h1 : p - 1 ≥ 2 := by omega
      have h2 : p * 2 ≤ p * (p - 1) := Nat.mul_le_mul_left p h1
      omega
    have hlt : 2 * b * (p * p - 1) < p * (p - 1) * (p * p - 1) :=
      Nat.mul_lt_mul_of_pos_right h2b hpp_pos
    have hge1 : p * (p - 1) * (p * p - 1) ≤ gspOrderPrime d p :=
      gspOrderPrime_ge_gl2 d p hd hp
    have hge2 : gspOrderPrime d p ≤ a * gspOrderPrime d p :=
      Nat.le_mul_of_pos_left _ ha
    have hassoc : b * (2 * (p * p - 1)) = 2 * b * (p * p - 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b 2]
    rw [hassoc]
    omega
  · intro d a b hd ha _
    rcases exists_prime_gt (b + 1) with ⟨p, hp, hgt⟩
    refine ⟨p, hp, ?_⟩
    rw [omega_prime p hp, Nat.pow_one, Nat.pow_one]
    have hp2 := hp.1
    have hgl_pos : 0 < countGL2 p := by
      rw [countGL2_prime p hp]
      have h1 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hbpp : b < p * p := by
      have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      omega
    have hlt : b * countGL2 p < p * p * countGL2 p :=
      Nat.mul_lt_mul_of_pos_right hbpp hgl_pos
    have hge1 : p * p * countGL2 p ≤ gspOrderPrime d p := by
      rw [countGL2_prime p hp]
      exact gspOrderPrime_ge_d2 d p hd hp
    have hge2 : gspOrderPrime d p ≤ a * gspOrderPrime d p :=
      Nat.le_mul_of_pos_left _ ha
    omega

theorem OMA.solution : type_of% @OMA.S_mo_87378.main :=
  ⟨part1_arith_and_rank1,
   part2_matrix_counts,
   part3_rank2_positive,
   part4_gsp_disproof⟩
