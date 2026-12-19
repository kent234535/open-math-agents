import OMAStatements.S_mo_222561

/-!
# Proof of `mo-222561` (*Minimal discriminant of an elliptic curve in terms of its Galois representation*)

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_222561.main` in pure `Mathlib.Init`.
-/

open OMA.S_mo_222561

/-! ### Part 2: Explicit Vélu 2-Isogeny Algebra -/

private theorem neg_two_mul_sq (a : Int) : (-2 * a) * (-2 * a) = 4 * (a * a) := by
  have h : (-2 * a) * (-2 * a) = (2 * a) * (2 * a) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  rw [h, Int.mul_assoc 2 a (2 * a), ← Int.mul_assoc a 2 a, Int.mul_comm a 2,
      Int.mul_assoc 2 a a, ← Int.mul_assoc 2 2 (a * a)]
  rfl

private theorem velu_core_identity (a b x : Int) :
    (x * x - b) * (x * x - b) =
      (x * x + a * x + b) * (x * x + a * x + b)
      - 2 * a * x * (x * x + a * x + b)
      + (a * a - 4 * b) * (x * x) := by
  let s : Int := x * x + b
  let t : Int := a * x
  have hst : x * x + a * x + b = s + t := by dsimp only [s, t]; omega
  have h1 : (s + t) * (s + t) = s * s + 2 * (s * t) + t * t := by
    rw [Int.add_mul, Int.mul_add s s t, Int.mul_add t s t, Int.mul_comm t s]
    omega
  have h2 : 2 * a * x * (s + t) = 2 * (s * t) + 2 * (t * t) := by
    have ht : 2 * a * x = 2 * t := Int.mul_assoc 2 a x
    rw [ht, Int.mul_add, Int.mul_assoc 2 t s, Int.mul_comm t s, Int.mul_assoc 2 t t]
  have h3 : (a * a - 4 * b) * (x * x) = t * t - 4 * (b * (x * x)) := by
    rw [Int.sub_mul]
    have ha : a * a * (x * x) = t * t := by
      dsimp only [t]
      rw [Int.mul_assoc a a (x * x), ← Int.mul_assoc a x x, Int.mul_comm a x,
          Int.mul_assoc x a x, ← Int.mul_assoc a x (a * x), Int.mul_comm x a]
    have hb : 4 * b * (x * x) = 4 * (b * (x * x)) := Int.mul_assoc 4 b (x * x)
    rw [ha, hb]
  have h4 : (x * x - b) * (x * x - b) = s * s - 4 * (b * (x * x)) := by
    have hs : s * s = (x * x) * (x * x) + 2 * (b * (x * x)) + b * b := by
      dsimp only [s]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (x * x) b]
      omega
    have hm : (x * x - b) * (x * x - b) = (x * x) * (x * x) - 2 * (b * (x * x)) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x * x) b]
      omega
    rw [hs, hm]
    omega
  rw [hst, h1, h2, h3, h4]
  omega

private theorem part2_proof : Part2ExplicitTwoIsogeny := by
  have hc4 : ∀ a b : Int, c4E2 a b = 16 * (a * a + 12 * b) := by
    intro a b
    unfold c4E2 c4E1
    have h2 : 3 * (a * a - 4 * b) = 3 * (a * a) - 12 * b := by
      rw [Int.mul_sub, ← Int.mul_assoc 3 4 b]
      rfl
    rw [neg_two_mul_sq, h2]
    congr 1
    omega
  have hdisc : ∀ a b : Int, discE2 a b = 256 * b * (a * a - 4 * b) * (a * a - 4 * b) := by
    intro a b
    unfold discE2 discE1
    have h1 : (-2 * a) * (-2 * a) - 4 * (a * a - 4 * b) = 16 * b := by
      have hb : 4 * (a * a - 4 * b) = 4 * (a * a) - 16 * b := by
        rw [Int.mul_sub, ← Int.mul_assoc 4 4 b]
        rfl
      rw [neg_two_mul_sq, hb]
      omega
    rw [h1]
    generalize a * a - 4 * b = d
    rw [Int.mul_assoc (16 * d) d (16 * b), Int.mul_comm d (16 * b),
        ← Int.mul_assoc (16 * d) (16 * b) d, Int.mul_assoc 16 d (16 * b),
        Int.mul_comm d (16 * b), ← Int.mul_assoc 16 (16 * b) d,
        ← Int.mul_assoc 16 16 b]
    rfl
  refine ⟨?_, hc4, hdisc, ?_⟩
  · -- (a) Exact Vélu 2-isogeny polynomial identity
    intro a b x y hy
    have hfactor : y * y = x * (x * x + a * x + b) := by
      rw [hy, Int.mul_add, Int.mul_add, ← Int.mul_assoc x x x, ← Int.mul_assoc x a x,
          Int.mul_comm x a, Int.mul_comm x b]
    have hlhs :
        (y * (x * x - b)) * (y * (x * x - b)) * (x * x) =
          (y * y) * ((x * x) * ((x * x - b) * (x * x - b))) := by
      rw [Int.mul_assoc y (x * x - b) (y * (x * x - b)),
          ← Int.mul_assoc (x * x - b) y (x * x - b), Int.mul_comm (x * x - b) y,
          Int.mul_assoc y (x * x - b) (x * x - b), ← Int.mul_assoc y y ((x * x - b) * (x * x - b)),
          Int.mul_assoc (y * y) ((x * x - b) * (x * x - b)) (x * x),
          Int.mul_comm ((x * x - b) * (x * x - b)) (x * x)]
    have hrhs :
        (y * y) * (y * y) * (y * y)
          - 2 * a * (y * y) * (y * y) * (x * x)
          + (a * a - 4 * b) * (y * y) * (x * x) * (x * x) =
        (y * y) * ((x * x) *
          ((x * x + a * x + b) * (x * x + a * x + b)
            - 2 * a * x * (x * x + a * x + b)
            + (a * a - 4 * b) * (x * x))) := by
      let q : Int := x * x + a * x + b
      have ht1 : (y * y) * (y * y) * (y * y) = (y * y) * ((x * x) * (q * q)) := by
        rw [Int.mul_assoc (y * y) (y * y) (y * y)]
        congr 1
        rw [hfactor, Int.mul_assoc x q (x * q), ← Int.mul_assoc q x q, Int.mul_comm q x,
            Int.mul_assoc x q q, ← Int.mul_assoc x x (q * q)]
      have ht2 : 2 * a * (y * y) * (y * y) * (x * x) =
          (y * y) * ((x * x) * (2 * a * x * q)) := by
        have hstep : 2 * a * (y * y) * (y * y) * (x * x) =
            (y * y) * ((x * x) * (2 * a * (y * y))) := by
          rw [Int.mul_assoc (2 * a * (y * y)) (y * y) (x * x),
              Int.mul_comm (2 * a * (y * y)) ((y * y) * (x * x)),
              Int.mul_assoc (y * y) (x * x) (2 * a * (y * y))]
        rw [hstep, hfactor, Int.mul_assoc (2 * a) x q]
      have ht3 : (a * a - 4 * b) * (y * y) * (x * x) * (x * x) =
          (y * y) * ((x * x) * ((a * a - 4 * b) * (x * x))) := by
        rw [Int.mul_comm (a * a - 4 * b) (y * y),
            Int.mul_assoc (y * y) (a * a - 4 * b) (x * x),
            Int.mul_assoc (y * y) ((a * a - 4 * b) * (x * x)) (x * x),
            Int.mul_comm ((a * a - 4 * b) * (x * x)) (x * x)]
      rw [ht1, ht2, ht3, ← Int.mul_sub, ← Int.mul_add, ← Int.mul_sub, ← Int.mul_add]
    rw [hlhs, hrhs, velu_core_identity a b x]
  · -- (c) Dual 2-isogeny scaling by 4096
    intro a b
    rw [hdisc (-2 * a) (a * a - 4 * b)]
    have h1 : (-2 * a) * (-2 * a) - 4 * (a * a - 4 * b) = 16 * b := by
      have hb : 4 * (a * a - 4 * b) = 4 * (a * a) - 16 * b := by
        rw [Int.mul_sub, ← Int.mul_assoc 4 4 b]
        rfl
      rw [neg_two_mul_sq, hb]
      omega
    rw [h1]
    unfold discE1
    generalize a * a - 4 * b = d
    rw [Int.mul_assoc (256 * d) (16 * b) (16 * b),
        Int.mul_assoc 16 b (16 * b), ← Int.mul_assoc b 16 b, Int.mul_comm b 16,
        Int.mul_assoc 16 b b, ← Int.mul_assoc 16 16 (b * b)]
    have h16sq : (16 : Int) * 16 = 256 := rfl
    rw [h16sq,
        Int.mul_assoc 256 d (256 * (b * b)), Int.mul_comm d (256 * (b * b)),
        ← Int.mul_assoc 256 (256 * (b * b)) d, ← Int.mul_assoc 256 256 (b * b),
        ← Int.mul_assoc 4096 (16 * (b * b)) d, ← Int.mul_assoc 4096 16 (b * b)]
    rfl

/-! ### Part 3: Constructive `p`-adic Valuation Witnesses (`p ≥ 5`) -/

private theorem int_pow_succ_cast (p k : Nat) :
    Int.ofNat (p ^ (k + 1)) = Int.ofNat (p ^ k) * Int.ofNat p := by
  rw [Nat.pow_succ]
  rfl

private theorem int_pow_add_cast (p a b : Nat) :
    Int.ofNat (p ^ (a + b)) = Int.ofNat (p ^ a) * Int.ofNat (p ^ b) := by
  rw [Nat.pow_add]
  rfl

private theorem hasExactVal_mul_unit {p k : Nat} {u : Int}
    (hp : 2 ≤ p) (hu : ¬ (Int.ofNat p ∣ u)) :
    HasExactVal p k (Int.ofNat (p ^ k) * u) := by
  refine ⟨⟨u, rfl⟩, ?_⟩
  rintro ⟨q, hq⟩
  rw [int_pow_succ_cast, Int.mul_assoc] at hq
  have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega : 0 < p)
  have hpk_ne : Int.ofNat (p ^ k) ≠ 0 := by
    intro h0
    have hz : p ^ k = 0 := Int.ofNat.inj h0
    omega
  have huq : u = Int.ofNat p * q := Int.eq_of_mul_eq_mul_left hpk_ne hq
  exact hu ⟨q, huq⟩

private theorem not_dvd_of_natAbs_lt {p : Nat} {c : Int} (hc : c ≠ 0) (hlt : c.natAbs < p) :
    ¬ (Int.ofNat p ∣ c) := by
  rintro ⟨q, hq⟩
  have habs := congrArg Int.natAbs hq
  rw [Int.natAbs_mul] at habs
  have hpabs : (Int.ofNat p).natAbs = p := rfl
  rw [hpabs] at habs
  cases hqn : q.natAbs with
  | zero =>
    rw [hqn, Nat.mul_zero] at habs
    have hcz : c = 0 := Int.natAbs_eq_zero.mp habs
    exact hc hcz
  | succ q' =>
    rw [hqn] at habs
    have hle : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
    omega

private theorem not_dvd_mul_of_prime {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (ha : ¬ (Int.ofNat p ∣ a)) (hb : ¬ (Int.ofNat p ∣ b)) :
    ¬ (Int.ofNat p ∣ a * b) := by
  intro hab
  rcases hp.2 a b hab with h | h
  · exact ha h
  · exact hb h

private theorem not_dvd_sixteen {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    ¬ (Int.ofNat p ∣ (16 : Int)) := by
  have h2 : ¬ (Int.ofNat p ∣ (2 : Int)) := not_dvd_of_natAbs_lt (by decide) (by omega)
  have h4 : ¬ (Int.ofNat p ∣ (4 : Int)) := not_dvd_mul_of_prime hp h2 h2
  exact not_dvd_mul_of_prime hp h4 h4

private theorem not_dvd_256 {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    ¬ (Int.ofNat p ∣ (256 : Int)) :=
  not_dvd_mul_of_prime hp (not_dvd_sixteen hp hp5) (not_dvd_sixteen hp hp5)

private theorem dvd_pow_of_pos {p n : Nat} (hn : 1 ≤ n) :
    Int.ofNat p ∣ Int.ofNat (p ^ n) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [int_pow_succ_cast, Int.mul_comm]
    exact ⟨Int.ofNat (p ^ m), rfl⟩

private theorem not_dvd_one_add_mul {p : Nat} {k c : Int} (hp5 : 5 ≤ p)
    (hk : Int.ofNat p ∣ k) : ¬ (Int.ofNat p ∣ 1 + c * k) := by
  rcases hk with ⟨q, rfl⟩
  rintro ⟨r, hr⟩
  have h1 : Int.ofNat p ∣ (1 : Int) := by
    refine ⟨r - c * q, ?_⟩
    rw [Int.mul_sub, ← hr]
    have hc : c * (Int.ofNat p * q) = Int.ofNat p * (c * q) := by
      rw [← Int.mul_assoc, Int.mul_comm c (Int.ofNat p), Int.mul_assoc]
    rw [hc]
    omega
  exact not_dvd_of_natAbs_lt (by decide) (by omega) h1

private theorem not_dvd_one_sub_mul {p : Nat} {k c : Int} (hp5 : 5 ≤ p)
    (hk : Int.ofNat p ∣ k) : ¬ (Int.ofNat p ∣ 1 - c * k) := by
  have h := not_dvd_one_add_mul (c := -c) hp5 hk
  intro hdvd
  apply h
  have heq : 1 + -c * k = 1 - c * k := by rw [Int.neg_mul]; omega
  rw [heq]
  exact hdvd

private theorem part3_proof : Part3PadicMinimalWitnesses := by
  have ⟨_, hc4E2, hdiscE2, _⟩ := part2_proof
  intro p hp hp5
  have h16 : ¬ (Int.ofNat p ∣ (16 : Int)) := not_dvd_sixteen hp hp5
  have h256 : ¬ (Int.ofNat p ∣ (256 : Int)) := not_dvd_256 hp hp5
  have h4 : ¬ (Int.ofNat p ∣ (4 : Int)) := not_dvd_of_natAbs_lt (by decide) (by omega)
  have h3 : ¬ (Int.ofNat p ∣ (3 : Int)) := not_dvd_of_natAbs_lt (by decide) (by omega)
  have h3neg : ¬ (Int.ofNat p ∣ (-3 : Int)) := not_dvd_of_natAbs_lt (by decide) (by omega)
  have h4neg : ¬ (Int.ofNat p ∣ (-4 : Int)) := not_dvd_of_natAbs_lt (by decide) (by omega)
  have hp2 : Int.ofNat p * Int.ofNat p = Int.ofNat (p ^ 2) := by
    rw [Nat.pow_succ, Nat.pow_one]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Multiplicative I_{2n} <-> I_n at (a, b) = (1, p^n)
    intro n hn
    dsimp only
    let b : Int := Int.ofNat (p ^ n)
    have hpb : Int.ofNat p ∣ b := dvd_pow_of_pos hn
    have hb2 : b * b = Int.ofNat (p ^ (2 * n)) := by
      have h2n : 2 * n = n + n := by omega
      rw [h2n, int_pow_add_cast]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- HasExactVal p 0 (c4E1 1 b)
      have heq : c4E1 1 b = Int.ofNat (p ^ 0) * (16 * (1 - 3 * b)) := by
        unfold c4E1; rw [Nat.pow_zero]; change 16 * (1 * 1 - 3 * b) = 1 * (16 * (1 - 3 * b))
        rw [Int.one_mul, Int.one_mul]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 (not_dvd_one_sub_mul hp5 hpb))
    · -- HasExactVal p 0 (c4E2 1 b)
      have heq : c4E2 1 b = Int.ofNat (p ^ 0) * (16 * (1 + 12 * b)) := by
        rw [hc4E2, Nat.pow_zero]; change 16 * (1 * 1 + 12 * b) = 1 * (16 * (1 + 12 * b))
        rw [Int.one_mul, Int.one_mul]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 (not_dvd_one_add_mul hp5 hpb))
    · -- HasExactVal p (2*n) (discE1 1 b)
      have heq : discE1 1 b = Int.ofNat (p ^ (2 * n)) * (16 * (1 - 4 * b)) := by
        unfold discE1
        rw [Int.one_mul, Int.mul_assoc 16 b b, hb2,
            Int.mul_comm 16 (Int.ofNat (p ^ (2 * n))), Int.mul_assoc]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 (not_dvd_one_sub_mul hp5 hpb))
    · -- HasExactVal p n (discE2 1 b)
      have heq : discE2 1 b = Int.ofNat (p ^ n) * (256 * ((1 - 4 * b) * (1 - 4 * b))) := by
        rw [hdiscE2, Int.one_mul, Int.mul_assoc 256 b (1 - 4 * b),
            Int.mul_assoc 256 (b * (1 - 4 * b)) (1 - 4 * b),
            Int.mul_assoc b (1 - 4 * b) (1 - 4 * b),
            Int.mul_comm 256 (b * ((1 - 4 * b) * (1 - 4 * b))),
            Int.mul_assoc b ((1 - 4 * b) * (1 - 4 * b)) 256,
            Int.mul_comm ((1 - 4 * b) * (1 - 4 * b)) 256]
      rw [heq]
      have hu := not_dvd_one_sub_mul (c := 4) hp5 hpb
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h256 (not_dvd_mul_of_prime hp hu hu))
  · -- (b) Potentially multiplicative I_{2n}^* <-> I_n^* at (a, b) = (p, p^{n+2})
    intro n hn
    dsimp only
    let a : Int := Int.ofNat p
    let b : Int := Int.ofNat (p ^ (n + 2))
    let pn : Int := Int.ofNat (p ^ n)
    have hpn : Int.ofNat p ∣ pn := dvd_pow_of_pos hn
    have hb_fac : b = Int.ofNat (p ^ 2) * pn := by
      have hadd : n + 2 = 2 + n := by omega
      show Int.ofNat (p ^ (n + 2)) = Int.ofNat (p ^ 2) * Int.ofNat (p ^ n)
      rw [hadd, int_pow_add_cast]
    have haa : a * a = Int.ofNat (p ^ 2) := hp2
    have hdisc_fac : a * a - 4 * b = Int.ofNat (p ^ 2) * (1 - 4 * pn) := by
      rw [haa, hb_fac, ← Int.mul_assoc 4 (Int.ofNat (p ^ 2)) pn,
          Int.mul_comm 4 (Int.ofNat (p ^ 2)), Int.mul_assoc (Int.ofNat (p ^ 2)) 4 pn,
          Int.mul_sub, Int.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- HasExactVal p 2 (c4E1 a b)
      have heq : c4E1 a b = Int.ofNat (p ^ 2) * (16 * (1 - 3 * pn)) := by
        unfold c4E1
        rw [haa, hb_fac, ← Int.mul_assoc 3 (Int.ofNat (p ^ 2)) pn,
            Int.mul_comm 3 (Int.ofNat (p ^ 2)), Int.mul_assoc (Int.ofNat (p ^ 2)) 3 pn]
        have hsub : Int.ofNat (p ^ 2) - Int.ofNat (p ^ 2) * (3 * pn) =
            Int.ofNat (p ^ 2) * (1 - 3 * pn) := by
          rw [Int.mul_sub, Int.mul_one]
        rw [hsub, ← Int.mul_assoc 16 (Int.ofNat (p ^ 2)),
            Int.mul_comm 16 (Int.ofNat (p ^ 2)), Int.mul_assoc]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 (not_dvd_one_sub_mul hp5 hpn))
    · -- HasExactVal p 2 (c4E2 a b)
      have heq : c4E2 a b = Int.ofNat (p ^ 2) * (16 * (1 + 12 * pn)) := by
        rw [hc4E2, haa, hb_fac, ← Int.mul_assoc 12 (Int.ofNat (p ^ 2)) pn,
            Int.mul_comm 12 (Int.ofNat (p ^ 2)), Int.mul_assoc (Int.ofNat (p ^ 2)) 12 pn]
        have hadd : Int.ofNat (p ^ 2) + Int.ofNat (p ^ 2) * (12 * pn) =
            Int.ofNat (p ^ 2) * (1 + 12 * pn) := by
          rw [Int.mul_add, Int.mul_one]
        rw [hadd, ← Int.mul_assoc 16 (Int.ofNat (p ^ 2)),
            Int.mul_comm 16 (Int.ofNat (p ^ 2)), Int.mul_assoc]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 (not_dvd_one_add_mul hp5 hpn))
    · -- HasExactVal p (6 + 2*n) (discE1 a b)
      have heq : discE1 a b = Int.ofNat (p ^ (6 + 2 * n)) * (16 * (1 - 4 * pn)) := by
        unfold discE1
        have hpow : b * b * Int.ofNat (p ^ 2) = Int.ofNat (p ^ (6 + 2 * n)) := by
          have hexp : 6 + 2 * n = (n + 2) + (n + 2) + 2 := by omega
          rw [hexp, int_pow_add_cast, int_pow_add_cast]
        rw [hdisc_fac, Int.mul_assoc 16 b b,
            Int.mul_assoc 16 (b * b) (Int.ofNat (p ^ 2) * (1 - 4 * pn)),
            ← Int.mul_assoc (b * b) (Int.ofNat (p ^ 2)) (1 - 4 * pn), hpow,
            ← Int.mul_assoc 16 (Int.ofNat (p ^ (6 + 2 * n))) (1 - 4 * pn),
            Int.mul_comm 16 (Int.ofNat (p ^ (6 + 2 * n))), Int.mul_assoc]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 (not_dvd_one_sub_mul hp5 hpn))
    · -- HasExactVal p (6 + n) (discE2 a b)
      have heq : discE2 a b = Int.ofNat (p ^ (6 + n)) * (256 * ((1 - 4 * pn) * (1 - 4 * pn))) := by
        rw [hdiscE2, hdisc_fac]
        let u : Int := 1 - 4 * pn
        have hpow : b * Int.ofNat (p ^ 2) * Int.ofNat (p ^ 2) = Int.ofNat (p ^ (6 + n)) := by
          have hexp : 6 + n = (n + 2) + 2 + 2 := by omega
          rw [hexp, int_pow_add_cast, int_pow_add_cast]
        rw [Int.mul_assoc 256 b (Int.ofNat (p ^ 2) * u),
            ← Int.mul_assoc b (Int.ofNat (p ^ 2)) u,
            Int.mul_assoc 256 (b * Int.ofNat (p ^ 2) * u) (Int.ofNat (p ^ 2) * u),
            Int.mul_assoc (b * Int.ofNat (p ^ 2)) u (Int.ofNat (p ^ 2) * u),
            ← Int.mul_assoc u (Int.ofNat (p ^ 2)) u, Int.mul_comm u (Int.ofNat (p ^ 2)),
            Int.mul_assoc (Int.ofNat (p ^ 2)) u u,
            ← Int.mul_assoc (b * Int.ofNat (p ^ 2)) (Int.ofNat (p ^ 2)) (u * u),
            hpow, ← Int.mul_assoc 256 (Int.ofNat (p ^ (6 + n))) (u * u),
            Int.mul_comm 256 (Int.ofNat (p ^ (6 + n))), Int.mul_assoc]
      rw [heq]
      have hu := not_dvd_one_sub_mul (c := 4) hp5 hpn
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h256 (not_dvd_mul_of_prime hp hu hu))
  · -- (c) Potentially good I_0^* <-> I_0^* at (a, b) = (0, p^2)
    dsimp only
    let b : Int := Int.ofNat (p ^ 2)
    have hpow6 : b * b * b = Int.ofNat (p ^ 6) := by
      have h6 : 6 = 2 + 2 + 2 := rfl
      rw [h6, int_pow_add_cast, int_pow_add_cast]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- HasExactVal p 2 (c4E1 0 b)
      have heq : c4E1 0 b = Int.ofNat (p ^ 2) * (16 * (-3)) := by
        unfold c4E1
        rw [Int.mul_zero, Int.zero_sub, Int.mul_neg, ← Int.mul_assoc 16 3 b,
            Int.mul_comm (16 * 3) b, Int.mul_neg 16 3, ← Int.mul_neg]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 h3neg)
    · -- HasExactVal p 2 (c4E2 0 b)
      have heq : c4E2 0 b = Int.ofNat (p ^ 2) * (16 * (4 * 3)) := by
        rw [hc4E2, Int.mul_zero, Int.zero_add, ← Int.mul_assoc 16 12 b, Int.mul_comm (16 * 12) b]
        rfl
      rw [heq]
      exact hasExactVal_mul_unit hp.1
        (not_dvd_mul_of_prime hp h16 (not_dvd_mul_of_prime hp h4 h3))
    · -- HasExactVal p 6 (discE1 0 b)
      have heq : discE1 0 b = Int.ofNat (p ^ 6) * (16 * (-4)) := by
        unfold discE1
        rw [Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.mul_assoc 16 b b,
            Int.mul_assoc 16 (b * b) (4 * b), ← Int.mul_assoc (b * b) 4 b,
            Int.mul_comm (b * b) 4, Int.mul_assoc 4 (b * b) b, hpow6,
            ← Int.mul_assoc 16 4 (Int.ofNat (p ^ 6)), Int.mul_comm (16 * 4) (Int.ofNat (p ^ 6)),
            Int.mul_neg 16 4, ← Int.mul_neg]
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h16 h4neg)
    · -- HasExactVal p 6 (discE2 0 b)
      have heq : discE2 0 b = Int.ofNat (p ^ 6) * (256 * 16) := by
        rw [hdiscE2, Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg,
            Int.mul_assoc 256 b (4 * b), ← Int.mul_assoc b 4 b, Int.mul_comm b 4,
            Int.mul_assoc 4 b b, Int.mul_assoc 256 (4 * (b * b)) (4 * b),
            Int.mul_assoc 4 (b * b) (4 * b), ← Int.mul_assoc (b * b) 4 b,
            Int.mul_comm (b * b) 4, Int.mul_assoc 4 (b * b) b, hpow6,
            ← Int.mul_assoc 4 4 (Int.ofNat (p ^ 6)), ← Int.mul_assoc 256 (4 * 4) (Int.ofNat (p ^ 6)),
            Int.mul_comm (256 * (4 * 4)) (Int.ofNat (p ^ 6))]
        rfl
      rw [heq]
      exact hasExactVal_mul_unit hp.1 (not_dvd_mul_of_prime hp h256 h16)

theorem OMA.solution : type_of% @OMA.S_mo_222561.main :=
  ⟨part2_proof, part3_proof⟩
