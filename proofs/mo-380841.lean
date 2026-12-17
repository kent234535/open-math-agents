import OMAStatements.S_mo_380841

/-!
# Proof of MathOverflow 380841 — Hodge Structure on Intersection Cohomology of Toric Varieties

This file proves `OMA.S_mo_380841.main` completely constructively (zero `Classical.choice`,
zero `Quot.sound`):
1. Pure Hodge–Tate properties (odd-weight vanishing, direct sums, Tate twists, Decomposition
   Theorem direct-summand inheritance, and diagonal Hodge profiles).
2. General McMullen–Stanley simplicial toric `h`-polynomial transform via Pascal's triangle
   and the binomial theorem.
3. Exact `d`-simplex (`ℙ^d`) `h`-vector `h_k(Δ^d) = 1` via factorial binomial absorption.
4. Exact Stanley intersection `h`-polynomial and Decomposition Theorem splitting for the
   singular square-pyramid toric 3-fold and its small / divisorial toric resolutions.
-/

open OMA.S_mo_380841

/-! ## Section 1: Part 1 — Pure Hodge–Tate Properties & Decomposition-Theorem Inheritance -/

private lemma part1_proof :
    (∀ k (H : PureHodgeProfile (2 * k + 1)), IsHodgeTate H → ∀ p q, H.h p q = 0) ∧
    (∀ n (H1 H2 : PureHodgeProfile n),
      IsHodgeTate H1 → IsHodgeTate H2 → IsHodgeTate (hodgeAdd H1 H2)) ∧
    (∀ n (H : PureHodgeProfile n),
      IsHodgeTate H → IsHodgeTate (hodgeTateTwist H)) ∧
    (∀ n (H_IH H_rem H_smooth : PureHodgeProfile n),
      (∀ p q, H_IH.h p q + H_rem.h p q = H_smooth.h p q) →
      IsHodgeTate H_smooth →
      IsHodgeTate H_IH) ∧
    (∀ k b, IsHodgeTate (diagHodgeProfile k b) ∧ (diagHodgeProfile k b).h k k = b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k H hHT p q
    by_cases hpq : p = q
    · exact H.pure_weight p q (by omega)
    · exact hHT p q hpq
  · intro n H1 H2 h1 h2 p q hpq
    change H1.h p q + H2.h p q = 0
    rw [h1 p q hpq, h2 p q hpq]
  · intro n H hHT p q hpq
    cases p with
    | zero => rfl
    | succ p' =>
      cases q with
      | zero => rfl
      | succ q' =>
        exact hHT p' q' (by omega)
  · intro n H_IH H_rem H_smooth hsum hsm p q hpq
    have hs := hsum p q
    have h0 := hsm p q hpq
    omega
  · intro k b
    refine ⟨?_, ?_⟩
    · intro p q hpq
      dsimp only [diagHodgeProfile]
      have hnot : ¬ (p = k ∧ q = k) := by omega
      rw [if_neg hnot]
    · dsimp only [diagHodgeProfile]
      simp

/-! ## Section 2: `intSum`, `altOne`, `binom`, and the Binomial Theorem -/

private lemma intSum_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun i => f i + g i) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih]
    omega

private lemma intSum_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    intSum (fun i => f i * c) n = intSum f n * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.add_mul]

private lemma intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    intSum (fun i => c * f i) n = c * intSum f n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.mul_add]

private lemma intSum_comm (f : Nat → Nat → Int) (m n : Nat) :
    intSum (fun i => intSum (fun j => f i j) n) m =
      intSum (fun j => intSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0 = intSum (fun j => intSum (fun i => f i j) 0) n + 0
      rw [← ih, Int.add_zero]
      rfl
  | succ m ih =>
    simp only [intSum, ih, ← intSum_add]

private lemma intSum_shift (f : Nat → Int) (n : Nat) :
    intSum f (n + 1) = f 0 + intSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    change intSum f (n + 1) + f (n + 1) = f 0 + (intSum (fun i => f (i + 1)) n + f (n + 1))
    rw [ih]
    omega

private lemma intSum_reverse (f : Nat → Int) (n : Nat) :
    intSum (fun i => f (n - 1 - i)) n = intSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intSum_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hcongr : intSum (fun i => f (n + 1 - 1 - (i + 1))) n =
        intSum (fun i => f (n - 1 - i)) n := by
      refine intSum_congr _ _ n (fun i hi => ?_)
      have hsub : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [hsub]
    rw [hcongr, ih]
    simp only [intSum]
    omega

private lemma altOne_succ (k : Nat) : altOne (k + 1) = -(altOne k) := by
  simp only [altOne]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    rfl

private lemma binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          simp only [binom, iha b (by omega), iha (b + 1) (by omega)]
    simp only [binom, ih, hgt n (n + 1) (by omega)]

private lemma intPow_sub_one_binom (m : Nat) (t : Int) :
    intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t j) (m + 1) =
      intPow (t - 1) m := by
  induction m with
  | zero =>
    simp [intSum, altOne, binom, intPow]
  | succ m ih =>
    have hstep : intPow (t - 1) (m + 1) = intPow (t - 1) m * t - intPow (t - 1) m := by
      simp only [intPow]
      rw [Int.mul_sub, Int.mul_one]
    rw [hstep, ← ih, ← intSum_mul_right]
    have h1 : intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t j * t) (m + 1) =
        intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t (j + 1)) (m + 1) := by
      refine intSum_congr _ _ (m + 1) (fun j _ => ?_)
      simp only [intPow, Int.mul_assoc]
    rw [h1]
    rw [intSum_shift]
    have h0 : altOne (m + 1 - 0) * (binom (m + 1) 0 : Int) * intPow t 0 =
        -(altOne (m - 0) * (binom m 0 : Int) * intPow t 0) := by
      simp only [Nat.sub_zero, altOne_succ, binom, intPow]
      omega
    have htail : intSum (fun i => altOne (m + 1 - (i + 1)) * (binom (m + 1) (i + 1) : Int) *
        intPow t (i + 1)) (m + 1) =
        intSum (fun i => altOne (m - i) * (binom m i : Int) * intPow t (i + 1)) m +
        intSum (fun i => -(altOne (m - (i + 1)) * (binom m (i + 1) : Int) * intPow t (i + 1))) m +
        altOne 0 * (binom m m : Int) * intPow t (m + 1) := by
      change intSum (fun i => altOne (m + 1 - (i + 1)) * (binom (m + 1) (i + 1) : Int) *
          intPow t (i + 1)) m +
        altOne (m + 1 - (m + 1)) * (binom (m + 1) (m + 1) : Int) * intPow t (m + 1) = _
      have hlast : altOne (m + 1 - (m + 1)) * (binom (m + 1) (m + 1) : Int) * intPow t (m + 1) =
          altOne 0 * (binom m m : Int) * intPow t (m + 1) := by
        simp only [Nat.sub_self, binom_self]
      rw [hlast]
      congr 1
      rw [← intSum_add]
      refine intSum_congr _ _ m (fun i hi => ?_)
      have hsub1 : m + 1 - (i + 1) = m - i := by omega
      have hsub2 : m - i = (m - (i + 1)) + 1 := by omega
      rw [hsub1]
      simp only [binom]
      have hcast : ((binom m i + binom m (i + 1) : Nat) : Int) =
          (binom m i : Int) + (binom m (i + 1) : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      congr 1
      rw [hsub2, altOne_succ, Int.neg_mul, Int.neg_mul]
    rw [h0, htail]
    have hA : intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t (j + 1)) (m + 1) =
        intSum (fun i => altOne (m - i) * (binom m i : Int) * intPow t (i + 1)) m +
        altOne 0 * (binom m m : Int) * intPow t (m + 1) := by
      simp only [intSum, Nat.sub_self]
    have hB : intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t j) (m + 1) =
        altOne (m - 0) * (binom m 0 : Int) * intPow t 0 +
        intSum (fun i => altOne (m - (i + 1)) * (binom m (i + 1) : Int) * intPow t (i + 1)) m :=
      intSum_shift _ m
    have hneg_sum : intSum (fun i =>
        -(altOne (m - (i + 1)) * (binom m (i + 1) : Int) * intPow t (i + 1))) m =
        -(intSum (fun i =>
          altOne (m - (i + 1)) * (binom m (i + 1) : Int) * intPow t (i + 1)) m) := by
      have : ∀ (g : Nat → Int) n, intSum (fun i => -(g i)) n = -(intSum g n) := by
        intro g n; induction n with
        | zero => rfl
        | succ n ihn => simp only [intSum, ihn]; omega
      exact this _ m
    rw [hA, hB, hneg_sum]
    omega

/-! ## Section 3: Part 2 — Simplicial Toric `h`-Polynomial Transform -/

private lemma part2_proof :
    ∀ (d : Nat) (f : Nat → Int) (t : Int),
      simplicialHPoly d f t = simplicialFPoly d f t := by
  intro d f t
  dsimp only [simplicialHPoly, simplicialFPoly, simplicialH]
  have hL : intSum (fun k =>
      intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * f i) (k + 1) *
        intPow t (d - k)) (d + 1) =
      intSum (fun k => intSum (fun i =>
        if i ≤ k then
          f i * (altOne (k - i) * (binom (d - i) (d - k) : Int) * intPow t (d - k))
        else 0) (d + 1)) (d + 1) := by
    refine intSum_congr _ _ (d + 1) (fun k hk => ?_)
    rw [← intSum_mul_right]
    have hpad : ∀ (g : Nat → Int) (a b : Nat), a ≤ b →
        intSum g a = intSum (fun i => if i < a then g i else 0) b := by
      intro g a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; rfl
      | succ b ih =>
        by_cases hlt : a ≤ b
        · simp only [intSum]
          have hnot : ¬ b < a := by omega
          rw [if_neg hnot, Int.add_zero]
          exact ih hlt
        · have heq : a = b + 1 := by omega
          subst heq
          refine intSum_congr _ _ (b + 1) (fun i hi => by rw [if_pos hi])
    rw [hpad _ (k + 1) (d + 1) (by omega)]
    refine intSum_congr _ _ (d + 1) (fun i _ => ?_)
    by_cases hik : i ≤ k
    · have hik' : i < k + 1 := by omega
      rw [if_pos hik', if_pos hik]
      have hcomm : altOne (k - i) * (binom (d - i) (d - k) : Int) * f i * intPow t (d - k) =
          f i * (altOne (k - i) * (binom (d - i) (d - k) : Int) * intPow t (d - k)) := by
        rw [Int.mul_comm (altOne (k - i) * (binom (d - i) (d - k) : Int)) (f i), Int.mul_assoc]
      exact hcomm
    · have hik' : ¬ i < k + 1 := by omega
      rw [if_neg hik', if_neg hik]
  rw [hL, intSum_comm]
  refine intSum_congr _ _ (d + 1) (fun i hi => ?_)
  have hfactor : intSum (fun k =>
      if i ≤ k then
        f i * (altOne (k - i) * (binom (d - i) (d - k) : Int) * intPow t (d - k))
      else 0) (d + 1) =
      f i * intSum (fun k =>
        if i ≤ k then
          altOne (k - i) * (binom (d - i) (d - k) : Int) * intPow t (d - k)
        else 0) (d + 1) := by
    rw [← intSum_mul_left]
    refine intSum_congr _ _ (d + 1) (fun k _ => ?_)
    by_cases hik : i ≤ k
    · rw [if_pos hik, if_pos hik]
    · rw [if_neg hik, if_neg hik, Int.mul_zero]
  rw [hfactor]
  congr 1
  rw [← intSum_reverse _ (d + 1)]
  have hcut : intSum (fun j =>
      if i ≤ d + 1 - 1 - j then
        altOne (d + 1 - 1 - j - i) *
          (binom (d - i) (d - (d + 1 - 1 - j)) : Int) *
          intPow t (d - (d + 1 - 1 - j))
      else 0) (d + 1) =
      intSum (fun j =>
        altOne ((d - i) - j) * (binom (d - i) j : Int) * intPow t j) (d - i + 1) := by
    have hsplit : ∀ (g : Nat → Int) (a b : Nat), a ≤ b →
        (∀ j, a ≤ j → j < b → g j = 0) → intSum g b = intSum g a := by
      intro g a b hab h0
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; rfl
      | succ b ih =>
        by_cases hlt : a ≤ b
        · simp only [intSum, h0 b hlt (by omega), Int.add_zero]
          exact ih hlt (fun j hj1 hj2 => h0 j hj1 (by omega))
        · have heq : a = b + 1 := by omega
          subst heq; rfl
    rw [hsplit _ (d - i + 1) (d + 1) (by omega) (fun j hj1 _ => by
      have hnot : ¬ i ≤ d + 1 - 1 - j := by omega
      rw [if_neg hnot])]
    refine intSum_congr _ _ (d - i + 1) (fun j hj => ?_)
    have hle : i ≤ d + 1 - 1 - j := by omega
    rw [if_pos hle]
    have hsub1 : d + 1 - 1 - j - i = d - i - j := by omega
    have hsub2 : d - (d + 1 - 1 - j) = j := by omega
    rw [hsub1, hsub2]
  rw [hcut]
  exact intPow_sub_one_binom (d - i) t

/-! ## Section 4: Part 3 — Exact `h`-Vector of the `d`-Simplex `Δ^d` (`ℙ^d`) -/

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private lemma fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos n) ih

private lemma binom_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binom, fact, Nat.sub_zero, Nat.one_mul]
    | succ k =>
      by_cases heq : k = n
      · subst heq
        simp only [binom_self, Nat.sub_self, fact, Nat.one_mul, Nat.mul_one]
      · have hle1 : k ≤ n := by omega
        have hle2 : k + 1 ≤ n := by omega
        have h1 := ih k hle1
        have h2 := ih (k + 1) hle2
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2]
        simp only [binom]
        have hf1 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          have hstep : fact (n - k) = fact ((n - (k + 1)) + 1) := congrArg fact hsub1
          rw [hstep]
          simp only [fact]
          congr 1; omega
        have hL1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          calc
            binom n k * (fact (k + 1) * fact (n - k))
              = binom n k * (((k + 1) * fact k) * fact (n - k)) := rfl
            _ = (k + 1) * (binom n k * (fact k * fact (n - k))) := by
                rw [Nat.mul_assoc (k + 1) (fact k) (fact (n - k)),
                    Nat.mul_left_comm (binom n k) (k + 1)]
            _ = (k + 1) * fact n := by rw [h1]
        have hL2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          calc
            binom n (k + 1) * (fact (k + 1) * fact (n - k))
              = binom n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) := by rw [hf1]
            _ = (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                rw [Nat.mul_left_comm (fact (k + 1)) (n - k),
                    Nat.mul_left_comm (binom n (k + 1)) (n - k)]
            _ = (n - k) * fact n := by rw [h2]
        calc
          (binom n k + binom n (k + 1)) * (fact (k + 1) * fact (n - k))
            = binom n k * (fact (k + 1) * fact (n - k)) +
              binom n (k + 1) * (fact (k + 1) * fact (n - k)) := Nat.add_mul _ _ _
          _ = (k + 1) * fact n + (n - k) * fact n := by rw [hL1, hL2]
          _ = ((k + 1) + (n - k)) * fact n := (Nat.add_mul _ _ _).symm
          _ = (n + 1) * fact n := by congr 1; omega

private lemma binom_absorb (d k i : Nat) (hik : i ≤ k) (hkd : k ≤ d) :
    binom (d - i) (d - k) * binom d i = binom d k * binom k i := by
  have h1 := binom_fact (d - i) (d - k) (by omega)
  have h2 := binom_fact d i (by omega)
  have h3 := binom_fact d k hkd
  have h4 := binom_fact k i hik
  have hsub : d - i - (d - k) = k - i := by omega
  rw [hsub] at h1
  let F := fact i * fact (k - i) * fact (d - k) * fact (d - i) * fact k
  have hFpos : 0 < F :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos i) (fact_pos (k - i)))
      (fact_pos (d - k))) (fact_pos (d - i))) (fact_pos k)
  have hL : (binom (d - i) (d - k) * binom d i) * F = fact (d - i) * fact d * fact k := by
    have hrearr : (binom (d - i) (d - k) * binom d i) * F =
        (binom (d - i) (d - k) * (fact (d - k) * fact (k - i))) *
        (binom d i * (fact i * fact (d - i))) * fact k := by
      dsimp only [F]; ac_rfl
    rw [hrearr, h1, h2]
  have hR : (binom d k * binom k i) * F = fact (d - i) * fact d * fact k := by
    have hrearr : (binom d k * binom k i) * F =
        (binom d k * (fact k * fact (d - k))) *
        (binom k i * (fact i * fact (k - i))) * fact (d - i) := by
      dsimp only [F]; ac_rfl
    rw [hrearr, h3, h4]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hFpos (hL.trans hR.symm)

private lemma alt_binom_sum_zero (k : Nat) (hk : 1 ≤ k) :
    intSum (fun i => altOne (k - i) * (binom k i : Int)) (k + 1) = 0 := by
  have h := intPow_sub_one_binom k 1
  have h1 : ∀ j, intPow 1 j = 1 := by
    intro j; induction j with | zero => rfl | succ j ih => simp [intPow, ih]
  have h0 : intPow (1 - 1) k = 0 := by
    cases k with
    | zero => omega
    | succ k => simp [intPow]
  rw [h0] at h
  rw [← h]
  refine intSum_congr _ _ (k + 1) (fun j _ => ?_)
  rw [h1 j, Int.mul_one]

private lemma part3_proof :
    ∀ (d k : Nat), k ≤ d →
      simplicialH d (fun i => (binom (d + 1) i : Int)) k = 1 := by
  intro d k
  induction k generalizing d with
  | zero =>
    intro _
    simp [simplicialH, intSum, altOne, binom_self, binom]
  | succ k ih =>
    intro hkd
    dsimp only [simplicialH]
    rw [intSum_shift]
    have h0 : altOne (k + 1 - 0) * (binom (d - 0) (d - (k + 1)) : Int) * (binom (d + 1) 0 : Int) =
        altOne (k + 1 - 0) * (binom (d - 0) (d - (k + 1)) : Int) * (binom d 0 : Int) := by
      simp [binom]
    have hsplit : intSum (fun i => altOne (k + 1 - (i + 1)) *
        (binom (d - (i + 1)) (d - (k + 1)) : Int) * (binom (d + 1) (i + 1) : Int)) (k + 1) =
        intSum (fun i => altOne (k + 1 - (i + 1)) *
          (binom (d - (i + 1)) (d - (k + 1)) : Int) * (binom d (i + 1) : Int)) (k + 1) +
        intSum (fun i => altOne (k - i) *
          (binom ((d - 1) - i) ((d - 1) - k) : Int) * (binom d i : Int)) (k + 1) := by
      rw [← intSum_add]
      refine intSum_congr _ _ (k + 1) (fun i _ => ?_)
      simp only [binom]
      have hcast : ((binom d i + binom d (i + 1) : Nat) : Int) =
          (binom d (i + 1) : Int) + (binom d i : Int) := by omega
      have hs1 : k + 1 - (i + 1) = k - i := by omega
      have hs2 : d - (i + 1) = d - 1 - i := by omega
      have hs3 : d - (k + 1) = d - 1 - k := by omega
      rw [hcast, Int.mul_add, hs1, hs2, hs3]
    rw [h0, hsplit]
    have hfirst_comb :
        altOne (k + 1 - 0) * (binom (d - 0) (d - (k + 1)) : Int) * (binom d 0 : Int) +
        intSum (fun i => altOne (k + 1 - (i + 1)) *
          (binom (d - (i + 1)) (d - (k + 1)) : Int) * (binom d (i + 1) : Int)) (k + 1) =
        intSum (fun i => altOne (k + 1 - i) *
          (binom (d - i) (d - (k + 1)) : Int) * (binom d i : Int)) (k + 2) :=
      (intSum_shift (fun i => altOne (k + 1 - i) *
        (binom (d - i) (d - (k + 1)) : Int) * (binom d i : Int)) (k + 1)).symm
    have hfirst_zero :
        intSum (fun i => altOne (k + 1 - i) *
          (binom (d - i) (d - (k + 1)) : Int) * (binom d i : Int)) (k + 2) = 0 := by
      have hcongr : intSum (fun i => altOne (k + 1 - i) *
          (binom (d - i) (d - (k + 1)) : Int) * (binom d i : Int)) (k + 2) =
          (binom d (k + 1) : Int) *
          intSum (fun i => altOne (k + 1 - i) * (binom (k + 1) i : Int)) (k + 2) := by
        rw [← intSum_mul_left]
        refine intSum_congr _ _ (k + 2) (fun i hi => ?_)
        have habs := binom_absorb d (k + 1) i (by omega) hkd
        have hcast : (binom (d - i) (d - (k + 1)) : Int) * (binom d i : Int) =
            (binom d (k + 1) : Int) * (binom (k + 1) i : Int) := by
          have hmul := congrArg (fun n : Nat => (n : Int)) habs
          simp only [Int.natCast_mul] at hmul
          exact hmul
        rw [Int.mul_assoc, hcast, Int.mul_left_comm]
      rw [hcongr, alt_binom_sum_zero (k + 1) (by omega), Int.mul_zero]
    have hsecond : intSum (fun i => altOne (k - i) *
        (binom ((d - 1) - i) ((d - 1) - k) : Int) * (binom d i : Int)) (k + 1) = 1 := by
      have hd_eq : (d - 1) + 1 = d := by omega
      have hih := ih (d - 1) (by omega)
      rw [hd_eq] at hih
      exact hih
    calc
      altOne (k + 1 - 0) * (binom (d - 0) (d - (k + 1)) : Int) * (binom d 0 : Int) +
          (intSum (fun i => altOne (k + 1 - (i + 1)) *
            (binom (d - (i + 1)) (d - (k + 1)) : Int) * (binom d (i + 1) : Int)) (k + 1) +
           intSum (fun i => altOne (k - i) *
            (binom ((d - 1) - i) ((d - 1) - k) : Int) * (binom d i : Int)) (k + 1))
        = (altOne (k + 1 - 0) * (binom (d - 0) (d - (k + 1)) : Int) * (binom d 0 : Int) +
           intSum (fun i => altOne (k + 1 - (i + 1)) *
            (binom (d - (i + 1)) (d - (k + 1)) : Int) * (binom d (i + 1) : Int)) (k + 1)) +
          intSum (fun i => altOne (k - i) *
            (binom ((d - 1) - i) ((d - 1) - k) : Int) * (binom d i : Int)) (k + 1) := by omega
      _ = 0 + 1 := by rw [hfirst_comb, hfirst_zero, hsecond]
      _ = 1 := rfl

/-! ## Section 5: Part 4 — Singular Square-Pyramid Toric 3-Fold & Decomposition Splitting -/

private lemma part4_proof :
    (∀ k, k ≤ 3 → pyramidIH k = pyramidIH (3 - k)) ∧
    (∀ t : Int,
      intSum (fun k => pyramidIH k * intPow t (3 - k)) 4 =
        1 * intPow (t - 1) 3 + 5 * intPow (t - 1) 2 + 8 * intPow (t - 1) 1 + 4 + (1 + t)) ∧
    (∀ k, k ≤ 3 → simplicialH 3 smallResF k = pyramidIH k) ∧
    (∀ t : Int,
      simplicialHPoly 3 octahedronF t =
        intSum (fun k => pyramidIH k * intPow t (3 - k)) 4 + t * (1 + t)) ∧
    (∀ k, k ≤ 3 →
      let H_IH := diagHodgeProfile k (pyramidIH k).toNat
      let H_exc := diagHodgeProfile k (if k = 1 ∨ k = 2 then 1 else 0)
      let H_smooth := diagHodgeProfile k (simplicialH 3 octahedronF k).toNat
      (∀ p q, H_IH.h p q + H_exc.h p q = H_smooth.h p q) ∧
      IsHodgeTate H_smooth ∧
      IsHodgeTate H_IH) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  · intro t
    change 0 + 1 * (1 * t * t * t) + 2 * (1 * t * t) + 2 * (1 * t) + 1 * 1 =
      1 * (1 * (t - 1) * (t - 1) * (t - 1)) + 5 * (1 * (t - 1) * (t - 1)) +
      8 * (1 * (t - 1)) + 4 + (1 + t)
    simp only [Int.one_mul]
    have hmul : ∀ a b : Int, (a - 1) * b = a * b - b := fun a b => by rw [Int.sub_mul, Int.one_mul]
    have h1 : (t - 1) * (t - 1) = t * t - 2 * t + 1 := by
      rw [hmul, Int.mul_sub, Int.mul_one]; omega
    have h2 : (t - 1) * (t - 1) * (t - 1) = t * t * t - 3 * (t * t) + 3 * t - 1 := by
      rw [h1, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.one_mul]
      have h2t : 2 * t * t = 2 * (t * t) := Int.mul_assoc 2 t t
      omega
    rw [h2, h1]
    omega
  · intro k hk
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  · intro t
    have ho0 : simplicialH 3 octahedronF 0 = 1 := rfl
    have ho1 : simplicialH 3 octahedronF 1 = 3 := rfl
    have ho2 : simplicialH 3 octahedronF 2 = 3 := rfl
    have ho3 : simplicialH 3 octahedronF 3 = 1 := rfl
    have hpoly : simplicialHPoly 3 octahedronF t =
        1 * (t * t * t) + 3 * (t * t) + 3 * t + 1 := by
      change 0 + simplicialH 3 octahedronF 0 * (1 * t * t * t) +
        simplicialH 3 octahedronF 1 * (1 * t * t) +
        simplicialH 3 octahedronF 2 * (1 * t) +
        simplicialH 3 octahedronF 3 * 1 = _
      rw [ho0, ho1, ho2, ho3]
      simp only [Int.one_mul]
      omega
    have hpyr : intSum (fun k => pyramidIH k * intPow t (3 - k)) 4 =
        1 * (t * t * t) + 2 * (t * t) + 2 * t + 1 := by
      change 0 + 1 * (1 * t * t * t) + 2 * (1 * t * t) + 2 * (1 * t) + 1 * 1 = _
      simp only [Int.one_mul]
      omega
    rw [hpoly, hpyr, Int.mul_add, Int.mul_one]
    omega
  · intro k hk
    have hvals : (pyramidIH k).toNat + (if k = 1 ∨ k = 2 then 1 else 0) =
        (simplicialH 3 octahedronF k).toNat := by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    refine ⟨?_, (part1_proof.2.2.2.2 k _).1, (part1_proof.2.2.2.2 k _).1⟩
    intro p q
    dsimp only [diagHodgeProfile]
    by_cases h : p = k ∧ q = k
    · rw [if_pos h, if_pos h, if_pos h, hvals]
    · rw [if_neg h, if_neg h, if_neg h]

/-! ## Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_380841.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
