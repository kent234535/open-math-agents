import OMAStatements.S_mo_326340

/-!
# Proof of MathOverflow 326340: Eilenberg–Moore Spectral Sequence for `S^n → Ω S^{n+1}`

Constructive (zero `Classical.choice`) first-principles proof of all five parts of
`OMA.S_mo_326340.main`:
- Section 1: Finite sums, alternating signs, binomial & factorial identities, `γ_1^k = k! · γ_k`.
- Section 2: `barDiff² = 0`, `oddResDiff² = 0`, contracting homotopy `D s + s D = id`, and
  change-of-rings `ℤ ⊗_{A_odd} R_• = B_•(ℤ, Γ_ℤ[x_2], ℤ)`.
- Section 3: Constructive `p`-adic valuation `vp` and Kummer's prime-power classification of
  `binomGcd`, plus constructive Bézout realization of `binomGcd`.
- Section 4: Complete integral `E_2` calculations for `n` odd (`p = 0`, `p > k`, `p = 1` all `k`).
- Section 5: `evenBarDiff² = 0` and complete integral `E_2` calculations for `n` even (`p = 0, 1` all `k`).
- Section 6: Higher filtration `E_2^{-2, *}` parity contrast at `k = 2, 3`.
- Section 7: Rational length-1 free resolution exactness and `E_2`-page collapse (`d_r = 0`, `r ≥ 2`).
-/

namespace OMA.P_mo_326340

open OMA.S_mo_326340

/-! ## Section 1: Finite Sums, Signs, Binomials, and Divided Power Identity -/

private theorem intSum_congr (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [intSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem intSum_zero (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i = 0) :
    intSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [intSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

private theorem intSum_add (n : Nat) (f g : Nat → Int) :
    intSum n (fun i => f i + g i) = intSum n f + intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [intSum]
    rw [ih]
    omega

private theorem intSum_neg (n : Nat) (f : Nat → Int) :
    intSum n (fun i => - f i) = - intSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [intSum]
    rw [ih]
    omega

private theorem intSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    intSum n (fun i => c * f i) = c * intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    dsimp [intSum]
    rw [ih, Int.mul_add]

private theorem intSum_comm (m n : Nat) (f : Nat → Nat → Int) :
    intSum m (fun i => intSum n (fun j => f i j)) =
      intSum n (fun j => intSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [intSum]
    exact (intSum_zero n _ (fun _ _ => rfl)).symm
  | succ m ih =>
    dsimp [intSum]
    rw [ih, ← intSum_add]

private theorem intSum_succ_shift (n : Nat) (f : Nat → Int) :
    intSum (n + 1) f = f 0 + intSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    dsimp [intSum] at ih ⊢
    rw [ih]
    omega

private theorem intSum_split (a b : Nat) (f : Nat → Int) :
    intSum (a + b) f = intSum a f + intSum b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [intSum]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    dsimp [intSum]
    rw [ih]
    omega

private theorem intSum_single (n k : Nat) (hk : k < n) (f : Nat → Int)
    (hz : ∀ i, i < n → i ≠ k → f i = 0) :
    intSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp [intSum]
    by_cases hkn : k = n
    · subst hkn
      rw [intSum_zero k f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega))]
      omega
    · have hk' : k < n := by omega
      rw [ih hk' (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne),
          hz n (Nat.lt_succ_self n) (fun h => hkn h.symm)]
      omega

private theorem intSum_rev (n : Nat) (f : Nat → Int) :
    intSum n (fun i => f (n - 1 - i)) = intSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intSum_succ_shift]
    dsimp [intSum]
    have hrest : intSum n (fun i => f (n - (i + 1))) = intSum n f := by
      rw [intSum_congr n (g := fun i => f (n - 1 - i)) (fun i _ => by congr 1; omega)]
      exact ih
    rw [hrest]
    omega

private theorem intSum_tri_swap (m : Nat) (F : Nat → Nat → Int) :
    intSum m (fun j => intSum j (fun i => F i (j - 1 - i))) =
      intSum m (fun i => intSum (m - 1 - i) (fun k => F i k)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [intSum]
    rw [ih]
    rw [Nat.sub_self]
    dsimp [intSum]
    rw [Int.add_zero]
    have hexp : intSum m (fun i => intSum (m - i) (fun k => F i k)) =
        intSum m (fun i => intSum (m - 1 - i) (fun k => F i k) + F i (m - 1 - i)) := by
      apply intSum_congr
      intro i hi
      have hm : m - i = (m - 1 - i) + 1 := by omega
      rw [hm]
      rfl
    rw [hexp, intSum_add]

private theorem altSign_succ (m : Nat) : altSign (m + 1) = - altSign m := by
  unfold altSign
  by_cases h : m % 2 = 0
  · have h1 : ¬ ((m + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]; rfl

private theorem altSign_mul_self (m : Nat) : altSign m * altSign m = 1 := by
  unfold altSign
  by_cases h : m % 2 = 0
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [binom]
    rw [ih]
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          dsimp [binom]
          rw [iha b (by omega), iha (b + 1) (by omega)]
    rw [hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [binom]
    have h0 : binom n 0 = 1 := by cases n <;> rfl
    rw [h0, ih]
    omega

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp [fact]
    exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem binom_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero =>
      dsimp [binom, fact]
      rw [Nat.one_mul, Nat.one_mul]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hkeq : k = n := by omega
        subst hkeq
        rw [binom_self, Nat.one_mul, Nat.sub_self]
        dsimp [fact]
        rw [Nat.mul_one]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        dsimp [binom]
        rw [Nat.add_mul]
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        have h1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          have hstep : fact (k + 1) * fact (n - k) = (k + 1) * (fact k * fact (n - k)) := by
            dsimp [fact]; rw [Nat.mul_assoc]
          rw [hstep, ← Nat.mul_assoc, Nat.mul_comm (binom n k) (k + 1), Nat.mul_assoc, ih k hk1]
        have h2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hnm : n - k = (n - (k + 1)) + 1 := by omega
          have hstep : fact (k + 1) * fact (n - k) = (n - k) * (fact (k + 1) * fact (n - (k + 1))) := by
            rw [hnm]
            change fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1))) = _
            rw [← Nat.mul_assoc, Nat.mul_comm (fact (k + 1)) (n - (k + 1) + 1), Nat.mul_assoc]
          rw [hstep, ← Nat.mul_assoc, Nat.mul_comm (binom n (k + 1)) (n - k), Nat.mul_assoc, ih (k + 1) hk2]
        rw [h1, h2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

private theorem binom_symm (n k : Nat) (hk : k ≤ n) :
    binom n (n - k) = binom n k := by
  have h1 := binom_fact n k hk
  have h2 := binom_fact n (n - k) (Nat.sub_le n k)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  have heq : binom n (n - k) * (fact k * fact (n - k)) = binom n k * (fact k * fact (n - k)) :=
    h2.trans h1.symm
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - k))) heq

private theorem binom_mul_assoc (a u v : Nat) (huv : u + v ≤ a) :
    binom a u * binom (a - u) v = binom a (u + v) * binom (u + v) u := by
  have hpos : 0 < fact u * fact v * fact (a - (u + v)) :=
    Nat.mul_pos (Nat.mul_pos (fact_pos u) (fact_pos v)) (fact_pos (a - (u + v)))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hl : (binom a u * binom (a - u) v) * (fact u * fact v * fact (a - (u + v))) = fact a := by
    have hsub : a - u - v = a - (u + v) := by omega
    have hstep : (binom a u * binom (a - u) v) * (fact u * fact v * fact (a - (u + v))) =
        binom a u * (fact u * (binom (a - u) v * (fact v * fact (a - u - v)))) := by
      rw [hsub]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm (binom (a - u) v) (fact u * (fact v * fact (a - (u + v)))),
          Nat.mul_assoc (fact u), Nat.mul_comm (fact v * fact (a - (u + v))) (binom (a - u) v)]
    rw [hstep, binom_fact (a - u) v (by omega), binom_fact a u (by omega)]
  have hr : (binom a (u + v) * binom (u + v) u) * (fact u * fact v * fact (a - (u + v))) = fact a := by
    have hsub : u + v - u = v := by omega
    have hstep : (binom a (u + v) * binom (u + v) u) * (fact u * fact v * fact (a - (u + v))) =
        binom a (u + v) * ((binom (u + v) u * (fact u * fact (u + v - u))) * fact (a - (u + v))) := by
      rw [hsub]
      simp only [Nat.mul_assoc]
    rw [hstep, binom_fact (u + v) u (by omega), binom_fact a (u + v) huv]
  exact hl.trans hr.symm

private theorem divPowPow_gamma1 (k m : Nat) :
    divPowPow (gammaBasis 1) k m = (fact k : Int) * gammaBasis k m := by
  induction k generalizing m with
  | zero =>
    dsimp [divPowPow, fact]
    omega
  | succ k ih =>
    dsimp [divPowPow, divPowMul]
    rw [intSum_congr (m + 1) (g := fun i =>
        (binom m i : Int) * gammaBasis 1 i * ((fact k : Int) * gammaBasis k (m - i)))
        (fun i _ => by rw [ih])]
    by_cases hm : m = k + 1
    · subst hm
      rw [intSum_single (k + 1 + 1) 1 (by omega)]
      · dsimp [gammaBasis]
        rw [if_pos rfl, binom_one]
        dsimp [fact]
        rw [Int.mul_one, Int.mul_one, if_pos rfl, Int.mul_one]
      · intro i hi hne
        dsimp [gammaBasis]
        rw [if_neg hne]
        simp
    · rw [intSum_zero (m + 1)]
      · dsimp [gammaBasis]
        rw [if_neg hm]; simp
      · intro i hi
        dsimp [gammaBasis]
        by_cases hi1 : i = 1
        · subst hi1
          have hmk : m - 1 ≠ k := by omega
          rw [if_pos rfl, if_neg hmk]; simp
        · rw [if_neg hi1]; simp

/-! ## Section 2: `barDiff² = 0`, `oddResDiff² = 0`, Contracting Homotopy, and Change of Rings -/

private theorem splitAt_length (r u v : Nat) (w : List Nat) (hr : r < w.length) :
    (splitAt r u v w).length = w.length + 1 := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero => rfl
    | succ r =>
      dsimp [splitAt]
      simp only [List.length_cons] at hr ⊢
      rw [ih r (by omega)]

private theorem getNat_splitAt_lt (r s u v : Nat) (w : List Nat) (hs : s < r) :
    getNat s (splitAt r u v w) = getNat s w := by
  induction w generalizing r s with
  | nil => cases r with | zero => omega | succ r => rfl
  | cons a as ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases s with
      | zero => rfl
      | succ s =>
        dsimp [splitAt, getNat]
        exact ih r s (by omega)

private theorem getNat_splitAt_eq (r u v : Nat) (w : List Nat) (hr : r < w.length) :
    getNat r (splitAt r u v w) = u := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero => rfl
    | succ r =>
      dsimp [splitAt, getNat]
      simp only [List.length_cons] at hr
      exact ih r (by omega)

private theorem getNat_splitAt_eq_succ (r u v : Nat) (w : List Nat) (hr : r < w.length) :
    getNat (r + 1) (splitAt r u v w) = v := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero => rfl
    | succ r =>
      dsimp [splitAt, getNat]
      simp only [List.length_cons] at hr
      exact ih r (by omega)

private theorem getNat_splitAt_gt (r s u v : Nat) (w : List Nat) (hs : r < s) :
    getNat (s + 1) (splitAt r u v w) = getNat s w := by
  induction w generalizing r s with
  | nil => cases r <;> cases s <;> rfl
  | cons a as ih =>
    cases r with
    | zero =>
      cases s with
      | zero => omega
      | succ s => rfl
    | succ r =>
      cases s with
      | zero => omega
      | succ s =>
        dsimp [splitAt, getNat]
        exact ih r s (by omega)

private theorem splitAt_splitAt_lt (r s u1 v1 u2 v2 : Nat) (w : List Nat) (hs : s < r) :
    splitAt s u2 v2 (splitAt r u1 v1 w) = splitAt (r + 1) u1 v1 (splitAt s u2 v2 w) := by
  induction w generalizing r s with
  | nil => cases r with | zero => omega | succ r => cases s <;> rfl
  | cons a as ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases s with
      | zero => rfl
      | succ s =>
        dsimp [splitAt]
        rw [ih r s (by omega)]

private theorem splitAt_splitAt_eq_left (r u1 v1 u2 v2 : Nat) (w : List Nat) (hr : r < w.length) :
    splitAt r u2 v2 (splitAt r u1 v1 w) = splitAt (r + 1) v2 v1 (splitAt r u2 (v2 + v1) w) := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero => rfl
    | succ r =>
      dsimp [splitAt]
      simp only [List.length_cons] at hr
      rw [ih r (by omega)]

private theorem barDiff_barDiff (f : BarChain) (w : List Nat) :
    barDiff (barDiff f) w = 0 := by
  dsimp [barDiff]
  -- Expand each inner barDiff f (splitAt r u (a-u) w) into 4 pieces:
  -- s < r, s = r, s = r + 1, s > r + 1.
  let termOff (r s : Nat) : Int :=
    let a := getNat r w
    let b := getNat s w
    altSign (r + 1) * altSign (s + 1) *
      intSum (a - 1) (fun j =>
        intSum (b - 1) (fun i =>
          (binom a (j + 1) : Int) * (binom b (i + 1) : Int) *
            f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))
  let termDiag (r : Nat) : Int :=
    let a := getNat r w
    intSum (a - 1) (fun j =>
      intSum j (fun i =>
        (binom a (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
          f (splitAt r (i + 1) (j + 1 - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) -
    intSum (a - 1) (fun j =>
      intSum (a - (j + 1) - 1) (fun i =>
        (binom a (j + 1) : Int) * (binom (a - (j + 1)) (i + 1) : Int) *
          f (splitAt (r + 1) (i + 1) (a - (j + 1) - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))
  have hdiag : ∀ r, r < w.length → termDiag r = 0 := by
    intro r hr
    dsimp only [termDiag]
    let a := getNat r w
    have h1 : intSum (a - 1) (fun j =>
        intSum j (fun i =>
          (binom a (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
            f (splitAt r (i + 1) (j + 1 - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) =
        intSum (a - 1) (fun j =>
          intSum j (fun i =>
            (binom a (i + 1) : Int) * (binom (a - (i + 1)) (j - i) : Int) *
              f (splitAt (r + 1) (j - i) (a - (i + 1) - (j - i))
                (splitAt r (i + 1) (a - (i + 1)) w)))) := by
      apply intSum_congr
      intro j hj
      apply intSum_congr
      intro i hi
      have huv : (i + 1) + (j - i) ≤ a := by omega
      have hba := binom_mul_assoc a (i + 1) (j - i) huv
      have heq1 : (i + 1) + (j - i) = j + 1 := by omega
      rw [heq1] at hba
      have hsp := splitAt_splitAt_eq_left r (j + 1) (a - (j + 1)) (i + 1) (j - i) w hr
      have heq2 : j + 1 - (i + 1) = j - i := by omega
      have heq3 : (j - i) + (a - (j + 1)) = a - (i + 1) := by omega
      have heq4 : a - (j + 1) = a - (i + 1) - (j - i) := by omega
      rw [heq2, hsp, heq3, heq4]
      have hbi : (binom a (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) =
          (binom a (i + 1) : Int) * (binom (a - (i + 1)) (j - i) : Int) := by
        exact_mod_cast hba.symm
      rw [hbi]
    rw [h1]
    have hswap := intSum_tri_swap (a - 1) (fun i k =>
      (binom a (i + 1) : Int) * (binom (a - (i + 1)) (k + 1) : Int) *
        f (splitAt (r + 1) (k + 1) (a - (i + 1) - (k + 1))
          (splitAt r (i + 1) (a - (i + 1)) w)))
    have hmatchL : intSum (a - 1) (fun j =>
        intSum j (fun i =>
          (binom a (i + 1) : Int) * (binom (a - (i + 1)) (j - i) : Int) *
            f (splitAt (r + 1) (j - i) (a - (i + 1) - (j - i))
              (splitAt r (i + 1) (a - (i + 1)) w)))) =
        intSum (a - 1) (fun j =>
          intSum j (fun i =>
            (binom a (i + 1) : Int) * (binom (a - (i + 1)) (j - 1 - i + 1) : Int) *
              f (splitAt (r + 1) (j - 1 - i + 1) (a - (i + 1) - (j - 1 - i + 1))
                (splitAt r (i + 1) (a - (i + 1)) w)))) := by
      apply intSum_congr; intro j _
      apply intSum_congr; intro i hi
      have he : j - 1 - i + 1 = j - i := by omega
      rw [he]
    have hmatchR : intSum (a - 1) (fun i =>
        intSum (a - 1 - 1 - i) (fun k =>
          (binom a (i + 1) : Int) * (binom (a - (i + 1)) (k + 1) : Int) *
            f (splitAt (r + 1) (k + 1) (a - (i + 1) - (k + 1))
              (splitAt r (i + 1) (a - (i + 1)) w)))) =
        intSum (a - 1) (fun j =>
          intSum (a - (j + 1) - 1) (fun i =>
            (binom a (j + 1) : Int) * (binom (a - (j + 1)) (i + 1) : Int) *
              f (splitAt (r + 1) (i + 1) (a - (j + 1) - (i + 1))
                (splitAt r (j + 1) (a - (j + 1)) w)))) := by
      apply intSum_congr; intro i _
      have he : a - 1 - 1 - i = a - (i + 1) - 1 := by omega
      rw [he]
    rw [hmatchL, hswap, hmatchR]
    exact Int.sub_self _
  have hexpand : intSum w.length (fun r =>
      let a := getNat r w
      altSign (r + 1) *
        intSum (a - 1) (fun j =>
          (binom a (j + 1) : Int) *
            intSum (splitAt r (j + 1) (a - (j + 1)) w).length (fun s =>
              let b := getNat s (splitAt r (j + 1) (a - (j + 1)) w)
              altSign (s + 1) *
                intSum (b - 1) (fun i =>
                  (binom b (i + 1) : Int) *
                    f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))))) =
      intSum w.length (fun r =>
        intSum r (fun s => termOff r s) + termDiag r -
        intSum (w.length - 1 - r) (fun k => termOff (r + 1 + k) r)) := by
    apply intSum_congr
    intro r hr
    let a := getNat r w
    have hsplit_inner : ∀ j, j < a - 1 →
        intSum (splitAt r (j + 1) (a - (j + 1)) w).length (fun s =>
          let b := getNat s (splitAt r (j + 1) (a - (j + 1)) w)
          altSign (s + 1) *
            intSum (b - 1) (fun i =>
              (binom b (i + 1) : Int) *
                f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) =
        intSum r (fun s =>
          let b := getNat s w
          altSign (s + 1) *
            intSum (b - 1) (fun i =>
              (binom b (i + 1) : Int) *
                f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) +
        altSign (r + 1) *
          intSum j (fun i =>
            (binom (j + 1) (i + 1) : Int) *
              f (splitAt r (i + 1) (j + 1 - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))) +
        altSign (r + 2) *
          intSum (a - (j + 1) - 1) (fun i =>
            (binom (a - (j + 1)) (i + 1) : Int) *
              f (splitAt (r + 1) (i + 1) (a - (j + 1) - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))) +
        intSum (w.length - 1 - r) (fun k =>
          let s' := r + 1 + k
          let b := getNat s' w
          altSign (s' + 2) *
            intSum (b - 1) (fun i =>
              (binom b (i + 1) : Int) *
                f (splitAt (s' + 1) (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) := by
      intro j _
      rw [splitAt_length r (j + 1) (a - (j + 1)) w hr]
      have hlen : w.length + 1 = (r + 2) + (w.length - 1 - r) := by omega
      rw [hlen, intSum_split (r + 2) (w.length - 1 - r)]
      dsimp [intSum]
      have hlt : intSum r (fun s =>
          let b := getNat s (splitAt r (j + 1) (a - (j + 1)) w)
          altSign (s + 1) *
            intSum (b - 1) (fun i =>
              (binom b (i + 1) : Int) *
                f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) =
          intSum r (fun s =>
            let b := getNat s w
            altSign (s + 1) *
              intSum (b - 1) (fun i =>
                (binom b (i + 1) : Int) *
                  f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) := by
        apply intSum_congr; intro s hs
        rw [getNat_splitAt_lt r s (j + 1) (a - (j + 1)) w hs]
      rw [hlt, getNat_splitAt_eq r (j + 1) (a - (j + 1)) w hr,
          getNat_splitAt_eq_succ r (j + 1) (a - (j + 1)) w hr]
      have hgt : intSum (w.length - 1 - r) (fun k =>
          let s := r + 2 + k
          let b := getNat s (splitAt r (j + 1) (a - (j + 1)) w)
          altSign (s + 1) *
            intSum (b - 1) (fun i =>
              (binom b (i + 1) : Int) *
                f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) =
          intSum (w.length - 1 - r) (fun k =>
            let s' := r + 1 + k
            let b := getNat s' w
            altSign (s' + 2) *
              intSum (b - 1) (fun i =>
                (binom b (i + 1) : Int) *
                  f (splitAt (s' + 1) (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) := by
        apply intSum_congr; intro k _
        dsimp only
        have hs : r + 2 + k = (r + 1 + k) + 1 := by omega
        rw [hs, getNat_splitAt_gt r (r + 1 + k) (j + 1) (a - (j + 1)) w (by omega)]
      rw [hgt]
      have hj1 : j + 1 - 1 = j := by omega
      rw [hj1]
    dsimp only
    rw [intSum_congr (a - 1) (fun j hj => by rw [hsplit_inner j hj])]
    -- Distribute (binom a (j+1)) and altSign (r+1) across the 4 summands
    simp only [Int.mul_add, intSum_add]
    have hP1 : altSign (r + 1) * intSum (a - 1) (fun j =>
        (binom a (j + 1) : Int) * intSum r (fun s =>
          let b := getNat s w
          altSign (s + 1) * intSum (b - 1) (fun i =>
            (binom b (i + 1) : Int) *
              f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))) =
        intSum r (fun s => termOff r s) := by
      rw [← intSum_mul_left]
      have h1 : intSum (a - 1) (fun j => altSign (r + 1) * ((binom a (j + 1) : Int) * intSum r (fun s =>
          let b := getNat s w
          altSign (s + 1) * intSum (b - 1) (fun i =>
            (binom b (i + 1) : Int) *
              f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))))) =
          intSum (a - 1) (fun j => intSum r (fun s =>
            let b := getNat s w
            altSign (r + 1) * altSign (s + 1) *
              intSum (b - 1) (fun i =>
                (binom a (j + 1) : Int) * (binom b (i + 1) : Int) *
                  f (splitAt s (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))) := by
        apply intSum_congr; intro j _
        rw [← intSum_mul_left, ← intSum_mul_left]
        apply intSum_congr; intro s _
        rw [← intSum_mul_left, ← intSum_mul_left, ← intSum_mul_left, ← intSum_mul_left]
        apply intSum_congr; intro i _
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm (binom a (j + 1) : Int) (altSign (s + 1))]
      rw [h1, intSum_comm]
      apply intSum_congr; intro s _
      dsimp [termOff]
      rw [← intSum_mul_left]
    have hP2 : altSign (r + 1) * intSum (a - 1) (fun j =>
        (binom a (j + 1) : Int) * (altSign (r + 1) * intSum j (fun i =>
          (binom (j + 1) (i + 1) : Int) *
            f (splitAt r (i + 1) (j + 1 - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))) =
        intSum (a - 1) (fun j =>
          intSum j (fun i =>
            (binom a (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
              f (splitAt r (i + 1) (j + 1 - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) := by
      rw [← intSum_mul_left]
      apply intSum_congr; intro j _
      rw [← Int.mul_assoc, Int.mul_comm (altSign (r + 1)) (binom a (j + 1) : Int),
          Int.mul_assoc (binom a (j + 1) : Int), ← Int.mul_assoc (altSign (r + 1)),
          altSign_mul_self, Int.one_mul, ← intSum_mul_left]
      apply intSum_congr; intro i _
      simp only [Int.mul_assoc]
    have hP3 : altSign (r + 1) * intSum (a - 1) (fun j =>
        (binom a (j + 1) : Int) * (altSign (r + 2) * intSum (a - (j + 1) - 1) (fun i =>
          (binom (a - (j + 1)) (i + 1) : Int) *
            f (splitAt (r + 1) (i + 1) (a - (j + 1) - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))) =
        - intSum (a - 1) (fun j =>
          intSum (a - (j + 1) - 1) (fun i =>
            (binom a (j + 1) : Int) * (binom (a - (j + 1)) (i + 1) : Int) *
              f (splitAt (r + 1) (i + 1) (a - (j + 1) - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))) := by
      rw [← intSum_mul_left, ← intSum_neg]
      apply intSum_congr; intro j _
      rw [altSign_succ (r + 1), Int.neg_mul, Int.mul_neg, Int.mul_neg,
          ← Int.mul_assoc, Int.mul_comm (altSign (r + 1)) (binom a (j + 1) : Int),
          Int.mul_assoc (binom a (j + 1) : Int), ← Int.mul_assoc (altSign (r + 1)),
          altSign_mul_self, Int.one_mul, ← intSum_mul_left]
      congr 1
      apply intSum_congr; intro i _
      simp only [Int.mul_assoc]
    have hP4 : altSign (r + 1) * intSum (a - 1) (fun j =>
        (binom a (j + 1) : Int) * intSum (w.length - 1 - r) (fun k =>
          let s' := r + 1 + k
          let b := getNat s' w
          altSign (s' + 2) * intSum (b - 1) (fun i =>
            (binom b (i + 1) : Int) *
              f (splitAt (s' + 1) (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w))))) =
        - intSum (w.length - 1 - r) (fun k => termOff (r + 1 + k) r) := by
      rw [← intSum_mul_left, ← intSum_neg]
      have h1 : intSum (a - 1) (fun j => altSign (r + 1) * ((binom a (j + 1) : Int) *
          intSum (w.length - 1 - r) (fun k =>
            let s' := r + 1 + k
            let b := getNat s' w
            altSign (s' + 2) * intSum (b - 1) (fun i =>
              (binom b (i + 1) : Int) *
                f (splitAt (s' + 1) (i + 1) (b - (i + 1)) (splitAt r (j + 1) (a - (j + 1)) w)))))) =
          intSum (a - 1) (fun j => intSum (w.length - 1 - r) (fun k =>
            let s' := r + 1 + k
            let b := getNat s' w;
            - (altSign (s' + 1) * altSign (r + 1) *
              intSum (b - 1) (fun i =>
                (binom b (i + 1) : Int) * (binom a (j + 1) : Int) *
                  f (splitAt r (j + 1) (a - (j + 1)) (splitAt s' (i + 1) (b - (i + 1)) w)))))) := by
        apply intSum_congr; intro j _
        rw [← intSum_mul_left, ← intSum_mul_left]
        apply intSum_congr; intro k _
        dsimp only
        rw [altSign_succ (r + 1 + k + 1), Int.neg_mul, Int.mul_neg, Int.mul_neg]
        congr 1
        rw [← intSum_mul_left, ← intSum_mul_left, ← intSum_mul_left, ← intSum_mul_left]
        apply intSum_congr; intro i _
        rw [← splitAt_splitAt_lt (r + 1 + k) r (i + 1) (getNat (r + 1 + k) w - (i + 1)) (j + 1) (a - (j + 1)) w (by omega)]
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm (binom a (j + 1) : Int) (altSign (r + 1 + k + 1)),
            Int.mul_left_comm (altSign (r + 1)) (altSign (r + 1 + k + 1)),
            Int.mul_left_comm (binom a (j + 1) : Int) (binom (getNat (r + 1 + k) w) (i + 1) : Int)]
      rw [h1, intSum_comm]
      apply intSum_congr; intro k _
      dsimp [termOff]
      rw [intSum_neg]
      congr 1
      rw [intSum_mul_left, intSum_comm]
    rw [hP1, hP2, hP3, hP4]
    dsimp [termDiag, a]
    omega
  rw [hexpand]
  -- Now cancel diag (= 0) and swap the two triangular sums of termOff!
  have hdrop : intSum w.length (fun r =>
      intSum r (fun s => termOff r s) + termDiag r -
      intSum (w.length - 1 - r) (fun k => termOff (r + 1 + k) r)) =
      intSum w.length (fun r => intSum r (fun s => termOff r s)) -
      intSum w.length (fun r => intSum (w.length - 1 - r) (fun k => termOff (r + 1 + k) r)) := by
    have h1 : intSum w.length (fun r =>
        intSum r (fun s => termOff r s) + termDiag r -
        intSum (w.length - 1 - r) (fun k => termOff (r + 1 + k) r)) =
        intSum w.length (fun r =>
          intSum r (fun s => termOff r s) +
          (- intSum (w.length - 1 - r) (fun k => termOff (r + 1 + k) r))) := by
      apply intSum_congr; intro r hr
      rw [hdiag r hr]; omega
    rw [h1, intSum_add, intSum_neg]; omega
  rw [hdrop]
  have htri := intSum_tri_swap w.length (fun s k => termOff (s + 1 + k) s)
  have htriL : intSum w.length (fun r => intSum r (fun s => termOff r s)) =
      intSum w.length (fun j => intSum j (fun i => termOff (i + 1 + (j - 1 - i)) i)) := by
    apply intSum_congr; intro r _
    apply intSum_congr; intro s hs
    have he : s + 1 + (r - 1 - s) = r := by omega
    rw [he]
  rw [htriL, htri]
  omega

private theorem barDiff_cons (f : BarChain) (a : Nat) (w : List Nat) :
    barDiff f (a :: w) =
      - intSum (a - 1) (fun j => (binom a (j + 1) : Int) * f ((j + 1) :: (a - (j + 1)) :: w)) -
      barDiff (fun u => f (a :: u)) w := by
  dsimp only [barDiff, List.length_cons]
  rw [intSum_succ_shift]
  have h0 : getNat 0 (a :: w) = a := rfl
  have hsign1 : altSign 1 = -1 := rfl
  rw [h0, hsign1, Int.neg_mul, Int.one_mul]
  have htail : intSum w.length (fun r =>
      let b := getNat (r + 1) (a :: w)
      altSign (r + 1 + 1) *
        intSum (b - 1) (fun j =>
          (binom b (j + 1) : Int) * f (splitAt (r + 1) (j + 1) (b - (j + 1)) (a :: w)))) =
      - intSum w.length (fun r =>
        let b := getNat r w
        altSign (r + 1) *
          intSum (b - 1) (fun j =>
            (binom b (j + 1) : Int) * f (a :: splitAt r (j + 1) (b - (j + 1)) w))) := by
    rw [← intSum_neg]
    apply intSum_congr; intro r _
    dsimp [getNat, splitAt]
    rw [altSign_succ (r + 1), Int.neg_mul]
  rw [htail]
  have hsplit0 : ∀ j, splitAt 0 (j + 1) (a - (j + 1)) (a :: w) = (j + 1) :: (a - (j + 1)) :: w :=
    fun _ => rfl
  simp only [hsplit0]
  omega

private theorem resBarDiff_resBarDiff (g : Nat → List Nat → Int) (m : Nat) (w : List Nat) :
    resBarDiff (resBarDiff g) m w = 0 := by
  dsimp [resBarDiff]
  -- Expand resBarDiff g (m - (j+1)) ((j+1) :: w) and barDiff (resBarDiff g m) w
  have houter : intSum m (fun j =>
      (binom m (j + 1) : Int) *
        (intSum (m - (j + 1)) (fun i =>
          (binom (m - (j + 1)) (i + 1) : Int) * g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w)) +
         barDiff (g (m - (j + 1))) ((j + 1) :: w))) =
      - intSum m (fun j =>
          (binom m (j + 1) : Int) * barDiff (fun u => g (m - (j + 1)) ((j + 1) :: u)) w) := by
    have hexp : ∀ j, j < m →
        (binom m (j + 1) : Int) *
          (intSum (m - (j + 1)) (fun i =>
            (binom (m - (j + 1)) (i + 1) : Int) * g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w)) +
           barDiff (g (m - (j + 1))) ((j + 1) :: w)) =
        intSum (m - (j + 1)) (fun i =>
          (binom m (j + 1) : Int) * (binom (m - (j + 1)) (i + 1) : Int) *
            g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w)) -
        intSum j (fun i =>
          (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
            g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w)) -
        (binom m (j + 1) : Int) * barDiff (fun u => g (m - (j + 1)) ((j + 1) :: u)) w := by
      intro j _
      rw [barDiff_cons (g (m - (j + 1)))]
      have hj1 : j + 1 - 1 = j := by omega
      rw [hj1, Int.mul_add, ← intSum_mul_left, Int.mul_sub, Int.mul_neg, ← intSum_mul_left]
      have h1 : intSum (m - (j + 1)) (fun i =>
          (binom m (j + 1) : Int) * ((binom (m - (j + 1)) (i + 1) : Int) *
            g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w))) =
          intSum (m - (j + 1)) (fun i =>
            (binom m (j + 1) : Int) * (binom (m - (j + 1)) (i + 1) : Int) *
              g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w)) := by
        apply intSum_congr; intro i _; simp only [Int.mul_assoc]
      have h2 : intSum j (fun i =>
          (binom m (j + 1) : Int) * ((binom (j + 1) (i + 1) : Int) *
            g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w))) =
          intSum j (fun i =>
            (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
              g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w)) := by
        apply intSum_congr; intro i _; simp only [Int.mul_assoc]
      rw [h1, h2]
      omega
    rw [intSum_congr m hexp]
    have hsplit : intSum m (fun j =>
        intSum (m - (j + 1)) (fun i =>
          (binom m (j + 1) : Int) * (binom (m - (j + 1)) (i + 1) : Int) *
            g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w)) -
        intSum j (fun i =>
          (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
            g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w)) -
        (binom m (j + 1) : Int) * barDiff (fun u => g (m - (j + 1)) ((j + 1) :: u)) w) =
        intSum m (fun j =>
          intSum (m - (j + 1)) (fun i =>
            (binom m (j + 1) : Int) * (binom (m - (j + 1)) (i + 1) : Int) *
              g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w))) -
        intSum m (fun j =>
          intSum j (fun i =>
            (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
              g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w))) -
        intSum m (fun j =>
          (binom m (j + 1) : Int) * barDiff (fun u => g (m - (j + 1)) ((j + 1) :: u)) w) := by
      have hrew : ∀ A B C : Nat → Int,
          intSum m (fun j => A j - B j - C j) = intSum m A - intSum m B - intSum m C := by
        intro A B C
        have h1 : intSum m (fun j => A j - B j - C j) =
            intSum m (fun j => (A j + (- B j)) + (- C j)) := by
          apply intSum_congr; intro j _; omega
        rw [h1, intSum_add, intSum_add, intSum_neg, intSum_neg]; omega
      exact hrew _ _ _
    rw [hsplit]
    -- Show the first two double sums are equal!
    have heq2 : intSum m (fun j =>
        intSum j (fun i =>
          (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
            g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w))) =
        intSum m (fun j =>
          intSum (m - (j + 1)) (fun i =>
            (binom m (j + 1) : Int) * (binom (m - (j + 1)) (i + 1) : Int) *
              g (m - (j + 1) - (i + 1)) ((i + 1) :: (j + 1) :: w))) := by
      have hswap := intSum_tri_swap m (fun i k =>
        (binom m (k + 1) : Int) * (binom (m - (k + 1)) (i + 1) : Int) *
          g (m - (k + 1) - (i + 1)) ((i + 1) :: (k + 1) :: w))
      have hL : intSum m (fun j =>
          intSum j (fun i =>
            (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) *
              g (m - (j + 1)) ((i + 1) :: (j + 1 - (i + 1)) :: w))) =
          intSum m (fun j =>
            intSum j (fun i =>
              (binom m (j - 1 - i + 1) : Int) * (binom (m - (j - 1 - i + 1)) (i + 1) : Int) *
                g (m - (j - 1 - i + 1) - (i + 1)) ((i + 1) :: (j - 1 - i + 1) :: w))) := by
        apply intSum_congr; intro j hj
        apply intSum_congr; intro i hi
        have hk : j - 1 - i + 1 = j + 1 - (i + 1) := by omega
        have hsum : (j + 1 - (i + 1)) + (i + 1) = j + 1 := by omega
        have hba := binom_mul_assoc m (j + 1 - (i + 1)) (i + 1) (by omega)
        rw [hsum, binom_symm (j + 1) (i + 1) (by omega)] at hba
        have hba' : (binom m (j + 1) : Int) * (binom (j + 1) (i + 1) : Int) =
            (binom m (j - 1 - i + 1) : Int) * (binom (m - (j - 1 - i + 1)) (i + 1) : Int) := by
          rw [hk]; exact_mod_cast hba.symm
        have hm : m - (j - 1 - i + 1) - (i + 1) = m - (j + 1) := by omega
        rw [hba', hm, hk]
      rw [hL, hswap]
      -- Swap i and k in the triangular sum: ∑_{i=0}^{m-1} ∑_{k=0}^{m-1-i} H(i, k) = ∑_{k=0}^{m-1} ∑_{i=0}^{m-1-k} H(i, k)
      have hsym : ∀ H : Nat → Nat → Int,
          intSum m (fun i => intSum (m - 1 - i) (fun k => H i k)) =
          intSum m (fun k => intSum (m - (k + 1)) (fun i => H i k)) := by
        intro H
        have h1 : intSum m (fun i => intSum (m - 1 - i) (fun k => H i k)) =
            intSum m (fun i => intSum m (fun k => if k < m - 1 - i then H i k else 0)) := by
          apply intSum_congr; intro i hi
          have hsp : m = (m - 1 - i) + (i + 1) := by omega
          conv => rhs; arg 1; rw [hsp]
          rw [intSum_split]
          rw [intSum_congr (m - 1 - i) (g := fun k => H i k) (fun k hk => if_pos hk),
              intSum_zero (i + 1) _ (fun k _ => if_neg (by omega))]
          omega
        have h2 : intSum m (fun k => intSum (m - (k + 1)) (fun i => H i k)) =
            intSum m (fun k => intSum m (fun i => if i < m - (k + 1) then H i k else 0)) := by
          apply intSum_congr; intro k hk
          have hsp : m = (m - (k + 1)) + (k + 1) := by omega
          conv => rhs; arg 1; rw [hsp]
          rw [intSum_split]
          rw [intSum_congr (m - (k + 1)) (g := fun i => H i k) (fun i hi => if_pos hi),
              intSum_zero (k + 1) _ (fun i _ => if_neg (by omega))]
          omega
        rw [h1, h2, intSum_comm]
        apply intSum_congr; intro k _
        apply intSum_congr; intro i _
        by_cases hcond : k < m - 1 - i
        · rw [if_pos hcond, if_pos (by omega)]
        · rw [if_neg hcond, if_neg (by omega)]
      exact hsym (fun i k =>
        (binom m (k + 1) : Int) * (binom (m - (k + 1)) (i + 1) : Int) *
          g (m - (k + 1) - (i + 1)) ((i + 1) :: (k + 1) :: w))
    rw [heq2]; omega
  -- Now expand barDiff (resBarDiff g m) w
  have hinner : barDiff (fun u =>
      intSum m (fun j => (binom m (j + 1) : Int) * g (m - (j + 1)) ((j + 1) :: u)) +
      barDiff (g m) u) w =
      intSum m (fun j =>
        (binom m (j + 1) : Int) * barDiff (fun u => g (m - (j + 1)) ((j + 1) :: u)) w) := by
    have hsplit : barDiff (fun u =>
        intSum m (fun j => (binom m (j + 1) : Int) * g (m - (j + 1)) ((j + 1) :: u)) +
        barDiff (g m) u) w =
        intSum w.length (fun r =>
          let a := getNat r w
          altSign (r + 1) * intSum (a - 1) (fun i =>
            (binom a (i + 1) : Int) *
              intSum m (fun j => (binom m (j + 1) : Int) * g (m - (j + 1)) ((j + 1) :: splitAt r (i + 1) (a - (i + 1)) w)))) +
        barDiff (barDiff (g m)) w := by
      dsimp only [barDiff]
      rw [← intSum_add]
      apply intSum_congr; intro r _
      rw [← Int.mul_add, ← intSum_add]
      congr 1
      apply intSum_congr; intro i _
      rw [Int.mul_add]
    rw [hsplit, show barDiff (barDiff (g m)) w = 0 from barDiff_barDiff (g m) w, Int.add_zero]
    dsimp only [barDiff]
    -- Pull intSum m out
    have hpull : intSum w.length (fun r =>
        let a := getNat r w
        altSign (r + 1) * intSum (a - 1) (fun i =>
          (binom a (i + 1) : Int) *
            intSum m (fun j => (binom m (j + 1) : Int) * g (m - (j + 1)) ((j + 1) :: splitAt r (i + 1) (a - (i + 1)) w)))) =
        intSum w.length (fun r => intSum m (fun j =>
          let a := getNat r w
          (binom m (j + 1) : Int) * (altSign (r + 1) * intSum (a - 1) (fun i =>
            (binom a (i + 1) : Int) * g (m - (j + 1)) ((j + 1) :: splitAt r (i + 1) (a - (i + 1)) w))))) := by
      apply intSum_congr; intro r _
      rw [← intSum_mul_left]
      have h1 : intSum (getNat r w - 1) (fun i =>
          altSign (r + 1) * ((binom (getNat r w) (i + 1) : Int) *
            intSum m (fun j => (binom m (j + 1) : Int) *
              g (m - (j + 1)) ((j + 1) :: splitAt r (i + 1) (getNat r w - (i + 1)) w)))) =
          intSum (getNat r w - 1) (fun i => intSum m (fun j =>
            (binom m (j + 1) : Int) * (altSign (r + 1) * ((binom (getNat r w) (i + 1) : Int) *
              g (m - (j + 1)) ((j + 1) :: splitAt r (i + 1) (getNat r w - (i + 1)) w))))) := by
        apply intSum_congr; intro i _
        rw [← intSum_mul_left, ← intSum_mul_left]
        apply intSum_congr; intro j _
        rw [Int.mul_left_comm (binom (getNat r w) (i + 1) : Int) (binom m (j + 1) : Int),
            Int.mul_left_comm (altSign (r + 1)) (binom m (j + 1) : Int)]
      rw [h1, intSum_comm]
      apply intSum_congr; intro j _
      dsimp only
      rw [← intSum_mul_left, ← intSum_mul_left]
    rw [hpull, intSum_comm]
    apply intSum_congr; intro j _
    rw [← intSum_mul_left]
  rw [houter]
  have hinner' : barDiff (resBarDiff g m) w =
      intSum m (fun j =>
        (binom m (j + 1) : Int) * barDiff (fun u => g (m - (j + 1)) ((j + 1) :: u)) w) := hinner
  rw [hinner']
  omega

private theorem resBar_homotopy_eq (p : Nat) (g : Nat → List Nat → Int)
    (hdeg : ∀ m w, ¬ (w.length = p ∧ AllPos w) → g m w = 0)
    (m : Nat) (w : List Nat) (hne : m ≠ 0 ∨ w ≠ []) :
    resBarDiff (resBarHomotopy g) m w + resBarHomotopy (resBarDiff g) m w = g m w := by
  cases m with
  | succ m =>
    -- m + 1 ≥ 1
    dsimp only [resBarDiff, resBarHomotopy]
    have hbar0 : barDiff (resBarHomotopy g (m + 1)) w = 0 := by
      dsimp only [barDiff, resBarHomotopy]
      apply intSum_zero; intro r _
      rw [intSum_zero _ _ (fun j _ => by simp), Int.mul_zero]
    rw [hbar0, Int.add_zero]
    change (intSum (m + 1) fun j => (binom (m + 1) (j + 1) : Int) * resBarHomotopy g (m + 1 - (j + 1)) ((j + 1) :: w)) + 0 = g (m + 1) w
    rw [Int.add_zero]
    rw [intSum_single (m + 1) m (Nat.lt_succ_self m)]
    · have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
      simp only [resBarHomotopy]
      rw [if_pos (by omega), binom_self]
      omega
    · intro j hj hjm
      have hne0 : m + 1 - (j + 1) ≠ 0 := by omega
      cases h : m + 1 - (j + 1) with
      | zero => omega
      | succ k => dsimp [resBarHomotopy]; simp
  | zero =>
    cases w with
    | nil => cases hne with | inl h => exact absurd rfl h | inr h => exact absurd rfl h
    | cons a w' =>
      by_cases ha : 1 ≤ a
      · change 0 + barDiff (resBarHomotopy g 0) (a :: w') +
            (if 1 ≤ a then intSum a (fun j => (binom a (j + 1) : Int) * g (a - (j + 1)) ((j + 1) :: w')) + barDiff (g a) w' else 0) =
            g 0 (a :: w')
        rw [Int.zero_add, if_pos ha, show barDiff (resBarHomotopy g 0) (a :: w') =
            - intSum (a - 1) (fun j => (binom a (j + 1) : Int) * resBarHomotopy g 0 ((j + 1) :: (a - (j + 1)) :: w')) -
            barDiff (fun u => resBarHomotopy g 0 (a :: u)) w' from barDiff_cons (resBarHomotopy g 0) a w']
        have hbar_tail : barDiff (fun u => resBarHomotopy g 0 (a :: u)) w' = barDiff (g a) w' := by
          dsimp [barDiff]
          apply intSum_congr; intro r _
          congr 1
          apply intSum_congr; intro j _
          simp only [resBarHomotopy]
          rw [if_pos ha]
        rw [hbar_tail]
        have hsum_a : intSum a (fun j => (binom a (j + 1) : Int) * g (a - (j + 1)) ((j + 1) :: w')) =
            intSum (a - 1) (fun j => (binom a (j + 1) : Int) * g (a - (j + 1)) ((j + 1) :: w')) +
            g 0 (a :: w') := by
          have ha1 : a = (a - 1) + 1 := by omega
          conv => lhs; arg 1; rw [ha1]
          dsimp [intSum]
          have hsub : a - (a - 1 + 1) = 0 := by omega
          have heq : a - 1 + 1 = a := by omega
          rw [hsub, heq, binom_self]; omega
        rw [hsum_a]
        have hrev : intSum (a - 1) (fun j => (binom a (j + 1) : Int) *
            resBarHomotopy g 0 ((j + 1) :: (a - (j + 1)) :: w')) =
            intSum (a - 1) (fun j => (binom a (j + 1) : Int) * g (a - (j + 1)) ((j + 1) :: w')) := by
          have h1 : intSum (a - 1) (fun j => (binom a (j + 1) : Int) *
              resBarHomotopy g 0 ((j + 1) :: (a - (j + 1)) :: w')) =
              intSum (a - 1) (fun j => (binom a (j + 1) : Int) * g (j + 1) ((a - (j + 1)) :: w')) := by
            apply intSum_congr; intro j _
            simp only [resBarHomotopy]; rw [if_pos (by omega)]
          rw [h1, ← intSum_rev (a - 1) (fun j => (binom a (j + 1) : Int) * g (a - (j + 1)) ((j + 1) :: w'))]
          apply intSum_congr; intro j hj
          have hsub1 : a - (a - 1 - 1 - j + 1) = j + 1 := by omega
          have hsub2 : a - 1 - 1 - j + 1 = a - (j + 1) := by omega
          rw [hsub1, hsub2, binom_symm a (j + 1) (by omega)]
        rw [hrev]
        omega
      · have ha0 : a = 0 := by omega
        subst ha0
        have hg0 : g 0 (0 :: w') = 0 := hdeg 0 (0 :: w') (fun h => by dsimp [AllPos] at h; omega)
        rw [hg0]
        change 0 + barDiff (resBarHomotopy g 0) (0 :: w') +
            (if 1 ≤ 0 then intSum 0 (fun j => (binom 0 (j + 1) : Int) * g (0 - (j + 1)) ((j + 1) :: w')) + barDiff (g 0) w' else 0) = 0
        rw [Int.zero_add, if_neg (by omega), Int.add_zero, show barDiff (resBarHomotopy g 0) (0 :: w') =
            - intSum (0 - 1) (fun j => (binom 0 (j + 1) : Int) * resBarHomotopy g 0 ((j + 1) :: (0 - (j + 1)) :: w')) -
            barDiff (fun u => resBarHomotopy g 0 (0 :: u)) w' from barDiff_cons (resBarHomotopy g 0) 0 w']
        dsimp [intSum]
        have hbar0 : barDiff (fun u => resBarHomotopy g 0 (0 :: u)) w' = 0 := by
          dsimp [barDiff]
          apply intSum_zero; intro r _
          rw [intSum_zero _ _ (fun j _ => by simp only [resBarHomotopy]; rw [if_neg (by omega)]; simp), Int.mul_zero]
        rw [hbar0]; rfl

private theorem part1_all :
    (∀ k m : Nat, divPowPow (gammaBasis 1) k m = (fact k : Int) * gammaBasis k m) ∧
    (∀ f : BarChain, ∀ w : List Nat, barDiff (barDiff f) w = 0) ∧
    (∀ c : OddResChain, ∀ m w,
      (oddResDiff (oddResDiff c)).1 m w = 0 ∧ (oddResDiff (oddResDiff c)).2 m w = 0) ∧
    (∀ p : Nat, ∀ c : OddResChain, OddResInDeg p c →
      ∀ m w, (m ≠ 0 ∨ w ≠ []) →
        ((oddResDiff (oddResHomotopy c)).1 m w + (oddResHomotopy (oddResDiff c)).1 m w = c.1 m w) ∧
        ((oddResDiff (oddResHomotopy c)).2 m w + (oddResHomotopy (oddResDiff c)).2 m w = c.2 m w)) ∧
    (∀ c : OddResChain, ∀ w : List Nat,
      oddResTensorZ (oddResDiff c) w = barDiff (oddResTensorZ c) w) := by
  refine ⟨divPowPow_gamma1, barDiff_barDiff, ?_, ?_, ?_⟩
  · intro c m w
    exact ⟨resBarDiff_resBarDiff c.1 m w, resBarDiff_resBarDiff c.2 m w⟩
  · intro p c hdeg m w hne
    exact ⟨resBar_homotopy_eq p c.1 hdeg.1 m w hne, resBar_homotopy_eq p c.2 hdeg.2 m w hne⟩
  · intro c w
    dsimp [oddResTensorZ, oddResDiff, resBarDiff, intSum]
    omega

/-! ## Section 3: Prime-Power Classification of `binomGcd` & Constructive Bézout -/

private def vp (p : Nat) (n : Nat) : Nat :=
  if h : 2 ≤ p ∧ n ≠ 0 ∧ n % p = 0 then
    have : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h.2.1) (by omega)
    1 + vp p (n / p)
  else
    0
termination_by n

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; exact ha (hp' ▸ Nat.gcd_dvd_right p a)
    have hcop : Nat.Coprime p a := hgcd
    exact hcop.dvd_of_dvd_mul_left h

private theorem vp_zero_of_not_dvd {p n : Nat} (hnd : ¬ p ∣ n) : vp p n = 0 := by
  unfold vp
  rw [dif_neg]
  intro h
  exact hnd (Nat.dvd_of_mod_eq_zero h.2.2)

private theorem vp_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    vp p (p * n) = 1 + vp p n := by
  conv => lhs; unfold vp
  have hne : p * n ≠ 0 := Nat.mul_ne_zero (by omega) hn
  have hmod : (p * n) % p = 0 := Nat.mul_mod_right p n
  rw [dif_pos ⟨hp, hne, hmod⟩]
  simp only [Nat.mul_div_cancel_left n (by omega : 0 < p)]

private theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    vp p (a * b) = vp p a + vp p b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hda : p ∣ a
    · rcases hda with ⟨a', rfl⟩
      have ha' : a' ≠ 0 := fun h => by subst h; simp at ha
      have hlt : a' < p * a' := by
        have hp2 := hp.1
        have hpos : 0 < a' := Nat.pos_of_ne_zero ha'
        calc a' = 1 * a' := (Nat.one_mul a').symm
          _ < p * a' := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      rw [Nat.mul_assoc, vp_mul_prime hp.1 (Nat.mul_ne_zero ha' hb),
          vp_mul_prime hp.1 ha', ih a' hlt ha']
      omega
    · rw [vp_zero_of_not_dvd hda, Nat.zero_add]
      clear ih
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hdb : p ∣ b
        · rcases hdb with ⟨b', rfl⟩
          have hb' : b' ≠ 0 := fun h => by subst h; simp at hb
          have hlt : b' < p * b' := by
            have hp2 := hp.1
            have hpos : 0 < b' := Nat.pos_of_ne_zero hb'
            calc b' = 1 * b' := (Nat.one_mul b').symm
              _ < p * b' := Nat.mul_lt_mul_of_pos_right (by omega) hpos
          rw [Nat.mul_left_comm, vp_mul_prime hp.1 (Nat.mul_ne_zero ha hb'),
              vp_mul_prime hp.1 hb', ihb b' hlt hb']
        · rw [vp_zero_of_not_dvd hdb, vp_zero_of_not_dvd]
          intro hmul
          rcases prime_dvd_mul hp hmul with h1 | h2
          · exact hda h1
          · exact hdb h2

private theorem vp_pow {p : Nat} (hp : IsPrime p) (r : Nat) : vp p (p ^ r) = r := by
  induction r with
  | zero =>
    apply vp_zero_of_not_dvd
    intro h
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    have := hp.1; omega
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm, vp_mul_prime hp.1 (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega))), ih]
    omega

private theorem pow_vp_dvd (p n : Nat) (hp : 2 ≤ p) (hn : n ≠ 0) :
    p ^ vp p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmod : n % p = 0
    · have hdv : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hdv with ⟨m, rfl⟩
      have hm : m ≠ 0 := fun h => by subst h; simp at hn
      have hlt : m < p * m := by
        calc m = 1 * m := (Nat.one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hm)
      rw [vp_mul_prime hp hm, Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_dvd_mul_left p (ih m hlt hm)
    · rw [vp_zero_of_not_dvd (fun h => hmod (Nat.mod_eq_zero_of_dvd h))]
      exact Nat.one_dvd n

private theorem dvd_of_vp_pos {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) (h : 1 ≤ vp p n) :
    p ∣ n := by
  have h1 := pow_vp_dvd p n hp hn
  have h2 : p ∣ p ^ vp p n := by
    have heq : vp p n = (vp p n - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    exact Nat.dvd_mul_left p _
  exact Nat.dvd_trans h2 h1

private theorem vp_lt_of_lt_pow {p r j : Nat} (hp : 2 ≤ p) (hj0 : 1 ≤ j) (hj : j < p ^ r) :
    vp p j < r := by
  by_cases h : r ≤ vp p j
  · exfalso
    have h1 := pow_vp_dvd p j hp (by omega)
    have h2 : p ^ r ∣ p ^ vp p j := Nat.pow_dvd_pow p h
    have h3 : p ^ r ∣ j := Nat.dvd_trans h2 h1
    have h4 := Nat.le_of_dvd (by omega) h3
    omega
  · omega

private theorem vp_sub_eq {p r k j : Nat} (hp : IsPrime p) (hk0 : k ≠ 0) (hdvd : p ^ r ∣ k)
    (hj0 : 1 ≤ j) (hj : j < p ^ r) :
    vp p (k - j) = vp p j := by
  have hkr : p ^ r ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
  have hvj : vp p j < r := vp_lt_of_lt_pow hp.1 hj0 hj
  let e := vp p j
  have he_dvd_j : p ^ e ∣ j := pow_vp_dvd p j hp.1 (by omega)
  have he_dvd_k : p ^ e ∣ k := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hvj)) hdvd
  have he1_dvd_k : p ^ (e + 1) ∣ k := Nat.dvd_trans (Nat.pow_dvd_pow p hvj) hdvd
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  rcases he_dvd_j with ⟨u, hu⟩
  rcases he1_dvd_k with ⟨v, hv⟩
  have hnd_u : ¬ p ∣ u := by
    intro hpu
    rcases hpu with ⟨u', rfl⟩
    have h1 : vp p j = e + 1 + vp p u' := by
      have hu' : u' ≠ 0 := by intro h0; subst h0; simp at hu; omega
      rw [hu, ← Nat.mul_assoc, ← Nat.pow_succ, vp_mul hp (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega))) hu', vp_pow hp]
    omega
  have hkj : k - j = p ^ e * (p * v - u) := by
    have hk_eq : k = p ^ e * (p * v) := by
      rw [hv, Nat.pow_succ, Nat.mul_assoc]
    rw [hk_eq, hu, ← Nat.mul_sub_left_distrib]
  have hpvu_pos : 0 < p * v - u := by
    have : p ^ e * u < p ^ e * (p * v) := by
      rw [← hu]
      have hk_eq : k = p ^ e * (p * v) := by rw [hv, Nat.pow_succ, Nat.mul_assoc]
      rw [← hk_eq]; omega
    have hlt := Nat.lt_of_mul_lt_mul_left this
    omega
  have hnd_diff : ¬ p ∣ (p * v - u) := by
    intro hpd
    have hsum : p * v - u + u = p * v := by
      have : u ≤ p * v := by
        have : p ^ e * u ≤ p ^ e * (p * v) := by
          rw [← hu]; have hk_eq : k = p ^ e * (p * v) := by rw [hv, Nat.pow_succ, Nat.mul_assoc]
          rw [← hk_eq]; omega
        exact Nat.le_of_mul_le_mul_left this hpe_pos
      omega
    have hdv_u : p ∣ u := by
      have hdv_pv : p ∣ p * v := Nat.dvd_mul_right p v
      rw [← hsum] at hdv_pv
      exact (Nat.dvd_add_right hpd).mp hdv_pv
    exact hnd_u hdv_u
  rw [hkj, vp_mul hp (Nat.ne_of_gt hpe_pos) (by omega), vp_pow hp, vp_zero_of_not_dvd hnd_diff]
  omega

/-- Falling product `∏_{j=0}^{m-1} (k - j)` = `binom k m * fact m`. -/
private def fallProd (k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => fallProd k m * (k - m)

private theorem fallProd_eq (k m : Nat) (hm : m ≤ k) :
    fallProd k m = binom k m * fact m := by
  apply Nat.eq_of_mul_eq_mul_right (fact_pos (k - m))
  rw [Nat.mul_assoc, binom_fact k m hm]
  induction m with
  | zero =>
    dsimp [fallProd]
    rw [Nat.one_mul]
  | succ m ih =>
    dsimp [fallProd]
    rw [Nat.mul_assoc]
    have hkm : k - m = (k - (m + 1)) + 1 := by omega
    have hf : (k - m) * fact (k - (m + 1)) = fact (k - m) := by
      conv => rhs; rw [hkm]; dsimp [fact]
      rw [← hkm]
    rw [hf, ih (by omega)]

private theorem fallProd_pos (k m : Nat) (hm : m ≤ k) : 0 < fallProd k m := by
  induction m with
  | zero => dsimp [fallProd]; decide
  | succ m ih =>
    dsimp [fallProd]
    exact Nat.mul_pos (ih (by omega)) (by omega)

private theorem vp_fallProd_sub (p r k m : Nat) (hp : IsPrime p) (hdvd : p ^ r ∣ k)
    (hm1 : 1 ≤ m) (hm2 : m ≤ p ^ r) (hmk : m ≤ k) :
    vp p (fallProd k m) = vp p k - vp p m + vp p (fact m) := by
  -- Induction on m ≥ 1 using fallProd k (t + 1) = fallProd k t * (k - t)
  have hstep : ∀ t, 1 ≤ t → t ≤ p ^ r → t ≤ k →
      vp p (fallProd k t) + vp p t = vp p k + vp p (fact t) := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro ht2 htk
      cases t with
      | zero =>
        dsimp [fallProd, fact]
        rw [Nat.one_mul]
      | succ t =>
        have hpos1 : 0 < fallProd k (t + 1) := fallProd_pos k (t + 1) (by omega)
        have hpos2 : 0 < k - (t + 1) := by omega
        change vp p (fallProd k (t + 1) * (k - (t + 1))) + vp p (t + 1 + 1) = vp p k + vp p (fact (t + 1 + 1))
        rw [vp_mul hp (Nat.ne_of_gt hpos1) (Nat.ne_of_gt hpos2)]
        have hsub := vp_sub_eq hp (by omega) hdvd (by omega) (by omega : t + 1 < p ^ r)
        rw [hsub]
        have hih := ih (by omega) (by omega) (by omega)
        have hft : fact (t + 1 + 1) = (t + 1 + 1) * fact (t + 1) := rfl
        rw [hft, vp_mul hp (by omega) (Nat.ne_of_gt (fact_pos (t + 1)))]
        omega
  have h := hstep m hm1 hm2 hmk
  have hv_le : vp p m ≤ vp p k := by
    have hk0 : k ≠ 0 := by omega
    have hpr : r ≤ vp p k := by
      rcases hdvd with ⟨q, rfl⟩
      have hq : q ≠ 0 := fun h0 => by subst h0; simp at hk0
      rw [vp_mul hp (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega))) hq, vp_pow hp]
      omega
    by_cases hmeq : m = p ^ r
    · subst hmeq; rw [vp_pow hp]; exact hpr
    · have := vp_lt_of_lt_pow hp.1 hm1 (by omega : m < p ^ r)
      omega
  omega

private theorem vp_binom_of_pow_dvd {p r k m : Nat} (hp : IsPrime p) (hdvd : p ^ r ∣ k)
    (hm1 : 1 ≤ m) (hm2 : m ≤ p ^ r) (hmk : m ≤ k) :
    vp p (binom k m) = vp p k - vp p m := by
  have hpos_b : 0 < binom k m := by
    have hfp := fallProd_pos k m hmk
    rw [fallProd_eq k m hmk] at hfp
    exact Nat.pos_of_mul_pos_right hfp
  have hfp := vp_fallProd_sub p r k m hp hdvd hm1 hm2 hmk
  rw [fallProd_eq k m hmk, vp_mul hp (Nat.ne_of_gt hpos_b) (Nat.ne_of_gt (fact_pos m))] at hfp
  omega

private theorem dvd_binomGcdAux (k i d : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ i → d ∣ binom k j) :
    d ∣ binomGcdAux k i := by
  induction i with
  | zero => exact Nat.dvd_zero d
  | succ i ih =>
    dsimp [binomGcdAux]
    exact Nat.dvd_gcd (ih (fun j hj1 hj2 => h j hj1 (by omega))) (h (i + 1) (by omega) (Nat.le_refl _))

private theorem binomGcdAux_dvd (k i j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ i) :
    binomGcdAux k i ∣ binom k j := by
  induction i with
  | zero => omega
  | succ i ih =>
    dsimp [binomGcdAux]
    by_cases hjeq : j = i + 1
    · subst hjeq; exact Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (ih (by omega))

private theorem binomGcd_prime_pow (p r : Nat) (hp : IsPrime p) (hr : 1 ≤ r) :
    binomGcd (p ^ r) = p := by
  have hpr_ge2 : 2 ≤ p ^ r := by
    calc 2 ≤ p := hp.1
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right (by have := hp.1; omega) hr
  have hp_dvd : p ∣ binomGcd (p ^ r) := by
    dsimp [binomGcd]
    apply dvd_binomGcdAux
    intro j hj1 hj2
    have hjlt : j < p ^ r := by omega
    have hvb := vp_binom_of_pow_dvd hp (Nat.dvd_refl (p ^ r)) hj1 (Nat.le_of_lt hjlt) (Nat.le_of_lt hjlt)
    rw [vp_pow hp] at hvb
    have hvj : vp p j < r := vp_lt_of_lt_pow hp.1 hj1 hjlt
    have hpos_b : 0 < binom (p ^ r) j := by
      have hfp := fallProd_pos (p ^ r) j (Nat.le_of_lt hjlt)
      rw [fallProd_eq (p ^ r) j (Nat.le_of_lt hjlt)] at hfp
      exact Nat.pos_of_mul_pos_right hfp
    exact dvd_of_vp_pos hp.1 (Nat.ne_of_gt hpos_b) (by omega)
  have hdvd_p : binomGcd (p ^ r) ∣ p := by
    -- binomGcd (p^r) divides binom (p^r) 1 = p^r and binom (p^r) (p^(r-1)) which has v_p = 1
    have h1 : binomGcd (p ^ r) ∣ p ^ r := by
      have h := binomGcdAux_dvd (p ^ r) (p ^ r - 1) 1 (by omega) (by omega)
      rw [binom_one] at h; exact h
    let m := p ^ (r - 1)
    have hm_pos : 1 ≤ m := Nat.pow_pos (by have := hp.1; omega)
    have hm_lt : m < p ^ r := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv => rhs; rw [hr1, Nat.pow_succ]
      calc m = m * 1 := (Nat.mul_one m).symm
        _ < m * p := Nat.mul_lt_mul_of_pos_left (by have := hp.1; omega) hm_pos
    have h2 : binomGcd (p ^ r) ∣ binom (p ^ r) m :=
      binomGcdAux_dvd (p ^ r) (p ^ r - 1) m hm_pos (by omega)
    have hvb := vp_binom_of_pow_dvd hp (Nat.dvd_refl (p ^ r)) hm_pos (Nat.le_of_lt hm_lt) (Nat.le_of_lt hm_lt)
    rw [vp_pow hp, vp_pow hp] at hvb
    have hvb1 : vp p (binom (p ^ r) m) = 1 := by omega
    -- Any divisor d of p^r with vp p d ≤ 1 divides p!
    have hg_pos : 0 < binomGcd (p ^ r) := by
      by_cases h0 : binomGcd (p ^ r) = 0
      · rw [h0] at h1; rcases h1 with ⟨c, hc⟩; rw [Nat.zero_mul] at hc
        have : 0 < p ^ r := Nat.pow_pos (by have := hp.1; omega)
        omega
      · omega
    have hnd_p2 : ¬ p ^ 2 ∣ binomGcd (p ^ r) := by
      intro hp2
      have hp2b : p ^ 2 ∣ binom (p ^ r) m := Nat.dvd_trans hp2 h2
      rcases hp2b with ⟨q, hq⟩
      have hpos_b : 0 < binom (p ^ r) m := by
        have hfp := fallProd_pos (p ^ r) m (Nat.le_of_lt hm_lt)
        rw [fallProd_eq (p ^ r) m (Nat.le_of_lt hm_lt)] at hfp
        exact Nat.pos_of_mul_pos_right hfp
      have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
      rw [hq, vp_mul hp (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega))) hq0, vp_pow hp] at hvb1
      omega
    -- Every divisor of p^r is a power of p; if ¬ p^2 ∣ d then d = 1 or d = p.
    have hdvd_pow : ∀ e d : Nat, d ∣ p ^ e → ¬ p ^ 2 ∣ d → d ∣ p := by
      intro e
      induction e with
      | zero =>
        intro d hd _
        have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
        subst hd1; exact Nat.one_dvd p
      | succ e ihe =>
        intro d hd hnp2
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨d', rfl⟩
          have hd' : d' ∣ p ^ e := by
            rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p] at hd
            exact Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) hd
          have hnd' : ¬ p ∣ d' := by
            intro h
            rcases h with ⟨u, rfl⟩
            exact hnp2 ⟨u, by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]⟩
          have hd'1 : d' = 1 := by
            -- d' ∣ p^e and ¬ p ∣ d' → d' = 1
            have : ∀ t x, x ∣ p ^ t → ¬ p ∣ x → x = 1 := by
              intro t
              induction t with
              | zero => intro x hx _; exact Nat.eq_one_of_dvd_one hx
              | succ t iht =>
                intro x hx hnpx
                have hcop : Nat.Coprime x p := by
                  rcases hp.2 (Nat.gcd x p) (Nat.gcd_dvd_right x p) with h1' | hp'
                  · exact h1'
                  · exfalso; exact hnpx (hp' ▸ Nat.gcd_dvd_left x p)
                rw [Nat.pow_succ] at hx
                exact iht x (hcop.dvd_of_dvd_mul_right hx) hnpx
            exact this e d' hd' hnd'
          subst hd'1; rw [Nat.mul_one]; exact Nat.dvd_refl p
        · have hcop : Nat.Coprime d p := by
            rcases hp.2 (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1' | hp'
            · exact h1'
            · exfalso; exact hpd (hp' ▸ Nat.gcd_dvd_left d p)
          rw [Nat.pow_succ] at hd
          exact ihe d (hcop.dvd_of_dvd_mul_right hd) hnp2
    exact hdvd_pow r (binomGcd (p ^ r)) h1 hnd_p2
  exact Nat.dvd_antisymm hdvd_p hp_dvd

private theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    -- Find smallest divisor ≥ 2
    have hstep : ∀ m, 2 ≤ m → m ≤ n → (∃ d, 2 ≤ d ∧ d ≤ m ∧ d ∣ n) → ∃ p, IsPrime p ∧ p ∣ n := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro hm2 hmn ⟨d, hd2, hdm, hdn⟩
        by_cases hdp : IsPrime d
        · exact ⟨d, hdp, hdn⟩
        · -- d has a proper divisor 2 ≤ e < d
          have hdiv : ∃ e, 2 ≤ e ∧ e < d ∧ e ∣ d := by
            -- Search from 2 to d - 1 constructively
            have hfind : ∀ k, (∀ e, 2 ≤ e → e < k → ¬ e ∣ d) → k ≤ d →
                (∃ e, 2 ≤ e ∧ e < d ∧ e ∣ d) ∨ (∀ e, 2 ≤ e → e < d → ¬ e ∣ d) := by
              intro k
              have hrev : ∀ t, t ≤ d → (∀ e, 2 ≤ e → e < d - t → ¬ e ∣ d) →
                  (∃ e, 2 ≤ e ∧ e < d ∧ e ∣ d) ∨ (∀ e, 2 ≤ e → e < d → ¬ e ∣ d) := by
                intro t
                induction t with
                | zero => intro _ h; right; simpa using h
                | succ t iht =>
                  intro ht h
                  by_cases h2 : 2 ≤ d - (t + 1)
                  · by_cases hdv : (d - (t + 1)) ∣ d
                    · left; exact ⟨d - (t + 1), h2, by omega, hdv⟩
                    · exact iht (by omega) (fun e he1 he2 => by
                        by_cases heq : e = d - (t + 1)
                        · subst heq; exact hdv
                        · exact h e he1 (by omega))
                  · exact iht (by omega) (fun e he1 he2 => h e he1 (by omega))
              intro h0 _
              exact hrev d (Nat.le_refl d) (fun e he1 he2 => by omega)
            rcases hfind 2 (fun e he1 he2 => by omega) hd2 with hex | hall
            · exact hex
            · exfalso
              apply hdp
              refine ⟨hd2, fun e hed => ?_⟩
              have he_le : e ≤ d := Nat.le_of_dvd (by omega) hed
              by_cases he1 : e = 1
              · exact Or.inl he1
              · by_cases hed' : e = d
                · exact Or.inr hed'
                · have he0 : e ≠ 0 := by intro h0; subst h0; rcases hed with ⟨c, hc⟩; simp at hc; omega
                  exact absurd hed (hall e (by omega) (by omega))
          rcases hdiv with ⟨e, he2, hed, hedd⟩
          exact ihm e (by omega) he2 (by omega) ⟨e, he2, Nat.le_refl e, Nat.dvd_trans hedd hdn⟩
    exact hstep n hn (Nat.le_refl n) ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩

private theorem binomGcd_two_primes (k p q : Nat) (hk : 2 ≤ k)
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) (hpk : p ∣ k) (hqk : q ∣ k) :
    binomGcd k = 1 := by
  have hg_dvd_k : binomGcd k ∣ k := by
    have h := binomGcdAux_dvd k (k - 1) 1 (by omega) (by omega)
    rw [binom_one] at h; exact h
  have hg_pos : 1 ≤ binomGcd k := by
    by_cases h0 : binomGcd k = 0
    · rw [h0] at hg_dvd_k; rcases hg_dvd_k with ⟨c, hc⟩; simp at hc; omega
    · omega
  by_cases hg1 : binomGcd k = 1
  · exact hg1
  · exfalso
    obtain ⟨r, hr_prime, hr_dvd_g⟩ := exists_prime_dvd (binomGcd k) (by omega)
    have hr_dvd_k : r ∣ k := Nat.dvd_trans hr_dvd_g hg_dvd_k
    -- Write v = vp r k ≥ 1; show r^v < k (since k has another prime divisor ≠ r)
    let v := vp r k
    have hv_pos : 1 ≤ v := by
      rcases hr_dvd_k with ⟨m, rfl⟩
      have hm : m ≠ 0 := fun h0 => by subst h0; simp at hk
      have : vp r (r * m) = 1 + vp r m := vp_mul_prime hr_prime.1 hm
      omega
    have hrv_dvd_k : r ^ v ∣ k := pow_vp_dvd r k hr_prime.1 (by omega)
    have hrv_lt_k : r ^ v < k := by
      have hle : r ^ v ≤ k := Nat.le_of_dvd (by omega) hrv_dvd_k
      by_cases heq : r ^ v = k
      · exfalso
        -- Pick whichever of p, q is ≠ r
        have hother : ∃ s, IsPrime s ∧ s ≠ r ∧ s ∣ k := by
          by_cases hpr : p = r
          · exact ⟨q, hq, fun h => hpq (hpr.trans h.symm), hqk⟩
          · exact ⟨p, hp, hpr, hpk⟩
        rcases hother with ⟨s, hs, hsr, hsk⟩
        rw [← heq] at hsk
        -- Prime s divides r^v → s = r, contradiction
        have hsr_eq : ∀ t, s ∣ r ^ t → s = r := by
          intro t
          induction t with
          | zero => intro h; have := Nat.eq_one_of_dvd_one h; have := hs.1; omega
          | succ t iht =>
            intro h
            rw [Nat.pow_succ] at h
            rcases prime_dvd_mul hs h with h1 | h2
            · exact iht h1
            · rcases hr_prime.2 s h2 with h1' | h2'
              · have := hs.1; omega
              · exact h2'
        exact hsr (hsr_eq v hsk)
      · omega
    have hrv_pos : 1 ≤ r ^ v := Nat.pow_pos (by have := hr_prime.1; omega)
    have hvb := vp_binom_of_pow_dvd hr_prime hrv_dvd_k hrv_pos (Nat.le_refl _) (Nat.le_of_lt hrv_lt_k)
    rw [vp_pow hr_prime] at hvb
    have hvb0 : vp r (binom k (r ^ v)) = 0 := by omega
    have hnd_b : ¬ r ∣ binom k (r ^ v) := by
      intro hd
      rcases hd with ⟨u, hu⟩
      have hpos_b : 0 < binom k (r ^ v) := by
        have hfp := fallProd_pos k (r ^ v) (Nat.le_of_lt hrv_lt_k)
        rw [fallProd_eq k (r ^ v) (Nat.le_of_lt hrv_lt_k)] at hfp
        exact Nat.pos_of_mul_pos_right hfp
      have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu; omega
      rw [hu, vp_mul_prime hr_prime.1 hu0] at hvb0
      omega
    have hgd := binomGcdAux_dvd k (k - 1) (r ^ v) hrv_pos (by omega)
    exact hnd_b (Nat.dvd_trans hr_dvd_g hgd)

/-- Constructive extended Euclidean algorithm on `Nat`: returns `(x, y)` with `a*x + b*y = gcd a b`. -/
private def natBezout (a b : Nat) : Int × Int :=
  if h : b = 0 then
    (1, 0)
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (x', y') := natBezout b (a % b)
    (y', x' - ((a / b : Nat) : Int) * y')
termination_by b

private theorem natBezout_spec (a b : Nat) :
    (a : Int) * (natBezout a b).1 + (b : Int) * (natBezout a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold natBezout
    by_cases hb : b = 0
    · subst hb
      rw [dif_pos rfl, Nat.gcd_zero_right]
      simp
    · rw [dif_neg hb]
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hih := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← hih]
      have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        have h' : (a : Int) = ((b * (a / b) + a % b : Nat) : Int) := by rw [h]
        rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at h'
        exact h'
      generalize natBezout b (a % b) = pr at hih ⊢
      rcases pr with ⟨x', y'⟩
      dsimp only
      have h1 : (a : Int) * y' + (b : Int) * (x' - ((a / b : Nat) : Int) * y') =
          ((a : Int) - ((a / b : Nat) : Int) * (b : Int)) * y' + (b : Int) * x' := by
        rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc (b : Int), Int.mul_comm (b : Int) ((a / b : Nat) : Int), Int.mul_assoc]
        omega
      have h2 : (a : Int) - ((a / b : Nat) : Int) * (b : Int) = ((a % b : Nat) : Int) := by omega
      rw [h1, h2]
      omega

private theorem binomGcdAux_bezout (k i : Nat) :
    ∃ c : Nat → Int,
      intSum i (fun j => (binom k (j + 1) : Int) * c j) = (binomGcdAux k i : Int) := by
  induction i with
  | zero => exact ⟨fun _ => 0, rfl⟩
  | succ i ih =>
    rcases ih with ⟨c, hc⟩
    let p := natBezout (binomGcdAux k i) (binom k (i + 1))
    refine ⟨fun j => if j < i then p.1 * c j else p.2, ?_⟩
    dsimp [intSum, binomGcdAux]
    rw [if_neg (Nat.lt_irrefl i)]
    have h1 : intSum i (fun j => (binom k (j + 1) : Int) * (if j < i then p.1 * c j else p.2)) =
        p.1 * intSum i (fun j => (binom k (j + 1) : Int) * c j) := by
      rw [← intSum_mul_left]
      apply intSum_congr; intro j hj
      rw [if_pos hj]
      rw [← Int.mul_assoc, Int.mul_comm (binom k (j + 1) : Int) p.1, Int.mul_assoc]
    rw [h1, hc]
    have hspec := natBezout_spec (binomGcdAux k i) (binom k (i + 1))
    rw [Int.mul_comm p.1 (binomGcdAux k i : Int)]
    exact hspec

/-! ## Section 4: Part 2 — Complete Integral `E_2` for `n` Odd -/

private theorem listSum_ge_length {w : List Nat} (h : AllPos w) : w.length ≤ listSum w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    dsimp [listSum, AllPos] at h ⊢
    have := ih h.2
    omega

private theorem isComp_0_0 {w : List Nat} (h : IsComp 0 0 w) : w = [] := by
  cases w with
  | nil => rfl
  | cons _ _ => simp [IsComp] at h

private theorem isComp_1_k {k : Nat} {w : List Nat} (h : IsComp 1 k w) : w = [k] := by
  cases w with
  | nil => simp [IsComp] at h
  | cons a as =>
    cases as with
    | nil =>
      dsimp [IsComp, listSum] at h
      have ha : a = k := by omega
      subst ha; rfl
    | cons _ _ => simp [IsComp] at h

private theorem barDiff_nil (f : BarChain) : barDiff f [] = 0 := rfl

private theorem barDiff_singleton (f : BarChain) (k : Nat) :
    barDiff f [k] = - intSum (k - 1) (fun j => (binom k (j + 1) : Int) * f [j + 1, k - (j + 1)]) := by
  dsimp [barDiff, intSum, getNat, splitAt]
  have hs : altSign 1 = -1 := rfl
  rw [hs]; omega

private theorem bar_H0_0 :
    HomologyIsoZMod barAdd (BarIsCycle 0 0) (BarIsBoundary 0 0) 0 := by
  dsimp [HomologyIsoZMod]
  refine ⟨fun f => f [], fun _ _ => rfl, ?_, ?_⟩
  · intro f hf
    constructor
    · rintro ⟨g, hg, hdg⟩
      have h0 := hdg []
      rw [barDiff_nil] at h0
      exact ⟨0, by dsimp only; omega⟩
    · rintro ⟨q, hq⟩
      dsimp only at hq
      refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
      by_cases hw : IsComp 0 0 w
      · have hw' := isComp_0_0 hw; subst hw'
        rw [show barDiff (fun _ => 0) [] = 0 from barDiff_nil _]; omega
      · rw [hf.1 w hw]
        dsimp [barDiff]
        apply intSum_zero; intro r _
        rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
  · intro z
    refine ⟨fun w => if w = [] then z else 0, ⟨?_, ?_⟩, rfl⟩
    · intro w hw
      by_cases h : w = []
      · subst h; exact absurd ⟨rfl, rfl, trivial⟩ hw
      · dsimp only; rw [if_neg h]
    · intro w
      dsimp [barDiff]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      rw [if_neg hne]; simp

private theorem bar_H0_pos (k : Nat) (hk : 1 ≤ k) :
    HomologyIsoZMod barAdd (BarIsCycle 0 k) (BarIsBoundary 0 k) 1 := by
  dsimp [HomologyIsoZMod]
  intro f hf
  refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
  have hnc : ¬ IsComp 0 k w := by
    intro hc
    cases w with
    | nil => dsimp [IsComp, listSum] at hc; omega
    | cons _ _ => simp [IsComp] at hc
  rw [hf.1 w hnc]
  dsimp [barDiff]
  apply intSum_zero; intro r _
  rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]

private theorem bar_Hp_above_diag (p k : Nat) (hkp : k < p) :
    HomologyIsoZMod barAdd (BarIsCycle p k) (BarIsBoundary p k) 1 := by
  dsimp [HomologyIsoZMod]
  intro f hf
  refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
  have hnc : ¬ IsComp p k w := by
    intro hc
    have hlen := hc.1
    have hsum := hc.2.1
    have := listSum_ge_length hc.2.2
    omega
  rw [hf.1 w hnc]
  dsimp [barDiff]
  apply intSum_zero; intro r _
  rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]

private theorem bar_H1_1 :
    HomologyIsoZMod barAdd (BarIsCycle 1 1) (BarIsBoundary 1 1) 0 := by
  dsimp [HomologyIsoZMod]
  refine ⟨fun f => f [1], fun _ _ => rfl, ?_, ?_⟩
  · intro f hf
    constructor
    · rintro ⟨g, _, hdg⟩
      have h0 := hdg [1]
      rw [barDiff_singleton] at h0
      dsimp [intSum] at h0
      exact ⟨0, by dsimp only; omega⟩
    · rintro ⟨q, hq⟩
      dsimp only at hq
      refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
      by_cases hw : IsComp 1 1 w
      · have hw' := isComp_1_k hw; subst hw'
        rw [show barDiff (fun _ => 0) [1] = 0 from by dsimp [barDiff, intSum]; rfl]; omega
      · rw [hf.1 w hw]
        dsimp [barDiff]
        apply intSum_zero; intro r _
        rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
  · intro z
    refine ⟨fun w => if w = [1] then z else 0, ⟨?_, ?_⟩, rfl⟩
    · intro w hw
      by_cases h : w = [1]
      · subst h; exact absurd ⟨rfl, rfl, ⟨Nat.le_refl 1, trivial⟩⟩ hw
      · dsimp only; rw [if_neg h]
    · intro w
      dsimp [barDiff]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [1] := by
        intro h0; rw [h0] at hlen; dsimp [List.length] at hlen; omega
      rw [if_neg hne]; simp

private theorem bar_H1_ge2_iff (k : Nat) (hk : 2 ≤ k) (f : BarChain) (hf : BarIsCycle 1 k f) :
    BarIsBoundary 1 k f ↔ ∃ q : Int, f [k] = (binomGcd k : Int) * q := by
  constructor
  · rintro ⟨g, _, hdg⟩
    have h1 := hdg [k]
    rw [barDiff_singleton] at h1
    -- Every term in intSum (k-1) is divisible by binomGcd k
    have hdvd : ∀ m, m ≤ k - 1 →
        ∃ q : Int, intSum m (fun j => (binom k (j + 1) : Int) * g [j + 1, k - (j + 1)]) =
          (binomGcd k : Int) * q := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0, by simp [intSum]⟩
      | succ m ihm =>
        intro hm
        rcases ihm (by omega) with ⟨q1, hq1⟩
        have hd : binomGcd k ∣ binom k (m + 1) :=
          binomGcdAux_dvd k (k - 1) (m + 1) (by omega) hm
        rcases hd with ⟨c, hc⟩
        refine ⟨q1 + (c : Int) * g [m + 1, k - (m + 1)], ?_⟩
        dsimp [intSum]
        rw [hq1, hc]
        push_cast
        rw [Int.mul_add, Int.mul_assoc]
    rcases hdvd (k - 1) (Nat.le_refl _) with ⟨q, hq⟩
    exact ⟨-q, by rw [← h1, hq, Int.mul_neg]⟩
  · rintro ⟨q, hq⟩
    obtain ⟨c, hc⟩ := binomGcdAux_bezout k (k - 1)
    -- Define g [u, v] = - q * c (u - 1) when u + v = k and 1 ≤ u ≤ k - 1
    let g : BarChain := fun w =>
      match w with
      | [u, v] => if 1 ≤ u ∧ 1 ≤ v ∧ u + v = k then - (q * c (u - 1)) else 0
      | _ => 0
    refine ⟨g, ?_, ?_⟩
    · intro w hw
      cases w with
      | nil => rfl
      | cons u rest =>
        cases rest with
        | nil => rfl
        | cons v rest2 =>
          cases rest2 with
          | nil =>
            dsimp [g]
            rw [if_neg]
            intro h
            exact hw ⟨rfl, by dsimp [listSum]; omega, ⟨h.1, h.2.1, trivial⟩⟩
          | cons _ _ => rfl
    · intro w
      by_cases hw : IsComp 1 k w
      · have hw' := isComp_1_k hw; subst hw'
        rw [barDiff_singleton]
        have hsum : intSum (k - 1) (fun j => (binom k (j + 1) : Int) * g [j + 1, k - (j + 1)]) =
            - (q * intSum (k - 1) (fun j => (binom k (j + 1) : Int) * c j)) := by
          rw [← intSum_mul_left, ← intSum_neg]
          apply intSum_congr; intro j hj
          dsimp [g]
          rw [if_pos (by omega)]
          simp only [Int.mul_neg]
          congr 1
          rw [← Int.mul_assoc, Int.mul_comm (binom k (j + 1) : Int) q, Int.mul_assoc]
        rw [hsum, hc]
        dsimp [binomGcd] at hq
        rw [hq, Int.neg_neg, Int.mul_comm]
      · rw [hf.1 w hw]
        -- Show barDiff g w = 0 whenever ¬ IsComp 1 k w
        dsimp [barDiff]
        apply intSum_zero; intro r hr
        rw [intSum_zero _ _ (fun j hj => ?_), Int.mul_zero]
        have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
        cases hs : splitAt r (j + 1) (getNat r w - (j + 1)) w with
        | nil => simp [g]
        | cons u rest =>
          cases rest with
          | nil => simp [g]
          | cons v rest2 =>
            cases rest2 with
            | nil =>
              dsimp [g]
              by_cases hcnd : 1 ≤ u ∧ 1 ≤ v ∧ u + v = k
              · exfalso
                rw [hs] at hlen; simp at hlen
                have hw1 : w.length = 1 := by omega
                cases w with
                | nil => simp at hw1
                | cons a as =>
                  cases as with
                  | nil =>
                    have hr0 : r = 0 := by simp at hr; omega
                    subst hr0
                    dsimp [splitAt, getNat] at hs
                    injection hs with hu hrest
                    injection hrest with hv _
                    have ha : a = k := by omega
                    subst ha
                    exact hw ⟨rfl, by dsimp [listSum], ⟨by omega, trivial⟩⟩
                  | cons _ _ => simp at hw1
              · rw [if_neg hcnd]; simp
            | cons _ _ => simp [g]

private theorem bar_H1_ge2 (k : Nat) (hk : 2 ≤ k) :
    HomologyIsoZMod barAdd (BarIsCycle 1 k) (BarIsBoundary 1 k) (binomGcd k) := by
  dsimp [HomologyIsoZMod]
  by_cases hg1 : binomGcd k = 1
  · rw [if_pos hg1]
    intro f hf
    exact (bar_H1_ge2_iff k hk f hf).mpr ⟨f [k], by rw [hg1]; omega⟩
  · rw [if_neg hg1]
    refine ⟨fun f => f [k], fun _ _ => rfl, bar_H1_ge2_iff k hk, ?_⟩
    intro z
    refine ⟨fun w => if w = [k] then z else 0, ⟨?_, ?_⟩, by simp⟩
    · intro w hw
      by_cases h : w = [k]
      · subst h; exact absurd ⟨rfl, by dsimp [listSum], ⟨by omega, trivial⟩⟩ hw
      · dsimp only; rw [if_neg h]
    · intro w
      dsimp [barDiff]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [k] := by
        intro h0; rw [h0] at hlen; dsimp [List.length] at hlen; omega
      rw [if_neg hne]; simp

/-! ## Section 5: Part 3 — `evenBarDiff² = 0` and Complete Integral `E_2` for `n` Even -/

private theorem splitAt_append (r u v : Nat) (w t : List Nat) (hr : r < w.length) :
    splitAt r u v (w ++ t) = splitAt r u v w ++ t := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero => rfl
    | succ r =>
      dsimp [splitAt]
      simp only [List.length_cons] at hr
      rw [ih r (by omega)]

private theorem getNat_append_left (r : Nat) (w t : List Nat) (hr : r < w.length) :
    getNat r (w ++ t) = getNat r w := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero => rfl
    | succ r =>
      dsimp [getNat]
      simp only [List.length_cons] at hr
      exact ih r (by omega)

private theorem getNat_append_last (w : List Nat) (a : Nat) :
    getNat w.length (w ++ [a]) = a := by
  induction w with
  | nil => rfl
  | cons _ as ih => exact ih

private theorem barDiff_append_one (f : BarChain) (w : List Nat) :
    barDiff f (w ++ [1]) = barDiff (fun u => f (u ++ [1])) w := by
  dsimp [barDiff]
  have hlen : (w ++ [1]).length = w.length + 1 := by simp
  rw [hlen]
  dsimp [intSum]
  rw [getNat_append_last]
  have h0 : intSum (1 - 1) (fun j => (binom 1 (j + 1) : Int) *
      f (splitAt w.length (j + 1) (1 - (j + 1)) (w ++ [1]))) = 0 := rfl
  rw [h0, Int.mul_zero, Int.add_zero]
  apply intSum_congr; intro r hr
  rw [getNat_append_left r w [1] hr]
  congr 1
  apply intSum_congr; intro j _
  rw [splitAt_append r (j + 1) (getNat r w - (j + 1)) w [1] hr]

private theorem evenBarDiff_evenBarDiff (c : EvenBarChain) (w : List Nat) :
    (evenBarDiff (evenBarDiff c)).1 w = 0 ∧ (evenBarDiff (evenBarDiff c)).2 w = 0 := by
  constructor
  · exact barDiff_barDiff c.1 w
  · dsimp [evenBarDiff]
    have hsplit : barDiff (fun u => barDiff c.2 u + altSign (u.length + 1) * c.1 (u ++ [1])) w =
        barDiff (barDiff c.2) w +
        barDiff (fun u => altSign (u.length + 1) * c.1 (u ++ [1])) w := by
      dsimp [barDiff]
      rw [← intSum_add]
      apply intSum_congr; intro r _
      rw [← Int.mul_add, ← intSum_add]
      congr 1
      apply intSum_congr; intro j _
      rw [Int.mul_add]
    rw [hsplit, barDiff_barDiff, Int.zero_add, barDiff_append_one]
    have hneg : barDiff (fun u => altSign (u.length + 1) * c.1 (u ++ [1])) w =
        - (altSign (w.length + 1) * barDiff (fun u => c.1 (u ++ [1])) w) := by
      dsimp only [barDiff]
      rw [← intSum_mul_left, ← intSum_neg]
      apply intSum_congr; intro r hr
      have h1 : altSign (r + 1) * intSum (getNat r w - 1) (fun j =>
          (binom (getNat r w) (j + 1) : Int) *
            (altSign ((splitAt r (j + 1) (getNat r w - (j + 1)) w).length + 1) *
              c.1 (splitAt r (j + 1) (getNat r w - (j + 1)) w ++ [1]))) =
          intSum (getNat r w - 1) (fun j =>
            - (altSign (w.length + 1) * (altSign (r + 1) * ((binom (getNat r w) (j + 1) : Int) *
              c.1 (splitAt r (j + 1) (getNat r w - (j + 1)) w ++ [1]))))) := by
        rw [← intSum_mul_left]
        apply intSum_congr; intro j _
        rw [splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr, altSign_succ (w.length + 1)]
        simp only [Int.neg_mul, Int.mul_neg]
        congr 1
        rw [Int.mul_left_comm (binom (getNat r w) (j + 1) : Int) (altSign (w.length + 1)),
            Int.mul_left_comm (altSign (r + 1)) (altSign (w.length + 1))]
      rw [h1, intSum_neg, intSum_mul_left, intSum_mul_left]
    rw [hneg]
    omega

private theorem even_H0_0 :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 0 0) (EvenBarIsBoundary 0 0) 0 := by
  dsimp [HomologyIsoZMod]
  refine ⟨fun c => c.1 [], fun _ _ => rfl, ?_, ?_⟩
  · intro c hc
    constructor
    · rintro ⟨g, _, hdg1, _⟩
      have h0 := hdg1 []
      dsimp [evenBarDiff] at h0
      rw [barDiff_nil] at h0
      exact ⟨0, by dsimp only; omega⟩
    · rintro ⟨q, hq⟩
      dsimp only at hq
      refine ⟨(fun _ => 0, fun _ => 0), ⟨fun _ _ => rfl, by dsimp; intro _; rfl⟩, ?_, ?_⟩
      · intro w
        by_cases hw : IsComp 0 0 w
        · have hw' := isComp_0_0 hw; subst hw'
          dsimp only [evenBarDiff]
          rw [show barDiff (fun _ => 0) [] = 0 from barDiff_nil _]; omega
        · rw [hc.1.1 w hw]; dsimp [evenBarDiff, barDiff]
          apply intSum_zero; intro r _; rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
      · intro w
        have hc2 : c.2 w = 0 := by have := hc.1.2; dsimp at this; exact this w
        rw [hc2]; dsimp [evenBarDiff, barDiff]
        rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]; simp
  · intro z
    refine ⟨(fun w => if w = [] then z else 0, fun _ => 0), ⟨⟨?_, by dsimp; intro _; rfl⟩, ?_, ?_⟩, rfl⟩
    · intro w hw
      by_cases h : w = []
      · subst h; exact absurd ⟨rfl, rfl, trivial⟩ hw
      · dsimp only; rw [if_neg h]
    · intro w
      dsimp [evenBarDiff, barDiff]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      rw [if_neg hne]; simp
    · intro w
      dsimp [evenBarDiff, barDiff]
      rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]
      have hne : w ++ [1] ≠ [] := by intro h0; cases w <;> simp at h0
      rw [if_neg hne]; simp

private theorem even_H0_pos (k : Nat) (hk : 1 ≤ k) :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 0 k) (EvenBarIsBoundary 0 k) 1 := by
  dsimp [HomologyIsoZMod]
  intro c hc
  by_cases hk1 : k = 1
  · subst hk1
    -- For k = 1: c.1 = 0, c.2 is supported at [] with value c.2 []; hit by g.1 [1] = - c.2 []!
    let g : EvenBarChain := (fun w => if w = [1] then - c.2 [] else 0, fun _ => 0)
    refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      by_cases h : w = [1]
      · subst h; exact absurd ⟨rfl, rfl, ⟨Nat.le_refl 1, trivial⟩⟩ hw
      · dsimp [g]; rw [if_neg h]
    · dsimp; intro _ _; rfl
    · intro w
      have hnc : ¬ IsComp 0 1 w := by
        intro h; cases w with | nil => dsimp [IsComp, listSum] at h; omega | cons _ _ => simp [IsComp] at h
      rw [hc.1.1 w hnc]
      dsimp [evenBarDiff, barDiff, g]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [1] := by
        intro h0; rw [h0] at hlen; dsimp [List.length] at hlen; omega
      rw [if_neg hne]; simp
    · intro w
      dsimp [evenBarDiff, g]
      have hbar0 : barDiff (fun _ => 0) w = 0 := by
        dsimp [barDiff]; apply intSum_zero; intro r _
        rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
      rw [hbar0, Int.zero_add]
      by_cases hw : w = []
      · subst hw; dsimp [altSign]; omega
      · have hne : w ++ [1] ≠ [1] := by
          cases w with | nil => exact absurd rfl hw | cons a as => simp
        rw [if_neg hne, Int.mul_zero]
        have hc2 := hc.1.2; dsimp at hc2
        exact (hc2 w (fun h => hw (isComp_0_0 h))).symm
  · -- For k ≥ 2: both c.1 and c.2 are 0!
    refine ⟨(fun _ => 0, fun _ => 0), ⟨fun _ _ => rfl, by dsimp; rw [if_neg (by omega)]; intro _ _; rfl⟩, ?_, ?_⟩
    · intro w
      have hnc : ¬ IsComp 0 k w := by
        intro h; cases w with | nil => dsimp [IsComp, listSum] at h; omega | cons _ _ => simp [IsComp] at h
      rw [hc.1.1 w hnc]
      dsimp [evenBarDiff, barDiff]; apply intSum_zero; intro r _
      rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
    · intro w
      have hc2 := hc.1.2; rw [if_neg (by omega)] at hc2
      have hnc : ¬ IsComp 0 (k - 1) w := by
        intro h; cases w with | nil => dsimp [IsComp, listSum] at h; omega | cons _ _ => simp [IsComp] at h
      rw [hc2 w hnc]
      dsimp [evenBarDiff, barDiff]; rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]; simp

private theorem even_H1_1 :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 1) (EvenBarIsBoundary 1 1) 1 := by
  dsimp [HomologyIsoZMod]
  intro c hc
  -- Since (evenBarDiff c).2 [] = - c.1 [1] = 0, we have c.1 [1] = 0, hence c = 0!
  have h1 := hc.2.2 []
  dsimp [evenBarDiff] at h1
  rw [barDiff_nil] at h1
  have hs : altSign 1 = -1 := rfl
  rw [hs] at h1
  have hc1_1 : c.1 [1] = 0 := by omega
  refine ⟨(fun _ => 0, fun _ => 0), ⟨fun _ _ => rfl, by dsimp; intro _ _; rfl⟩, ?_, ?_⟩
  · intro w
    by_cases hw : IsComp 1 1 w
    · have hw' := isComp_1_k hw; subst hw'
      dsimp only [evenBarDiff]
      rw [hc1_1, show barDiff (fun _ => 0) [1] = 0 from by dsimp [barDiff, intSum]; rfl]
    · rw [hc.1.1 w hw]; dsimp [evenBarDiff, barDiff]
      apply intSum_zero; intro r _; rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
  · intro w
    have hc2 := hc.1.2; dsimp at hc2
    have hnc : ¬ IsComp 1 0 w := by
      intro h; have := h.1; have := h.2.1; have := listSum_ge_length h.2.2; omega
    rw [hc2 w hnc]
    dsimp [evenBarDiff, barDiff]; rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]; simp

private theorem even_H1_2 :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 2) (EvenBarIsBoundary 1 2) 0 := by
  dsimp [HomologyIsoZMod]
  -- In B_1(k=2): basis [2]⊗1, [1]⊗x; d_2([1,1]⊗1) = -2([2]⊗1) + ([1]⊗x), so φ(c) = c.1 [2] + 2 * c.2 [1]!
  refine ⟨fun c => c.1 [2] + 2 * c.2 [1], fun a b => by dsimp [evenBarAdd, barAdd]; omega, ?_, ?_⟩
  · intro c hc
    constructor
    · rintro ⟨g, hg, hdg1, hdg2⟩
      have h1 := hdg1 [2]
      have h2 := hdg2 [1]
      dsimp [evenBarDiff] at h1 h2
      rw [barDiff_singleton] at h1 h2
      dsimp [intSum, binom] at h1 h2
      have hs2 : altSign 2 = 1 := rfl
      rw [hs2] at h2
      exact ⟨0, by dsimp only; omega⟩
    · rintro ⟨q, hq⟩
      dsimp only at hq
      -- Set g = (fun w => if w = [1, 1] then c.2 [1] else 0, 0)
      let g : EvenBarChain := (fun w => if w = [1, 1] then c.2 [1] else 0, fun _ => 0)
      refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro w hw
        by_cases h : w = [1, 1]
        · subst h; exact absurd ⟨rfl, rfl, ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩⟩ hw
        · dsimp [g]; rw [if_neg h]
      · dsimp; intro _ _; rfl
      · intro w
        by_cases hw : IsComp 1 2 w
        · have hw' := isComp_1_k hw; subst hw'
          dsimp only [evenBarDiff]
          rw [show barDiff g.1 [2] = - intSum (2 - 1) (fun j => (binom 2 (j + 1) : Int) * g.1 [j + 1, 2 - (j + 1)]) from barDiff_singleton g.1 2]
          dsimp [g, intSum, binom]; omega
        · rw [hc.1.1 w hw]
          dsimp [evenBarDiff, barDiff, g]
          apply intSum_zero; intro r hr
          rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
          by_cases hsp : splitAt r (j + 1) (getNat r w - (j + 1)) w = [1, 1]
          · exfalso
            have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
            rw [hsp] at hlen; simp at hlen
            cases w with
            | nil => simp at hlen
            | cons a as =>
              cases as with
              | nil =>
                have hr0 : r = 0 := by simp at hr; omega
                subst hr0; dsimp [splitAt, getNat] at hsp
                injection hsp with h1' hrest; injection hrest with h2' _
                have ha : a = 2 := by omega
                subst ha; exact hw ⟨rfl, rfl, ⟨by omega, trivial⟩⟩
              | cons _ _ => simp at hlen
          · rw [if_neg hsp]; simp
      · intro w
        dsimp [evenBarDiff, g]
        have hbar0 : barDiff (fun _ => 0) w = 0 := by
          dsimp [barDiff]; apply intSum_zero; intro r _
          rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
        rw [hbar0, Int.zero_add]
        by_cases hw : w = [1]
        · subst hw; dsimp [altSign]; omega
        · have hne : w ++ [1] ≠ [1, 1] := by
            cases w with
            | nil => simp
            | cons a as =>
              cases as with
              | nil => intro h; injection h with ha _; subst ha; exact hw rfl
              | cons _ _ => simp
          rw [if_neg hne, Int.mul_zero]
          have hc2 := hc.1.2; dsimp at hc2
          exact (hc2 w (fun h => hw (isComp_1_k h))).symm
  · intro z
    refine ⟨(fun w => if w = [2] then z else 0, fun _ => 0), ⟨⟨?_, by dsimp; intro _ _; rfl⟩, ?_, ?_⟩, by simp⟩
    · intro w hw
      by_cases h : w = [2]
      · subst h; exact absurd ⟨rfl, rfl, ⟨by omega, trivial⟩⟩ hw
      · dsimp only; rw [if_neg h]
    · intro w
      dsimp [evenBarDiff, barDiff]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [2] := by
        intro h0; rw [h0] at hlen; dsimp [List.length] at hlen; omega
      rw [if_neg hne]; simp
    · intro w
      dsimp [evenBarDiff, barDiff]
      rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]
      have hne : w ++ [1] ≠ [2] := by
        cases w with | nil => simp | cons a as => cases as <;> simp
      rw [if_neg hne]; simp

private theorem even_H1_ge3_iff (k : Nat) (hk : 3 ≤ k) (c : EvenBarChain) (hc : EvenBarIsCycle 1 k c) :
    EvenBarIsBoundary 1 k c ↔ ∃ q : Int, c.1 [k] + (k : Int) * c.2 [k - 1] = (binomGcd k : Int) * q := by
  constructor
  · rintro ⟨g, _, hdg1, hdg2⟩
    have h1 := hdg1 [k]
    have h2 := hdg2 [k - 1]
    dsimp [evenBarDiff] at h1 h2
    rw [barDiff_singleton] at h1 h2
    have hs2 : altSign 2 = 1 := rfl
    rw [hs2, Int.one_mul] at h2
    -- Note: c.1 [k] + k * c.2 [k-1] = - ∑_{j=0}^{k-3} C(k, j+1) g.1 [j+1, k-(j+1)]
    --                                - k * ∑_{j=0}^{k-3} C(k-1, j+1) g.2 [j+1, k-1-(j+1)]
    -- because the j = k - 2 term in h1 is - C(k, k-1) * g.1 [k-1, 1] = - k * g.1 [k-1, 1],
    -- which cancels + k * g.1 [k-1, 1] from k * h2!
    have hk_eq : k - 1 = (k - 2) + 1 := by omega
    have h1_split : intSum (k - 1) (fun j => (binom k (j + 1) : Int) * g.1 [j + 1, k - (j + 1)]) =
        intSum (k - 2) (fun j => (binom k (j + 1) : Int) * g.1 [j + 1, k - (j + 1)]) +
        (k : Int) * g.1 [k - 1, 1] := by
      conv => lhs; rw [hk_eq]; dsimp [intSum]
      have hsub1 : k - 2 + 1 = k - 1 := by omega
      have hsub2 : k - (k - 1) = 1 := by omega
      rw [hsub1, hsub2, binom_symm k 1 (by omega), binom_one]
    rw [h1_split] at h1
    have hcomb : c.1 [k] + (k : Int) * c.2 [k - 1] =
        - intSum (k - 2) (fun j => (binom k (j + 1) : Int) * g.1 [j + 1, k - (j + 1)]) -
        (k : Int) * intSum (k - 2) (fun j => (binom (k - 1) (j + 1) : Int) * g.2 [j + 1, k - 1 - (j + 1)]) := by
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2] at h2
      have hmul : (k : Int) * c.2 [k - 1] =
          - ((k : Int) * intSum (k - 2) (fun j => (binom (k - 1) (j + 1) : Int) * g.2 [j + 1, k - 1 - (j + 1)])) +
          (k : Int) * g.1 [k - 1, 1] := by
        rw [← h2]; simp only [Int.mul_add, Int.mul_neg]
      rw [← h1, hmul]
      omega
    -- Both sums are divisible by binomGcd k (since binomGcd k ∣ binom k (j+1) and binomGcd k ∣ binom k 1 = k)
    have hd1 : ∀ m, m ≤ k - 2 →
        ∃ q : Int, intSum m (fun j => (binom k (j + 1) : Int) * g.1 [j + 1, k - (j + 1)]) =
          (binomGcd k : Int) * q := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0, by simp [intSum]⟩
      | succ m ihm =>
        intro hm
        rcases ihm (by omega) with ⟨q1, hq1⟩
        rcases binomGcdAux_dvd k (k - 1) (m + 1) (by omega) (by omega) with ⟨d, hd⟩
        refine ⟨q1 + (d : Int) * g.1 [m + 1, k - (m + 1)], ?_⟩
        dsimp [intSum, binomGcd]; rw [hq1, hd]; dsimp [binomGcd]; rw [Int.mul_add, Int.mul_assoc]
    rcases hd1 (k - 2) (Nat.le_refl _) with ⟨q1, hq1⟩
    have hdk : binomGcd k ∣ k := by
      have h := binomGcdAux_dvd k (k - 1) 1 (by omega) (by omega)
      rw [binom_one] at h; exact h
    rcases hdk with ⟨dk, hdk_eq⟩
    refine ⟨- q1 - (dk : Int) * intSum (k - 2) (fun j => (binom (k - 1) (j + 1) : Int) * g.2 [j + 1, k - 1 - (j + 1)]), ?_⟩
    have hdk' : (k : Int) = (binomGcd k : Int) * (dk : Int) := by
      conv => lhs; rw [hdk_eq]
      rw [Int.natCast_mul]
    rw [hcomb, hq1, hdk', Int.mul_sub, Int.mul_neg, Int.mul_assoc]
  · rintro ⟨q, hq⟩
    obtain ⟨b, hb⟩ := binomGcdAux_bezout k (k - 1)
    -- Build g = (g1, 0) where:
    -- g1 [u, v] = - q * b (u - 1) for 1 ≤ u ≤ k - 2, u + v = k
    -- g1 [k - 1, 1] = c.2 [k - 1] (so (evenBarDiff g).2 [k - 1] = g1 [k - 1, 1] = c.2 [k - 1]!)
    -- WAIT: then (evenBarDiff g).1 [k] = - ∑_{u=1}^{k-2} C(k, u) (-q b_{u-1}) - k * c.2 [k - 1]
    -- = q * (∑_{u=1}^{k-2} C(k, u) b_{u-1}) - k * c.2 [k - 1]!
    -- What about the u = k - 1 term in hb? It is C(k, k - 1) * b_{k - 2} = k * b_{k - 2} = C(k, 1) * b_{k - 2}!
    -- So we fold b_{k - 2} into the u = 1 coefficient: b'_0 = b_0 + b_{k - 2}!
    -- Since k ≥ 3, 1 ≤ k - 2, so u = 1 IS strictly less than k - 1!
    let b' : Nat → Int := fun j => if j = 0 then b 0 + b (k - 2) else b j
    have hb' : intSum (k - 2) (fun j => (binom k (j + 1) : Int) * b' j) = (binomGcd k : Int) := by
      have hk_eq : k - 1 = (k - 2) + 1 := by omega
      have hsplit : intSum (k - 1) (fun j => (binom k (j + 1) : Int) * b j) =
          intSum (k - 2) (fun j => (binom k (j + 1) : Int) * b j) + (k : Int) * b (k - 2) := by
        conv => lhs; rw [hk_eq]; dsimp [intSum]
        have h1 : k - 2 + 1 = k - 1 := by omega
        rw [h1, binom_symm k 1 (by omega), binom_one]
      dsimp [binomGcd]
      rw [← hb, hsplit]
      have hk2_pos : k - 2 = (k - 3) + 1 := by omega
      rw [hk2_pos, intSum_succ_shift, intSum_succ_shift]
      dsimp [b']
      rw [binom_one, Int.mul_add]
      have h32 : k - 3 + 1 = k - 2 := by omega
      rw [h32]
      omega
    let g1 : BarChain := fun w =>
      match w with
      | [u, v] =>
          if u = k - 1 ∧ v = 1 then c.2 [k - 1]
          else if 1 ≤ u ∧ u ≤ k - 2 ∧ u + v = k then - (q * b' (u - 1))
          else 0
      | _ => 0
    refine ⟨(g1, fun _ => 0), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      cases w with
      | nil => rfl
      | cons u rest =>
        cases rest with
        | nil => rfl
        | cons v rest2 =>
          cases rest2 with
          | nil =>
            dsimp [g1]
            rw [if_neg, if_neg]
            · intro h; exact hw ⟨rfl, by dsimp [listSum]; omega, ⟨h.1, by omega, trivial⟩⟩
            · intro h; exact hw ⟨rfl, by dsimp [listSum]; omega, ⟨by omega, by omega, trivial⟩⟩
          | cons _ _ => rfl
    · dsimp; rw [if_neg (by omega)]; intro _ _; rfl
    · intro w
      by_cases hw : IsComp 1 k w
      · have hw' := isComp_1_k hw; subst hw'
        dsimp [evenBarDiff]; rw [barDiff_singleton]
        have hk_eq : k - 1 = (k - 2) + 1 := by omega
        conv => lhs; rw [hk_eq]; dsimp [intSum]
        have hlast : k - 2 + 1 = k - 1 := by omega
        have hsub : k - (k - 1) = 1 := by omega
        rw [hlast, hsub, binom_symm k 1 (by omega), binom_one]
        have hg_last : g1 [k - 1, 1] = c.2 [k - 1] := by dsimp [g1]; rw [if_pos ⟨rfl, rfl⟩]
        rw [hg_last]
        have hsum : intSum (k - 2) (fun j => (binom k (j + 1) : Int) * g1 [j + 1, k - (j + 1)]) =
            - (q * intSum (k - 2) (fun j => (binom k (j + 1) : Int) * b' j)) := by
          rw [← intSum_mul_left, ← intSum_neg]
          apply intSum_congr; intro j hj
          dsimp [g1]
          rw [if_neg (by omega), if_pos (by omega)]
          simp only [Int.mul_neg]
          congr 1
          rw [← Int.mul_assoc, Int.mul_comm (binom k (j + 1) : Int) q, Int.mul_assoc]
        rw [hsum, hb']
        rw [Int.mul_comm q (binomGcd k : Int)]
        omega
      · rw [hc.1.1 w hw]
        dsimp [evenBarDiff, barDiff]
        apply intSum_zero; intro r hr
        rw [intSum_zero _ _ (fun j hj => ?_), Int.mul_zero]
        have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
        cases hs : splitAt r (j + 1) (getNat r w - (j + 1)) w with
        | nil => simp [g1]
        | cons u rest =>
          cases rest with
          | nil => simp [g1]
          | cons v rest2 =>
            cases rest2 with
            | nil =>
              have hw1 : w.length = 1 := by rw [hs] at hlen; simp at hlen; omega
              dsimp [g1]
              by_cases hc1 : u = k - 1 ∧ v = 1
              · exfalso
                cases w with
                | nil => simp at hw1
                | cons a as =>
                  cases as with
                  | nil =>
                    have hr0 : r = 0 := by simp at hr; omega
                    subst hr0; dsimp [splitAt, getNat] at hs
                    injection hs with hu hrest; injection hrest with hv _
                    have ha : a = k := by omega
                    subst ha; exact hw ⟨rfl, by dsimp [listSum], ⟨by omega, trivial⟩⟩
                  | cons _ _ => simp at hw1
              · rw [if_neg hc1]
                by_cases hc2 : 1 ≤ u ∧ u ≤ k - 2 ∧ u + v = k
                · exfalso
                  cases w with
                  | nil => simp at hw1
                  | cons a as =>
                    cases as with
                    | nil =>
                      have hr0 : r = 0 := by simp at hr; omega
                      subst hr0; dsimp [splitAt, getNat] at hs
                      injection hs with hu hrest; injection hrest with hv _
                      have ha : a = k := by omega
                      subst ha; exact hw ⟨rfl, by dsimp [listSum], ⟨by omega, trivial⟩⟩
                    | cons _ _ => simp at hw1
                · rw [if_neg hc2]; simp
            | cons _ _ => simp [g1]
    · intro w
      dsimp [evenBarDiff]
      have hbar0 : barDiff (fun _ => 0) w = 0 := by
        dsimp [barDiff]; apply intSum_zero; intro r _
        rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
      rw [hbar0, Int.zero_add]
      by_cases hw : w = [k - 1]
      · subst hw
        dsimp [g1, altSign]
        rw [if_pos ⟨rfl, rfl⟩]; omega
      · have hg0 : g1 (w ++ [1]) = 0 := by
          cases w with
          | nil => rfl
          | cons u rest =>
            cases rest with
            | nil =>
              dsimp [g1]
              rw [if_neg (fun h => hw (by rw [h.1])), if_neg (by omega)]
            | cons v rest2 =>
              cases rest2 with
              | nil => rfl
              | cons _ _ => rfl
        rw [hg0, Int.mul_zero]
        have hc2 := hc.1.2; rw [if_neg (by omega)] at hc2
        exact (hc2 w (fun h => hw (isComp_1_k h))).symm

private theorem even_H1_ge3 (k : Nat) (hk : 3 ≤ k) :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 k) (EvenBarIsBoundary 1 k) (binomGcd k) := by
  dsimp [HomologyIsoZMod]
  by_cases hg1 : binomGcd k = 1
  · rw [if_pos hg1]
    intro c hc
    exact (even_H1_ge3_iff k hk c hc).mpr ⟨c.1 [k] + (k : Int) * c.2 [k - 1], by rw [hg1]; omega⟩
  · rw [if_neg hg1]
    refine ⟨fun c => c.1 [k] + (k : Int) * c.2 [k - 1],
      fun a b => by dsimp [evenBarAdd, barAdd]; rw [Int.mul_add]; omega,
      even_H1_ge3_iff k hk, ?_⟩
    intro z
    refine ⟨(fun w => if w = [k] then z else 0, fun _ => 0),
      ⟨⟨?_, by dsimp; rw [if_neg (by omega)]; intro _ _; rfl⟩, ?_, ?_⟩, by simp⟩
    · intro w hw
      by_cases h : w = [k]
      · subst h; exact absurd ⟨rfl, by dsimp [listSum], ⟨by omega, trivial⟩⟩ hw
      · dsimp only; rw [if_neg h]
    · intro w
      dsimp [evenBarDiff, barDiff]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
      have hne : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [k] := by
        intro h0; rw [h0] at hlen; dsimp [List.length] at hlen; omega
      rw [if_neg hne]; simp
    · intro w
      dsimp [evenBarDiff, barDiff]
      rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]
      have hne : w ++ [1] ≠ [k] := by
        cases w with | nil => simp; omega | cons a as => cases as <;> simp
      rw [if_neg hne]; simp

/-! ## Section 6: Part 4 — Higher Filtration `E_2^{-2, *}` Contrast at `k = 2, 3` -/

private theorem isComp_2_2 {w : List Nat} (h : IsComp 2 2 w) : w = [1, 1] := by
  cases w with
  | nil => simp [IsComp] at h
  | cons a rest =>
    cases rest with
    | nil => simp [IsComp] at h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        dsimp [IsComp, listSum, AllPos] at h
        have ha : a = 1 := by omega
        have hb : b = 1 := by omega
        subst ha; subst hb; rfl
      | cons _ _ => simp [IsComp] at h

private theorem isComp_2_3 {w : List Nat} (h : IsComp 2 3 w) : w = [1, 2] ∨ w = [2, 1] := by
  cases w with
  | nil => simp [IsComp] at h
  | cons a rest =>
    cases rest with
    | nil => simp [IsComp] at h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        dsimp [IsComp, listSum, AllPos] at h
        have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      | cons _ _ => simp [IsComp] at h

private theorem bar_H2_2 :
    HomologyIsoZMod barAdd (BarIsCycle 2 2) (BarIsBoundary 2 2) 1 := by
  dsimp [HomologyIsoZMod]
  intro f hf
  have h0 := hf.2 [2]
  rw [barDiff_singleton] at h0
  dsimp [intSum, binom] at h0
  have hf11 : f [1, 1] = 0 := by omega
  refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
  by_cases hw : IsComp 2 2 w
  · rw [isComp_2_2 hw, hf11]
    dsimp [barDiff]; apply intSum_zero; intro r _
    rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
  · rw [hf.1 w hw]
    dsimp [barDiff]; apply intSum_zero; intro r _
    rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]

private theorem bar_H2_3 :
    HomologyIsoZMod barAdd (BarIsCycle 2 3) (BarIsBoundary 2 3) 2 := by
  dsimp [HomologyIsoZMod]
  -- For f ∈ BarIsCycle 2 3: d_2(f) [3] = -(3 f[1,2] + 3 f[2,1]) = 0 → f[2,1] = -f[1,2].
  -- For g ∈ B_3(3) (only [1,1,1]): d_3(g)[1,2] = 2 g[1,1,1], d_3(g)[2,1] = -2 g[1,1,1].
  refine ⟨fun f => f [1, 2], fun _ _ => rfl, ?_, ?_⟩
  · intro f hf
    have hcyc := hf.2 [3]
    rw [barDiff_singleton] at hcyc
    dsimp [intSum, binom] at hcyc
    have hbal : f [2, 1] = - f [1, 2] := by omega
    constructor
    · rintro ⟨g, _, hdg⟩
      have h12 := hdg [1, 2]
      dsimp [barDiff, intSum, getNat, splitAt, altSign, binom] at h12
      exact ⟨g [1, 1, 1], by dsimp only; omega⟩
    · rintro ⟨q, hq⟩
      dsimp only at hq
      let g : BarChain := fun w => if w = [1, 1, 1] then q else 0
      refine ⟨g, ?_, ?_⟩
      · intro w hw
        by_cases h : w = [1, 1, 1]
        · subst h; exact absurd ⟨rfl, rfl, ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, trivial⟩⟩ hw
        · dsimp [g]; rw [if_neg h]
      · intro w
        by_cases hw : IsComp 2 3 w
        · rcases isComp_2_3 hw with rfl | rfl
          · dsimp [barDiff, intSum, getNat, splitAt, altSign, binom, g]; omega
          · dsimp [barDiff, intSum, getNat, splitAt, altSign, binom, g]; omega
        · rw [hf.1 w hw]
          dsimp [barDiff, g]
          apply intSum_zero; intro r hr
          rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
          by_cases hsp : splitAt r (j + 1) (getNat r w - (j + 1)) w = [1, 1, 1]
          · exfalso
            have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
            rw [hsp] at hlen; simp at hlen
            cases w with
            | nil => simp at hlen
            | cons a r1 =>
              cases r1 with
              | nil => simp at hlen
              | cons b r2 =>
                cases r2 with
                | nil =>
                  cases r with
                  | zero =>
                    dsimp [splitAt, getNat] at hsp
                    injection hsp with h1' hrest; injection hrest with h2' hrest2; injection hrest2 with h3' _
                    have : a = 2 ∧ b = 1 := by omega
                    rcases this with ⟨rfl, rfl⟩
                    exact hw ⟨rfl, rfl, ⟨by omega, by omega, trivial⟩⟩
                  | succ r' =>
                    have hr' : r' = 0 := by simp at hr; omega
                    subst hr'; dsimp [splitAt, getNat] at hsp
                    injection hsp with h1' hrest; injection hrest with h2' hrest2; injection hrest2 with h3' _
                    have : a = 1 ∧ b = 2 := by omega
                    rcases this with ⟨rfl, rfl⟩
                    exact hw ⟨rfl, rfl, ⟨by omega, by omega, trivial⟩⟩
                | cons _ _ => simp at hlen
          · rw [if_neg hsp]; simp
  · intro z
    let f : BarChain := fun w => if w = [1, 2] then z else if w = [2, 1] then -z else 0
    refine ⟨f, ⟨?_, ?_⟩, rfl⟩
    · intro w hw
      dsimp [f]
      rw [if_neg (fun h => hw (by subst h; exact ⟨rfl, rfl, ⟨by omega, by omega, trivial⟩⟩)),
          if_neg (fun h => hw (by subst h; exact ⟨rfl, rfl, ⟨by omega, by omega, trivial⟩⟩))]
    · intro w
      by_cases hw : w = [3]
      · subst hw; rw [barDiff_singleton]; dsimp [intSum, binom, f]; omega
      · dsimp [barDiff, f]
        apply intSum_zero; intro r hr
        rw [intSum_zero _ _ (fun j hj => ?_), Int.mul_zero]
        have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
        have hne1 : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [1, 2] := by
          intro hsp
          rw [hsp] at hlen; simp at hlen
          cases w with
          | nil => simp at hlen
          | cons a as =>
            cases as with
            | nil =>
              have hr0 : r = 0 := by simp at hr; omega
              subst hr0; dsimp [splitAt, getNat] at hsp
              injection hsp with h1' hrest; injection hrest with h2' _
              exact hw (by congr 1; omega)
            | cons _ _ => simp at hlen
        have hne2 : splitAt r (j + 1) (getNat r w - (j + 1)) w ≠ [2, 1] := by
          intro hsp
          rw [hsp] at hlen; simp at hlen
          cases w with
          | nil => simp at hlen
          | cons a as =>
            cases as with
            | nil =>
              have hr0 : r = 0 := by simp at hr; omega
              subst hr0; dsimp [splitAt, getNat] at hsp
              injection hsp with h1' hrest; injection hrest with h2' _
              exact hw (by congr 1; omega)
            | cons _ _ => simp at hlen
        rw [if_neg hne1, if_neg hne2]; simp

private theorem even_H2_2 :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 2 2) (EvenBarIsBoundary 2 2) 1 := by
  dsimp [HomologyIsoZMod]
  intro c hc
  have h1 := hc.2.1 [2]
  dsimp [evenBarDiff] at h1
  rw [barDiff_singleton] at h1
  dsimp [intSum, binom] at h1
  have hc11 : c.1 [1, 1] = 0 := by omega
  refine ⟨(fun _ => 0, fun _ => 0), ⟨fun _ _ => rfl, by dsimp; intro _ _; rfl⟩, ?_, ?_⟩
  · intro w
    by_cases hw : IsComp 2 2 w
    · rw [isComp_2_2 hw, hc11]
      dsimp [evenBarDiff, barDiff]; apply intSum_zero; intro r _
      rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
    · rw [hc.1.1 w hw]
      dsimp [evenBarDiff, barDiff]; apply intSum_zero; intro r _
      rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
  · intro w
    have hc2 := hc.1.2; dsimp at hc2
    have hnc : ¬ IsComp 2 1 w := by
      intro h; have := h.1; have := h.2.1; have := listSum_ge_length h.2.2; omega
    rw [hc2 w hnc]
    dsimp [evenBarDiff, barDiff]; rw [intSum_zero _ _ (fun r _ => by rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero])]; simp

private theorem even_H2_3 :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 2 3) (EvenBarIsBoundary 2 3) 1 := by
  dsimp [HomologyIsoZMod]
  intro c hc
  -- Cycles in B_2(k=3): c.1 supported at [1,2],[2,1]; c.2 supported at [1,1].
  -- d_2(c).1 [3] = -3 c.1[1,2] - 3 c.1[2,1] = 0 → c.1[2,1] = -c.1[1,2].
  -- d_2(c).2 [2] = -2 c.2[1,1] + c.1[2,1] = 0 → c.1[2,1] = 2 c.2[1,1], c.1[1,2] = -2 c.2[1,1].
  -- Hit by g = (fun w => if w = [1,1,1] then -c.2[1,1] else 0, 0)!
  have h1 := hc.2.1 [3]
  have h2 := hc.2.2 [2]
  dsimp [evenBarDiff] at h1 h2
  rw [barDiff_singleton] at h1 h2
  dsimp [intSum, binom, altSign] at h1 h2
  have h21 : c.1 [2, 1] = 2 * c.2 [1, 1] := by omega
  have h12 : c.1 [1, 2] = - (2 * c.2 [1, 1]) := by omega
  let g1 : BarChain := fun w => if w = [1, 1, 1] then - c.2 [1, 1] else 0
  refine ⟨(g1, fun _ => 0), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w hw
    by_cases h : w = [1, 1, 1]
    · subst h; exact absurd ⟨rfl, rfl, ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, trivial⟩⟩ hw
    · dsimp [g1]; rw [if_neg h]
  · dsimp; intro _ _; rfl
  · intro w
    by_cases hw : IsComp 2 3 w
    · rcases isComp_2_3 hw with rfl | rfl
      · dsimp [evenBarDiff, barDiff, intSum, getNat, splitAt, altSign, binom, g1]; omega
      · dsimp [evenBarDiff, barDiff, intSum, getNat, splitAt, altSign, binom, g1]; omega
    · rw [hc.1.1 w hw]
      dsimp [evenBarDiff, barDiff, g1]
      apply intSum_zero; intro r hr
      rw [intSum_zero _ _ (fun j _ => ?_), Int.mul_zero]
      by_cases hsp : splitAt r (j + 1) (getNat r w - (j + 1)) w = [1, 1, 1]
      · exfalso
        have hlen := splitAt_length r (j + 1) (getNat r w - (j + 1)) w hr
        rw [hsp] at hlen; simp at hlen
        cases w with
        | nil => simp at hlen
        | cons a r1 =>
          cases r1 with
          | nil => simp at hlen
          | cons b r2 =>
            cases r2 with
            | nil =>
              cases r with
              | zero =>
                dsimp [splitAt, getNat] at hsp
                injection hsp with h1' hrest; injection hrest with h2' hrest2; injection hrest2 with h3' _
                have : a = 2 ∧ b = 1 := by omega
                rcases this with ⟨rfl, rfl⟩
                exact hw ⟨rfl, rfl, ⟨by omega, by omega, trivial⟩⟩
              | succ r' =>
                have hr' : r' = 0 := by simp at hr; omega
                subst hr'; dsimp [splitAt, getNat] at hsp
                injection hsp with h1' hrest; injection hrest with h2' hrest2; injection hrest2 with h3' _
                have : a = 1 ∧ b = 2 := by omega
                rcases this with ⟨rfl, rfl⟩
                exact hw ⟨rfl, rfl, ⟨by omega, by omega, trivial⟩⟩
            | cons _ _ => simp at hlen
      · rw [if_neg hsp]; simp
  · intro w
    dsimp [evenBarDiff, g1]
    have hbar0 : barDiff (fun _ => 0) w = 0 := by
      dsimp [barDiff]; apply intSum_zero; intro r _
      rw [intSum_zero _ _ (fun _ _ => by simp), Int.mul_zero]
    rw [hbar0, Int.zero_add]
    by_cases hw : w = [1, 1]
    · subst hw; dsimp [altSign]; omega
    · have hne : w ++ [1] ≠ [1, 1, 1] := by
        cases w with
        | nil => simp
        | cons a r1 =>
          cases r1 with
          | nil => simp
          | cons b r2 =>
            cases r2 with
            | nil => intro h; injection h with ha hrest; injection hrest with hb _; subst ha; subst hb; exact hw rfl
            | cons _ _ => simp
      rw [if_neg hne, Int.mul_zero]
      have hc2 := hc.1.2; dsimp at hc2
      exact (hc2 w (fun h => hw (isComp_2_2 h))).symm

/-! ## Section 7: Part 5 — Rational Length-1 Free Resolution & `E_2`-Page Collapse -/

private theorem part5_all :
    (∀ d : Nat, 1 ≤ d →
      (∀ f g : Nat → Int, (∀ k, polyMulShift d f k = polyMulShift d g k) → ∀ k, f k = g k) ∧
      (∀ h : Nat → Int, (∀ k, k < d → h k = 0) ↔ ∃ f : Nat → Int, ∀ k, polyMulShift d f k = h k)) ∧
    (∀ n : Nat, 1 ≤ n →
      rationalEMDim n 0 0 = 1 ∧
      rationalEMDim n 1 (2 * n) = 1 ∧
      (∀ r p q : Nat, 2 ≤ r →
        rationalEMDim n p q = 0 ∨ (r ≤ p ∧ rationalEMDim n (p - r) (q + r - 1) = 0) ∨ p < r)) := by
  constructor
  · intro d _
    constructor
    · intro f g hfg k
      have h1 := hfg (k + d)
      dsimp [polyMulShift] at h1
      rw [if_pos (by omega), if_pos (by omega)] at h1
      have hsub : k + d - d = k := by omega
      rw [hsub] at h1
      exact h1
    · intro h
      constructor
      · intro h0
        refine ⟨fun k => h (k + d), fun k => ?_⟩
        dsimp [polyMulShift]
        by_cases hdk : d ≤ k
        · rw [if_pos hdk]; congr 1; omega
        · rw [if_neg hdk]; exact (h0 k (by omega)).symm
      · rintro ⟨f, hf⟩ k hk
        rw [← hf k]
        dsimp [polyMulShift]
        rw [if_neg (by omega)]
  · intro n _
    refine ⟨by dsimp [rationalEMDim], by dsimp [rationalEMDim]; rw [if_pos (Or.inr ⟨rfl, rfl⟩)], ?_⟩
    intro r p q hr
    by_cases hpr : p < r
    · exact Or.inr (Or.inr hpr)
    · left
      dsimp [rationalEMDim]
      rw [if_neg]
      intro h
      rcases h with ⟨hp0, _⟩ | ⟨hp1, _⟩ <;> omega

end OMA.P_mo_326340

theorem OMA.solution : type_of% @OMA.S_mo_326340.main :=
  ⟨OMA.P_mo_326340.part1_all,
   ⟨OMA.P_mo_326340.bar_H0_0,
    OMA.P_mo_326340.bar_H0_pos,
    OMA.P_mo_326340.bar_Hp_above_diag,
    OMA.P_mo_326340.bar_H1_1,
    OMA.P_mo_326340.bar_H1_ge2,
    OMA.P_mo_326340.binomGcd_prime_pow,
    OMA.P_mo_326340.binomGcd_two_primes⟩,
   ⟨OMA.P_mo_326340.evenBarDiff_evenBarDiff,
    OMA.P_mo_326340.even_H0_0,
    OMA.P_mo_326340.even_H0_pos,
    OMA.P_mo_326340.even_H1_1,
    OMA.P_mo_326340.even_H1_2,
    OMA.P_mo_326340.even_H1_ge3⟩,
   ⟨OMA.P_mo_326340.bar_H2_2,
    OMA.P_mo_326340.bar_H2_3,
    OMA.P_mo_326340.even_H2_2,
    OMA.P_mo_326340.even_H2_3⟩,
   OMA.P_mo_326340.part5_all⟩
