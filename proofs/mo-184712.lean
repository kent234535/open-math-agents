import OMAStatements.S_mo_184712
import Mathlib

/-!
# Exact Complete Subset Regression and Superpolynomial Output Bit Length

We prove both claims of `OMA.S_mo_184712.main`:
1. `NormalEq S b ↔ b = candidate S` for every subset `S : Finset (Fin m)`.
2. For every `C d N : ℕ`, there exist `m ≥ N` and `k ∈ [1, m + 1]` such that
   `C * (m + 2)^d < Nat.log2 ((coordinateAverage k (Fin.last m)).den) + 1`,
   proved via an elementary Chebyshev bound on primes in `(2^m, 2^(m+1))`,
   pigeonhole over subset cardinalities, and prime divisibility of the reduced
   denominator.
-/

namespace OMA.P_mo_184712

private lemma diag_sq_sum (i : ℕ) :
    OMA.S_mo_184712.diagEntry i false ^ 2 + OMA.S_mo_184712.diagEntry i true ^ 2 =
      1 / (2 : ℚ) ^ i := by
  unfold OMA.S_mo_184712.diagEntry
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have hdiv : (i + 1) / 2 = i / 2 := by omega
    have hmul : i = 2 * (i / 2) := by omega
    simp only [hi, hdiv, ↓reduceIte, true_or, one_div]
    conv_rhs => rw [hmul, mul_comm 2 (i / 2), pow_mul]
    norm_num
  · have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
    have hmul : i = 2 * (i / 2) + 1 := by omega
    simp only [hi, hdiv, ↓reduceIte, or_true, one_div]
    conv_rhs => rw [hmul, pow_add, mul_comm 2 (i / 2), pow_mul, pow_one]
    simp only [pow_add, pow_one]
    have h2nz : (2 : ℚ) ^ (i / 2) ≠ 0 := by positivity
    field_simp
    ring

private lemma gram_eq {N : ℕ} (i j : Fin N) :
    OMA.S_mo_184712.gram i j = 1 + if i = j then 1 / (2 : ℚ) ^ i.val else 0 := by
  unfold OMA.S_mo_184712.gram
  rw [Fintype.sum_option]
  have hnone : OMA.S_mo_184712.design none i * OMA.S_mo_184712.design none j = 1 := by
    simp [OMA.S_mo_184712.design]
  rw [hnone]
  congr 1
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ x : Fin N, ∑ b : Bool,
        OMA.S_mo_184712.design (some (x, b)) i * OMA.S_mo_184712.design (some (x, b)) i) =
        ∑ b : Bool, OMA.S_mo_184712.diagEntry i.val b * OMA.S_mo_184712.diagEntry i.val b := by
      rw [Finset.sum_eq_single i]
      · simp [OMA.S_mo_184712.design]
      · intro k _ hk
        simp [OMA.S_mo_184712.design, hk]
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem
    rw [hsum, Fintype.sum_bool, if_pos rfl]
    simpa [sq, add_comm] using diag_sq_sum i.val
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hki : k = i
    · have hkj : k ≠ j := hki ▸ hij
      simp [OMA.S_mo_184712.design, hkj]
    · simp [OMA.S_mo_184712.design, hki]

private lemma rhs_eq_one {N : ℕ} (i : Fin N) : OMA.S_mo_184712.rhs i = 1 := by
  unfold OMA.S_mo_184712.rhs
  rw [Fintype.sum_option]
  simp [OMA.S_mo_184712.design, OMA.S_mo_184712.response]

private lemma one_add_mass_pos {N : ℕ} (S : Finset (Fin N)) :
    (0 : ℚ) < 1 + OMA.S_mo_184712.mass S := by
  unfold OMA.S_mo_184712.mass
  have hnonneg : (0 : ℚ) ≤ ∑ j ∈ S, (2 : ℚ) ^ j.val :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

private lemma normalEq_iff (m : ℕ) (S : Finset (Fin m)) (b : Fin m → ℚ) :
    OMA.S_mo_184712.NormalEq S b ↔ b = OMA.S_mo_184712.candidate S := by
  have hpos := one_add_mass_pos S
  have hne : 1 + OMA.S_mo_184712.mass S ≠ 0 := ne_of_gt hpos
  constructor
  · rintro ⟨hzero, heq⟩
    ext i
    by_cases hi : i ∈ S
    · set M := ∑ j ∈ S, b j
      have hbi : ∀ k ∈ S, b k = (1 - M) * (2 : ℚ) ^ k.val := by
        intro k hk
        have heqk : ∑ j ∈ S, OMA.S_mo_184712.gram k j * b j = 1 := by
          simpa [rhs_eq_one k] using heq k hk
        have hsplitk : ∑ j ∈ S, OMA.S_mo_184712.gram k j * b j =
            M + (1 / (2 : ℚ) ^ k.val) * b k := by
          have hterm : ∀ j ∈ S, OMA.S_mo_184712.gram k j * b j =
              b j + (if k = j then (1 / (2 : ℚ) ^ k.val) * b k else 0) := by
            intro j _
            rw [gram_eq k j]
            by_cases hkj : k = j
            · subst hkj; simp; ring
            · simp [hkj]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            exact if_neg (Ne.symm hjk)
          · intro hnk
            exact absurd hk hnk
        rw [hsplitk] at heqk
        have h2k : (2 : ℚ) ^ k.val ≠ 0 := by positivity
        field_simp at heqk ⊢
        linarith
      have hM : M = (1 - M) * OMA.S_mo_184712.mass S := by
        unfold OMA.S_mo_184712.mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hbi
      have h1M : (1 - M) * (1 + OMA.S_mo_184712.mass S) = 1 := by linarith
      have h1M_val : 1 - M = 1 / (1 + OMA.S_mo_184712.mass S) := by
        field_simp [hne]
        linarith
      rw [hbi i hi, h1M_val]
      simp [OMA.S_mo_184712.candidate, hi]
      ring
    · rw [hzero i hi]
      simp [OMA.S_mo_184712.candidate, hi]
  · intro hcand
    subst hcand
    constructor
    · intro i hi
      simp [OMA.S_mo_184712.candidate, hi]
    · intro i hi
      rw [rhs_eq_one i]
      have hterm : ∀ j ∈ S, OMA.S_mo_184712.gram i j * OMA.S_mo_184712.candidate S j =
          OMA.S_mo_184712.candidate S j +
            (if i = j then (1 / (2 : ℚ) ^ i.val) * OMA.S_mo_184712.candidate S i else 0) := by
        intro j _
        rw [gram_eq i j]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsum_cand : ∑ j ∈ S, OMA.S_mo_184712.candidate S j =
          OMA.S_mo_184712.mass S / (1 + OMA.S_mo_184712.mass S) := by
        have ht : ∀ j ∈ S, OMA.S_mo_184712.candidate S j =
            (2 : ℚ) ^ j.val / (1 + OMA.S_mo_184712.mass S) := by
          intro j hj
          simp [OMA.S_mo_184712.candidate, hj]
        rw [Finset.sum_congr rfl ht, ← Finset.sum_div]
        rfl
      have hdiag : (∑ j ∈ S, if i = j then (1 / (2 : ℚ) ^ i.val) * OMA.S_mo_184712.candidate S i else 0) =
          1 / (1 + OMA.S_mo_184712.mass S) := by
        rw [Finset.sum_eq_single i]
        · simp [OMA.S_mo_184712.candidate, hi]
          have h2i : (2 : ℚ) ^ i.val ≠ 0 := by positivity
          field_simp [hne, h2i]
        · intro j _ hji
          exact if_neg (Ne.symm hji)
        · intro hni
          exact absurd hi hni
      rw [hsum_cand, hdiag]
      field_simp [hne]
      ring

/-! ### Part 2 helpers: Chebyshev lower bound on primes in `(2^m, 2^(m+1)]` -/

private lemma four_pow_le_choose (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
  have hsum := Nat.sum_range_choose (2 * n)
  have hmid : ∀ r ∈ Finset.range (2 * n + 1), (2 * n).choose r ≤ (2 * n).choose n := by
    intro r _
    have h := Nat.choose_le_middle r (2 * n)
    simpa [Nat.mul_div_cancel_left n two_pos] using h
  have hle : 2 ^ (2 * n) ≤ ∑ _r ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
    rw [← hsum]
    exact Finset.sum_le_sum hmid
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 from by decide, ← pow_mul]
  linarith

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ']
    omega

private lemma factorial_factorization (m p : ℕ) (hp : p.Prime) :
    (m.factorial).factorization p = ∑ k ∈ Finset.Ico 1 (m + 1), m / p ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, ih]
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hlt_pow : m + 1 < p ^ (m + 1) := by
      have h1 : m + 1 < 2 ^ (m + 1) := lt_two_pow_self (m + 1)
      have h2 : 2 ^ (m + 1) ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp_ge2 (m + 1)
      exact lt_of_lt_of_le h1 h2
    have htop_zero : (m + 1) / p ^ (m + 1) = 0 := Nat.div_eq_of_lt hlt_pow
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), htop_zero, add_zero]
    have hstep : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1) / p ^ k =
        ∑ k ∈ Finset.Ico 1 (m + 1), (m / p ^ k + if p ^ k ∣ m + 1 then 1 else 0) :=
      Finset.sum_congr rfl fun _ _ => Nat.succ_div
    rw [hstep, Finset.sum_add_distrib, add_comm]
    congr 1
    have hcard_eq : (∑ k ∈ Finset.Ico 1 (m + 1), if p ^ k ∣ m + 1 then 1 else 0) =
        ((Finset.Ico 1 (m + 1)).filter fun k => p ^ k ∣ m + 1).card := by
      rw [Finset.card_filter]
    rw [hcard_eq]
    have he_le : (m + 1).factorization p ≤ m := by
      set e := (m + 1).factorization p
      have hdvd : p ^ e ∣ m + 1 := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mpr le_rfl
      have hle_m1 : p ^ e ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      have h2e : e < p ^ e := lt_of_lt_of_le (lt_two_pow_self e) (Nat.pow_le_pow_left hp_ge2 e)
      omega
    have hfilter_eq : (Finset.Ico 1 (m + 1)).filter (fun k => p ^ k ∣ m + 1) =
        Finset.Ico 1 ((m + 1).factorization p + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico,
        hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m), Nat.succ_eq_add_one]
      omega
    rw [hfilter_eq, Nat.card_Ico, Nat.succ_eq_add_one]
    omega

private lemma div_two_mul_le (n d : ℕ) :
    2 * (n / d) ≤ (2 * n) / d ∧ (2 * n) / d ≤ 2 * (n / d) + 1 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hdiv := Nat.div_add_mod n d
    have hmod : n % d < d := Nat.mod_lt n hd_pos
    have h1 : d * (2 * (n / d)) ≤ 2 * n := by
      calc
        d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
        _ ≤ 2 * (d * (n / d) + n % d) := by omega
        _ = 2 * n := by rw [hdiv]
    have h2 : 2 * n < d * (2 * (n / d) + 2) := by
      calc
        2 * n = 2 * (d * (n / d) + n % d) := by rw [hdiv]
        _ < 2 * (d * (n / d) + d) := by omega
        _ = d * (2 * (n / d) + 2) := by ring
    exact ⟨(Nat.le_div_iff_mul_le hd_pos).mpr (by linarith),
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith))⟩

private lemma choose_factorization_eq (n p : ℕ) (hp : p.Prime) :
    ((2 * n).choose n).factorization p =
      ∑ k ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) := by
  have hrel : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    simpa [show 2 * n - n = n by omega, mul_assoc] using h
  have hch_ne : (2 * n).choose n ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
  have hff_ne : n.factorial * n.factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)
  have hfac := congrArg (fun x => x.factorization p) hrel
  rw [Nat.factorization_mul hch_ne hff_ne,
    Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at hfac
  rw [factorial_factorization n p hp, factorial_factorization (2 * n) p hp] at hfac
  have hext : ∑ k ∈ Finset.Ico 1 (n + 1), n / p ^ k =
      ∑ k ∈ Finset.Ico 1 (2 * n + 1), n / p ^ k := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) ?_
    intro k hk hnot
    simp only [Finset.mem_Ico] at hk hnot
    have hk_gt : n < k := by omega
    have hlt_pow : n < p ^ k := by
      have h1 : n < 2 ^ k := lt_of_lt_of_le hk_gt (lt_two_pow_self k).le
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hp.two_le k)
    exact Nat.div_eq_of_lt hlt_pow
  rw [hext] at hfac
  have hsum_add : 2 * ∑ k ∈ Finset.Ico 1 (2 * n + 1), n / p ^ k +
      ∑ k ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) =
      ∑ k ∈ Finset.Ico 1 (2 * n + 1), (2 * n) / p ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hle := (div_two_mul_le n (p ^ k)).1
    omega
  omega

private lemma pow_factorization_choose_le {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    p ^ (((2 * n).choose n).factorization p) ≤ 2 * n := by
  set e := ((2 * n).choose n).factorization p
  by_cases he0 : e = 0
  · rw [he0, pow_zero]; omega
  · have hsum := choose_factorization_eq n p hp
    have hle_filter : e ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun k => p ^ k ≤ 2 * n).card := by
      have hterm : ∀ k ∈ Finset.Ico 1 (2 * n + 1),
          (2 * n) / p ^ k - 2 * (n / p ^ k) ≤ if p ^ k ≤ 2 * n then 1 else 0 := by
        intro k _
        split_ifs with hle
        · have h2 := (div_two_mul_le n (p ^ k)).2; omega
        · have hlt : 2 * n < p ^ k := Nat.lt_of_not_ge hle
          rw [Nat.div_eq_of_lt hlt]; simp
      have h1 : e ≤ ∑ k ∈ Finset.Ico 1 (2 * n + 1), if p ^ k ≤ 2 * n then 1 else 0 := by
        rw [show e = ((2 * n).choose n).factorization p from rfl, hsum]
        exact Finset.sum_le_sum hterm
      rw [Finset.card_filter]
      exact h1
    by_contra hbig
    have hlt : 2 * n < p ^ e := Nat.lt_of_not_ge hbig
    have hsub : ((Finset.Ico 1 (2 * n + 1)).filter fun k => p ^ k ≤ 2 * n) ⊆ Finset.Ico 1 e := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      refine ⟨hk.1.1, ?_⟩
      by_contra hge
      have hge' : e ≤ k := Nat.le_of_not_lt hge
      have hpow : p ^ e ≤ p ^ k := Nat.pow_le_pow_right hp.pos hge'
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega

private lemma factorization_choose_le_one {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hsq : 2 * n < p * p) :
    ((2 * n).choose n).factorization p ≤ 1 := by
  rw [choose_factorization_eq n p hp]
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 * n + 1)]
  have hrest : ∑ k ∈ Finset.Ico 2 (2 * n + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpk : 2 * n < p ^ k := by
      calc
        2 * n < p * p := hsq
        _ = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
    rw [Nat.div_eq_of_lt hpk]; simp
  rw [hrest, add_zero, pow_one]
  have h2 := (div_two_mul_le n p).2
  omega

private lemma factorization_choose_eq_zero_mid {n p : ℕ} (_hn : 1 ≤ n) (hp : p.Prime)
    (hsq : 2 * n < p * p) (h3p : 2 * n < 3 * p) (hpn : p ≤ n) :
    ((2 * n).choose n).factorization p = 0 := by
  rw [choose_factorization_eq n p hp]
  apply Finset.sum_eq_zero
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [pow_one]
    have hqn : n / p = 1 := by
      have hge1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have hlt2 : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hq2n : (2 * n) / p = 2 := by
      have hge2 : 2 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      have hlt3 : (2 * n) / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
      omega
    omega
  · have hpk : 2 * n < p ^ k := by
      calc
        2 * n < p * p := hsq
        _ = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
    rw [Nat.div_eq_of_lt hpk]; simp

private lemma factorization_choose_eq_zero_gt {n p : ℕ} (hp : p.Prime) (hgt : 2 * n < p) :
    ((2 * n).choose n).factorization p = 0 := by
  rw [choose_factorization_eq n p hp]
  apply Finset.sum_eq_zero
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hpk : 2 * n < p ^ k := lt_of_lt_of_le hgt (Nat.le_self_pow (by omega) p)
  rw [Nat.div_eq_of_lt hpk]; simp

private def primesBetween (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2 * n)).filter Nat.Prime

private lemma primesBetween_card_pow2 (m : ℕ) (hm : 5 ≤ m) :
    (2 : ℝ) / 3 * (2 : ℝ) ^ m ≤
      ((primesBetween (2 ^ m)).card : ℝ) * (m + 1) +
        5 * (2 : ℝ) ^ (m / 2 + 1) * (m + 1) + (m + 2) := by
  set n := 2 ^ m
  have hn32 : 32 ≤ n := by
    calc
      32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hn5 : 5 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hch_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have h4_le := four_pow_le_choose n
  have hlog_lb : ((2 * n : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * n).choose n : ℝ) := by
    have h4_real : ((4 ^ n : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) := by
      exact_mod_cast h4_le
    have hlog := Real.log_le_log (by positivity) h4_real
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    have h4eq : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) := by
      push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h4eq, Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  have hlog_add1 : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ (m + 2 : ℝ) * Real.log 2 := by
    have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      have hnat : 2 * n + 1 ≤ 2 ^ (m + 2) := by
        dsimp [n]
        rw [pow_succ', pow_succ']
        omega
      exact_mod_cast hnat
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h
    simpa [Nat.cast_add] using h
  set S := ((2 * n).choose n).primeFactors
  have hprod_nat : ∏ p ∈ S, p ^ (((2 * n).choose n).factorization p) = (2 * n).choose n :=
    Nat.factorization_prod_pow_eq_self (ne_of_gt hch_pos)
  have hlog_eq : Real.log ((2 * n).choose n : ℝ) =
      ∑ p ∈ S, (((2 * n).choose n).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod_real : ((2 * n).choose n : ℝ) =
        ∏ p ∈ S, ((p : ℝ) ^ (((2 * n).choose n).factorization p)) := by
      exact_mod_cast hprod_nat.symm
    rw [hprod_real, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  set A := (Finset.Ioc 0 (2 * n)).filter Nat.Prime
  have hSA : S ⊆ A := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ 2 * n := by
      by_contra hgt
      have hgt' : 2 * n < p := Nat.lt_of_not_ge hgt
      have hzero := factorization_choose_eq_zero_gt hp_prime hgt'
      have hpos_fac : ((2 * n).choose n).factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp hp
      exact hpos_fac hzero
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_prime.pos, hp_le⟩, hp_prime⟩
  have hsum_le_A : Real.log ((2 * n).choose n : ℝ) ≤
      ∑ p ∈ A, (((2 * n).choose n).factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hlog_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hSA ?_
    intro p hp _
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    positivity
  have hterm_bound : ∀ p ∈ A,
      (((2 * n).choose n).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (if n < p then Real.log ((2 * n : ℕ) : ℝ) else 0) +
        (if p ≤ Nat.sqrt (2 * n) then Real.log ((2 * n : ℕ) : ℝ) else 0) +
        (if p ≤ 2 * n / 3 then Real.log (p : ℝ) else 0) := by
    intro p hpA
    have hp_le : p ≤ 2 * n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpA).1).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpA).2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have hlog2n_nn : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    by_cases hnp : n < p
    · have hsq : 2 * n < p * p := by nlinarith
      have hle1 := factorization_choose_le_one hn1 hp_prime hsq
      have he1 : (((2 * n).choose n).factorization p : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hlp : Real.log (p : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp_le)
      have h1 : (((2 * n).choose n).factorization p : ℝ) * Real.log (p : ℝ) ≤
          Real.log ((2 * n : ℕ) : ℝ) := by nlinarith
      rw [if_pos hnp]
      split_ifs <;> linarith
    · have hpn : p ≤ n := Nat.le_of_not_lt hnp
      by_cases h3p : 2 * n / 3 < p
      · have h3p_mul : 2 * n < 3 * p := by omega
        have hsq : 2 * n < p * p := by
          have h9 : 18 * n < 9 * (p * p) := by
            have h4 : 4 * n * n < 9 * p * p := by nlinarith
            nlinarith
          omega
        have hz := factorization_choose_eq_zero_mid hn1 hp_prime hsq h3p_mul hpn
        rw [hz, Nat.cast_zero, zero_mul, if_neg hnp]
        split_ifs <;> linarith
      · have hp23 : p ≤ 2 * n / 3 := Nat.le_of_not_lt h3p
        rw [if_neg hnp, if_pos hp23, zero_add]
        by_cases hsqrt : p ≤ Nat.sqrt (2 * n)
        · rw [if_pos hsqrt]
          have hpow := pow_factorization_choose_le hn1 hp_prime
          have hlogpow : (((2 * n).choose n).factorization p : ℝ) * Real.log (p : ℝ) =
              Real.log ((p ^ ((2 * n).choose n).factorization p : ℕ) : ℝ) := by
            push_cast
            exact (Real.log_pow _ _).symm
          rw [hlogpow]
          have hle_real : Real.log ((p ^ ((2 * n).choose n).factorization p : ℕ) : ℝ) ≤
              Real.log ((2 * n : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast pow_pos hp_prime.pos _) (by exact_mod_cast hpow)
          linarith
        · rw [if_neg hsqrt]
          have hsq : 2 * n < p * p := by
            have h := Nat.lt_succ_sqrt (2 * n)
            have hle : Nat.sqrt (2 * n) + 1 ≤ p := Nat.lt_of_not_ge hsqrt
            nlinarith
          have hle1 := factorization_choose_le_one hn1 hp_prime hsq
          have he1 : (((2 * n).choose n).factorization p : ℝ) ≤ 1 := by exact_mod_cast hle1
          nlinarith
  have hsum_split : ∑ p ∈ A, (((2 * n).choose n).factorization p : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ A, (if n < p then Real.log ((2 * n : ℕ) : ℝ) else 0) +
      ∑ p ∈ A, (if p ≤ Nat.sqrt (2 * n) then Real.log ((2 * n : ℕ) : ℝ) else 0) +
      ∑ p ∈ A, (if p ≤ 2 * n / 3 then Real.log (p : ℝ) else 0) := by
    calc
      _ ≤ ∑ p ∈ A, ((if n < p then Real.log ((2 * n : ℕ) : ℝ) else 0) +
          (if p ≤ Nat.sqrt (2 * n) then Real.log ((2 * n : ℕ) : ℝ) else 0) +
          (if p ≤ 2 * n / 3 then Real.log (p : ℝ) else 0)) := Finset.sum_le_sum hterm_bound
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hpart1 : ∑ p ∈ A, (if n < p then Real.log ((2 * n : ℕ) : ℝ) else 0) =
      ((primesBetween n).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    have hflt : A.filter (fun p => n < p) = primesBetween n := by
      ext p
      simp only [A, primesBetween, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨by omega, h.1.2⟩, h.2⟩, h.1.1⟩⟩
    rw [hflt, Finset.sum_const, nsmul_eq_mul]
  have hpart2 : ∑ p ∈ A, (if p ≤ Nat.sqrt (2 * n) then Real.log ((2 * n : ℕ) : ℝ) else 0) ≤
      (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : A.filter (fun p => p ≤ Nat.sqrt (2 * n)) ⊆ Finset.Ioc 0 (Nat.sqrt (2 * n)) := by
      intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    have hcard : (A.filter (fun p => p ≤ Nat.sqrt (2 * n))).card ≤ Nat.sqrt (2 * n) := by
      simpa [Nat.card_Ioc] using Finset.card_le_card hsub
    have hlog_nn : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn
  have hpart3 : ∑ p ∈ A, (if p ≤ 2 * n / 3 then Real.log (p : ℝ) else 0) ≤
      Chebyshev.theta ((2 * n / 3 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    have hflt : A.filter (fun p => p ≤ 2 * n / 3) =
        (Finset.Ioc 0 ⌊((2 * n / 3 : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      rw [Nat.floor_natCast]
      have hdiv_le : 2 * n / 3 ≤ 2 * n := Nat.div_le_self (2 * n) 3
      ext p
      simp only [A, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, by omega⟩, h.2⟩, h.1.2⟩⟩
    rw [hflt]
    rfl
  have h2n3_ge1 : (1 : ℝ) ≤ ((2 * n / 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * n / 3)
  have hcheb : Chebyshev.theta ((2 * n / 3 : ℕ) : ℝ) ≤
      Real.log 4 * ((2 * n / 3 : ℕ) : ℝ) +
        2 * √((2 * n / 3 : ℕ) : ℝ) * Real.log ((2 * n / 3 : ℕ) : ℝ) :=
    (Chebyshev.theta_le_psi _).trans (Chebyshev.psi_le h2n3_ge1)
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) = (m + 1 : ℝ) * Real.log 2 := by
    have hpow : ((2 * n : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by
      dsimp [n]
      push_cast
      rw [pow_succ']
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hlog2n3 : Real.log ((2 * n / 3 : ℕ) : ℝ) ≤ (m + 1 : ℝ) * Real.log 2 := by
    have hle : ((2 * n / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_self (2 * n) 3
    rw [← hlog2n]
    exact Real.log_le_log (by positivity) hle
  have hsqrt_le : √((2 * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m / 2 + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hnat : 2 * n ≤ (2 ^ (m / 2 + 1)) ^ 2 := by
      dsimp [n]
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hsqrt_nat_le : (Nat.sqrt (2 * n) : ℝ) ≤ (2 : ℝ) ^ (m / 2 + 1) := by
    have hnat : Nat.sqrt (2 * n) ≤ 2 ^ (m / 2 + 1) := by
      by_contra hlt
      have h1 : 2 ^ (m / 2 + 1) + 1 ≤ Nat.sqrt (2 * n) := Nat.lt_of_not_ge hlt
      have h2 := Nat.sqrt_le' (2 * n)
      have h3 : (2 ^ (m / 2 + 1) + 1) ^ 2 ≤ (Nat.sqrt (2 * n)) ^ 2 := Nat.pow_le_pow_left h1 2
      have h4 : 2 * n ≤ (2 ^ (m / 2 + 1)) ^ 2 := by
        dsimp [n]
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h34 : (2 ^ (m / 2 + 1) + 1) ^ 2 ≤ (2 ^ (m / 2 + 1)) ^ 2 :=
        le_trans h3 (le_trans h2 h4)
      rw [add_sq] at h34
      ring_nf at h34
      omega
    exact_mod_cast hnat
  have hsqrt2n3_le : √((2 * n / 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m / 2 + 1) := by
    have hle : ((2 * n / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_self (2 * n) 3
    exact (Real.sqrt_le_sqrt hle).trans hsqrt_le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2n3_div : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have hnat : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have hreal : 3 * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog2n3_nn : 0 ≤ Real.log ((2 * n / 3 : ℕ) : ℝ) := Real.log_nonneg h2n3_ge1
  have hcheb' : Chebyshev.theta ((2 * n / 3 : ℕ) : ℝ) ≤
      (4 / 3 * (n : ℝ) + 2 * (2 : ℝ) ^ (m / 2 + 1) * (m + 1)) * Real.log 2 := by
    have h1 : Real.log 4 * ((2 * n / 3 : ℕ) : ℝ) ≤ (4 / 3 * (n : ℝ)) * Real.log 2 := by
      rw [hlog4]
      nlinarith
    have h2 : 2 * √((2 * n / 3 : ℕ) : ℝ) * Real.log ((2 * n / 3 : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ (m / 2 + 1) * ((m + 1 : ℝ) * Real.log 2) := by
      have ha : √((2 * n / 3 : ℕ) : ℝ) * Real.log ((2 * n / 3 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (m / 2 + 1) * ((m + 1 : ℝ) * Real.log 2) :=
        mul_le_mul hsqrt2n3_le hlog2n3 hlog2n3_nn (by positivity)
      linarith
    linarith
  have hcomb : ((2 * n : ℕ) : ℝ) * Real.log 2 ≤
      (((primesBetween n).card : ℝ) * (m + 1) +
        (2 : ℝ) ^ (m / 2 + 1) * (m + 1) +
        (4 / 3 * (n : ℝ) + 2 * (2 : ℝ) ^ (m / 2 + 1) * (m + 1)) + (m + 2)) * Real.log 2 := by
    have hA_total := hlog_lb.trans (hsum_le_A.trans hsum_split)
    rw [hpart1, hlog2n] at hA_total
    have hp2 : (Nat.sqrt (2 * n) : ℝ) * ((m + 1 : ℝ) * Real.log 2) ≤
        (2 : ℝ) ^ (m / 2 + 1) * ((m + 1 : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hsqrt_nat_le (by positivity)
    rw [hlog2n] at hpart2
    have hpart2' := hpart2.trans hp2
    have hpart3' := hpart3.trans hcheb'
    linarith
  have hdiv_log2 : ((2 * n : ℕ) : ℝ) ≤
      ((primesBetween n).card : ℝ) * (m + 1) +
        3 * (2 : ℝ) ^ (m / 2 + 1) * (m + 1) + 4 / 3 * (n : ℝ) + (m + 2) := by
    have := le_of_mul_le_mul_right hcomb hlog2_pos
    linarith
  have hn_eq : ((n : ℕ) : ℝ) = (2 : ℝ) ^ m := by dsimp [n]; push_cast; rfl
  rw [Nat.cast_mul, Nat.cast_two, hn_eq] at hdiv_log2
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m / 2 + 1) * ((m : ℝ) + 1) := by positivity
  linarith

private lemma primesBetween_card_nat (m : ℕ) (hm : 5 ≤ m) :
    2 * 2 ^ m ≤ 3 * (primesBetween (2 ^ m)).card * (m + 1) +
      15 * 2 ^ (m / 2 + 1) * (m + 1) + 3 * (m + 2) := by
  have hreal := primesBetween_card_pow2 m hm
  have h3 : 2 * (2 : ℝ) ^ m ≤
      3 * ((primesBetween (2 ^ m)).card : ℝ) * ((m : ℝ) + 1) +
        15 * (2 : ℝ) ^ (m / 2 + 1) * ((m : ℝ) + 1) + 3 * ((m : ℝ) + 2) := by
    linarith
  exact_mod_cast h3

/-! ### Part 2 helpers: Binary representation, pigeonhole, and denominator divisibility -/

private def massNat {N : ℕ} (S : Finset (Fin N)) : ℕ :=
  ∑ j ∈ S, 2 ^ j.val

private lemma massNat_cast {N : ℕ} (S : Finset (Fin N)) :
    (1 + OMA.S_mo_184712.mass S : ℚ) = ((1 + massNat S : ℕ) : ℚ) := by
  unfold OMA.S_mo_184712.mass massNat
  push_cast
  rfl

private lemma massNat_lt {N : ℕ} (S : Finset (Fin N)) : massNat S < 2 ^ N := by
  induction N with
  | zero =>
    have hS : S = ∅ := Subsingleton.elim _ _
    subst hS
    simp [massNat]
  | succ N ih =>
    let S' : Finset (Fin N) := Finset.univ.filter fun j => j.succ ∈ S
    have hsplit : massNat S = (if 0 ∈ S then 1 else 0) + 2 * massNat S' := by
      have hsum_ite : ∑ j : Fin (N + 1), (if j ∈ S then 2 ^ j.val else 0) = massNat S := by
        unfold massNat
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [← hsum_ite, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      have hS'_eq : ∑ x : Fin N, (if x.succ ∈ S then 2 ^ (x.val + 1) else 0) =
          2 * ∑ x ∈ S', 2 ^ x.val := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ']
      rw [hS'_eq]
      rfl
    rw [hsplit, pow_succ']
    have ihS' := ih S'
    split_ifs <;> omega

private lemma massNat_inj {N : ℕ} {S T : Finset (Fin N)} (h : massNat S = massNat T) : S = T := by
  induction N with
  | zero => exact Subsingleton.elim _ _
  | succ N ih =>
    let S' : Finset (Fin N) := Finset.univ.filter fun j => j.succ ∈ S
    let T' : Finset (Fin N) := Finset.univ.filter fun j => j.succ ∈ T
    have split_fn : ∀ U : Finset (Fin (N + 1)),
        massNat U = (if 0 ∈ U then 1 else 0) + 2 * massNat (Finset.univ.filter fun j => j.succ ∈ U) := by
      intro U
      have hsum_ite : ∑ j : Fin (N + 1), (if j ∈ U then 2 ^ j.val else 0) = massNat U := by
        unfold massNat
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [← hsum_ite, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      congr 1
      unfold massNat
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']
    rw [split_fn S, split_fn T] at h
    change (if 0 ∈ S then 1 else 0) + 2 * massNat S' =
        (if 0 ∈ T then 1 else 0) + 2 * massNat T' at h
    have h0 : (0 ∈ S ↔ 0 ∈ T) := by
      by_cases hS0 : 0 ∈ S <;> by_cases hT0 : 0 ∈ T <;>
        simp [hS0, hT0] at h ⊢ <;> omega
    have htail : massNat S' = massNat T' := by split_ifs at h <;> omega
    have hST' : S' = T' := ih htail
    ext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ k =>
      have hk := congrArg (fun U => k ∈ U) hST'
      simpa [S', T'] using hk

private lemma exists_subset_massNat (N x : ℕ) (hx : x < 2 ^ N) :
    ∃ S : Finset (Fin N), massNat S = x := by
  induction N generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    exact ⟨∅, by simp [massNat]⟩
  | succ N ih =>
    have hx2 : x / 2 < 2 ^ N := by rw [pow_succ'] at hx; omega
    obtain ⟨S', hS'⟩ := ih (x / 2) hx2
    let U : Finset (Fin (N + 1)) := S'.image Fin.succ
    have hU : massNat U = 2 * (x / 2) := by
      unfold massNat U
      rw [Finset.sum_image (fun a _ b _ hab => Fin.succ_inj.mp hab)]
      have hterm : ∑ j ∈ S', 2 ^ (j.succ : Fin (N + 1)).val = 2 * ∑ j ∈ S', 2 ^ j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [pow_succ']
      rw [hterm]
      change 2 * massNat S' = 2 * (x / 2)
      rw [hS']
    by_cases hodd : x % 2 = 1
    · refine ⟨insert 0 U, ?_⟩
      have h0not : (0 : Fin (N + 1)) ∉ U := by
        simp only [U, Finset.mem_image]
        rintro ⟨j, _, hj⟩
        exact Fin.succ_ne_zero j hj
      unfold massNat at hU ⊢
      rw [Finset.sum_insert h0not, Fin.val_zero, pow_zero]
      rw [hU]
      omega
    · refine ⟨U, ?_⟩
      rw [hU]
      omega

private lemma last_mem_of_ge {m : ℕ} {S : Finset (Fin (m + 1))} (hge : 2 ^ m ≤ massNat S) :
    Fin.last m ∈ S := by
  by_contra hnot
  have hsub : S ⊆ Finset.univ.erase (Fin.last m) := Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩
  have hle : massNat S ≤ ∑ j ∈ Finset.univ.erase (Fin.last m), 2 ^ j.val :=
    Finset.sum_le_sum_of_subset hsub
  have hcast : ∑ j : Fin m, 2 ^ j.val = ∑ j ∈ Finset.univ.erase (Fin.last m), 2 ^ j.val := by
    refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact Fin.castSucc_injective m hab
    · intro b hb
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hb).1
      exact ⟨j, Finset.mem_univ _, hj⟩
    · intro j _; rfl
  have hlt : ∑ j : Fin m, 2 ^ j.val < 2 ^ m := by
    have := massNat_lt (Finset.univ : Finset (Fin m))
    simpa [massNat] using this
  omega

private lemma pigeonhole_fiber {α : Type*} (s : Finset α) (f : α → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ a ∈ s, f a ∈ Finset.Icc 1 n) :
    ∃ k ∈ Finset.Icc 1 n, s.card ≤ n * (s.filter fun a => f a = k).card := by
  by_contra hnone
  push Not at hnone
  have hsum : ∑ k ∈ Finset.Icc 1 n, (s.filter fun a => f a = k).card = s.card := by
    have hpart := Finset.sum_card_fiberwise_eq_card_filter s (Finset.Icc 1 n) f
    have hflt : s.filter (fun a => f a ∈ Finset.Icc 1 n) = s :=
      Finset.filter_true_of_mem hf
    rw [hflt] at hpart
    exact hpart
  have hstrict : ∑ k ∈ Finset.Icc 1 n, n * (s.filter fun a => f a = k).card <
      ∑ _k ∈ Finset.Icc 1 n, s.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hn) hnone
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hstrict
  have hcard : n + 1 - 1 = n := by omega
  rw [hcard] at hstrict
  have hpos : 0 < n * s.card := by
    by_cases hs0 : s.card = 0
    · simp [hs0] at hstrict
    · exact Nat.mul_pos hn (Nat.pos_of_ne_zero hs0)
  omega

private lemma prime_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) : p ∣ ∏ x ∈ s, f x → ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro h1
    exact absurd h1 hp.not_dvd_one
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x s, h1⟩
    · obtain ⟨y, hy, hy_dvd⟩ := ih h2
      exact ⟨y, Finset.mem_insert_of_mem hy, hy_dvd⟩

private lemma prod_primes_dvd {s : Finset ℕ} {D : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ D) : ∏ p ∈ s, p ∣ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    rw [Finset.prod_insert hp_not]
    have hp_prime : p.Prime := (hs p (Finset.mem_insert_self p s)).1
    have hp_dvd : p ∣ D := (hs p (Finset.mem_insert_self p s)).2
    have hs_dvd : ∏ q ∈ s, q ∣ D := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod hp_prime s id hdvd
      have hq_prime : q.Prime := (hs q (Finset.mem_insert_of_mem hq)).1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hqp
      exact hp_not (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

private lemma prime_dvd_coordAvg_den {m k p : ℕ} (hm : 2 ≤ m) (_hk1 : 1 ≤ k) (hk2 : k ≤ m + 1)
    (hp : p.Prime) (hp_lo : 2 ^ m < p) (hp_hi : p < 2 ^ (m + 1))
    (S₀ : Finset (Fin (m + 1))) (hS₀_card : S₀.card = k) (hS₀_mass : 1 + massNat S₀ = p) :
    p ∣ (OMA.S_mo_184712.coordinateAverage k (Fin.last m)).den := by
  set allK := OMA.S_mo_184712.allOfSize (m + 1) k
  have hS₀_mem : S₀ ∈ allK := by
    simp only [allK, OMA.S_mo_184712.allOfSize, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hS₀_card⟩
  set rest := allK.erase S₀
  have hnot_dvd : ∀ S ∈ rest, ¬ p ∣ 1 + massNat S := by
    intro S hS hdvd
    have hS_ne : S ≠ S₀ := (Finset.mem_erase.mp hS).1
    have hlt_2p : 1 + massNat S < 2 * p := by
      have h1 : massNat S < 2 ^ (m + 1) := massNat_lt S
      omega
    have hpos : 0 < 1 + massNat S := by omega
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t ≠ 0 := by intro ht0; subst ht0; simp at ht
    have ht1 : t = 1 := by
      have : t < 2 := by nlinarith
      omega
    rw [ht1, mul_one] at ht
    have hmass : massNat S = massNat S₀ := by omega
    exact hS_ne (massNat_inj hmass)
  let D : ℕ := ∏ S ∈ rest, (1 + massNat S)
  have hD_pos : 0 < D := Finset.prod_pos fun S _ => by omega
  have hnot_dvd_D : ¬ p ∣ D := by
    intro hdvd
    obtain ⟨S, hS, hSdvd⟩ := prime_dvd_finset_prod hp rest (fun S => 1 + massNat S) hdvd
    exact hnot_dvd S hS hSdvd
  have hdvd_D : ∀ S ∈ rest, (1 + massNat S) ∣ D :=
    fun S hS => Finset.dvd_prod_of_mem _ hS
  let numTerm : Finset (Fin (m + 1)) → ℕ := fun S =>
    if Fin.last m ∈ S then 2 ^ m * (D / (1 + massNat S)) else 0
  let A : ℕ := ∑ S ∈ rest, numTerm S
  have hrest_rat : (∑ S ∈ rest, OMA.S_mo_184712.candidate S (Fin.last m)) * (D : ℚ) = (A : ℚ) := by
    rw [Finset.sum_mul]
    push_cast [A]
    refine Finset.sum_congr rfl fun S hS => ?_
    unfold OMA.S_mo_184712.candidate numTerm
    by_cases hmS : Fin.last m ∈ S
    · simp only [hmS, ↓reduceIte, Fin.val_last]
      rw [massNat_cast]
      have hdvd : (1 + massNat S) ∣ D := hdvd_D S hS
      have hD_eq : ((D : ℕ) : ℚ) = ((1 + massNat S : ℕ) : ℚ) * ((D / (1 + massNat S) : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hne : ((1 + massNat S : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hD_eq]
      field_simp [hne]
      push_cast
      ring
    · simp [hmS]
  have hS₀_last : Fin.last m ∈ S₀ := last_mem_of_ge (by omega : 2 ^ m ≤ massNat S₀)
  have hS₀_rat : OMA.S_mo_184712.candidate S₀ (Fin.last m) * (D : ℚ) =
      ((2 ^ m * D : ℕ) : ℚ) / (p : ℚ) := by
    unfold OMA.S_mo_184712.candidate
    simp only [hS₀_last, ↓reduceIte, Fin.val_last]
    rw [massNat_cast, hS₀_mass]
    push_cast
    ring
  have hsum_all : ∑ S ∈ allK, OMA.S_mo_184712.candidate S (Fin.last m) =
      OMA.S_mo_184712.candidate S₀ (Fin.last m) +
        ∑ S ∈ rest, OMA.S_mo_184712.candidate S (Fin.last m) :=
    (Finset.add_sum_erase allK _ hS₀_mem).symm
  set q := OMA.S_mo_184712.coordinateAverage k (Fin.last m)
  have hq_def : q * (allK.card : ℚ) = ∑ S ∈ allK, OMA.S_mo_184712.candidate S (Fin.last m) := by
    have hcard_pos : 0 < allK.card := by
      dsimp [allK]
      unfold OMA.S_mo_184712.allOfSize
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hk2
    have hcard_ne : (allK.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
    unfold q OMA.S_mo_184712.coordinateAverage
    change ((∑ S ∈ allK, OMA.S_mo_184712.candidate S (Fin.last m)) / (allK.card : ℚ)) *
      (allK.card : ℚ) = _
    field_simp [hcard_ne]
  have hmul_D : q * ((allK.card * D : ℕ) : ℚ) = ((2 ^ m * D + p * A : ℕ) : ℚ) / (p : ℚ) := by
    calc
      q * ((allK.card * D : ℕ) : ℚ) = (q * (allK.card : ℚ)) * (D : ℚ) := by push_cast; ring
      _ = (OMA.S_mo_184712.candidate S₀ (Fin.last m) +
            ∑ S ∈ rest, OMA.S_mo_184712.candidate S (Fin.last m)) * (D : ℚ) := by rw [hq_def, hsum_all]
      _ = OMA.S_mo_184712.candidate S₀ (Fin.last m) * (D : ℚ) +
            (∑ S ∈ rest, OMA.S_mo_184712.candidate S (Fin.last m)) * (D : ℚ) := add_mul _ _ _
      _ = ((2 ^ m * D : ℕ) : ℚ) / (p : ℚ) + (A : ℚ) := by rw [hS₀_rat, hrest_rat]
      _ = ((2 ^ m * D + p * A : ℕ) : ℚ) / (p : ℚ) := by
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hp_ne]
        push_cast
        ring
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hq_nonneg : 0 ≤ q := by
    unfold q OMA.S_mo_184712.coordinateAverage
    refine div_nonneg (Finset.sum_nonneg fun S _ => ?_) (by positivity)
    unfold OMA.S_mo_184712.candidate
    split_ifs with h
    · exact div_nonneg (by positivity) (le_of_lt (one_add_mass_pos S))
    · exact le_rfl
  have hq_num_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
  set numNat : ℕ := q.num.toNat
  have hq_num_cast : (q.num : ℚ) = (numNat : ℚ) := by
    have := Int.toNat_of_nonneg hq_num_nn
    exact_mod_cast this.symm
  have hq_eq_nat : q = (numNat : ℚ) / (q.den : ℚ) := by
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := hq_eq.symm
      _ = (numNat : ℚ) / (q.den : ℚ) := by rw [hq_num_cast]
  have hcross_q : ((numNat * (p * (allK.card * D)) : ℕ) : ℚ) =
      ((q.den * (2 ^ m * D + p * A) : ℕ) : ℚ) := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 := congrArg (fun x => x * (q.den : ℚ) * (p : ℚ)) hmul_D
    rw [hq_eq_nat] at h1
    field_simp [hden_ne, hp_ne] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hcross : numNat * (p * (allK.card * D)) = q.den * (2 ^ m * D + p * A) := by
    exact_mod_cast hcross_q
  have hp_dvd_rhs : p ∣ q.den * (2 ^ m * D + p * A) := by
    rw [← hcross]
    exact ⟨numNat * (allK.card * D), by ring⟩
  rcases hp.dvd_mul.mp hp_dvd_rhs with hden_dvd | hnum_dvd
  · exact hden_dvd
  · exfalso
    have hp_dvd_2D : p ∣ 2 ^ m * D := (Nat.dvd_add_left ⟨A, rfl⟩).mp hnum_dvd
    rcases hp.dvd_mul.mp hp_dvd_2D with h2m | hD
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h2m
      have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      have h2_lt : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      omega
    · exact hnot_dvd_D hD

private lemma two_pow_beats_linear (A B : ℕ) : ∃ t ≥ B, A * (t + 1) < 2 ^ t := by
  have hsq : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht with h5 | hgt
      · cases h5; decide
      · have ih' := ih (by omega)
        rw [pow_succ']
        nlinarith
  refine ⟨max B (max 5 (2 * A + 2)), le_max_left _ _, ?_⟩
  set t := max B (max 5 (2 * A + 2))
  have ht5 : 5 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have htA : 2 * A + 2 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : A * (t + 1) ≤ t * t := by nlinarith
  exact lt_of_le_of_lt h1 (hsq t ht5)

end OMA.P_mo_184712

/-- Proves both parts of `OMA.S_mo_184712.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_184712.main := by
  refine ⟨OMA.P_mo_184712.normalEq_iff, ?_⟩
  intro C d N
  obtain ⟨t, htB, ht_pow⟩ :=
    OMA.P_mo_184712.two_pow_beats_linear (3 * (C + 1) * (d + 8)) (max N 10)
  have htN : N ≤ t := le_trans (le_max_left _ _) htB
  have ht10 : 10 ≤ t := le_trans (le_max_right _ _) htB
  let m : ℕ := (d + 8) * t
  have hm_ge_N : N ≤ m := le_trans htN (Nat.le_mul_of_pos_left t (by omega))
  have hm40 : 40 ≤ m := by
    have : 8 * 10 ≤ (d + 8) * t := Nat.mul_le_mul (by omega) ht10
    omega
  have hm5 : 5 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hpoly_lt : 3 * (C + 1) * (m + 2) ^ (d + 3) < 2 ^ m := by
    have hm2_le : m + 2 ≤ (d + 8) * (t + 1) := by dsimp [m]; nlinarith
    have hpow1 : (m + 2) ^ (d + 3) ≤ ((d + 8) * (t + 1)) ^ (d + 3) :=
      Nat.pow_le_pow_left hm2_le _
    have hpow2 : 3 * (C + 1) * ((d + 8) * (t + 1)) ^ (d + 3) ≤
        (3 * (C + 1) * (d + 8) * (t + 1)) ^ (d + 3) := by
      calc
        3 * (C + 1) * ((d + 8) * (t + 1)) ^ (d + 3)
            ≤ (3 * (C + 1)) ^ (d + 3) * ((d + 8) * (t + 1)) ^ (d + 3) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
        _ = (3 * (C + 1) * ((d + 8) * (t + 1))) ^ (d + 3) := (Nat.mul_pow _ _ _).symm
        _ = (3 * (C + 1) * (d + 8) * (t + 1)) ^ (d + 3) := by ring_nf
    have hpow3 : (3 * (C + 1) * (d + 8) * (t + 1)) ^ (d + 3) < (2 ^ t) ^ (d + 3) := by
      have hmul : 3 * (C + 1) * (d + 8) * (t + 1) < 2 ^ t := by
        simpa [mul_assoc] using ht_pow
      exact Nat.pow_lt_pow_left hmul (by omega)
    have hpow4 : (2 ^ t) ^ (d + 3) ≤ 2 ^ m := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [m]; nlinarith)
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hpow1) hpow2) (lt_of_lt_of_le hpow3 hpow4)
  have htail_le : 15 * 2 ^ (m / 2 + 1) * (m + 1) + 3 * (m + 2) ≤ 2 ^ m := by
    have h15 : 15 * (m + 1) ≤ (m + 2) ^ 3 := by
      have hsq : 15 ≤ (m + 2) ^ 2 := by nlinarith
      calc
        15 * (m + 1) ≤ (m + 2) ^ 2 * (m + 2) := Nat.mul_le_mul hsq (by omega)
        _ = (m + 2) ^ 3 := by ring
    have h3_le : 3 * (m + 2) ≤ 2 ^ (m / 2 + 1) * (m + 2) ^ 3 := by
      have h2pow_pos : 1 ≤ 2 ^ (m / 2 + 1) := Nat.one_le_pow _ _ (by decide)
      have hsq : 3 ≤ (m + 2) ^ 2 := by nlinarith
      calc
        3 * (m + 2) ≤ (m + 2) ^ 2 * (m + 2) := Nat.mul_le_mul_right _ hsq
        _ = 1 * (m + 2) ^ 3 := by ring
        _ ≤ 2 ^ (m / 2 + 1) * (m + 2) ^ 3 := Nat.mul_le_mul_right _ h2pow_pos
    have hdouble : 2 ^ (m / 2 + 1) * (m + 2) ^ 3 + 3 * (m + 2) ≤
        2 * (2 ^ (m / 2 + 1) * (m + 2) ^ 3) := by omega
    have hhalf2 : 2 * (2 ^ (m / 2 + 1) * (m + 2) ^ 3) ≤ 2 ^ m := by
      have hm8t : 8 * t ≤ m := by
        dsimp [m]
        exact Nat.mul_le_mul_right t (by omega)
      have hm_sub : 3 * t ≤ m - (m / 2 + 2) := by omega
      have hm2_cube : (m + 2) ^ 3 ≤ 2 ^ (3 * t) := by
        have hm2_le : m + 2 ≤ (d + 8) * (t + 1) := by dsimp [m]; nlinarith
        have h1 : (m + 2) ^ 3 ≤ (3 * (C + 1) * (d + 8) * (t + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by nlinarith) 3
        have h2 : (3 * (C + 1) * (d + 8) * (t + 1)) ^ 3 ≤ (2 ^ t) ^ 3 := by
          have hmul : 3 * (C + 1) * (d + 8) * (t + 1) < 2 ^ t := by
            simpa [mul_assoc] using ht_pow
          exact Nat.pow_le_pow_left hmul.le 3
        rw [← pow_mul, mul_comm t 3] at h2
        exact le_trans h1 h2
      have h2m_sum : 1 + (m / 2 + 1 + (m - (m / 2 + 2))) ≤ m := by omega
      calc
        2 * (2 ^ (m / 2 + 1) * (m + 2) ^ 3)
            ≤ 2 * (2 ^ (m / 2 + 1) * 2 ^ (m - (m / 2 + 2))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (le_trans hm2_cube (Nat.pow_le_pow_right (by decide) hm_sub)))
        _ = 2 ^ (1 + (m / 2 + 1 + (m - (m / 2 + 2)))) := by
          simp only [pow_add, pow_one]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h2m_sum
    calc
      15 * 2 ^ (m / 2 + 1) * (m + 1) + 3 * (m + 2)
          = 2 ^ (m / 2 + 1) * (15 * (m + 1)) + 3 * (m + 2) := by ring
      _ ≤ 2 ^ (m / 2 + 1) * (m + 2) ^ 3 + 3 * (m + 2) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h15) _
      _ ≤ 2 ^ m := le_trans hdouble hhalf2
  have hP_card := OMA.P_mo_184712.primesBetween_card_nat m hm5
  have hP_lb : 2 ^ m ≤ 3 * (OMA.P_mo_184712.primesBetween (2 ^ m)).card * (m + 1) := by omega
  let pickS : ℕ → Finset (Fin (m + 1)) := fun p =>
    if hp : p ∈ OMA.P_mo_184712.primesBetween (2 ^ m) then
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := hp_mem.2
      have hp_lo : 2 ^ m < p := (Finset.mem_Ioc.mp hp_mem.1).1
      have hp_le : p ≤ 2 ^ (m + 1) := by simpa [pow_succ'] using (Finset.mem_Ioc.mp hp_mem.1).2
      have hp_lt : p < 2 ^ (m + 1) := by
        refine lt_of_le_of_ne hp_le ?_
        intro heq
        have hdvd2 : p ∣ 2 ^ (m + 1) := by rw [heq]
        have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow hdvd2)
        have h2m : 4 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm2)
        omega
      Classical.choose (OMA.P_mo_184712.exists_subset_massNat (m + 1) (p - 1) (by omega))
    else ∅
  have hpick_spec : ∀ p ∈ OMA.P_mo_184712.primesBetween (2 ^ m),
      1 + OMA.P_mo_184712.massNat (pickS p) = p ∧
      (pickS p).card ∈ Finset.Icc 1 (m + 1) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp_mem.2
    have hp_lo : 2 ^ m < p := (Finset.mem_Ioc.mp hp_mem.1).1
    have hp_le : p ≤ 2 ^ (m + 1) := by simpa [pow_succ'] using (Finset.mem_Ioc.mp hp_mem.1).2
    have hp_lt : p < 2 ^ (m + 1) := by
      refine lt_of_le_of_ne hp_le ?_
      intro heq
      have hdvd2 : p ∣ 2 ^ (m + 1) := by rw [heq]
      have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow hdvd2)
      have h2m : 4 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm2)
      omega
    have hspec := Classical.choose_spec (OMA.P_mo_184712.exists_subset_massNat (m + 1) (p - 1) (by omega))
    have hmass : OMA.P_mo_184712.massNat (pickS p) = p - 1 := by
      dsimp [pickS]
      rw [dif_pos hp]
      exact hspec
    have hp1 : 1 ≤ p := hp_prime.one_lt.le
    have hne : pickS p ≠ ∅ := by
      intro hemp
      rw [hemp, OMA.P_mo_184712.massNat] at hmass
      simp at hmass
      have h2m : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm2)
      omega
    have hcard_pos : 1 ≤ (pickS p).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hcard_le : (pickS p).card ≤ m + 1 := by
      simpa using Finset.card_le_univ (pickS p)
    exact ⟨by omega, Finset.mem_Icc.mpr ⟨hcard_pos, hcard_le⟩⟩
  obtain ⟨k, hk_mem, hk_pig⟩ := OMA.P_mo_184712.pigeonhole_fiber
    (OMA.P_mo_184712.primesBetween (2 ^ m)) (fun p => (pickS p).card) (by omega)
    (fun p hp => (hpick_spec p hp).2)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hk2 : k ≤ m + 1 := (Finset.mem_Icc.mp hk_mem).2
  set Q := (OMA.P_mo_184712.primesBetween (2 ^ m)).filter fun p => (pickS p).card = k
  have hQ_lb : 2 ^ m ≤ 3 * Q.card * (m + 1) ^ 2 := by
    calc
      2 ^ m ≤ 3 * (OMA.P_mo_184712.primesBetween (2 ^ m)).card * (m + 1) := hP_lb
      _ ≤ 3 * ((m + 1) * Q.card) * (m + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hk_pig)
      _ = 3 * Q.card * (m + 1) ^ 2 := by ring
  set den := (OMA.S_mo_184712.coordinateAverage k (Fin.last m)).den
  have hden_pos : 0 < den := (OMA.S_mo_184712.coordinateAverage k (Fin.last m)).pos
  have hdvd_all : ∀ p ∈ Q, p.Prime ∧ p ∣ den := by
    intro p hpQ
    have hp_mem := (Finset.mem_filter.mp hpQ).1
    have hcard_p : (pickS p).card = k := (Finset.mem_filter.mp hpQ).2
    have hp_f := Finset.mem_filter.mp hp_mem
    have hp_prime : p.Prime := hp_f.2
    have hp_lo : 2 ^ m < p := (Finset.mem_Ioc.mp hp_f.1).1
    have hp_le : p ≤ 2 ^ (m + 1) := by simpa [pow_succ'] using (Finset.mem_Ioc.mp hp_f.1).2
    have hp_lt : p < 2 ^ (m + 1) := by
      refine lt_of_le_of_ne hp_le ?_
      intro heq
      have hdvd2 : p ∣ 2 ^ (m + 1) := by rw [heq]
      have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow hdvd2)
      have h2m : 4 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm2)
      omega
    exact ⟨hp_prime, OMA.P_mo_184712.prime_dvd_coordAvg_den hm2 hk1 hk2 hp_prime hp_lo hp_lt
      (pickS p) hcard_p (hpick_spec p hp_mem).1⟩
  have hprod_dvd : ∏ p ∈ Q, p ∣ den := OMA.P_mo_184712.prod_primes_dvd hdvd_all
  have hprod_le_den : ∏ p ∈ Q, p ≤ den := Nat.le_of_dvd hden_pos hprod_dvd
  have hpow_le_prod : (2 ^ m) ^ Q.card ≤ ∏ p ∈ Q, p := by
    have hterm : ∀ p ∈ Q, 2 ^ m ≤ p := fun p hpQ =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpQ).1).1).1.le
    calc
      (2 ^ m) ^ Q.card = ∏ _p ∈ Q, 2 ^ m := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod' hterm
  have hpow_le_den : 2 ^ (m * Q.card) ≤ den := by
    rw [pow_mul]
    exact le_trans hpow_le_prod hprod_le_den
  have hlog_ge : m * Q.card ≤ Nat.log2 den := by
    by_contra hlt
    have hlt' : Nat.log2 den < m * Q.card := Nat.lt_of_not_ge hlt
    have hden_lt : den < 2 ^ (m * Q.card) :=
      (Nat.log2_lt (ne_of_gt hden_pos)).mp hlt'
    omega
  have hC_lt_mQ : C * (m + 2) ^ d < m * Q.card := by
    have hstep1 : 3 * (m + 1) ^ 2 * (C * (m + 2) ^ d) ≤ 3 * (C + 1) * (m + 2) ^ (d + 3) := by
      have hm1 : m + 1 ≤ m + 2 := by omega
      have hsq : (m + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left hm1 2
      have hc : C ≤ C + 1 := by omega
      calc
        3 * (m + 1) ^ 2 * (C * (m + 2) ^ d) ≤ 3 * (m + 2) ^ 2 * ((C + 1) * (m + 2) ^ d) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hsq) (Nat.mul_le_mul_right _ hc)
        _ = 3 * (C + 1) * ((m + 2) ^ d * (m + 2) ^ 2) := by ring
        _ ≤ 3 * (C + 1) * ((m + 2) ^ d * (m + 2) ^ 3) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
        _ = 3 * (C + 1) * (m + 2) ^ (d + 3) := by rw [← pow_add]
    have hstep2 : 3 * (m + 1) ^ 2 * (C * (m + 2) ^ d) < 3 * Q.card * (m + 1) ^ 2 :=
      lt_of_le_of_lt hstep1 (lt_of_lt_of_le hpoly_lt hQ_lb)
    have hQ_gt : C * (m + 2) ^ d < Q.card := by
      have hrew : 3 * Q.card * (m + 1) ^ 2 = 3 * (m + 1) ^ 2 * Q.card := by ring
      rw [hrew] at hstep2
      exact Nat.lt_of_mul_lt_mul_left hstep2
    have hQ_le_mQ : Q.card ≤ m * Q.card := Nat.le_mul_of_pos_left Q.card (by omega)
    exact lt_of_lt_of_le hQ_gt hQ_le_mQ
  exact ⟨m, hm_ge_N, k, hk1, hk2, lt_of_lt_of_le hC_lt_mQ (Nat.le_trans hlog_ge (Nat.le_succ _))⟩
