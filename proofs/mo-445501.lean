import OMAStatements.S_mo_445501

open OMA.S_mo_445501

namespace OMA.P_mo_445501

noncomputable section

private lemma hClass_pow_succ_eq_zero (r : ℕ) : (hClass r) ^ (r + 1) = 0 := by
  change (Ideal.Quotient.mk (koszulIdeal r) Polynomial.X) ^ (r + 1) = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private lemma hClass_pow_eq_zero_of_gt {r k : ℕ} (hk : r < k) : (hClass r) ^ k = 0 := by
  have hle : r + 1 ≤ k := hk
  rw [← Nat.add_sub_of_le hle, pow_add, hClass_pow_succ_eq_zero, zero_mul]

private lemma geom_sum_mul_one_sub {R : Type} [CommRing R] (x : R) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, x ^ j) * (1 - x) = 1 - x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub x k, mul_sub, mul_one, ← pow_succ]
    rw [sub_add_sub_cancel]

private lemma O_one_mul_O_minus_one (r : ℕ) : O_one r * O_minus_one r = 1 := by
  rw [O_one, O_minus_one, geom_sum_mul_one_sub, hClass_pow_succ_eq_zero, sub_zero]

private def O_one_unit (r : ℕ) : (K0Proj r)ˣ where
  val := O_one r
  inv := O_minus_one r
  val_inv := O_one_mul_O_minus_one r
  inv_val := (mul_comm _ _).trans (O_one_mul_O_minus_one r)

private lemma lineBundleClass_eq_zpow (r : ℕ) :
    ∀ a : ℤ, lineBundleClass r a = ((O_one_unit r ^ a : (K0Proj r)ˣ) : K0Proj r)
  | Int.ofNat k => by
    change (O_one r) ^ k = ((O_one_unit r ^ (k : ℤ) : (K0Proj r)ˣ) : K0Proj r)
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  | Int.negSucc k => by
    change (O_minus_one r) ^ (k + 1) = ((O_one_unit r ^ Int.negSucc k : (K0Proj r)ˣ) : K0Proj r)
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

private lemma lineBundleClass_add (r : ℕ) (a b : ℤ) :
    lineBundleClass r (a + b) = lineBundleClass r a * lineBundleClass r b := by
  rw [lineBundleClass_eq_zpow, lineBundleClass_eq_zpow, lineBundleClass_eq_zpow,
    zpow_add, Units.val_mul]

private lemma lineBundleClass_neg_nat (r : ℕ) (j : ℕ) :
    lineBundleClass r (-(j : ℤ)) = (O_minus_one r) ^ j := by
  cases j with
  | zero =>
    change (O_one r) ^ 0 = (O_minus_one r) ^ 0
    rw [pow_zero, pow_zero]
  | succ k =>
    change lineBundleClass r (Int.negSucc k) = (O_minus_one r) ^ (k + 1)
    rfl

private lemma koszul_relation (r : ℕ) (a : ℤ) :
    ∑ j ∈ Finset.range (r + 2),
      ((-1 : ℤ) ^ j * (Nat.choose (r + 1) j : ℤ)) • lineBundleClass r (a - j) = 0 := by
  have hterm : ∀ j : ℕ,
      ((-1 : ℤ) ^ j * (Nat.choose (r + 1) j : ℤ)) • lineBundleClass r (a - j) =
        lineBundleClass r a * ((-O_minus_one r) ^ j * (1 : K0Proj r) ^ (r + 1 - j) *
          (Nat.choose (r + 1) j : K0Proj r)) := by
    intro j
    rw [sub_eq_add_neg, lineBundleClass_add, lineBundleClass_neg_nat, one_pow, mul_one,
      neg_eq_neg_one_mul (O_minus_one r), mul_pow, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [mul_comm (lineBundleClass r a) ((O_minus_one r) ^ j), ← mul_assoc,
      mul_comm _ (lineBundleClass r a), mul_right_comm ((-1 : K0Proj r) ^ j)]
  simp_rw [hterm, ← Finset.mul_sum, ← add_pow]
  have hbase : (-O_minus_one r) + (1 : K0Proj r) = hClass r := by
    rw [O_minus_one, neg_sub, sub_add_cancel]
  rw [hbase, hClass_pow_succ_eq_zero, mul_zero]

private lemma mk_eq_sum_hClass (r : ℕ) (p : Polynomial ℤ) :
    Ideal.Quotient.mk (koszulIdeal r) p =
      ∑ i ∈ Finset.range (r + 1), p.coeff i • (hClass r) ^ i := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_add, add_smul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    by_cases hn : n ≤ r
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, zsmul_eq_mul]
        change Ideal.Quotient.mk (koszulIdeal r) (Polynomial.C a) * (hClass r) ^ n =
          (a : K0Proj r) * (hClass r) ^ n
        rw [show Polynomial.C a = (a : Polynomial ℤ) from rfl, map_intCast]
      · intro i _ hin
        rw [Polynomial.coeff_C_mul_X_pow, if_neg hin, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
    · have hgt : r < n := Nat.lt_of_not_ge hn
      change Ideal.Quotient.mk (koszulIdeal r) (Polynomial.C a) * (hClass r) ^ n = _
      rw [hClass_pow_eq_zero_of_gt hgt, mul_zero]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ n := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne, zero_smul]

private lemma hilbertPoly_hClass_pow (r i t : ℕ) (hi : i ≤ r) :
    hilbertPoly r ((hClass r) ^ i) t = (Nat.choose (t + (r - i)) (r - i) : ℤ) := by
  have hmk : (hClass r) ^ i = Ideal.Quotient.mk (koszulIdeal r) (Polynomial.X ^ i) := by
    rw [hClass, map_pow]
  rw [hmk]
  change ∑ k ∈ Finset.range (r + 1),
    (Polynomial.X ^ i : Polynomial ℤ).coeff k * (Nat.choose (t + (r - k)) (r - k) : ℤ) =
    (Nat.choose (t + (r - i)) (r - i) : ℤ)
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_X_pow_self, one_mul]
  · intro k _ hki
    rw [Polynomial.coeff_X_pow, if_neg hki, zero_mul]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'

private lemma sum_range_choose_sub (t : ℕ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (Nat.choose (t + (k - j)) (k - j) : ℤ) =
      (Nat.choose (t + 1 + k) k : ℤ)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ']
    have hsub : ∀ j : ℕ, k + 1 - (j + 1) = k - j := fun j => Nat.succ_sub_succ k j
    simp_rw [hsub]
    rw [sum_range_choose_sub t k, Nat.sub_zero]
    rw [show t + (k + 1) = t + 1 + k by omega, show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega]
    exact_mod_cast (Nat.choose_succ_succ (t + 1 + k) k).symm

private lemma hilbertPoly_O_one_mul (r : ℕ) (x : K0Proj r) (t : ℕ) :
    hilbertPoly r (O_one r * x) t = hilbertPoly r x (t + 1) := by
  induction x using Submodule.Quotient.induction_on with
  | H p =>
    change hilbertPoly r (O_one r * Ideal.Quotient.mk (koszulIdeal r) p) t =
      hilbertPoly r (Ideal.Quotient.mk (koszulIdeal r) p) (t + 1)
    rw [mk_eq_sum_hClass r p, Finset.mul_sum, map_sum, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_smul_comm, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
    congr 1
    rw [hilbertPoly_hClass_pow r i (t + 1) hir, O_one, Finset.sum_mul]
    simp_rw [← pow_add]
    have hle : r - i + 1 ≤ r + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · rw [map_sum]
      simp only [Finset.sum_apply]
      have hterm : ∀ j ∈ Finset.range (r - i + 1),
          hilbertPoly r ((hClass r) ^ (j + i)) t =
            (Nat.choose (t + (r - i - j)) (r - i - j) : ℤ) := by
        intro j hj
        have hj' : j + i ≤ r := by
          have := Finset.mem_range.mp hj
          omega
        rw [hilbertPoly_hClass_pow r (j + i) t hj']
        have hsub : r - (j + i) = r - i - j := by omega
        rw [hsub]
      rw [Finset.sum_congr rfl hterm, sum_range_choose_sub t (r - i)]
    · intro j _ hj
      have hgt : r < j + i := by
        have := Finset.mem_range.not.mp hj
        omega
      exact hClass_pow_eq_zero_of_gt hgt

private lemma hilbertPoly_lineBundle_mul (r : ℕ) (x : K0Proj r) :
    ∀ (a t : ℕ), hilbertPoly r (lineBundleClass r a * x) t = hilbertPoly r x (t + a)
  | 0, t => by
    change hilbertPoly r ((O_one r) ^ 0 * x) t = hilbertPoly r x (t + 0)
    rw [pow_zero, one_mul, Nat.add_zero]
  | a + 1, t => by
    have hstep : lineBundleClass r (a + 1 : ℕ) = lineBundleClass r a * O_one r := by
      change (O_one r) ^ (a + 1) = (O_one r) ^ a * O_one r
      exact pow_succ (O_one r) a
    rw [hstep, mul_assoc, hilbertPoly_lineBundle_mul r (O_one r * x) a t,
      hilbertPoly_O_one_mul, Nat.add_assoc, Nat.add_comm a 1]

private lemma binom_basis_linear_indep :
    ∀ (k : ℕ) (a : ℕ → ℤ) (t0 : ℕ),
      (∀ t : ℕ, ∑ d ∈ Finset.range k, a d * (Nat.choose (t + t0 + d) d : ℤ) = 0) →
      ∀ d < k, a d = 0
  | 0, _, _, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | k + 1, a, t0, h, d, hd => by
    have hdiff : ∀ t : ℕ,
        ∑ d' ∈ Finset.range k, a (d' + 1) * (Nat.choose (t + (t0 + 1) + d') d' : ℤ) = 0 := by
      intro t
      have h1 := h (t + 1)
      have h0 := h t
      have hsub :
          (∑ j ∈ Finset.range (k + 1), a j * (Nat.choose (t + 1 + t0 + j) j : ℤ)) -
            (∑ j ∈ Finset.range (k + 1), a j * (Nat.choose (t + t0 + j) j : ℤ)) = 0 := by
        rw [h1, h0, sub_self]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_succ'] at hsub
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self, add_zero] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [← mul_sub]
      congr 1
      have hchoose : Nat.choose (t + 1 + t0 + (d' + 1)) (d' + 1) =
          Nat.choose (t + t0 + (d' + 1)) (d' + 1) + Nat.choose (t + (t0 + 1) + d') d' := by
        rw [show t + 1 + t0 + (d' + 1) = (t + t0 + d' + 1) + 1 by omega,
          show t + t0 + (d' + 1) = t + t0 + d' + 1 by omega,
          show t + (t0 + 1) + d' = t + t0 + d' + 1 by omega]
        rw [Nat.choose_succ_succ, Nat.add_comm]
      have hchooseZ : (Nat.choose (t + 1 + t0 + (d' + 1)) (d' + 1) : ℤ) =
          (Nat.choose (t + t0 + (d' + 1)) (d' + 1) : ℤ) + (Nat.choose (t + (t0 + 1) + d') d' : ℤ) := by
        exact_mod_cast hchoose
      omega
    have hsucc : ∀ d' < k, a (d' + 1) = 0 := binom_basis_linear_indep k (fun d' => a (d' + 1)) (t0 + 1) hdiff
    cases d with
    | zero =>
      have h0 := h 0
      rw [Finset.sum_range_succ'] at h0
      have hrest : ∑ d' ∈ Finset.range k, a (d' + 1) * (Nat.choose (0 + t0 + (d' + 1)) (d' + 1) : ℤ) = 0 :=
        Finset.sum_eq_zero fun d' hd' => by rw [hsucc d' (Finset.mem_range.mp hd'), zero_mul]
      rw [hrest, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
      exact h0
    | succ d' =>
      exact hsucc d' (Nat.lt_of_succ_lt_succ hd)

private lemma hilbertPoly_injective (r : ℕ) : Function.Injective (hilbertPoly r) := by
  intro x y hxy
  have hzero : hilbertPoly r (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  suffices h : x - y = 0 from sub_eq_zero.mp h
  generalize hz : x - y = z at hzero ⊢
  induction z using Submodule.Quotient.induction_on with
  | H p =>
    change hilbertPoly r (Ideal.Quotient.mk (koszulIdeal r) p) = 0 at hzero
    change Ideal.Quotient.mk (koszulIdeal r) p = 0
    rw [mk_eq_sum_hClass r p] at hzero ⊢
    have hsum : ∀ t : ℕ,
        ∑ d ∈ Finset.range (r + 1), p.coeff (r - d) * (Nat.choose (t + 0 + d) d : ℤ) = 0 := by
      intro t
      have ht := congrFun hzero t
      rw [map_sum] at ht
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
      have hrew : ∑ i ∈ Finset.range (r + 1), p.coeff i * hilbertPoly r ((hClass r) ^ i) t =
          ∑ i ∈ Finset.range (r + 1), p.coeff i * (Nat.choose (t + (r - i)) (r - i) : ℤ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hilbertPoly_hClass_pow r i t (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [hrew] at ht
      rw [← ht]
      refine Finset.sum_nbij (fun d => r - d) ?_ ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp at heq
        have h1 := Finset.mem_range.mp hd₁
        have h2 := Finset.mem_range.mp hd₂
        omega
      · intro i hi
        refine ⟨r - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), ?_⟩
        dsimp
        have := Finset.mem_range.mp hi
        omega
      · intro d hd
        have := Finset.mem_range.mp hd
        rw [Nat.add_zero, show r - (r - d) = d by omega]
    have hcoeff := binom_basis_linear_indep (r + 1) (fun d => p.coeff (r - d)) 0 hsum
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hc : p.coeff i = 0 := by
      have h1 := hcoeff (r - i) (by omega)
      rwa [show r - (r - i) = i by omega] at h1
    rw [hc, zero_smul]

private def segreCoeff (p q d : ℕ) : ℤ :=
  if d ≤ p + q then
    (-1 : ℤ) ^ (p + q - d) * (Nat.choose d p : ℤ) * (Nat.choose p (p + q - d) : ℤ)
  else 0

private lemma segreCoeff_recurrence (p q d : ℕ) :
    segreCoeff (p + 1) (q + 1) (d + 1) =
      segreCoeff p (q + 1) d + segreCoeff (p + 1) q d - segreCoeff p q d := by
  by_cases h1 : d ≤ p + q
  · have h2 : d + 1 ≤ (p + 1) + (q + 1) := by omega
    have h3 : d ≤ p + (q + 1) := by omega
    have h4 : d ≤ (p + 1) + q := by omega
    simp only [segreCoeff, h1, h2, h3, h4, ↓reduceIte]
    have hs1 : (p + 1) + (q + 1) - (d + 1) = (p + q - d) + 1 := by omega
    have hs2 : p + (q + 1) - d = (p + q - d) + 1 := by omega
    have hs3 : (p + 1) + q - d = (p + q - d) + 1 := by omega
    rw [hs1, hs2, hs3]
    set s := p + q - d
    have hp1 : (Nat.choose (p + 1) (s + 1) : ℤ) = (Nat.choose p s : ℤ) + (Nat.choose p (s + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ p s
    have hp2 : (Nat.choose (d + 1) (p + 1) : ℤ) = (Nat.choose d p : ℤ) + (Nat.choose d (p + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ d p
    rw [pow_succ (-1 : ℤ) s, hp2, hp1]
    have hneg : ∀ x : ℤ, x * (-1 : ℤ) = -x := fun x => by rw [mul_neg, mul_one]
    simp only [hneg, neg_mul, add_mul, mul_add]
    omega
  · by_cases h2 : d = p + q + 1
    · subst h2
      have ha : ¬ (p + q + 1 ≤ p + q) := by omega
      have hb : p + q + 1 + 1 ≤ (p + 1) + (q + 1) := by omega
      have hc : p + q + 1 ≤ p + (q + 1) := by omega
      have hd : p + q + 1 ≤ (p + 1) + q := by omega
      simp only [segreCoeff, ha, hb, hc, hd, ↓reduceIte, sub_zero]
      have hs1 : (p + 1) + (q + 1) - (p + q + 1 + 1) = 0 := by omega
      have hs2 : p + (q + 1) - (p + q + 1) = 0 := by omega
      have hs3 : (p + 1) + q - (p + q + 1) = 0 := by omega
      rw [hs1, hs2, hs3, pow_zero]
      simp only [one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_succ_succ (p + q + 1) p
    · have ha : ¬ (d + 1 ≤ (p + 1) + (q + 1)) := by omega
      have hb : ¬ (d ≤ p + (q + 1)) := by omega
      have hc : ¬ (d ≤ (p + 1) + q) := by omega
      simp only [segreCoeff, h1, ha, hb, hc, ↓reduceIte, add_zero, sub_zero]

private lemma sum_segreCoeff_eq_one :
    ∀ (s p q : ℕ), p + q = s → ∑ d ∈ Finset.range (p + q + 1), segreCoeff p q d = 1
  | _, 0, q, _ => by
    rw [Nat.zero_add, Finset.sum_eq_single q]
    · simp [segreCoeff]
    · intro d hd hne
      have hle : d ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hqd : q - d = (q - d - 1) + 1 := by omega
      simp only [segreCoeff, Nat.zero_add, hle, ↓reduceIte]
      rw [hqd, Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
    · intro hq
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq
  | _, p + 1, 0, _ => by
    rw [Nat.add_zero, Finset.sum_eq_single (p + 1)]
    · simp [segreCoeff]
    · intro d hd hne
      have hlt : d < p + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hne
      simp only [segreCoeff, Nat.add_zero, Nat.le_of_lt hlt, ↓reduceIte,
        Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
    · intro hp
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (p + 1))) hp
  | s + 1, p + 1, q + 1, hs => by
    rw [show p + 1 + (q + 1) + 1 = (p + q + 2) + 1 by omega, Finset.sum_range_succ']
    have hzero : segreCoeff (p + 1) (q + 1) 0 = 0 := by
      simp [segreCoeff, Nat.choose_zero_succ]
    rw [hzero, add_zero]
    simp_rw [segreCoeff_recurrence]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ih1 : ∑ d ∈ Finset.range (p + q + 2), segreCoeff p (q + 1) d = 1 :=
      sum_segreCoeff_eq_one s p (q + 1) (by omega)
    have ih2 : ∑ d ∈ Finset.range (p + q + 2), segreCoeff (p + 1) q d = 1 := by
      rw [show p + q + 2 = p + 1 + q + 1 by omega]
      exact sum_segreCoeff_eq_one s (p + 1) q (by omega)
    have ih3 : ∑ d ∈ Finset.range (p + q + 2), segreCoeff p q d = 1 := by
      rw [Finset.sum_range_succ]
      have hlast : segreCoeff p q (p + q + 1) = 0 := by
        simp only [segreCoeff, show ¬ (p + q + 1 ≤ p + q) by omega, ↓reduceIte]
      rw [hlast, add_zero]
      exact sum_segreCoeff_eq_one (p + q) p q rfl
    rw [ih1, ih2, ih3]
    omega

private lemma segreCoeff_sum_identity :
    ∀ (s p q t : ℕ), p + q = s →
      (Nat.choose (t + p) p : ℤ) * (Nat.choose (t + q) q : ℤ) =
        ∑ d ∈ Finset.range (p + q + 1), segreCoeff p q d * (Nat.choose (t + d) d : ℤ)
  | _, 0, q, t, _ => by
    rw [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add]
    symm
    rw [Finset.sum_eq_single q]
    · simp [segreCoeff]
    · intro d hd hne
      have hle : d ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hqd : q - d = (q - d - 1) + 1 := by omega
      simp only [segreCoeff, Nat.zero_add, hle, ↓reduceIte]
      rw [hqd, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul]
    · intro hq
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq
  | _, p + 1, 0, t, _ => by
    rw [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
    symm
    rw [Finset.sum_eq_single (p + 1)]
    · simp [segreCoeff]
    · intro d hd hne
      have hlt : d < p + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hne
      simp only [segreCoeff, Nat.add_zero, Nat.le_of_lt hlt, ↓reduceIte,
        Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
    · intro hp
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (p + 1))) hp
  | s + 1, p + 1, q + 1, 0, hs => by
    simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one]
    exact (sum_segreCoeff_eq_one (s + 1) (p + 1) (q + 1) hs).symm
  | s + 1, p + 1, q + 1, t + 1, hs => by
    have ih_t := segreCoeff_sum_identity (s + 1) (p + 1) (q + 1) t hs
    have ih1 := segreCoeff_sum_identity s p (q + 1) (t + 1) (by omega)
    have ih2 := segreCoeff_sum_identity s (p + 1) q (t + 1) (by omega)
    have ih3 := segreCoeff_sum_identity (p + q) p q (t + 1) rfl
    have hL : (Nat.choose (t + 1 + (p + 1)) (p + 1) : ℤ) * (Nat.choose (t + 1 + (q + 1)) (q + 1) : ℤ) -
        (Nat.choose (t + (p + 1)) (p + 1) : ℤ) * (Nat.choose (t + (q + 1)) (q + 1) : ℤ) =
        (Nat.choose (t + 1 + p) p : ℤ) * (Nat.choose (t + 1 + (q + 1)) (q + 1) : ℤ) +
        (Nat.choose (t + 1 + (p + 1)) (p + 1) : ℤ) * (Nat.choose (t + 1 + q) q : ℤ) -
        (Nat.choose (t + 1 + p) p : ℤ) * (Nat.choose (t + 1 + q) q : ℤ) := by
      have hp : (Nat.choose (t + 1 + (p + 1)) (p + 1) : ℤ) =
          (Nat.choose (t + (p + 1)) (p + 1) : ℤ) + (Nat.choose (t + 1 + p) p : ℤ) := by
        rw [show t + 1 + (p + 1) = (t + p + 1) + 1 by omega,
          show t + (p + 1) = t + p + 1 by omega, show t + 1 + p = t + p + 1 by omega]
        exact_mod_cast (Nat.choose_succ_succ (t + p + 1) p).trans (Nat.add_comm _ _)
      have hq : (Nat.choose (t + 1 + (q + 1)) (q + 1) : ℤ) =
          (Nat.choose (t + (q + 1)) (q + 1) : ℤ) + (Nat.choose (t + 1 + q) q : ℤ) := by
        rw [show t + 1 + (q + 1) = (t + q + 1) + 1 by omega,
          show t + (q + 1) = t + q + 1 by omega, show t + 1 + q = t + q + 1 by omega]
        exact_mod_cast (Nat.choose_succ_succ (t + q + 1) q).trans (Nat.add_comm _ _)
      set a := (Nat.choose (t + (p + 1)) (p + 1) : ℤ)
      set a' := (Nat.choose (t + 1 + p) p : ℤ)
      set b := (Nat.choose (t + (q + 1)) (q + 1) : ℤ)
      set b' := (Nat.choose (t + 1 + q) q : ℤ)
      rw [hp, hq]
      simp only [add_mul, mul_add]
      omega
    have hR : (∑ d ∈ Finset.range (p + 1 + (q + 1) + 1),
          segreCoeff (p + 1) (q + 1) d * (Nat.choose (t + 1 + d) d : ℤ)) -
        (∑ d ∈ Finset.range (p + 1 + (q + 1) + 1),
          segreCoeff (p + 1) (q + 1) d * (Nat.choose (t + d) d : ℤ)) =
        (∑ d ∈ Finset.range (p + (q + 1) + 1),
          segreCoeff p (q + 1) d * (Nat.choose (t + 1 + d) d : ℤ)) +
        (∑ d ∈ Finset.range (p + 1 + q + 1),
          segreCoeff (p + 1) q d * (Nat.choose (t + 1 + d) d : ℤ)) -
        (∑ d ∈ Finset.range (p + q + 1),
          segreCoeff p q d * (Nat.choose (t + 1 + d) d : ℤ)) := by
      rw [← Finset.sum_sub_distrib, show p + 1 + (q + 1) + 1 = (p + q + 2) + 1 by omega,
        Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self, add_zero]
      have hterm : ∀ d : ℕ,
          segreCoeff (p + 1) (q + 1) (d + 1) * (Nat.choose (t + 1 + (d + 1)) (d + 1) : ℤ) -
            segreCoeff (p + 1) (q + 1) (d + 1) * (Nat.choose (t + (d + 1)) (d + 1) : ℤ) =
          (segreCoeff p (q + 1) d + segreCoeff (p + 1) q d - segreCoeff p q d) *
            (Nat.choose (t + 1 + d) d : ℤ) := by
        intro d
        rw [← mul_sub, segreCoeff_recurrence]
        congr 1
        have hch : (Nat.choose (t + 1 + (d + 1)) (d + 1) : ℤ) =
            (Nat.choose (t + (d + 1)) (d + 1) : ℤ) + (Nat.choose (t + 1 + d) d : ℤ) := by
          rw [show t + 1 + (d + 1) = (t + d + 1) + 1 by omega,
            show t + (d + 1) = t + d + 1 by omega, show t + 1 + d = t + d + 1 by omega]
          exact_mod_cast (Nat.choose_succ_succ (t + d + 1) d).trans (Nat.add_comm _ _)
        omega
      simp_rw [hterm, sub_mul, add_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hlen1 : p + (q + 1) + 1 = p + q + 2 := by omega
      have hlen2 : p + 1 + q + 1 = p + q + 2 := by omega
      rw [hlen1, hlen2]
      congr 1
      rw [show p + q + 2 = (p + q + 1) + 1 by omega, Finset.sum_range_succ]
      have hlast : segreCoeff p q (p + q + 1) = 0 := by
        simp only [segreCoeff, show ¬ (p + q + 1 ≤ p + q) by omega, ↓reduceIte]
      rw [hlast, zero_mul, add_zero]
    rw [ih1, ih2, ih3] at hL
    omega

private lemma choose_mul_choose_eq_segre (p q t : ℕ) :
    (Nat.choose (t + p) p : ℤ) * (Nat.choose (t + q) q : ℤ) =
      ∑ r ∈ Finset.range (min p q + 1),
        (-1 : ℤ) ^ r * (Nat.choose (p + q - r) p : ℤ) * (Nat.choose p r : ℤ) *
          (Nat.choose (t + (p + q - r)) (p + q - r) : ℤ) := by
  rw [segreCoeff_sum_identity (p + q) p q t rfl]
  have hsub : ∑ d ∈ Finset.range (p + q + 1), segreCoeff p q d * (Nat.choose (t + d) d : ℤ) =
      ∑ r ∈ Finset.range (p + q + 1), segreCoeff p q (p + q - r) *
        (Nat.choose (t + (p + q - r)) (p + q - r) : ℤ) := by
    refine Finset.sum_nbij (fun d => p + q - d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp at heq
      have h1 := Finset.mem_range.mp hd₁
      have h2 := Finset.mem_range.mp hd₂
      omega
    · intro r hr
      refine ⟨p + q - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ?_⟩
      dsimp
      have := Finset.mem_range.mp hr
      omega
    · intro d hd
      have := Finset.mem_range.mp hd
      rw [show p + q - (p + q - d) = d by omega]
  rw [hsub]
  have hle : min p q + 1 ≤ p + q + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hle)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    simp only [segreCoeff, show p + q - r ≤ p + q by omega, ↓reduceIte,
      show p + q - (p + q - r) = r by omega]
  · intro r hr hnot
    have hr1 := Finset.mem_range.mp hr
    have hr2 : min p q < r := Nat.lt_of_not_ge (fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    simp only [segreCoeff, show p + q - r ≤ p + q by omega, ↓reduceIte,
      show p + q - (p + q - r) = r by omega]
    by_cases hpr : p < r
    · rw [Nat.choose_eq_zero_of_lt hpr, Nat.cast_zero, mul_zero, zero_mul]
    · have hqr : q < r := by omega
      have hlt : p + q - r < p := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul, zero_mul]

private lemma hilbertPoly_segreBasisClass (m n i j t : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    hilbertPoly (m * n + m + n) (segreBasisClass m n i j) t =
      (Nat.choose (t + (m - i)) (m - i) : ℤ) * (Nat.choose (t + (n - j)) (n - j) : ℤ) := by
  rw [segreBasisClass, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [choose_mul_choose_eq_segre (m - i) (n - j) t]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hbound : (m - i) + (n - j) - r ≤ m * n + m + n := by omega
  have hsub1 : m * n + m + n - ((m - i) + (n - j) - r) ≤ m * n + m + n := Nat.sub_le _ _
  rw [hilbertPoly_hClass_pow (m * n + m + n) _ t hsub1]
  have hsub2 : m * n + m + n - (m * n + m + n - ((m - i) + (n - j) - r)) = (m - i) + (n - j) - r :=
    Nat.sub_sub_self hbound
  rw [hsub2]

private lemma hilbertPoly_segrePushforward (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (t : ℕ) :
    hilbertPoly (m * n + m + n) (segrePushforward m n x y) t =
      hilbertPoly m x t * hilbertPoly n y t := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction y using Submodule.Quotient.induction_on with
    | H g =>
      change hilbertPoly (m * n + m + n)
        (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (f.coeff i * g.coeff j) • segreBasisClass m n i j) t =
        hilbertPoly m (Ideal.Quotient.mk (koszulIdeal m) f) t *
          hilbertPoly n (Ideal.Quotient.mk (koszulIdeal n) g) t
      simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      change ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (f.coeff i * g.coeff j) * hilbertPoly (m * n + m + n) (segreBasisClass m n i j) t =
        (∑ i ∈ Finset.range (m + 1), f.coeff i * (Nat.choose (t + (m - i)) (m - i) : ℤ)) *
          (∑ j ∈ Finset.range (n + 1), g.coeff j * (Nat.choose (t + (n - j)) (n - j) : ℤ))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hilbertPoly_segreBasisClass m n i j t
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [mul_mul_mul_comm]

private lemma projection_formula (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (c : ℤ) :
    segrePushforward m n (lineBundleClass m c * x) (lineBundleClass n c * y) =
      lineBundleClass (m * n + m + n) c * segrePushforward m n x y := by
  have hnat : ∀ (k : ℕ) (x' : K0Proj m) (y' : K0Proj n),
      segrePushforward m n (lineBundleClass m k * x') (lineBundleClass n k * y') =
        lineBundleClass (m * n + m + n) k * segrePushforward m n x' y' := by
    intro k x' y'
    apply hilbertPoly_injective (m * n + m + n)
    funext t
    rw [hilbertPoly_segrePushforward, hilbertPoly_lineBundle_mul, hilbertPoly_lineBundle_mul,
      hilbertPoly_lineBundle_mul, hilbertPoly_segrePushforward]
  cases c with
  | ofNat k => exact hnat k x y
  | negSucc k =>
    have hmul : lineBundleClass (m * n + m + n) (k + 1 : ℕ) *
        segrePushforward m n (lineBundleClass m (Int.negSucc k) * x)
          (lineBundleClass n (Int.negSucc k) * y) =
        segrePushforward m n x y := by
      rw [← hnat (k + 1), ← mul_assoc, ← mul_assoc, ← lineBundleClass_add, ← lineBundleClass_add]
      have h0 : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [h0]
      change segrePushforward m n ((O_one m) ^ 0 * x) ((O_one n) ^ 0 * y) = segrePushforward m n x y
      rw [pow_zero, pow_zero, one_mul, one_mul]
    have hinv : lineBundleClass (m * n + m + n) (Int.negSucc k) *
        lineBundleClass (m * n + m + n) (k + 1 : ℕ) = 1 := by
      rw [← lineBundleClass_add, show Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 by omega]
      exact pow_zero _
    calc segrePushforward m n (lineBundleClass m (Int.negSucc k) * x)
            (lineBundleClass n (Int.negSucc k) * y)
        = 1 * segrePushforward m n (lineBundleClass m (Int.negSucc k) * x)
            (lineBundleClass n (Int.negSucc k) * y) := (one_mul _).symm
      _ = (lineBundleClass (m * n + m + n) (Int.negSucc k) *
            lineBundleClass (m * n + m + n) (k + 1 : ℕ)) *
            segrePushforward m n (lineBundleClass m (Int.negSucc k) * x)
            (lineBundleClass n (Int.negSucc k) * y) := by rw [hinv]
      _ = lineBundleClass (m * n + m + n) (Int.negSucc k) * segrePushforward m n x y := by
            rw [mul_assoc, hmul]

private lemma hClass_mul_O_one (r : ℕ) : hClass r * O_one r = O_one r - 1 := by
  have h1 := O_one_mul_O_minus_one r
  rw [O_minus_one, mul_sub, mul_one] at h1
  rw [mul_comm, ← h1]
  abel

private lemma lineBundle_basis_exists (r : ℕ) (x : K0Proj r) :
    ∃ α : Fin (r + 1) → ℤ, x = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1 := by
  have hstep : ∀ k : ℕ, k ≤ r →
      (∀ m < k, ∃ α : Fin (r + 1) → ℤ,
        (hClass r) ^ (r - m) = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1) →
      ∃ α : Fin (r + 1) → ℤ,
        (hClass r) ^ (r - k) = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1 := by
    intro k hk hlt
    let i := r - k
    have hi : i ≤ r := Nat.sub_le r k
    -- (O_one r - 1)^i = (hClass r)^i * (O_one r)^i
    have h1 : (O_one r - 1) ^ i = ∑ a : Fin (r + 1),
        (if a.1 ≤ i then (-1 : ℤ) ^ (i - a.1) * (Nat.choose i a.1 : ℤ) else 0) •
          lineBundleClass r a.1 := by
      rw [sub_eq_add_neg, add_pow,
        Fin.sum_univ_eq_sum_range (fun a => (if a ≤ i then (-1 : ℤ) ^ (i - a) * (Nat.choose i a : ℤ) else 0) • lineBundleClass r a)]
      have hle : i + 1 ≤ r + 1 := Nat.succ_le_succ hi
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [if_pos hai]
        change (O_one r) ^ a * (-1 : K0Proj r) ^ (i - a) * (Nat.choose i a : K0Proj r) =
          ((-1 : ℤ) ^ (i - a) * (Nat.choose i a : ℤ)) • (O_one r) ^ a
        rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
          mul_comm ((O_one r) ^ a), mul_assoc, mul_comm ((O_one r) ^ a), ← mul_assoc]
      · intro a _ hnot
        have hgt : ¬ (a ≤ i) := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        rw [if_neg hgt, zero_smul]
    -- Also (O_one r)^i = 1 + hClass r * q for some q : K0Proj r
    have hO_pow : ∃ q : K0Proj r, (O_one r) ^ i = 1 + hClass r * q := by
      have hO1 : ∃ q1 : K0Proj r, O_one r = 1 + hClass r * q1 := by
        refine ⟨∑ j ∈ Finset.range r, (hClass r) ^ j, ?_⟩
        rw [O_one, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rcases hO1 with ⟨q1, hq1⟩
      induction i with
      | zero => exact ⟨0, by rw [pow_zero, mul_zero, add_zero]⟩
      | succ t iht =>
        rcases iht with ⟨qt, hqt⟩
        refine ⟨qt + q1 + hClass r * (qt * q1), ?_⟩
        rw [pow_succ, hqt, hq1]
        simp only [add_mul, mul_add, one_mul, mul_one]
        rw [mul_assoc (hClass r) qt, mul_left_comm qt (hClass r) q1]
        abel
    rcases hO_pow with ⟨q, hq⟩
    have hdecomp : (hClass r) ^ i = (O_one r - 1) ^ i - (hClass r) ^ (i + 1) * q := by
      rw [← hClass_mul_O_one, mul_pow, hq, mul_add, mul_one, ← mul_assoc, ← pow_succ]
      abel
    -- Express (hClass r)^(i+1) * q in terms of (hClass r)^j for j > i
    have htail : ∃ β : Fin (r + 1) → ℤ,
        (hClass r) ^ (i + 1) * q = ∑ a : Fin (r + 1), β a • lineBundleClass r a.1 := by
      induction q using Submodule.Quotient.induction_on with
      | H p =>
        change ∃ β : Fin (r + 1) → ℤ,
          (hClass r) ^ (i + 1) * Ideal.Quotient.mk (koszulIdeal r) p =
            ∑ a : Fin (r + 1), β a • lineBundleClass r a.1
        rw [mk_eq_sum_hClass r p, Finset.mul_sum]
        suffices hsum : ∀ s : Finset ℕ,
            ∃ β : Fin (r + 1) → ℤ,
              ∑ j ∈ s, (hClass r) ^ (i + 1) * (p.coeff j • (hClass r) ^ j) =
                ∑ a : Fin (r + 1), β a • lineBundleClass r a.1 from hsum (Finset.range (r + 1))
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert j s' hj ihs =>
          rcases ihs with ⟨βs, hβs⟩
          rw [Finset.sum_insert hj, hβs, mul_smul_comm, ← pow_add]
          by_cases hgt : r < i + 1 + j
          · refine ⟨βs, ?_⟩
            rw [hClass_pow_eq_zero_of_gt hgt, smul_zero, zero_add]
          · have hm : r - (i + 1 + j) < k := by omega
            rcases hlt (r - (i + 1 + j)) hm with ⟨γ, hγ⟩
            rw [show r - (r - (i + 1 + j)) = i + 1 + j by omega] at hγ
            refine ⟨fun a => p.coeff j * γ a + βs a, ?_⟩
            rw [hγ, Finset.smul_sum]
            simp_rw [smul_smul, add_smul, Finset.sum_add_distrib]
    rcases htail with ⟨β, hβ⟩
    refine ⟨fun a => (if a.1 ≤ i then (-1 : ℤ) ^ (i - a.1) * (Nat.choose i a.1 : ℤ) else 0) - β a, ?_⟩
    rw [hdecomp, h1, hβ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_smul]
  have hall : ∀ k : ℕ, k ≤ r →
      ∃ α : Fin (r + 1) → ℤ,
        (hClass r) ^ (r - k) = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      exact hstep k hk (fun m hm => ih m hm (Nat.le_of_lt (Nat.lt_of_lt_of_le hm hk)))
  induction x using Submodule.Quotient.induction_on with
  | H p =>
    change ∃ α : Fin (r + 1) → ℤ,
      Ideal.Quotient.mk (koszulIdeal r) p = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1
    rw [mk_eq_sum_hClass r p]
    suffices hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ r) →
        ∃ α : Fin (r + 1) → ℤ,
          ∑ i ∈ s, p.coeff i • (hClass r) ^ i = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1 from
      hsum (Finset.range (r + 1)) (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i s' hi ihs =>
      rcases ihs (fun j hj => hs j (Finset.mem_insert_of_mem hj)) with ⟨αs, hαs⟩
      have hir : i ≤ r := hs i (Finset.mem_insert_self i s')
      rcases hall (r - i) (Nat.sub_le r i) with ⟨γ, hγ⟩
      rw [Nat.sub_sub_self hir] at hγ
      refine ⟨fun a => p.coeff i * γ a + αs a, ?_⟩
      rw [Finset.sum_insert hi, hαs, hγ, Finset.smul_sum]
      simp_rw [smul_smul, add_smul, Finset.sum_add_distrib]

private lemma lineBundle_basis_unique (r : ℕ) (α β : Fin (r + 1) → ℤ)
    (h : ∑ a : Fin (r + 1), α a • lineBundleClass r a.1 =
      ∑ a : Fin (r + 1), β a • lineBundleClass r a.1) : α = β := by
  have h0 : ∑ a : Fin (r + 1), (α a - β a) • lineBundleClass r a.1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  -- Express (O_one r)^a = (1 + u)^a where u = hClass r * O_one r, u^(r+1) = 0
  let u := hClass r * O_one r
  have hu : O_one r = 1 + u := by
    dsimp [u]
    rw [hClass_mul_O_one]
    abel
  have hsum_u : ∑ k ∈ Finset.range (r + 1),
      (∑ a : Fin (r + 1), (α a - β a) * (Nat.choose a.1 k : ℤ)) • u ^ k = 0 := by
    have hpow : ∀ a : Fin (r + 1),
        (α a - β a) • lineBundleClass r a.1 =
          ∑ k ∈ Finset.range (r + 1),
            ((α a - β a) * (Nat.choose a.1 k : ℤ)) • u ^ k := by
      intro a
      change (α a - β a) • (O_one r) ^ a.1 = _
      rw [hu, add_comm 1 u, add_pow]
      have hle : a.1 + 1 ≤ r + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp a.2)
      rw [← Finset.sum_subset (Finset.range_mono hle), Finset.smul_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          mul_comm (u ^ k), mul_assoc]
      · intro k _ hnot
        have hgt : a.1 < k := Nat.lt_of_not_ge (fun hle' => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle')))
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_smul]
    simp_rw [hpow] at h0
    rw [Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
  -- Multiply successively by (hClass r)^(r - k) to kill terms > k and show each coeff c k = 0
  let c : ℕ → ℤ := fun k => ∑ a : Fin (r + 1), (α a - β a) * (Nat.choose a.1 k : ℤ)
  have hc : ∀ k ≤ r, c k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkr
      have hmul : (hClass r) ^ (r - k) * ∑ j ∈ Finset.range (r + 1), c j • u ^ j = 0 := by
        rw [hsum_u, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hsingle : ∑ j ∈ Finset.range (r + 1), (hClass r) ^ (r - k) * (c j • u ^ j) =
          c k • (hClass r) ^ r := by
        rw [Finset.sum_eq_single k]
        · rw [mul_smul_comm]
          congr 1
          dsimp [u]
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkr]
          have hhr : (hClass r) ^ r * O_one r = (hClass r) ^ r := by
            rw [O_one, Finset.mul_sum, Finset.sum_range_succ']
            simp only [pow_zero, mul_one]
            have hrest : ∑ j ∈ Finset.range r, (hClass r) ^ r * (hClass r) ^ (j + 1) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                rw [← pow_add]
                exact hClass_pow_eq_zero_of_gt (by omega)
            rw [hrest, zero_add]
          have hhrn : ∀ m : ℕ, (hClass r) ^ r * (O_one r) ^ m = (hClass r) ^ r := by
            intro m
            induction m with
            | zero => rw [pow_zero, mul_one]
            | succ m ihm => rw [pow_succ, ← mul_assoc, ihm, hhr]
          exact hhrn k
        · intro j hj hjk
          by_cases hlt : j < k
          · rw [ih j hlt (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hkr)), zero_smul, mul_zero]
          · have hgt : r < r - k + j := by omega
            dsimp [u]
            rw [mul_smul_comm, mul_pow, ← mul_assoc, ← pow_add,
              hClass_pow_eq_zero_of_gt hgt, zero_mul, smul_zero]
        · intro hk'
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr)) hk'
      rw [hsingle] at hmul
      have hhp := congrArg (fun z => hilbertPoly r z 0) hmul
      rw [map_zero, map_smul, Pi.smul_apply, smul_eq_mul, hilbertPoly_hClass_pow r r 0 le_rfl,
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hhp
      exact hhp
  -- Upper-triangular back-substitution on c k = ∑ a, (α a - β a) * C(a, k) = 0
  have hdiff : ∀ d : ℕ, d ≤ r → ∀ a : Fin (r + 1), a.1 = r - d → α a - β a = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdr a ha
      have hck := hc (r - d) (Nat.sub_le r d)
      dsimp [c] at hck
      rw [Finset.sum_eq_single a] at hck
      · rw [ha, Nat.choose_self, Nat.cast_one, mul_one] at hck
        exact hck
      · intro b _ hba
        by_cases hlt : b.1 < r - d
        · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
        · have hgt : r - d < b.1 := by
            have hne : b.1 ≠ r - d := fun heq => hba (Fin.ext (heq.trans ha.symm))
            omega
          have hdb : r - b.1 < d := by have := b.2; omega
          rw [ih (r - b.1) hdb (Nat.sub_le r b.1) b (by have := b.2; omega), zero_mul]
      · intro ha'
        exact absurd (Finset.mem_univ a) ha'
  funext a
  have h1 := hdiff (r - a.1) (Nat.sub_le r a.1) a (by have := a.2; omega)
  exact sub_eq_zero.mp h1

private lemma segre_quadric_1_1 :
    segrePushforward 1 1 1 1 = 2 • hClass 3 - (hClass 3) ^ 2 ∧
    segrePushforward 1 1 1 1 = 1 - lineBundleClass 3 (-2) := by
  have h1 : segrePushforward 1 1 1 1 = 2 • hClass 3 - (hClass 3) ^ 2 := by
    change ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      ((1 : Polynomial ℤ).coeff i * (1 : Polynomial ℤ).coeff j) • segreBasisClass 1 1 i j =
      2 • hClass 3 - (hClass 3) ^ 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.coeff_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, zero_smul,
      mul_one, one_smul, add_zero]
    simp only [segreBasisClass, Nat.sub_zero, min_self, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    norm_num [pow_one, sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [h1]
  change 2 • hClass 3 - (hClass 3) ^ 2 = 1 - (1 - hClass 3) ^ 2
  rw [sq (1 - hClass 3), sq (hClass 3)]
  simp only [mul_sub, sub_mul, mul_one, one_mul, two_nsmul]
  abel

end

end OMA.P_mo_445501

open OMA.P_mo_445501 in
theorem OMA.solution : type_of% @OMA.S_mo_445501.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨hClass_pow_succ_eq_zero r, O_one_mul_O_minus_one r,
      lineBundleClass_add r, koszul_relation r⟩
  · intro r
    refine ⟨hilbertPoly_lineBundle_mul r, ?_, hilbertPoly_injective r⟩
    intro a t
    have h := hilbertPoly_lineBundle_mul r 1 a t
    rw [mul_one] at h
    rw [h]
    have h1 := hilbertPoly_hClass_pow r 0 (t + a) (Nat.zero_le r)
    rw [pow_zero, Nat.sub_zero] at h1
    exact h1
  · intro m n
    refine ⟨hilbertPoly_segrePushforward m n, ?_⟩
    intro Φ hΦ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply hilbertPoly_injective (m * n + m + n)
    funext t
    rw [hΦ x y t, hilbertPoly_segrePushforward m n x y t]
  · intro m n x y c
    exact projection_formula m n x y c
  · refine ⟨?_, ?_, segre_quadric_1_1.1, segre_quadric_1_1.2⟩
    · intro r x
      rcases lineBundle_basis_exists r x with ⟨α, hα⟩
      exact ⟨α, hα, fun β hβ => (lineBundle_basis_unique r α β (hα.symm.trans hβ)).symm⟩
    · intro m n x y α β hx hy
      rw [hx, hy]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm (β b) (α a)]

