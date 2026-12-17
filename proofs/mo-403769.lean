import OMAStatements.S_mo_403769
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_mo_403769

namespace OMA.P_mo_403769

private lemma two_eq_zero_of_zmod2 {A : Type*} [Semiring A] [Algebra (ZMod 2) A] :
    (2 : A) = 0 := by
  have h : algebraMap (ZMod 2) A 2 = (2 : A) := map_ofNat (algebraMap (ZMod 2) A) 2
  rw [← h, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma add_self_eq_zero_of_zmod2 {A : Type*} [Semiring A] [Algebra (ZMod 2) A] (x : A) :
    x + x = 0 := by
  calc
    x + x = (2 : A) * x := (two_mul x).symm
    _ = 0 := by rw [two_eq_zero_of_zmod2, zero_mul]

private lemma natCast_eq_zero_of_even {A : Type*} [Semiring A] [Algebra (ZMod 2) A]
    {n : ℕ} (hn : Even n) : (n : A) = 0 := by
  rcases hn with ⟨k, rfl⟩
  push_cast
  exact add_self_eq_zero_of_zmod2 (k : A)

private lemma natCast_eq_one_of_odd {A : Type*} [Semiring A] [Algebra (ZMod 2) A]
    {n : ℕ} (hn : Odd n) : (n : A) = 1 := by
  rcases hn with ⟨k, rfl⟩
  push_cast
  rw [two_eq_zero_of_zmod2, zero_mul, zero_add]

private lemma even_choose_of_even_odd {n k : ℕ} (hn : Even n) (hk : Odd k) :
    Even (Nat.choose n k) := by
  rcases hk with ⟨m, rfl⟩
  rcases hn with ⟨r, hr⟩
  by_cases hkn : 2 * m + 1 ≤ n
  · have hcm := Nat.choose_mul (n := n) (k := 2 * m + 1) (s := 1) (show 1 ≤ 2 * m + 1 by linarith)
    simp only [Nat.choose_one_right] at hcm
    have hdvd : 2 ∣ (2 * m + 1) * Nat.choose n (2 * m + 1) := by
      rw [mul_comm, hcm]
      set c := Nat.choose (n - 1) (2 * m + 1 - 1)
      exact ⟨r * c, by rw [hr]; ring⟩
    have hcop : Nat.Coprime 2 (2 * m + 1) := by
      rw [Nat.coprime_two_left]
      exact ⟨m, rfl⟩
    have h2 : 2 ∣ Nat.choose n (2 * m + 1) := hcop.dvd_of_dvd_mul_left hdvd
    rcases h2 with ⟨q, hq⟩
    exact ⟨q, by linarith⟩
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    exact ⟨0, rfl⟩

private lemma sw_eq_X {d k : ℕ} (h2 : 2 ≤ k) (hle : k ≤ 2 * d) :
    sw d k = MvPolynomial.X ⟨k - 2, by
      have h2d : 2 ≤ 2 * d := le_trans h2 hle
      exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hle 2)
        (Nat.sub_lt_sub_left h2d (by decide))⟩ := by
  have hk0 : k ≠ 0 := by linarith
  simp [sw, hk0, h2, hle]

private lemma sw_zero (d : ℕ) : sw d 0 = 1 := by simp [sw]

private lemma sw_one (d : ℕ) : sw d 1 = 0 := by simp [sw]

private lemma todaCoaction_sw {d k : ℕ} (hle : k ≤ 2 * d) :
    todaCoaction d (sw d k) =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (2 * d - j) (k - j) : ℕ) : Polynomial (CohBSO d)) *
          Polynomial.C (sw d j) * Polynomial.X ^ (k - j) := by
  by_cases h0 : k = 0
  · subst h0
    simp [sw_zero]
  · by_cases h1 : k = 1
    · subst h1
      simp only [sw_one, map_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.sub_zero, Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right, sw_zero,
        map_one, pow_one, pow_zero, mul_one, mul_zero, add_zero]
      have hev : Even (2 * d) := ⟨d, by ring⟩
      rw [natCast_eq_zero_of_even hev, zero_mul]
    · have h2 : 2 ≤ k := by
        cases k with
        | zero => exact absurd rfl h0
        | succ k' =>
          cases k' with
          | zero => exact absurd rfl h1
          | succ k'' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k''))
      rw [sw_eq_X h2 hle]
      simp only [todaCoaction, MvPolynomial.aeval_X]
      have hsub2 : k - 2 + 2 = k := Nat.sub_add_cancel h2
      have hsub3 : k - 2 + 3 = k + 1 := by linarith
      simp only [hsub2, hsub3]

private lemma todaCoaction_eval_zero (d : ℕ) (f : CohBSO d) :
    Polynomial.eval 0 (todaCoaction d f) = f := by
  have hhom : (Polynomial.evalRingHom (0 : CohBSO d)).comp (todaCoaction d).toRingHom =
      RingHom.id (CohBSO d) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_evalRingHom]
      have hle : i.1 + 2 ≤ 2 * d := by
        have hi : i.1 < 2 * d - 1 := i.2
        have h2d : 1 ≤ 2 * d := by
          cases d with
          | zero => exact absurd hi (Nat.not_lt_zero _)
          | succ d' => linarith
        have : i.1 + 1 ≤ 2 * d - 1 := hi
        have hsub : 2 * d - 1 + 1 = 2 * d := Nat.sub_add_cancel h2d
        linarith
      have hsw : MvPolynomial.X i = sw d (i.1 + 2) := by
        rw [sw_eq_X (by linarith) hle]
        congr 1
      rw [hsw, todaCoaction_sw hle, Polynomial.eval_finsetSum,
        Finset.sum_eq_single (i.1 + 2)]
      · simp
      · intro j hj hne
        have hlt : j < i.1 + 2 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
        have hpos : i.1 + 2 - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
        simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hpos]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem
  have := RingHom.congr_fun hhom f
  simpa using this

private lemma todaCoaction_coassoc (d : ℕ) (f : CohBSO d) :
    (todaCoaction d f).map (todaCoaction d).toRingHom =
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (todaCoaction d f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [Polynomial.map_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hp]
    have hmul : ∀ q₁ q₂ : Polynomial (CohBSO d),
        Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
          (Polynomial.C Polynomial.X + Polynomial.X) (q₁ * q₂) =
        Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
          (Polynomial.C Polynomial.X + Polynomial.X) q₁ *
        Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
          (Polynomial.C Polynomial.X + Polynomial.X) q₂ := by
      intro q₁ q₂
      induction q₁ using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [add_mul, Polynomial.eval₂_add, Polynomial.eval₂_add, ha, hb, add_mul]
      | monomial n a =>
        induction q₂ using Polynomial.induction_on' with
        | add c e hc he =>
          rw [mul_add, Polynomial.eval₂_add, Polynomial.eval₂_add, hc, he, mul_add]
        | monomial m b =>
          rw [Polynomial.monomial_mul_monomial, Polynomial.eval₂_monomial,
            Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, pow_add]
          ring
    rw [hmul]
    congr 1
    have hle : i.1 + 2 ≤ 2 * d := by
      have hi : i.1 < 2 * d - 1 := i.2
      have h2d : 1 ≤ 2 * d := by
        cases d with
        | zero => exact absurd hi (Nat.not_lt_zero _)
        | succ d' => linarith
      have : i.1 + 1 ≤ 2 * d - 1 := hi
      have hsub : 2 * d - 1 + 1 = 2 * d := Nat.sub_add_cancel h2d
      linarith
    have hsw : MvPolynomial.X i = sw d (i.1 + 2) := by
      rw [sw_eq_X (by linarith) hle]
      congr 1
    set k := i.1 + 2
    change (todaCoaction d (MvPolynomial.X i)).map (todaCoaction d).toRingHom =
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (todaCoaction d (MvPolynomial.X i))
    rw [hsw, todaCoaction_sw hle]
    rw [Polynomial.map_sum, Polynomial.eval₂_finsetSum]
    have hlhs :
        (∑ l ∈ Finset.range (k + 1),
          (((Nat.choose (2 * d - l) (k - l) : ℕ) : Polynomial (CohBSO d)) *
            Polynomial.C (sw d l) * Polynomial.X ^ (k - l)).map (todaCoaction d).toRingHom) =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          ((Nat.choose (2 * d - l) (k - l) * Nat.choose (2 * d - j) (l - j) : ℕ) :
            Polynomial (Polynomial (CohBSO d))) *
            Polynomial.C (Polynomial.C (sw d j)) *
            (Polynomial.C Polynomial.X) ^ (l - j) * Polynomial.X ^ (k - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_natCast,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      change ((Nat.choose (2 * d - l) (k - l) : ℕ) : Polynomial (Polynomial (CohBSO d))) *
          Polynomial.C (todaCoaction d (sw d l)) * Polynomial.X ^ (k - l) = _
      rw [todaCoaction_sw (le_trans hlk hle), map_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul, map_natCast, map_pow, Nat.cast_mul]
      ring
    rw [hlhs]
    have hrhs :
        (∑ j ∈ Finset.range (k + 1),
          Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
            (Polynomial.C Polynomial.X + Polynomial.X)
            (((Nat.choose (2 * d - j) (k - j) : ℕ) : Polynomial (CohBSO d)) *
              Polynomial.C (sw d j) * Polynomial.X ^ (k - j))) =
        ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k - j + 1),
          ((Nat.choose (2 * d - j) (k - j) * Nat.choose (k - j) r : ℕ) :
            Polynomial (Polynomial (CohBSO d))) *
            Polynomial.C (Polynomial.C (sw d j)) *
            (Polynomial.C Polynomial.X) ^ r * Polynomial.X ^ (k - j - r) := by
      apply Finset.sum_congr rfl
      intro j _
      have hpow : ∀ n : ℕ,
          Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
            (Polynomial.C Polynomial.X + Polynomial.X) (Polynomial.X ^ n) =
            (Polynomial.C Polynomial.X + Polynomial.X) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, hmul, ih, Polynomial.eval₂_X, pow_succ]
      rw [hmul, hmul, Polynomial.eval₂_natCast, Polynomial.eval₂_C, hpow]
      simp only [RingHom.coe_comp, Function.comp_apply]
      have hbp := add_pow (Polynomial.C (Polynomial.X : Polynomial (CohBSO d))) Polynomial.X (k - j)
      rw [hbp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Nat.cast_mul]
      ring
    rw [hrhs]
    -- Reindex double sum: ∑_{l=0}^k ∑_{j=0}^l = ∑_{j=0}^k ∑_{r=0}^{k-j} (with l = j + r)
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.2, p.1 - p.2⟩)
      (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      exact ⟨lt_of_le_of_lt (Nat.lt_succ_iff.mp hp.2) hp.1,
        Nat.lt_succ_iff.mpr (Nat.sub_le_sub_right (Nat.lt_succ_iff.mp hp.1) p.2)⟩
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      have h1 : q.1 ≤ k := Nat.lt_succ_iff.mp hq.1
      have h2 : q.2 ≤ k - q.1 := Nat.lt_succ_iff.mp hq.2
      exact ⟨Nat.lt_succ_iff.mpr (by linarith [Nat.add_sub_of_le h1]),
        Nat.lt_succ_iff.mpr (Nat.le_add_right q.1 q.2)⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      ext
      · exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp hp.2)
      · rfl
    · intro q _
      exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left q.1 q.2))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hjl : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
      have hlk : p.1 ≤ k := Nat.lt_succ_iff.mp hp.1
      have hjk : p.2 ≤ k := le_trans hjl hlk
      have hsub : k - p.2 - (p.1 - p.2) = k - p.1 := by
        have h1 : p.1 - p.2 + p.2 = p.1 := Nat.sub_add_cancel hjl
        have h2 : k - p.2 + p.2 = k := Nat.sub_add_cancel hjk
        have h3 : k - p.1 + p.1 = k := Nat.sub_add_cancel hlk
        have hle' : p.1 - p.2 ≤ k - p.2 := Nat.sub_le_sub_right hlk p.2
        have h4 : k - p.2 - (p.1 - p.2) + (p.1 - p.2) = k - p.2 := Nat.sub_add_cancel hle'
        linarith
      have hchoose : Nat.choose (2 * d - p.1) (k - p.1) * Nat.choose (2 * d - p.2) (p.1 - p.2) =
          Nat.choose (2 * d - p.2) (k - p.2) * Nat.choose (k - p.2) (p.1 - p.2) := by
        have hcm := Nat.choose_mul (n := 2 * d - p.2) (k := k - p.2) (s := p.1 - p.2)
          (Nat.sub_le_sub_right hlk p.2)
        have hsub2 : 2 * d - p.2 - (p.1 - p.2) = 2 * d - p.1 := by
          have h1 : p.1 - p.2 + p.2 = p.1 := Nat.sub_add_cancel hjl
          have h2 : 2 * d - p.2 + p.2 = 2 * d := Nat.sub_add_cancel (le_trans hjk hle)
          have h3 : 2 * d - p.1 + p.1 = 2 * d := Nat.sub_add_cancel (le_trans hlk hle)
          have hle' : p.1 - p.2 ≤ 2 * d - p.2 := Nat.sub_le_sub_right (le_trans hlk hle) p.2
          have h4 : 2 * d - p.2 - (p.1 - p.2) + (p.1 - p.2) = 2 * d - p.2 :=
            Nat.sub_add_cancel hle'
          linarith
        rw [hsub2, hsub] at hcm
        linarith
      rw [hsub, hchoose]

private lemma todaCoaction_involution (d : ℕ) (f : CohBSO d) :
    Polynomial.eval Polynomial.X ((todaCoaction d f).map (todaCoaction d).toRingHom) =
      Polynomial.C f := by
  rw [todaCoaction_coassoc d f]
  have hev : ∀ p : Polynomial (CohBSO d),
      Polynomial.eval Polynomial.X
        (Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
          (Polynomial.C Polynomial.X + Polynomial.X) p) =
      Polynomial.C (Polynomial.eval 0 p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, RingHom.coe_comp, Function.comp_apply,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_monomial]
      rw [add_self_eq_zero_of_zmod2 (Polynomial.X : Polynomial (CohBSO d))]
      simp only [map_mul, map_pow, map_zero]
  rw [hev, todaCoaction_eval_zero d f]

private lemma todaCoaction_sw_two {d : ℕ} (hd : 1 ≤ d) :
    todaCoaction d (sw d 2) =
      Polynomial.C (sw d 2) + (if Odd d then Polynomial.X ^ 2 else 0) := by
  rw [todaCoaction_sw (by linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sw_zero, sw_one,
    map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, one_mul]
  have hch : Nat.choose (2 * d) 2 = d * (2 * d - 1) := by
    rw [Nat.choose_two_right]
    have hmul : 2 * d * (2 * d - 1) = 2 * (d * (2 * d - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  rw [hch]
  by_cases hodd : Odd d
  · have hodd2 : Odd (2 * d - 1) := by
      refine ⟨d - 1, ?_⟩
      have : 2 * (d - 1) + 1 = 2 * d - 1 := by
        have h1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
        have h2 : 2 * d - 1 + 1 = 2 * d := Nat.sub_add_cancel (by linarith)
        linarith
      exact this.symm
    rw [if_pos hodd, natCast_eq_one_of_odd (hodd.mul hodd2), one_mul, add_comm]
  · have heven : Even d := Nat.not_odd_iff_even.mp hodd
    rw [if_neg hodd, natCast_eq_zero_of_even (heven.mul_right _), zero_mul, zero_add, add_zero]

private lemma isTodaInvariant_sw_two_iff {d : ℕ} (hd : 1 ≤ d) :
    IsTodaInvariant d (sw d 2) ↔ Even d := by
  unfold IsTodaInvariant
  rw [todaCoaction_sw_two hd]
  constructor
  · intro h
    by_contra hne
    have hodd : Odd d := Nat.not_even_iff_odd.mp hne
    rw [if_pos hodd] at h
    have hX2 : (Polynomial.X : Polynomial (CohBSO d)) ^ 2 = 0 := by
      have h1 := congrArg (· + Polynomial.C (sw d 2)) h
      simp only [add_comm (Polynomial.C (sw d 2) + Polynomial.X ^ 2), ← add_assoc,
        add_self_eq_zero_of_zmod2, zero_add] at h1
      exact h1
    have hc := congrArg (fun p => p.coeff 2) hX2
    simp [Polynomial.coeff_X_pow] at hc
  · intro heven
    have hnot : ¬ Odd d := Nat.not_odd_iff_even.mpr heven
    rw [if_neg hnot, add_zero]

private lemma isTodaInvariant_sw_three {d : ℕ} (hd : 2 ≤ d) :
    IsTodaInvariant d (sw d 3) := by
  unfold IsTodaInvariant
  rw [todaCoaction_sw (by linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sw_zero, sw_one,
    map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, one_mul]
  have h0 : Even (Nat.choose (2 * d) 3) :=
    even_choose_of_even_odd ⟨d, by ring⟩ ⟨1, by ring⟩
  have h2 : Even (Nat.choose (2 * d - 2) (3 - 2)) := by
    have : Nat.choose (2 * d - 2) (3 - 2) = 2 * d - 2 := Nat.choose_one_right _
    rw [this]
    refine ⟨d - 1, ?_⟩
    have h1 : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith)
    have h2' : 2 * d - 2 + 2 = 2 * d := Nat.sub_add_cancel (by linarith)
    linarith
  rw [natCast_eq_zero_of_even h0, natCast_eq_zero_of_even h2]
  simp

private lemma todaCoaction_sw_five {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    todaCoaction d (sw d 5) =
      Polynomial.C (sw d 5) + Polynomial.C (sw d 3) * Polynomial.X ^ 2 := by
  rw [todaCoaction_sw (by linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sw_zero, sw_one,
    map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, one_mul]
  have h0 : Even (Nat.choose (2 * d) 5) :=
    even_choose_of_even_odd ⟨d, by ring⟩ ⟨2, by ring⟩
  have h2 : Even (Nat.choose (2 * d - 2) (5 - 2)) := by
    have hev : Even (2 * d - 2) := by
      refine ⟨d - 1, ?_⟩
      have h1 : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith)
      have h2' : 2 * d - 2 + 2 = 2 * d := Nat.sub_add_cancel (by linarith)
      linarith
    exact even_choose_of_even_odd hev ⟨1, by ring⟩
  have h3 : Odd (Nat.choose (2 * d - 3) (5 - 3)) := by
    rcases hodd with ⟨m, rfl⟩
    have hm : 1 ≤ m := by linarith
    have hsub1 : 2 * (2 * m + 1) - 3 = 4 * m - 1 := by
      have h1 : 4 * m - 1 + 1 = 4 * m := Nat.sub_add_cancel (by linarith)
      have h2' : 2 * (2 * m + 1) - 3 + 3 = 2 * (2 * m + 1) := Nat.sub_add_cancel (by linarith)
      linarith
    rw [show 5 - 3 = 2 from rfl, hsub1, Nat.choose_two_right]
    have hsub2 : 4 * m - 1 - 1 = 2 * (2 * m - 1) := by
      have h1 : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by linarith)
      have h2' : 4 * m - 1 + 1 = 4 * m := Nat.sub_add_cancel (by linarith)
      have h3' : 4 * m - 1 - 1 + 1 = 4 * m - 1 := Nat.sub_add_cancel (by linarith)
      linarith
    rw [hsub2, ← mul_assoc, mul_comm (4 * m - 1) 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have ho1 : Odd (4 * m - 1) := by
      refine ⟨2 * m - 1, ?_⟩
      have h1 : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by linarith)
      have h2' : 4 * m - 1 + 1 = 4 * m := Nat.sub_add_cancel (by linarith)
      linarith
    have ho2 : Odd (2 * m - 1) := by
      refine ⟨m - 1, ?_⟩
      have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have h2' : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by linarith)
      linarith
    exact ho1.mul ho2
  have h4 : Even (Nat.choose (2 * d - 4) (5 - 4)) := by
    rw [show 5 - 4 = 1 from rfl, Nat.choose_one_right]
    refine ⟨d - 2, ?_⟩
    have h1 : d - 2 + 2 = d := Nat.sub_add_cancel (by linarith)
    have h2' : 2 * d - 4 + 4 = 2 * d := Nat.sub_add_cancel (by linarith)
    linarith
  rw [natCast_eq_zero_of_even h0, natCast_eq_zero_of_even h2,
    natCast_eq_one_of_odd h3, natCast_eq_zero_of_even h4]
  simp [add_comm]

private lemma natDegree_eq_zero_of_eval₂_monic {R : Type*} [CommRing R] [Nontrivial R]
    {p q : Polynomial R} {c : R}
    (hq : q.Monic) (hqdeg : 0 < q.natDegree)
    (heq : Polynomial.eval₂ Polynomial.C q p = Polynomial.C c) :
    p.natDegree = 0 := by
  by_contra hne
  have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hne
    exact hne rfl
  set n := p.natDegree
  set d := q.natDegree
  have hnd : 0 < n * d := Nat.mul_pos hpos hqdeg
  have hrhs : (Polynomial.eval₂ Polynomial.C q p).coeff (n * d) = 0 := by
    rw [heq, Polynomial.coeff_C, if_neg (Nat.ne_of_gt hnd)]
  have hlhs : (Polynomial.eval₂ Polynomial.C q p).coeff (n * d) = p.coeff n := by
    have hsum : p = ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow p
    conv_lhs => rw [hsum]
    rw [Polynomial.eval₂_finsetSum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single n]
    · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.coeff_C_mul]
      have hqd : (q ^ n).natDegree = n * d := by
        rw [hq.natDegree_pow]
      have hql : (q ^ n).coeff (n * d) = 1 := by
        rw [← hqd, ← Polynomial.leadingCoeff, (hq.pow n).leadingCoeff]
      rw [hql, mul_one]
    · intro i hi hni
      have hilt : i < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hni
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc
        (Polynomial.C (p.coeff i) * q ^ i).natDegree
          ≤ (Polynomial.C (p.coeff i)).natDegree + (q ^ i).natDegree :=
            Polynomial.natDegree_mul_le
        _ = i * d := by
            rw [Polynomial.natDegree_C, zero_add, hq.natDegree_pow]
        _ < n * d := Nat.mul_lt_mul_of_pos_right hilt hqdeg
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  rw [hlhs] at hrhs
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hrhs

private lemma bpso2_invariants (f : CohBSO 1) :
    IsTodaInvariant 1 f ↔ f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  constructor
  · intro hinv
    let toPoly : CohBSO 1 →ₐ[ZMod 2] Polynomial (ZMod 2) :=
      MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial (ZMod 2)))
    let proj : CohBSO 1 →ₐ[ZMod 2] ZMod 2 :=
      MvPolynomial.aeval (fun _ : Fin 1 => (0 : ZMod 2))
    let q : Polynomial (ZMod 2) := Polynomial.X ^ 2
    have hcomp : (Polynomial.mapAlgHom proj).comp (todaCoaction 1) =
        (Polynomial.aeval q).comp toPoly := by
      apply MvPolynomial.algHom_ext
      intro i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi
      have hsw : MvPolynomial.X (⟨0, by decide⟩ : Fin 1) = sw 1 2 :=
        (sw_eq_X (d := 1) (k := 2) (by decide) (by decide)).symm
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.coe_mapAlgHom, toPoly,
        MvPolynomial.aeval_X, Polynomial.aeval_X]
      rw [hsw, todaCoaction_sw_two (by decide)]
      simp [proj, q, sw_eq_X (d := 1) (k := 2) (by decide) (by decide)]
    have hmap := congrArg (Polynomial.mapAlgHom proj) hinv
    have heq : Polynomial.eval₂ Polynomial.C q (toPoly f) = Polynomial.C (proj f) := by
      have h1 := AlgHom.congr_fun hcomp f
      simp only [AlgHom.coe_comp, Function.comp_apply] at h1
      rw [h1] at hmap
      simpa [Polynomial.aeval_def, Polynomial.algebraMap_eq, Polynomial.coe_mapAlgHom,
        Polynomial.map_C] using hmap
    have hq_monic : q.Monic := Polynomial.monic_X_pow 2
    have hq_deg : 0 < q.natDegree := by
      dsimp only [q]
      rw [Polynomial.natDegree_X_pow]
      decide
    have hdeg0 : (toPoly f).natDegree = 0 :=
      natDegree_eq_zero_of_eval₂_monic hq_monic hq_deg heq
    have hconst : toPoly f = Polynomial.C ((toPoly f).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    let recov : Polynomial (ZMod 2) →ₐ[ZMod 2] CohBSO 1 :=
      Polynomial.aeval (sw 1 2)
    have hrec : recov.comp toPoly = AlgHom.id (ZMod 2) (CohBSO 1) := by
      apply MvPolynomial.algHom_ext
      intro i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi
      simp [recov, toPoly, sw_eq_X (d := 1) (k := 2) (by decide) (by decide)]
    have hf := AlgHom.congr_fun hrec f
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq] at hf
    have hfc : f = MvPolynomial.C ((toPoly f).coeff 0) := by
      rw [← hf, hconst]
      simp [recov]
    rw [hfc, MvPolynomial.constantCoeff_C]
  · intro h
    rw [h]
    unfold IsTodaInvariant
    simp

private lemma todaCoaction_two_sw_four :
    todaCoaction 2 (sw 2 4) =
      Polynomial.C (sw 2 4) + Polynomial.C (sw 2 3) * Polynomial.X +
        Polynomial.C (sw 2 2) * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
  rw [todaCoaction_sw (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sw_zero, sw_one,
    map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, one_mul]
  norm_num
  ring

private lemma bpso4_invariants (f : CohBSO 2) :
    IsTodaInvariant 2 f ↔
      ∃ p : MvPolynomial (Fin 2) (ZMod 2),
        f = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then sw 2 2 else sw 2 3) p := by
  let emb : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] CohBSO 2 :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then sw 2 2 else sw 2 3)
  constructor
  · intro hinv
    let R := MvPolynomial (Fin 2) (ZMod 2)
    let toPoly : CohBSO 2 →ₐ[ZMod 2] Polynomial R :=
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => Polynomial.C (MvPolynomial.X 0)
        | ⟨1, _⟩ => Polynomial.C (MvPolynomial.X 1)
        | ⟨2, _⟩ => Polynomial.X)
    let proj : CohBSO 2 →ₐ[ZMod 2] R :=
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => MvPolynomial.X 0
        | ⟨1, _⟩ => MvPolynomial.X 1
        | ⟨2, _⟩ => 0)
    let q : Polynomial R :=
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 + Polynomial.X ^ 4
    have hcomp : (Polynomial.mapRingHom proj.toRingHom).comp (todaCoaction 2).toRingHom =
        (Polynomial.eval₂RingHom Polynomial.C q).comp toPoly.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [proj, toPoly, Polynomial.map_C]
      · intro i
        fin_cases i
        · have hsw : MvPolynomial.X (0 : Fin 3) = sw 2 2 :=
            (sw_eq_X (d := 2) (k := 2) (by decide) (by decide)).symm
          change Polynomial.map proj.toRingHom (todaCoaction 2 (MvPolynomial.X 0)) =
            Polynomial.eval₂ Polynomial.C q (toPoly (MvPolynomial.X 0))
          rw [hsw, (isTodaInvariant_sw_two_iff (by decide)).mpr ⟨1, rfl⟩, Polynomial.map_C]
          simp [proj, toPoly, sw_eq_X (d := 2) (k := 2) (by decide) (by decide)]
        · have hsw : MvPolynomial.X (1 : Fin 3) = sw 2 3 :=
            (sw_eq_X (d := 2) (k := 3) (by decide) (by decide)).symm
          change Polynomial.map proj.toRingHom (todaCoaction 2 (MvPolynomial.X 1)) =
            Polynomial.eval₂ Polynomial.C q (toPoly (MvPolynomial.X 1))
          rw [hsw, isTodaInvariant_sw_three (by decide), Polynomial.map_C]
          simp [proj, toPoly, sw_eq_X (d := 2) (k := 3) (by decide) (by decide)]
        · have hsw : MvPolynomial.X (2 : Fin 3) = sw 2 4 :=
            (sw_eq_X (d := 2) (k := 4) (by decide) (by decide)).symm
          change Polynomial.map proj.toRingHom (todaCoaction 2 (MvPolynomial.X 2)) =
            Polynomial.eval₂ Polynomial.C q (toPoly (MvPolynomial.X 2))
          rw [hsw, todaCoaction_two_sw_four]
          simp [proj, toPoly, q, sw_eq_X (d := 2) (k := 2) (by decide) (by decide),
            sw_eq_X (d := 2) (k := 3) (by decide) (by decide),
            sw_eq_X (d := 2) (k := 4) (by decide) (by decide)]
    have hmap := congrArg (Polynomial.map proj.toRingHom) hinv
    have heq : Polynomial.eval₂ Polynomial.C q (toPoly f) = Polynomial.C (proj f) := by
      have h1 := RingHom.congr_fun hcomp f
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        Polynomial.coe_mapRingHom, Polynomial.coe_eval₂RingHom, RingHom.coe_coe] at h1
      rw [← h1]
      simpa [Polynomial.map_C] using hmap
    have hq_lt : (Polynomial.C (MvPolynomial.X 1 : R) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X ^ 2).natDegree <
        (Polynomial.X ^ 4 : Polynomial R).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc
        (Polynomial.C (MvPolynomial.X 1 : R) * Polynomial.X +
            Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X ^ 2).natDegree
          ≤ max (Polynomial.C (MvPolynomial.X 1 : R) * Polynomial.X).natDegree
              (Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X ^ 2).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 2 := by
            apply max_le_max
            · exact le_trans Polynomial.natDegree_mul_le (by simp)
            · exact le_trans Polynomial.natDegree_mul_le (by simp)
        _ < 4 := by decide
    have hq_monic : q.Monic := by
      dsimp only [q]
      exact (Polynomial.monic_X_pow 4).add_of_right (Polynomial.degree_lt_degree hq_lt)
    have hq_deg : 0 < q.natDegree := by
      dsimp only [q]
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hq_lt, Polynomial.natDegree_X_pow]
      decide
    have hdeg0 : (toPoly f).natDegree = 0 :=
      natDegree_eq_zero_of_eval₂_monic hq_monic hq_deg heq
    have hconst : toPoly f = Polynomial.C ((toPoly f).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    refine ⟨(toPoly f).coeff 0, ?_⟩
    let recov : Polynomial R →+* CohBSO 2 :=
      Polynomial.eval₂RingHom emb.toRingHom (sw 2 4)
    have hrec : recov.comp toPoly.toRingHom = RingHom.id (CohBSO 2) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [recov, toPoly, emb]
      · intro i
        fin_cases i
        · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, recov, toPoly, MvPolynomial.aeval_X,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rw [show emb (MvPolynomial.X 0) = sw 2 2 by simp [emb]]
          exact sw_eq_X (d := 2) (k := 2) (by decide) (by decide)
        · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, recov, toPoly, MvPolynomial.aeval_X,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rw [show emb (MvPolynomial.X 1) = sw 2 3 by
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp [emb, h10]]
          exact sw_eq_X (d := 2) (k := 3) (by decide) (by decide)
        · simp [recov, toPoly, sw_eq_X (d := 2) (k := 4) (by decide) (by decide)]
    have hf := RingHom.congr_fun hrec f
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hf
    exact hf.symm.trans (by rw [hconst]; simp [recov, emb])
  · rintro ⟨p, rfl⟩
    have hhom : (todaCoaction 2).comp emb =
        (Polynomial.CAlgHom (R := ZMod 2) (A := CohBSO 2)).comp emb := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, emb, MvPolynomial.aeval_X,
          Polynomial.CAlgHom_apply]
        exact (isTodaInvariant_sw_two_iff (by decide)).mpr ⟨1, rfl⟩
      · simp only [AlgHom.coe_comp, Function.comp_apply, emb, MvPolynomial.aeval_X,
          Polynomial.CAlgHom_apply]
        have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
        rw [if_neg h10]
        exact isTodaInvariant_sw_three (by decide)
    exact AlgHom.congr_fun hhom p

private lemma todaCoaction_three_sw_four :
    todaCoaction 3 (sw 3 4) =
      Polynomial.C (sw 3 4) + Polynomial.C (sw 3 3) * Polynomial.X + Polynomial.X ^ 4 := by
  rw [todaCoaction_sw (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sw_zero, sw_one,
    map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, one_mul]
  have hc64 : Nat.choose 6 4 = 15 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc31 : Nat.choose 3 1 = 3 := by decide
  have h15 : ((15 : ℕ) : Polynomial (CohBSO 3)) = 1 := natCast_eq_one_of_odd ⟨7, rfl⟩
  have h6 : ((6 : ℕ) : Polynomial (CohBSO 3)) = 0 := natCast_eq_zero_of_even ⟨3, rfl⟩
  have h3 : ((3 : ℕ) : Polynomial (CohBSO 3)) = 1 := natCast_eq_one_of_odd ⟨1, rfl⟩
  simp only [show 2 * 3 = 6 from rfl, show 6 - 2 = 4 from rfl, show 4 - 2 = 2 from rfl,
    show 6 - 3 = 3 from rfl, show 4 - 3 = 1 from rfl, hc64, hc42, hc31, h15, h6, h3]
  ring

private lemma todaCoaction_three_sw_six :
    todaCoaction 3 (sw 3 6) =
      Polynomial.C (sw 3 6) + Polynomial.C (sw 3 5) * Polynomial.X +
        Polynomial.C (sw 3 4) * Polynomial.X ^ 2 + Polynomial.C (sw 3 3) * Polynomial.X ^ 3 +
        Polynomial.C (sw 3 2) * Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [todaCoaction_sw (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sw_zero, sw_one,
    map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, one_mul]
  norm_num
  ring

private lemma bpso6_gen_invariant (i : Fin 6) : IsTodaInvariant 3 (bpso6Gen i) := by
  have hw2 : todaCoaction 3 (sw 3 2) = Polynomial.C (sw 3 2) + Polynomial.X ^ 2 := by
    have h := todaCoaction_sw_two (d := 3) (by decide)
    simpa [show Odd 3 from ⟨1, rfl⟩] using h
  have hw3 : todaCoaction 3 (sw 3 3) = Polynomial.C (sw 3 3) :=
    isTodaInvariant_sw_three (by decide)
  have hw4 := todaCoaction_three_sw_four
  have hw5 := todaCoaction_sw_five (d := 3) (by decide) ⟨1, rfl⟩
  have hw6 := todaCoaction_three_sw_six
  have h2 : (2 : Polynomial (CohBSO 3)) = 0 := two_eq_zero_of_zmod2
  have h4 : (4 : Polynomial (CohBSO 3)) = 0 := natCast_eq_zero_of_even ⟨2, rfl⟩
  have h6 : (6 : Polynomial (CohBSO 3)) = 0 := natCast_eq_zero_of_even ⟨3, rfl⟩
  fin_cases i
  · simp [IsTodaInvariant, bpso6Gen]
  · exact hw3
  · unfold IsTodaInvariant bpso6Gen
    simp only [map_add, map_mul, hw2, hw3, hw5]
    ring_nf
    simp [h2]
  · unfold IsTodaInvariant bpso6Gen
    simp only [map_add, map_mul, map_pow, hw2, hw3, hw4]
    ring_nf
    simp [h2, h4, h6]
  · unfold IsTodaInvariant bpso6Gen
    simp only [map_add, map_mul, map_pow, hw2, hw3, hw4, hw5, hw6]
    ring_nf
    simp [h2, h4, h6]
  · unfold IsTodaInvariant bpso6Gen
    simp only [map_add, map_mul, map_pow, hw2, hw3, hw4, hw5, hw6]
    ring_nf
    simp [h2, h4, h6]

private lemma bpso6_quartic_rel :
    bpso6Gen 4 ^ 2 + bpso6Gen 1 ^ 2 * bpso6Gen 5 + bpso6Gen 2 ^ 2 * bpso6Gen 3 = 0 := by
  have h2 : (2 : CohBSO 3) = 0 := two_eq_zero_of_zmod2
  have h4 : (4 : CohBSO 3) = 0 := natCast_eq_zero_of_even ⟨2, rfl⟩
  unfold bpso6Gen
  ring_nf
  simp [h2, h4]

private lemma bpso6_y9_not_in_subalg :
    ¬ ∃ p : MvPolynomial (Fin 4) (ZMod 2),
      bpso6Gen 4 = MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => bpso6Gen 1
          | ⟨1, _⟩ => bpso6Gen 2
          | ⟨2, _⟩ => bpso6Gen 3
          | ⟨3, _⟩ => bpso6Gen 5) p := by
  rintro ⟨p, hp⟩
  let ev : CohBSO 3 →ₐ[ZMod 2] Polynomial (ZMod 2) :=
    MvPolynomial.aeval (fun i : Fin 5 =>
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => Polynomial.X)
  have hev_y1 : ev (bpso6Gen 1) = 1 := by
    simp [ev, bpso6Gen, sw_eq_X (d := 3) (k := 3) (by decide) (by decide)]
  have hev_y2 : ev (bpso6Gen 2) = 0 := by
    simp [ev, bpso6Gen,
      sw_eq_X (d := 3) (k := 2) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 3) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 5) (by decide) (by decide)]
  have hev_y3 : ev (bpso6Gen 3) = 0 := by
    simp [ev, bpso6Gen,
      sw_eq_X (d := 3) (k := 2) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 3) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 4) (by decide) (by decide)]
  have hev_y4 : ev (bpso6Gen 4) = Polynomial.X := by
    simp [ev, bpso6Gen,
      sw_eq_X (d := 3) (k := 2) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 3) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 4) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 5) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 6) (by decide) (by decide)]
  have hev_y5 : ev (bpso6Gen 5) = Polynomial.X ^ 2 := by
    simp [ev, bpso6Gen,
      sw_eq_X (d := 3) (k := 2) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 3) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 4) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 5) (by decide) (by decide),
      sw_eq_X (d := 3) (k := 6) (by decide) (by decide)]
  have h1 := congrArg ev hp
  rw [hev_y4] at h1
  have h2 : ev (MvPolynomial.aeval
      (fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => bpso6Gen 1
        | ⟨1, _⟩ => bpso6Gen 2
        | ⟨2, _⟩ => bpso6Gen 3
        | ⟨3, _⟩ => bpso6Gen 5) p) =
      MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (1 : Polynomial (ZMod 2))
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => 0
          | ⟨3, _⟩ => Polynomial.X ^ 2) p := by
    have hhom : ev.comp (MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => bpso6Gen 1
          | ⟨1, _⟩ => bpso6Gen 2
          | ⟨2, _⟩ => bpso6Gen 3
          | ⟨3, _⟩ => bpso6Gen 5)) =
        MvPolynomial.aeval
          (fun i : Fin 4 =>
            match i with
            | ⟨0, _⟩ => (1 : Polynomial (ZMod 2))
            | ⟨1, _⟩ => 0
            | ⟨2, _⟩ => 0
            | ⟨3, _⟩ => Polynomial.X ^ 2) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [hev_y1, hev_y2, hev_y3, hev_y5]
    exact AlgHom.congr_fun hhom p
  rw [h2] at h1
  have hodd_zero : ∀ q : MvPolynomial (Fin 4) (ZMod 2),
      (MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (1 : Polynomial (ZMod 2))
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => 0
          | ⟨3, _⟩ => Polynomial.X ^ 2) q).coeff 1 = 0 := by
    intro q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m _
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [huniv]
    simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    by_cases h12 : m 1 ≠ 0 ∨ m 2 ≠ 0
    · rcases h12 with hm1 | hm2
      · simp [zero_pow hm1]
      · simp [zero_pow hm2]
    · push Not at h12
      simp only [h12.1, h12.2, pow_zero, one_pow, one_mul, ← pow_mul]
      change (Polynomial.C (MvPolynomial.coeff m q) * Polynomial.X ^ (2 * m 3)).coeff 1 = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : 1 ≠ 2 * m 3 := by
        intro heq
        have hpar : Even 1 := ⟨m 3, by linarith⟩
        exact absurd hpar (by decide)
      rw [if_neg hne, mul_zero]
  have hc := congrArg (fun r => r.coeff 1) h1
  rw [hodd_zero p, Polynomial.coeff_X_one] at hc
  exact one_ne_zero hc

end OMA.P_mo_403769

open OMA.P_mo_403769

theorem OMA.solution : type_of% @OMA.S_mo_403769.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Hopf comodule algebra axioms
    intro d f
    exact ⟨todaCoaction_eval_zero d f, todaCoaction_coassoc d f, todaCoaction_involution d f⟩
  · -- Part 2: Odd/even d dichotomy and universal invariants
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      exact ⟨todaCoaction_sw_two hd, isTodaInvariant_sw_two_iff hd⟩
    · intro d hd
      exact isTodaInvariant_sw_three hd
    · intro d hd hodd
      refine ⟨todaCoaction_sw_five hd hodd, ?_⟩
      unfold IsTodaInvariant
      rw [map_add, map_mul, todaCoaction_sw_five hd hodd,
        todaCoaction_sw_two (by linarith), if_pos hodd, isTodaInvariant_sw_three (by linarith)]
      have h2 : (2 : Polynomial (CohBSO d)) = 0 := two_eq_zero_of_zmod2
      simp only [map_add, map_mul]
      ring_nf
      simp [h2]
  · -- Part 3: Complete invariant subrings for BPSO(2) and BPSO(4)
    exact ⟨bpso2_invariants, bpso4_invariants⟩
  · -- Part 4: Toda's Theorem 4.10 for BPSO(6) ≅ BPU(4)
    refine ⟨bpso6_gen_invariant, bpso6_quartic_rel, ?_, bpso6_y9_not_in_subalg⟩
    let f : MvPolynomial (Fin 6) (ZMod 2) →ₐ[ZMod 2] CohBSO 3 := MvPolynomial.aeval bpso6Gen
    have hfI : ∀ a ∈ todaIdealBPSO6, f a = 0 := by
      intro a ha
      have hle : todaIdealBPSO6 ≤ RingHom.ker f.toRingHom := by
        unfold todaIdealBPSO6
        rw [Ideal.span_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · simp [f, bpso6Gen]
        · simp [f, bpso6Gen]
        · simp [f, bpso6Gen]
        · simpa [f] using bpso6_quartic_rel
      exact hle ha
    refine ⟨Ideal.Quotient.liftₐ todaIdealBPSO6 f hfI, ?_, ?_⟩
    · intro i
      exact MvPolynomial.aeval_X bpso6Gen i
    · intro z
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      change IsTodaInvariant 3 (f q)
      induction q using MvPolynomial.induction_on with
      | C c =>
        unfold IsTodaInvariant
        simp [f]
      | add p₁ p₂ hp₁ hp₂ =>
        unfold IsTodaInvariant at hp₁ hp₂ ⊢
        simp only [map_add, hp₁, hp₂]
      | mul_X p i hp =>
        unfold IsTodaInvariant at hp ⊢
        rw [map_mul, map_mul, map_mul, hp]
        have hx : f (MvPolynomial.X i) = bpso6Gen i := MvPolynomial.aeval_X bpso6Gen i
        rw [hx, bpso6_gen_invariant i]
