import OMAStatements.S_mo_408188
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# First-Principles Proof of MathOverflow 408188: Quillen–Lichtenbaum vs. Borel's Computation

Proves `OMA.S_mo_408188.main` from first principles.
-/

open OMA.S_mo_408188

/-! ## 1. Tate Archimedean Euler–Poincaré Difference -/

private lemma tate_arch_diff_eq_borel (r1 r2 n : ℕ) :
    ((r1 + 2 * r2 : ℕ) : ℤ) - (archInvDim r1 r2 n : ℤ) = (borelRank r1 r2 n : ℤ) := by
  unfold archInvDim borelRank
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hmod with h0 | h1
  · simp only [h0, ↓reduceIte, zero_ne_one]
    omega
  · simp only [h1, ↓reduceIte, one_ne_zero]
    omega

/-! ## 2. Borel-Free Consequences of Quillen–Lichtenbaum + Tate -/

private lemma ql_tate_rank_diff (r1 r2 : ℕ) (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    (S.kRank (2 * n - 1) : ℤ) - (S.kRank (2 * n - 2) : ℤ) = (borelRank r1 r2 n : ℤ) := by
  have heul := S.tate_euler n hn
  rw [S.h0_vanish n hn, Nat.cast_zero, ← S.ql_odd n hn, ← S.ql_even n hn] at heul
  have harch := tate_arch_diff_eq_borel r1 r2 n
  linarith

private lemma ql_tate_odd_lower_bound (r1 r2 : ℕ) (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    borelRank r1 r2 n ≤ S.kRank (2 * n - 1) := by
  have hdiff := ql_tate_rank_diff r1 r2 S n hn
  omega

private lemma ql_tate_borel_iff_h2_zero (r1 r2 : ℕ) (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    (S.kRank (2 * n - 2) = 0 ∧ S.kRank (2 * n - 1) = borelRank r1 r2 n) ↔ S.hEt 2 n = 0 := by
  have hdiff := ql_tate_rank_diff r1 r2 S n hn
  have heven := S.ql_even n hn
  constructor
  · rintro ⟨hk0, _⟩
    omega
  · intro hh2
    constructor
    · omega
    · omega

/-! ## 3. Specialization to `ℤ` (`r1 = 1, r2 = 0`) -/

private lemma ql_tate_Z_lower_bound (S : QLTateSystem 1 0) (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ S.kRank (4 * m + 1) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hlb := ql_tate_odd_lower_bound 1 0 S (2 * m + 1) hn
  have hidx : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
  have hbr : borelRank 1 0 (2 * m + 1) = 1 := by
    unfold borelRank
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp [hmod]
  rw [hidx, hbr] at hlb
  exact hlb

private lemma ql_tate_Z_borel_periodic (S : QLTateSystem 1 0)
    (hvan : ∀ n : ℕ, 2 ≤ n → S.hEt 2 n = 0) (i : ℕ) (hi : 2 ≤ i) :
    S.kRank i = if i % 4 = 1 then 1 else 0 := by
  have hmod2 : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
  rcases hmod2 with heven | hodd
  · set n := i / 2 + 1
    have hn : 2 ≤ n := by omega
    have hidx : 2 * n - 2 = i := by omega
    have hiff := (ql_tate_borel_iff_h2_zero 1 0 S n hn).mpr (hvan n hn)
    have hne1 : i % 4 ≠ 1 := by omega
    rw [if_neg hne1, ← hidx]
    exact hiff.1
  · set n := (i + 1) / 2
    have hn : 2 ≤ n := by omega
    have hidx : 2 * n - 1 = i := by omega
    have hiff := (ql_tate_borel_iff_h2_zero 1 0 S n hn).mpr (hvan n hn)
    have hk : S.kRank i = borelRank 1 0 n := by
      rw [← hidx]
      exact hiff.2
    rw [hk]
    unfold borelRank
    by_cases h4 : i % 4 = 1
    · have hnmod : n % 2 = 1 := by omega
      simp [h4, hnmod]
    · have hnmod : n % 2 ≠ 1 := by omega
      simp [h4, hnmod]

/-! ## 4. Sharpness / Obstruction: Arbitrary `H^2` Defect Compatible with QL + Tate -/

private def defectQLTateSystem (r1 r2 : ℕ) (δ : ℕ → ℕ) : QLTateSystem r1 r2 where
  kRank i :=
    if i < 2 then 0
    else if i % 2 = 0 then δ (i / 2 + 1)
    else borelRank r1 r2 ((i + 1) / 2) + δ ((i + 1) / 2)
  hEt j n :=
    if j = 1 then borelRank r1 r2 n + δ n
    else if j = 2 then δ n
    else 0
  ql_odd n hn := by
    have hge : ¬ (2 * n - 1 < 2) := by omega
    have hodd : (2 * n - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * n - 1 + 1) / 2 = n := by omega
    simp [hge, hodd, hdiv]
  ql_even n hn := by
    have hge : ¬ (2 * n - 2 < 2) := by omega
    have heven : (2 * n - 2) % 2 = 0 := by omega
    have hdiv : (2 * n - 2) / 2 + 1 = n := by omega
    simp [hge, heven, hdiv]
  h0_vanish _ _ := by
    simp
  tate_euler n _ := by
    change (0 : ℤ) - ((borelRank r1 r2 n + δ n : ℕ) : ℤ) + (δ n : ℤ) =
      (archInvDim r1 r2 n : ℤ) - ((r1 + 2 * r2 : ℕ) : ℤ)
    rw [Nat.cast_add]
    have harch := tate_arch_diff_eq_borel r1 r2 n
    linarith

private lemma defect_system_realizes (r1 r2 : ℕ) (δ : ℕ → ℕ) :
    ∃ S : QLTateSystem r1 r2,
      ∀ n : ℕ, 2 ≤ n →
        S.hEt 2 n = δ n ∧
        S.kRank (2 * n - 2) = δ n ∧
        S.kRank (2 * n - 1) = borelRank r1 r2 n + δ n := by
  refine ⟨defectQLTateSystem r1 r2 δ, ?_⟩
  intro n hn
  have h1 : (defectQLTateSystem r1 r2 δ).hEt 2 n = δ n := by
    simp [defectQLTateSystem]
  have h2 : (defectQLTateSystem r1 r2 δ).kRank (2 * n - 2) = δ n := by
    rw [(defectQLTateSystem r1 r2 δ).ql_even n hn, h1]
  have h3 : (defectQLTateSystem r1 r2 δ).kRank (2 * n - 1) = borelRank r1 r2 n + δ n := by
    rw [(defectQLTateSystem r1 r2 δ).ql_odd n hn]
    simp [defectQLTateSystem]
  exact ⟨h1, h2, h3⟩

private lemma obstruction_Z_witness :
    ∃ S : QLTateSystem 1 0, S.kRank 2 = 1 ∧ S.kRank 3 = 1 := by
  rcases defect_system_realizes 1 0 (fun _ => 1) with ⟨S, hS⟩
  refine ⟨S, ?_, ?_⟩
  · have h2 := (hS 2 (by omega)).2.1
    simpa using h2
  · have h3 := (hS 2 (by omega)).2.2
    have hbr : borelRank 1 0 2 = 0 := by simp [borelRank]
    simpa [hbr] using h3

/-! ## 5. Bezout Coinvariant Characterization & Analysis-Free Iwasawa Recovery -/

private lemma coinvTrivial_iff_eval_ne_zero {K : Type*} [Field K] (f : Polynomial K) (a : K) :
    CoinvTrivial f a ↔ f.eval a ≠ 0 := by
  constructor
  · rintro ⟨u, v, huv⟩ hfa
    have hev := congrArg (Polynomial.eval a) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, sub_self, mul_zero, add_zero, hfa] at hev
    exact zero_ne_one hev
  · intro hne
    have hroot : (f - Polynomial.C (f.eval a)).IsRoot a := by
      simp [Polynomial.IsRoot]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨q, hq⟩
    refine ⟨Polynomial.C ((f.eval a)⁻¹), -Polynomial.C ((f.eval a)⁻¹) * q, ?_⟩
    have hlin : f - Polynomial.C (f.eval a) = (Polynomial.X - Polynomial.C a) * q := hq
    have hcomb :
        Polynomial.C ((f.eval a)⁻¹) * f +
          (-Polynomial.C ((f.eval a)⁻¹) * q) * (Polynomial.X - Polynomial.C a) =
        Polynomial.C ((f.eval a)⁻¹) * (f - (Polynomial.X - Polynomial.C a) * q) := by
      ring
    rw [hcomb, ← hlin, sub_sub_cancel, ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma iwasawa_recovery_cofinite {K : Type*} [Field K] (r1 r2 : ℕ)
    (f : Polynomial K) (κ : ℕ → K) (S : QLTateSystem r1 r2)
    (hf : f ≠ 0) (hκ : Function.Injective κ)
    (hctrl : ∀ n : ℕ, 2 ≤ n → CoinvTrivial f (κ n) → S.hEt 2 n = 0) :
    ∃ bad : Finset ℕ, bad.card ≤ f.natDegree ∧
      ∀ n : ℕ, 2 ≤ n → n ∉ bad →
        S.kRank (2 * n - 2) = 0 ∧ S.kRank (2 * n - 1) = borelRank r1 r2 n := by
  classical
  let s : Finset K := f.roots.toFinset
  let pre : K → Finset ℕ := fun r =>
    if h : ∃ n : ℕ, κ n = r then {Classical.choose h} else ∅
  let bad : Finset ℕ := s.biUnion pre
  refine ⟨bad, ?_, ?_⟩
  · have h1 : bad.card ≤ ∑ r ∈ s, (pre r).card := Finset.card_biUnion_le
    have h2 : ∑ r ∈ s, (pre r).card ≤ ∑ _r ∈ s, 1 := by
      apply Finset.sum_le_sum
      intro r _
      dsimp only [pre]
      split_ifs
      · simp
      · simp
    have h3 : ∑ _r ∈ s, 1 = s.card := by simp
    have h4 : s.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    have h5 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
    omega
  · intro n hn hnbad
    have heval : f.eval (κ n) ≠ 0 := by
      intro hzero
      have hmem_roots : κ n ∈ f.roots := (Polynomial.mem_roots hf).mpr hzero
      have hmem_s : κ n ∈ s := Multiset.mem_toFinset.mpr hmem_roots
      have hex : ∃ m : ℕ, κ m = κ n := ⟨n, rfl⟩
      have hch_eq : Classical.choose hex = n := hκ (Classical.choose_spec hex)
      have hmem_pre : n ∈ pre (κ n) := by
        dsimp only [pre]
        rw [dif_pos hex, Finset.mem_singleton]
        exact hch_eq.symm
      exact hnbad (Finset.mem_biUnion.mpr ⟨κ n, hmem_s, hmem_pre⟩)
    have hcoinv : CoinvTrivial f (κ n) := (coinvTrivial_iff_eval_ne_zero f (κ n)).mpr heval
    exact (ql_tate_borel_iff_h2_zero r1 r2 S n hn).mpr (hctrl n hn hcoinv)

/-! ## 6. Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_408188.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tate_arch_diff_eq_borel
  · intro r1 r2 S n hn
    exact ⟨ql_tate_rank_diff r1 r2 S n hn,
      ql_tate_odd_lower_bound r1 r2 S n hn,
      ql_tate_borel_iff_h2_zero r1 r2 S n hn⟩
  · intro S
    exact ⟨ql_tate_Z_lower_bound S, ql_tate_Z_borel_periodic S⟩
  · exact defect_system_realizes
  · exact obstruction_Z_witness
  · intro K _ f a
    exact coinvTrivial_iff_eval_ne_zero f a
  · intro K _ r1 r2 f κ S hf hκ hctrl
    exact iwasawa_recovery_cofinite r1 r2 f κ S hf hκ hctrl
