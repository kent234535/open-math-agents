import OMAStatements.S_mo_314646
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_314646

/-!
# Proof of mo-314646: Fractional Sobolev Norm via Littlewood-Paley Projections

Complete first-principles proof of all five parts of `OMA.S_mo_314646.main`:
1. Telescoping dyadic Littlewood-Paley partition of unity on `ℝ^d`.
2. Finite-overlap Cauchy-Schwarz (`≤ 3` active shells) and sharp pointwise
   two-sided equivalence of the Bessel and Littlewood-Paley weights.
3. Global inhomogeneous-vs-homogeneous symbol equivalence and high-frequency
   factorization via `reductionMultiplier`.
4. Scale-invariant Mikhlin-Hörmander first-order derivative bounds for `m_s` and `m_{-s}`.
5. Exact Plancherel (`W^{s,2}`) fractional Sobolev norm equivalence.
-/

section BasicHelpers

private lemma xiNormSq_nonneg {d : ℕ} (ξ : Fin d → ℝ) : 0 ≤ xiNormSq ξ :=
  Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)

private lemma four_pi_sq_gt_one : (1 : ℝ) < 4 * Real.pi ^ 2 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

private lemma one_add_four_pi_sq_pos {d : ℕ} (ξ : Fin d → ℝ) :
    0 < 1 + 4 * Real.pi ^ 2 * xiNormSq ξ := by
  have h1 := xiNormSq_nonneg ξ
  have h2 := four_pi_sq_gt_one
  nlinarith

private lemma two_pow_sq_eq_four_pow (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma two_rpow_two_mul_eq_four_rpow (j : ℕ) (s : ℝ) :
    (2 : ℝ) ^ (2 * (j : ℝ) * s) = ((4 : ℝ) ^ j) ^ s := by
  have h1 : (2 : ℝ) ^ (2 * (j : ℝ) * s) = ((2 : ℝ) ^ (2 * (j : ℝ))) ^ s := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h1]
  congr 1
  have h2 : (2 : ℝ) ^ (2 * (j : ℝ)) = ((2 : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2, Real.rpow_natCast]
  norm_num

end BasicHelpers

section Part1

private noncomputable def lpCutoff (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t ≤ 4 then (4 - t) / 3 else 0

private lemma lpCutoff_bounds (t : ℝ) : 0 ≤ lpCutoff t ∧ lpCutoff t ≤ 1 := by
  unfold lpCutoff
  split_ifs <;> constructor <;> linarith

private lemma lpCutoff_antitone {t1 t2 : ℝ} (h : t1 ≤ t2) :
    lpCutoff t2 ≤ lpCutoff t1 := by
  unfold lpCutoff
  split_ifs <;> linarith

private lemma lpCutoff_eq_one {t : ℝ} (h : t ≤ 1) : lpCutoff t = 1 := by
  simp [lpCutoff, h]

private lemma lpCutoff_eq_zero {t : ℝ} (h : 4 < t) : lpCutoff t = 0 := by
  unfold lpCutoff
  split_ifs <;> linarith

private noncomputable def stdPsi0 {d : ℕ} (ξ : Fin d → ℝ) : ℝ :=
  lpCutoff (xiNormSq ξ)

private noncomputable def stdPsi {d : ℕ} (j : ℕ) (ξ : Fin d → ℝ) : ℝ :=
  if j = 0 then 0
  else lpCutoff (xiNormSq ξ / (4 : ℝ) ^ j) - lpCutoff (xiNormSq ξ / (4 : ℝ) ^ (j - 1))

private lemma stdPsi_telescope {d : ℕ} (ξ : Fin d → ℝ) :
    ∀ N : ℕ, stdPsi0 ξ + ∑ j ∈ Finset.Icc 1 N, stdPsi j ξ =
      lpCutoff (xiNormSq ξ / (4 : ℝ) ^ N)
  | 0 => by
    simp [stdPsi0]
  | N + 1 => by
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    have ih := stdPsi_telescope ξ N
    have hstep : stdPsi (N + 1) ξ =
        lpCutoff (xiNormSq ξ / (4 : ℝ) ^ (N + 1)) - lpCutoff (xiNormSq ξ / (4 : ℝ) ^ N) := by
      simp [stdPsi]
    linarith

private lemma part1_exists_lp_partition (d : ℕ) :
    ∃ (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ),
      IsLittlewoodPaleyPartition ψ0 ψ := by
  refine ⟨stdPsi0, stdPsi, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    exact lpCutoff_bounds (xiNormSq ξ)
  · intro j ξ
    by_cases hj : j = 0
    · subst hj
      simp [stdPsi]
    · simp only [stdPsi, hj, ↓reduceIte]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (j - 1) := by positivity
      have h4le : (4 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ j := by
        have hle : j - 1 ≤ j := Nat.sub_le j 1
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hle
      have hdiv : xiNormSq ξ / (4 : ℝ) ^ j ≤ xiNormSq ξ / (4 : ℝ) ^ (j - 1) :=
        div_le_div_of_nonneg_left (xiNormSq_nonneg ξ) h4pos h4le
      have hlo := lpCutoff_antitone hdiv
      have hb1 := lpCutoff_bounds (xiNormSq ξ / (4 : ℝ) ^ j)
      have hb2 := lpCutoff_bounds (xiNormSq ξ / (4 : ℝ) ^ (j - 1))
      constructor <;> linarith
  · intro ξ hξ
    exact lpCutoff_eq_zero hξ
  · intro j ξ hj hsup
    have hj0 : j ≠ 0 := by omega
    simp only [stdPsi, hj0, ↓reduceIte]
    rcases hsup with hlt | hgt
    · rw [two_pow_sq_eq_four_pow] at hlt
      have h4pos1 : (0 : ℝ) < (4 : ℝ) ^ (j - 1) := by positivity
      have h4pos2 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      have h4le : (4 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.sub_le j 1)
      have hd1 : xiNormSq ξ / (4 : ℝ) ^ (j - 1) ≤ 1 := (div_le_one h4pos1).2 (le_of_lt hlt)
      have hd2 : xiNormSq ξ / (4 : ℝ) ^ j ≤ 1 := (div_le_one h4pos2).2 (le_trans (le_of_lt hlt) h4le)
      rw [lpCutoff_eq_one hd2, lpCutoff_eq_one hd1, sub_self]
    · rw [two_pow_sq_eq_four_pow] at hgt
      have h4pos1 : (0 : ℝ) < (4 : ℝ) ^ (j - 1) := by positivity
      have h4pos2 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      have h4mul : 4 * (4 : ℝ) ^ j = (4 : ℝ) ^ (j + 1) := by ring
      have h4le : 4 * (4 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ (j + 1) := by
        have hle : j - 1 ≤ j := Nat.sub_le j 1
        have hp : (4 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hle
        linarith
      have hd2 : 4 < xiNormSq ξ / (4 : ℝ) ^ j := (lt_div_iff₀ h4pos2).2 (by linarith)
      have hd1 : 4 < xiNormSq ξ / (4 : ℝ) ^ (j - 1) := (lt_div_iff₀ h4pos1).2 (by linarith)
      rw [lpCutoff_eq_zero hd2, lpCutoff_eq_zero hd1, sub_self]
  · intro ξ N hN
    rw [stdPsi_telescope]
    rw [two_pow_sq_eq_four_pow] at hN
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
    exact lpCutoff_eq_one ((div_le_one h4pos).2 (le_of_lt hN))

end Part1

section Part2

private lemma sq_sum_le_card_mul_sum_sq_finset (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have hsub : ∀ j, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma lp_sum_sq_ge_one_third {d : ℕ}
    {ψ0 : (Fin d → ℝ) → ℝ} {ψ : ℕ → (Fin d → ℝ) → ℝ}
    (hLP : IsLittlewoodPaleyPartition ψ0 ψ)
    (ξ : Fin d → ℝ) (N : ℕ) (hN : xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2) :
    (1 : ℝ) ≤ 3 * (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, ψ j ξ ^ 2) := by
  rcases hLP with ⟨_, _, hsup0, hsupj, hsum1⟩
  have h1 := hsum1 ξ N hN
  let A : Finset ℕ := (Finset.Icc 1 N).filter (fun j => ψ j ξ ≠ 0)
  have hsumA : ∑ j ∈ Finset.Icc 1 N, ψ j ξ = ∑ j ∈ A, ψ j ξ := by
    symm
    exact Finset.sum_filter_of_ne (fun j _ hne => hne)
  have hsqA : ∑ j ∈ Finset.Icc 1 N, ψ j ξ ^ 2 = ∑ j ∈ A, ψ j ξ ^ 2 := by
    symm
    refine Finset.sum_filter_of_ne ?_
    intro j _ hne
    exact fun h0 => hne (by rw [h0]; norm_num)
  rw [hsumA] at h1
  rw [hsqA]
  by_cases hle4 : xiNormSq ξ ≤ 4
  · have hAsub : A ⊆ Finset.Icc 1 2 := by
      intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj with ⟨⟨hj1, _⟩, hne⟩
      simp only [Finset.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hgt2
      have hj3 : 3 ≤ j := by omega
      have hpow : (4 : ℝ) < ((2 : ℝ) ^ (j - 1)) ^ 2 := by
        rw [two_pow_sq_eq_four_pow]
        have h2le : 2 ≤ j - 1 := by omega
        have hp : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (j - 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h2le
        linarith [show (4 : ℝ) < (4 : ℝ) ^ 2 by norm_num]
      exact hne (hsupj j ξ hj1 (Or.inl (lt_of_le_of_lt hle4 hpow)))
    have hcard : A.card ≤ 2 := by
      have hc := Finset.card_le_card hAsub
      simpa using hc
    have hcardR : (A.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hcs := sq_sum_le_card_mul_sum_sq_finset A (fun j => ψ j ξ)
    have hsum_sq_nn : 0 ≤ ∑ j ∈ A, ψ j ξ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcs2 : (∑ j ∈ A, ψ j ξ) ^ 2 ≤ 2 * ∑ j ∈ A, ψ j ξ ^ 2 := by
      nlinarith
    have hkey : (2 * ψ0 ξ - ∑ j ∈ A, ψ j ξ) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  · push Not at hle4
    have hψ0 : ψ0 ξ = 0 := hsup0 ξ hle4
    rw [hψ0] at h1 ⊢
    simp only [zero_add] at h1
    have hAne : A.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at h1
      norm_num at h1
    let j0 := A.min' hAne
    have hj0_mem : j0 ∈ A := Finset.min'_mem A hAne
    have hj0_props := Finset.mem_filter.1 hj0_mem
    have hj0_ge1 : 1 ≤ j0 := (Finset.mem_Icc.1 hj0_props.1).1
    have hxi_le : xiNormSq ξ ≤ ((2 : ℝ) ^ (j0 + 1)) ^ 2 := by
      by_contra hgt
      push Not at hgt
      exact hj0_props.2 (hsupj j0 ξ hj0_ge1 (Or.inr hgt))
    have hAsub : A ⊆ Finset.Icc j0 (j0 + 2) := by
      intro j hj
      have hj_le : j0 ≤ j := Finset.min'_le A j hj
      have hj_props := Finset.mem_filter.1 hj
      have hj_ge1 : 1 ≤ j := (Finset.mem_Icc.1 hj_props.1).1
      have hxi_ge : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ xiNormSq ξ := by
        by_contra hlt
        push Not at hlt
        exact hj_props.2 (hsupj j ξ hj_ge1 (Or.inl hlt))
      have hpow_le : (4 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ (j0 + 1) := by
        rw [← two_pow_sq_eq_four_pow, ← two_pow_sq_eq_four_pow]
        exact le_trans hxi_ge hxi_le
      have hexp_le : j - 1 ≤ j0 + 1 := by
        by_contra hgt
        push Not at hgt
        have hlt : (4 : ℝ) ^ (j0 + 1) < (4 : ℝ) ^ (j - 1) :=
          pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) hgt
        linarith
      simp only [Finset.mem_Icc]
      omega
    have hcard : A.card ≤ 3 := by
      have hc := Finset.card_le_card hAsub
      have hIcc_card : (Finset.Icc j0 (j0 + 2)).card = 3 := by
        rw [Nat.card_Icc]
        omega
      omega
    have hcardR : (A.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hcs := sq_sum_le_card_mul_sum_sq_finset A (fun j => ψ j ξ)
    have hsum_sq_nn : 0 ≤ ∑ j ∈ A, ψ j ξ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [h1] at hcs
    nlinarith

private lemma part2_pointwise_equiv (d : ℕ) (s : ℝ) (hs : 0 < s)
    (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ)
    (hLP : IsLittlewoodPaleyPartition ψ0 ψ)
    (ξ : Fin d → ℝ) (N : ℕ) (hN : xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2) :
    ((4 : ℝ) ^ s)⁻¹ *
      (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) ≤
      (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ∧
    (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ≤
      3 * (1 + 16 * Real.pi ^ 2) ^ s *
      (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) := by
  have hLP' := hLP
  rcases hLP with ⟨hb0, hbj, hsup0, hsupj, hsum1⟩
  have h1 := hsum1 ξ N hN
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 4 * Real.pi ^ 2 * xiNormSq ξ := by
    have hxi := xiNormSq_nonneg ξ
    have hpi := four_pi_sq_gt_one
    nlinarith
  have hbase_pos : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * xiNormSq ξ := by linarith
  have h4s_pos : (0 : ℝ) < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  constructor
  · -- Lower bound: (4^s)⁻¹ * (ψ0² + ∑ 2^{2js} ψ_j²) ≤ (1 + 4π²|ξ|²)^s
    have hlow0 : ψ0 ξ ^ 2 ≤ (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ0 ξ := by
      have h0 := hb0 ξ
      have hsq : ψ0 ξ ^ 2 ≤ ψ0 ξ := by nlinarith
      have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) (le_of_lt hs)
      have hbge1 : (1 : ℝ) ≤ (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s :=
        Real.one_le_rpow hbase_ge1 (le_of_lt hs)
      have hprod : (1 : ℝ) ≤ (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by nlinarith
      nlinarith
    have hlowj : ∀ j ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2 ≤
          (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ j ξ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hbj' := hbj j ξ
      by_cases hzero : ψ j ξ = 0
      · simp [hzero]
      · have hxi_ge : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ xiNormSq ξ := by
          by_contra hlt
          push Not at hlt
          exact hzero (hsupj j ξ hj1 (Or.inl hlt))
        rw [two_pow_sq_eq_four_pow] at hxi_ge
        have h4j_le : (4 : ℝ) ^ j ≤ 4 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) := by
          have h4j_eq : (4 : ℝ) ^ j = 4 * (4 : ℝ) ^ (j - 1) := by
            have hj_eq : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hj_eq, pow_succ]
            ring
          have hpi := four_pi_sq_gt_one
          have hxi := xiNormSq_nonneg ξ
          nlinarith
        have hpow_le : (2 : ℝ) ^ (2 * (j : ℝ) * s) ≤
            (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
          rw [two_rpow_two_mul_eq_four_rpow]
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hbase_pos)]
          exact Real.rpow_le_rpow (by positivity) h4j_le (le_of_lt hs)
        have hsq : ψ j ξ ^ 2 ≤ ψ j ξ := by nlinarith
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (j : ℝ) * s) :=
          Real.rpow_nonneg (by norm_num) _
        nlinarith
    have hsum_le : ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2 ≤
        (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
      have hsj := Finset.sum_le_sum hlowj
      rw [← Finset.mul_sum] at hsj
      calc ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2
          ≤ (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ0 ξ +
              (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s *
                ∑ j ∈ Finset.Icc 1 N, ψ j ξ := by linarith
        _ = (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s *
              (ψ0 ξ + ∑ j ∈ Finset.Icc 1 N, ψ j ξ) := by ring
        _ = (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by rw [h1, mul_one]
    have hinv_pos : (0 : ℝ) ≤ ((4 : ℝ) ^ s)⁻¹ := inv_nonneg.2 (le_of_lt h4s_pos)
    calc ((4 : ℝ) ^ s)⁻¹ *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)
        ≤ ((4 : ℝ) ^ s)⁻¹ * ((4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s) :=
          mul_le_mul_of_nonneg_left hsum_le hinv_pos
      _ = (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h4s_pos), one_mul]
  · -- Upper bound: (1 + 4π²|ξ|²)^s ≤ 3 * (1 + 16π²)^s * (ψ0² + ∑ 2^{2js} ψ_j²)
    have hup0 : (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ0 ξ ^ 2 ≤
        (1 + 16 * Real.pi ^ 2) ^ s * ψ0 ξ ^ 2 := by
      by_cases hzero : ψ0 ξ = 0
      · simp [hzero]
      · have hle4 : xiNormSq ξ ≤ 4 := by
          by_contra hgt
          push Not at hgt
          exact hzero (hsup0 ξ hgt)
        have hbase_le : 1 + 4 * Real.pi ^ 2 * xiNormSq ξ ≤ 1 + 16 * Real.pi ^ 2 := by
          have hpi2 : (0 : ℝ) ≤ Real.pi ^ 2 := sq_nonneg _
          nlinarith
        have hrpow := Real.rpow_le_rpow (le_of_lt hbase_pos) hbase_le (le_of_lt hs)
        exact mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
    have hupj : ∀ j ∈ Finset.Icc 1 N,
        (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ j ξ ^ 2 ≤
          (1 + 16 * Real.pi ^ 2) ^ s * ((2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      by_cases hzero : ψ j ξ = 0
      · simp [hzero]
      · have hle : xiNormSq ξ ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by
          by_contra hgt
          push Not at hgt
          exact hzero (hsupj j ξ hj1 (Or.inr hgt))
        rw [two_pow_sq_eq_four_pow] at hle
        have h4j_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ j :=
          one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
        have h4jp1 : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by ring
        have hbase_le : 1 + 4 * Real.pi ^ 2 * xiNormSq ξ ≤
            (1 + 16 * Real.pi ^ 2) * (4 : ℝ) ^ j := by
          have hpi2 : (0 : ℝ) ≤ Real.pi ^ 2 := sq_nonneg _
          nlinarith
        have hrpow : (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ≤
            (1 + 16 * Real.pi ^ 2) ^ s * (2 : ℝ) ^ (2 * (j : ℝ) * s) := by
          rw [two_rpow_two_mul_eq_four_rpow]
          rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + 16 * Real.pi ^ 2) (by positivity)]
          exact Real.rpow_le_rpow (le_of_lt hbase_pos) hbase_le (le_of_lt hs)
        have hmul := mul_le_mul_of_nonneg_right hrpow (sq_nonneg (ψ j ξ))
        linarith
    have hsum_up : (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s *
        (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, ψ j ξ ^ 2) ≤
        (1 + 16 * Real.pi ^ 2) ^ s *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) := by
      have hsj := Finset.sum_le_sum hupj
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsj
      linarith
    have hcs := lp_sum_sq_ge_one_third hLP' ξ N hN
    have hbp_s : (0 : ℝ) ≤ (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s :=
      Real.rpow_nonneg (le_of_lt hbase_pos) s
    have hstep : (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ≤
        3 * ((1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, ψ j ξ ^ 2)) := by
      nlinarith
    linarith

end Part2

section Part3

private lemma part3_symbol_reduction (d : ℕ) (s : ℝ) (hs : 0 < s) (ξ : Fin d → ℝ) :
    (1 / 2 : ℝ) * (1 + homogSymbol s ξ) ≤ besselSymbol s ξ ∧
    besselSymbol s ξ ≤ (2 : ℝ) ^ (s / 2) * (1 + homogSymbol s ξ) ∧
    ((1 / 4 : ℝ) ≤ xiNormSq ξ →
      besselSymbol s ξ =
        reductionMultiplier s (Real.sqrt (xiNormSq ξ)) * homogSymbol s ξ ∧
      homogSymbol s ξ =
        reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) * besselSymbol s ξ ∧
      1 ≤ reductionMultiplier s (Real.sqrt (xiNormSq ξ)) ∧
      reductionMultiplier s (Real.sqrt (xiNormSq ξ)) ≤ (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2) ∧
      (1 + (Real.pi ^ 2)⁻¹) ^ (-(s / 2)) ≤ reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) ∧
      reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) ≤ 1) := by
  unfold besselSymbol homogSymbol reductionMultiplier
  set u : ℝ := 4 * Real.pi ^ 2 * xiNormSq ξ
  have hu_nn : 0 ≤ u := by
    have hxi := xiNormSq_nonneg ξ
    have hpi := four_pi_sq_gt_one
    nlinarith
  have hs2 : 0 < s / 2 := by linarith
  have h1u_nn : 0 ≤ 1 + u := by linarith
  have h1_le_bessel : (1 : ℝ) ≤ (1 + u) ^ (s / 2) :=
    Real.one_le_rpow (by linarith) (le_of_lt hs2)
  have hu_le_bessel : u ^ (s / 2) ≤ (1 + u) ^ (s / 2) :=
    Real.rpow_le_rpow hu_nn (by linarith) (le_of_lt hs2)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · by_cases hu1 : u ≤ 1
    · have h1u_le2 : 1 + u ≤ 2 := by linarith
      have hr : (1 + u) ^ (s / 2) ≤ (2 : ℝ) ^ (s / 2) :=
        Real.rpow_le_rpow h1u_nn h1u_le2 (le_of_lt hs2)
      have hu_s_nn : 0 ≤ u ^ (s / 2) := Real.rpow_nonneg hu_nn _
      have h2s_nn : 0 ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    · push Not at hu1
      have h1u_le2u : 1 + u ≤ 2 * u := by linarith
      have hr : (1 + u) ^ (s / 2) ≤ (2 : ℝ) ^ (s / 2) * u ^ (s / 2) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu_nn]
        exact Real.rpow_le_rpow h1u_nn h1u_le2u (le_of_lt hs2)
      have h2s_nn : 0 ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_nonneg (by norm_num) _
      nlinarith
  · intro hge
    have hxi_nn : 0 ≤ xiNormSq ξ := xiNormSq_nonneg ξ
    have hsq : Real.sqrt (xiNormSq ξ) ^ 2 = xiNormSq ξ := Real.sq_sqrt hxi_nn
    rw [hsq]
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hu_ge_pi2 : Real.pi ^ 2 ≤ u := by
      dsimp only [u]
      nlinarith
    have hu_pos : 0 < u := lt_of_lt_of_le hpi2_pos hu_ge_pi2
    have hinv_pos : 0 < u⁻¹ := inv_pos.2 hu_pos
    have hinv_le : u⁻¹ ≤ (Real.pi ^ 2)⁻¹ := inv_anti₀ hpi2_pos hu_ge_pi2
    have h1inv_ge1 : (1 : ℝ) ≤ 1 + u⁻¹ := by linarith
    have h1inv_pos : (0 : ℝ) < 1 + u⁻¹ := by linarith
    have hfac_eq : 1 + u = (1 + u⁻¹) * u := by
      field_simp [ne_of_gt hu_pos]
      ring
    have hfac1 : (1 + u) ^ (s / 2) = (1 + u⁻¹) ^ (s / 2) * u ^ (s / 2) := by
      rw [hfac_eq, Real.mul_rpow (le_of_lt h1inv_pos) (le_of_lt hu_pos)]
    have hfac2 : u ^ (s / 2) = (1 + u⁻¹) ^ (-s / 2) * (1 + u) ^ (s / 2) := by
      rw [hfac1, ← mul_assoc, ← Real.rpow_add h1inv_pos]
      have hzero : -s / 2 + s / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero, one_mul]
    refine ⟨hfac1, hfac2, ?_, ?_, ?_, ?_⟩
    · exact Real.one_le_rpow h1inv_ge1 (le_of_lt hs2)
    · exact Real.rpow_le_rpow (le_of_lt h1inv_pos) (by linarith) (le_of_lt hs2)
    · have hneg : -s / 2 = -(s / 2) := by ring
      rw [hneg, Real.rpow_neg (le_of_lt h1inv_pos), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1inv_pos _)
        (Real.rpow_le_rpow (le_of_lt h1inv_pos) (by linarith) (le_of_lt hs2))
    · have hneg : -s / 2 = -(s / 2) := by ring
      rw [hneg, Real.rpow_neg (le_of_lt h1inv_pos)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1inv_ge1 (le_of_lt hs2))

end Part3

section Part4

private lemma hasDerivAt_reductionMultiplier (p r : ℝ) (hr : (1 / 2 : ℝ) ≤ r) :
    HasDerivAt (reductionMultiplier p)
      ((p / 2) * (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (p / 2 - 1) *
        (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2)) r := by
  have hr_pos : 0 < r := by linarith
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hden_pos : 0 < 4 * Real.pi ^ 2 * r ^ 2 := by positivity
  have hu_pos : 0 < 1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹ := by positivity
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hmul : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2)
      (4 * Real.pi ^ 2 * (2 * r)) r := hsq.const_mul (4 * Real.pi ^ 2)
  have hinv : HasDerivAt (fun x : ℝ => (4 * Real.pi ^ 2 * x ^ 2)⁻¹)
      (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2) r :=
    hmul.inv (ne_of_gt hden_pos)
  have hadd : HasDerivAt (fun x : ℝ => 1 + (4 * Real.pi ^ 2 * x ^ 2)⁻¹)
      (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2) r :=
    hinv.const_add 1
  have hrpow := hadd.rpow_const (p := p / 2) (Or.inl (ne_of_gt hu_pos))
  exact hrpow.congr_deriv (by ring)

private lemma mikhlin_abs_bound (p r : ℝ) (hr : (1 / 2 : ℝ) ≤ r) :
    |r * ((p / 2) * (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (p / 2 - 1) *
      (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2))| ≤
      |p| * (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (p / 2) := by
  have hr_pos : 0 < r := by linarith
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hden_pos : 0 < 4 * Real.pi ^ 2 * r ^ 2 := by positivity
  set u : ℝ := 1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹
  have hu_pos : 0 < u := by positivity
  have hsimp : r * ((p / 2) * u ^ (p / 2 - 1) *
      (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2)) =
      -(p * (u ^ (p / 2 - 1) * (4 * Real.pi ^ 2 * r ^ 2)⁻¹)) := by
    field_simp [ne_of_gt hr_pos, ne_of_gt hpi2_pos]
  rw [hsimp, abs_neg, abs_mul]
  have hpos_rhs : 0 ≤ u ^ (p / 2 - 1) * (4 * Real.pi ^ 2 * r ^ 2)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hu_pos) _) (inv_nonneg.2 (le_of_lt hden_pos))
  rw [abs_of_nonneg hpos_rhs]
  have hinv_le_u : (4 * Real.pi ^ 2 * r ^ 2)⁻¹ ≤ u := by
    dsimp only [u]
    linarith
  have hstep : u ^ (p / 2 - 1) * (4 * Real.pi ^ 2 * r ^ 2)⁻¹ ≤ u ^ (p / 2 - 1) * u :=
    mul_le_mul_of_nonneg_left hinv_le_u (Real.rpow_nonneg (le_of_lt hu_pos) _)
  have hmerge : u ^ (p / 2 - 1) * u = u ^ (p / 2) := by
    calc u ^ (p / 2 - 1) * u = u ^ (p / 2 - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (p / 2 - 1 + 1) := (Real.rpow_add hu_pos _ _).symm
      _ = u ^ (p / 2) := by congr 1; ring
  rw [hmerge] at hstep
  exact mul_le_mul_of_nonneg_left hstep (abs_nonneg p)

private lemma part4_mikhlin_deriv (s r : ℝ) (hs : 0 < s) (hr : (1 / 2 : ℝ) ≤ r) :
    (∃ d1 : ℝ, HasDerivAt (reductionMultiplier s) d1 r ∧
      |r * d1| ≤ s * (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2)) ∧
    (∃ d2 : ℝ, HasDerivAt (reductionMultiplier (-s)) d2 r ∧
      |r * d2| ≤ s) := by
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hr2 : (1 : ℝ) ≤ 4 * r ^ 2 := by nlinarith
  have hden_ge : Real.pi ^ 2 ≤ 4 * Real.pi ^ 2 * r ^ 2 := by nlinarith
  have hinv_le : (4 * Real.pi ^ 2 * r ^ 2)⁻¹ ≤ (Real.pi ^ 2)⁻¹ :=
    inv_anti₀ hpi2_pos hden_ge
  have hu_ge1 : (1 : ℝ) ≤ 1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹ := by
    have : 0 ≤ (4 * Real.pi ^ 2 * r ^ 2)⁻¹ := by positivity
    linarith
  have hu_pos : (0 : ℝ) < 1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹ := by linarith
  constructor
  · refine ⟨_, hasDerivAt_reductionMultiplier s r hr, ?_⟩
    have hb := mikhlin_abs_bound s r hr
    rw [abs_of_pos hs] at hb
    have hrpow : (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (s / 2) ≤
        (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2) :=
      Real.rpow_le_rpow (le_of_lt hu_pos) (by linarith) (by linarith)
    exact le_trans hb (mul_le_mul_of_nonneg_left hrpow (le_of_lt hs))
  · refine ⟨_, hasDerivAt_reductionMultiplier (-s) r hr, ?_⟩
    have hb := mikhlin_abs_bound (-s) r hr
    rw [abs_neg, abs_of_pos hs] at hb
    have hrpow_le1 : (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (-s / 2) ≤ 1 := by
      have hneg : -s / 2 = -(s / 2) := by ring
      rw [hneg, Real.rpow_neg (le_of_lt hu_pos)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu_ge1 (by linarith))
    calc _ ≤ s * (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (-s / 2) := hb
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (le_of_lt hs)
      _ = s := mul_one s

end Part4

section Part5

private lemma besselSymbol_sq (s : ℝ) {d : ℕ} (ξ : Fin d → ℝ) :
    besselSymbol s ξ ^ 2 = (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
  unfold besselSymbol
  have hpos := one_add_four_pi_sq_pos ξ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]
  congr 1
  push_cast
  ring

private lemma part5_l2_norm_equiv (d : ℕ) (s : ℝ) (hs : 0 < s)
    (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ)
    (hLP : IsLittlewoodPaleyPartition ψ0 ψ)
    (S : Finset (Fin d → ℝ)) (w F : (Fin d → ℝ) → ℝ) (N : ℕ)
    (hw : ∀ ξ ∈ S, 0 ≤ w ξ)
    (hN : ∀ ξ ∈ S, xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2) :
    (Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ *
      (lpLowL2Norm ψ0 S w F + lpHighL2Norm s ψ N S w F) ≤
      besselL2Norm s S w F ∧
    besselL2Norm s S w F ≤
      Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) *
      (lpLowL2Norm ψ0 S w F + lpHighL2Norm s ψ N S w F) := by
  set E2 : ℝ := ∑ ξ ∈ S, w ξ * (besselSymbol s ξ * F ξ) ^ 2
  set A2 : ℝ := ∑ ξ ∈ S, w ξ * (ψ0 ξ * F ξ) ^ 2
  set B2 : ℝ := ∑ j ∈ Finset.Icc 1 N,
    (2 : ℝ) ^ (2 * (j : ℝ) * s) * ∑ ξ ∈ S, w ξ * (ψ j ξ * F ξ) ^ 2
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun ξ hξ => mul_nonneg (hw ξ hξ) (sq_nonneg _)
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun ξ hξ => mul_nonneg (hw ξ hξ) (sq_nonneg _)
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun ξ hξ => mul_nonneg (hw ξ hξ) (sq_nonneg _))
  have hE2_eq : E2 = ∑ ξ ∈ S, (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * (w ξ * F ξ ^ 2) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_pow, besselSymbol_sq]
    ring
  have hAB_eq : A2 + B2 =
      ∑ ξ ∈ S, (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) *
        (w ξ * F ξ ^ 2) := by
    have hA : A2 = ∑ ξ ∈ S, ψ0 ξ ^ 2 * (w ξ * F ξ ^ 2) :=
      Finset.sum_congr rfl fun ξ _ => by ring
    have hB : B2 = ∑ ξ ∈ S,
        (∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) * (w ξ * F ξ ^ 2) := by
      dsimp only [B2]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    ring
  have hsq_lo : ((4 : ℝ) ^ s)⁻¹ * (A2 + B2) ≤ E2 := by
    rw [hE2_eq, hAB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hpt := (part2_pointwise_equiv d s hs ψ0 ψ hLP ξ N (hN ξ hξ)).1
    have hwf : 0 ≤ w ξ * F ξ ^ 2 := mul_nonneg (hw ξ hξ) (sq_nonneg _)
    calc ((4 : ℝ) ^ s)⁻¹ *
          ((ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) *
            (w ξ * F ξ ^ 2))
        = (((4 : ℝ) ^ s)⁻¹ *
            (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)) *
          (w ξ * F ξ ^ 2) := by ring
      _ ≤ (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * (w ξ * F ξ ^ 2) :=
          mul_le_mul_of_nonneg_right hpt hwf
  have hsq_hi : E2 ≤ 3 * (1 + 16 * Real.pi ^ 2) ^ s * (A2 + B2) := by
    rw [hE2_eq, hAB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hpt := (part2_pointwise_equiv d s hs ψ0 ψ hLP ξ N (hN ξ hξ)).2
    have hwf : 0 ≤ w ξ * F ξ ^ 2 := mul_nonneg (hw ξ hξ) (sq_nonneg _)
    calc (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * (w ξ * F ξ ^ 2)
        ≤ (3 * (1 + 16 * Real.pi ^ 2) ^ s *
            (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)) *
          (w ξ * F ξ ^ 2) := mul_le_mul_of_nonneg_right hpt hwf
      _ = 3 * (1 + 16 * Real.pi ^ 2) ^ s *
          ((ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) *
            (w ξ * F ξ ^ 2)) := by ring
  change (Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ * (Real.sqrt A2 + Real.sqrt B2) ≤ Real.sqrt E2 ∧
    Real.sqrt E2 ≤ Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) * (Real.sqrt A2 + Real.sqrt B2)
  have hA_nn : 0 ≤ Real.sqrt A2 := Real.sqrt_nonneg A2
  have hB_nn : 0 ≤ Real.sqrt B2 := Real.sqrt_nonneg B2
  have h4s_eq : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  constructor
  · have hsum_sq : (Real.sqrt A2 + Real.sqrt B2) ^ 2 ≤ 2 * (A2 + B2) := by
      have hdiff : (Real.sqrt A2 - Real.sqrt B2) ^ 2 ≥ 0 := sq_nonneg _
      have hsqA : Real.sqrt A2 ^ 2 = A2 := Real.sq_sqrt hA2_nn
      have hsqB : Real.sqrt B2 ^ 2 = B2 := Real.sq_sqrt hB2_nn
      nlinarith
    have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hden_pos : 0 < Real.sqrt 2 * (2 : ℝ) ^ s :=
      mul_pos (Real.sqrt_pos.2 (by norm_num)) h2s_pos
    have hden_sq : (Real.sqrt 2 * (2 : ℝ) ^ s) ^ 2 = 2 * (4 : ℝ) ^ s := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h4s_eq]
    have hlhs_sq : ((Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ * (Real.sqrt A2 + Real.sqrt B2)) ^ 2 ≤ E2 := by
      rw [mul_pow, inv_pow, hden_sq]
      have hinv2_nn : 0 ≤ (2 * (4 : ℝ) ^ s)⁻¹ := by positivity
      calc (2 * (4 : ℝ) ^ s)⁻¹ * (Real.sqrt A2 + Real.sqrt B2) ^ 2
          ≤ (2 * (4 : ℝ) ^ s)⁻¹ * (2 * (A2 + B2)) := mul_le_mul_of_nonneg_left hsum_sq hinv2_nn
        _ = ((4 : ℝ) ^ s)⁻¹ * (A2 + B2) := by
            rw [mul_inv, mul_comm ((2 : ℝ)⁻¹), mul_assoc, ← mul_assoc (2 : ℝ)⁻¹,
              inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
        _ ≤ E2 := hsq_lo
    have hlhs_nn : 0 ≤ (Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ * (Real.sqrt A2 + Real.sqrt B2) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nn]
    exact Real.sqrt_le_sqrt hlhs_sq
  · have hAB_le : A2 + B2 ≤ (Real.sqrt A2 + Real.sqrt B2) ^ 2 := by
      have hsqA : Real.sqrt A2 ^ 2 = A2 := Real.sq_sqrt hA2_nn
      have hsqB : Real.sqrt B2 ^ 2 = B2 := Real.sq_sqrt hB2_nn
      nlinarith
    have h16_pos : 0 < 1 + 16 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
    have hrpow_sq : ((1 + 16 * Real.pi ^ 2) ^ (s / 2)) ^ 2 = (1 + 16 * Real.pi ^ 2) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h16_pos)]
      congr 1
      push_cast
      ring
    have hrhs_nn : 0 ≤ Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) *
        (Real.sqrt A2 + Real.sqrt B2) :=
      mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg 3) (Real.rpow_nonneg (le_of_lt h16_pos) _))
        (add_nonneg hA_nn hB_nn)
    have hE2_le : E2 ≤ (Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) *
        (Real.sqrt A2 + Real.sqrt B2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hrpow_sq]
      have hcoef_nn : 0 ≤ 3 * (1 + 16 * Real.pi ^ 2) ^ s :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt h16_pos) _)
      exact le_trans hsq_hi (mul_le_mul_of_nonneg_left hAB_le hcoef_nn)
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hE2_le

end Part5

theorem OMA.solution : type_of% @OMA.S_mo_314646.main :=
  ⟨part1_exists_lp_partition, part2_pointwise_equiv, part3_symbol_reduction,
    part4_mikhlin_deriv, part5_l2_norm_equiv⟩
