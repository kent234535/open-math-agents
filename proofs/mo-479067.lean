import OMAStatements.S_mo_479067
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OMA.S_mo_479067
open scoped BigOperators

namespace OMA.P_mo_479067

private theorem part1 :
    ∀ (N : Nat) (a_f a_ff : Nat → ℝ),
      (∀ p ∈ N.primeFactors, |a_f p| ≤ 2 ∧ |a_ff p| ≤ 4) →
      |∑ p ∈ N.primeFactors, (a_ff p - (a_f p) ^ 2) / (p : ℝ)| ≤
        8 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ N.primeFactors, (a_f p) ^ 2 / (p : ℝ) ≤
        4 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) := by
  intro N a_f a_ff hbound
  have hsq : ∀ p ∈ N.primeFactors, (a_f p) ^ 2 ≤ 4 := by
    intro p hp
    have h1 : |a_f p| ≤ 2 := (hbound p hp).1
    have h2 : |a_f p| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith
  refine ⟨?_, ?_⟩
  · calc |∑ p ∈ N.primeFactors, (a_ff p - (a_f p) ^ 2) / (p : ℝ)|
        ≤ ∑ p ∈ N.primeFactors, |(a_ff p - (a_f p) ^ 2) / (p : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ N.primeFactors, 8 * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          rw [abs_div, abs_of_nonneg hp0, mul_one_div]
          refine div_le_div_of_nonneg_right ?_ hp0
          have hff : |a_ff p| ≤ 4 := (hbound p hp).2
          have hf2 : (a_f p) ^ 2 ≤ 4 := hsq p hp
          have hf2nn : 0 ≤ (a_f p) ^ 2 := sq_nonneg _
          calc |a_ff p - (a_f p) ^ 2|
              ≤ |a_ff p| + |(a_f p) ^ 2| := abs_sub _ _
            _ = |a_ff p| + (a_f p) ^ 2 := by rw [abs_of_nonneg hf2nn]
            _ ≤ 4 + 4 := add_le_add hff hf2
            _ = 8 := by norm_num
      _ = 8 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) := by
          rw [← Finset.mul_sum]
  · calc ∑ p ∈ N.primeFactors, (a_f p) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ N.primeFactors, 4 * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hsq p hp) hp0
      _ = 4 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) := by
          rw [← Finset.mul_sum]

private theorem nth_prime_le_orderEmb {S : Finset Nat} (hS : ∀ p ∈ S, Nat.Prime p)
    (k : Nat) (hk : k < S.card) :
    Nat.nth Nat.Prime k ≤ S.orderEmbOfFin rfl ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have hp : Nat.Prime (S.orderEmbOfFin rfl ⟨0, hk⟩) :=
      hS _ (Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩)
    rw [Nat.nth_zero]
    exact le_trans (Nat.sInf_le Nat.prime_two) hp.two_le
  | succ k ih =>
    have hk' : k < S.card := Nat.lt_of_succ_lt hk
    have hlt : Nat.nth Nat.Prime k < S.orderEmbOfFin rfl ⟨k + 1, hk⟩ :=
      lt_of_le_of_lt (ih hk') ((S.orderEmbOfFin rfl).strictMono (Nat.lt_succ_self k))
    have hp : Nat.Prime (S.orderEmbOfFin rfl ⟨k + 1, hk⟩) :=
      hS _ (Finset.orderEmbOfFin_mem S rfl ⟨k + 1, hk⟩)
    have hcount : k < Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨k + 1, hk⟩) := by
      by_contra hle
      push Not at hle
      have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime hle
      rw [Nat.nth_count hp] at hmono
      exact absurd hmono (not_le_of_gt hlt)
    have hle_succ : k + 1 ≤ Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨k + 1, hk⟩) := hcount
    calc Nat.nth Nat.Prime (k + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (S.orderEmbOfFin rfl ⟨k + 1, hk⟩)) :=
          Nat.nth_monotone Nat.infinite_setOfPred_prime hle_succ
      _ = S.orderEmbOfFin rfl ⟨k + 1, hk⟩ := Nat.nth_count hp

private theorem part2 :
    ∀ N : Nat, 1 ≤ N →
      (∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) ≤ N ∧
      ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤
        ∑ k ∈ Finset.range N.primeFactors.card, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) := by
  intro N hN
  let S := N.primeFactors
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  let emb := S.orderEmbOfFin (rfl : S.card = S.card)
  have hle : ∀ k : Fin S.card, Nat.nth Nat.Prime k.1 ≤ emb k :=
    fun k => nth_prime_le_orderEmb hS k.1 k.2
  have himage : Finset.univ.image emb = S := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl k
    · intro hp
      exact ⟨(S.orderIsoOfFin rfl).symm ⟨p, hp⟩,
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨p, hp⟩)⟩
  have hprod_emb : (∏ k : Fin S.card, emb k) = ∏ p ∈ S, p := by
    conv_rhs => rw [← himage]
    rw [Finset.prod_image (fun a _ b _ h => emb.injective h)]
  have hsum_emb : (∑ k : Fin S.card, (1 : ℝ) / (emb k : ℝ)) = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    conv_rhs => rw [← himage]
    rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]
  refine ⟨?_, ?_⟩
  · calc ∏ k ∈ Finset.range S.card, Nat.nth Nat.Prime k
        = ∏ k : Fin S.card, Nat.nth Nat.Prime k.1 := (Fin.prod_univ_eq_prod_range _ _).symm
      _ ≤ ∏ k : Fin S.card, emb k := Finset.prod_le_prod' (fun k _ => hle k)
      _ = ∏ p ∈ S, p := hprod_emb
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  · calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        = ∑ k : Fin S.card, (1 : ℝ) / (emb k : ℝ) := hsum_emb.symm
      _ ≤ ∑ k : Fin S.card, (1 : ℝ) / (Nat.nth Nat.Prime k.1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hppos : (0 : ℝ) < (Nat.nth Nat.Prime k.1 : ℝ) := by
            exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k.1).pos
          exact one_div_le_one_div_of_le hppos (by exact_mod_cast hle k)
      _ = ∑ k ∈ Finset.range S.card, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) :=
          Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) S.card

private theorem inv_nat_le_log_diff (n : Nat) (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : Nat) : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hdiv : (0 : ℝ) < ((n - 1 : Nat) : ℝ) / (n : ℝ) := div_pos hn1 hn0
  have hlog := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div hn1.ne' hn0.ne'] at hlog
  have hsub : ((n : ℝ) - 1) / (n : ℝ) - 1 = -((1 : ℝ) / (n : ℝ)) := by
    field_simp [hn0.ne']
    ring
  rw [← hcast] at hsub
  linarith

private theorem harmonic_sum_le_log (M : Nat) :
    ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (n : ℝ) ≤ Real.log (max 1 M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM : M < 1
    · have hM0 : M = 0 := by omega
      subst hM0
      simp
    · have hM1 : 1 ≤ M := by omega
      have hsub : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : M + 1 ∉ Finset.Icc 2 M := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert hnot]
      rw [max_eq_right (by exact_mod_cast hM1)] at ih
      rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 1))]
      have hstep := inv_nat_le_log_diff (M + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      linarith

private theorem part3 :
    ∀ N : Nat, 8 ≤ N →
      ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (N : ℝ)) + 1 / Real.log (Real.log (N : ℝ)) := by
  intro N hN
  let y : ℝ := Real.log (N : ℝ)
  have hexp2 : Real.exp 2 < (N : ℝ) := by
    have h1 : (15 : ℝ) / 16 ≤ Real.exp (-1 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have h2 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
      have hpos : (0 : ℝ) < Real.exp (-1 / 16 : ℝ) := Real.exp_pos _
      rw [show (1 / 16 : ℝ) = -(-1 / 16 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
    have h3 : Real.exp 2 = (Real.exp (1 / 16 : ℝ)) ^ 32 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4 : (Real.exp (1 / 16 : ℝ)) ^ 32 ≤ ((16 : ℝ) / 15) ^ 32 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 32
    have h5 : ((16 : ℝ) / 15) ^ 32 < 8 := by norm_num
    have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hy2 : 2 < y := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hypos : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  let S_small : Finset Nat := N.primeFactors.filter (fun p : Nat => (p : ℝ) ≤ y)
  let S_large : Finset Nat := N.primeFactors.filter (fun p : Nat => ¬ (p : ℝ) ≤ y)
  have hsplit : ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ S_small, (1 : ℝ) / (p : ℝ) + ∑ p ∈ S_large, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p : Nat => (p : ℝ) ≤ y)]
  have hsmall : ∑ p ∈ S_small, (1 : ℝ) / (p : ℝ) ≤ Real.log y := by
    have hsub : S_small ⊆ Finset.Icc 2 (Nat.floor y) := by
      intro p hp
      simp only [S_small, Finset.mem_filter] at hp
      simp only [Finset.mem_Icc]
      refine ⟨(Nat.prime_of_mem_primeFactors hp.1).two_le, ?_⟩
      exact Nat.le_floor hp.2
    have hsum1 : ∑ p ∈ S_small, (1 : ℝ) / (p : ℝ) ≤
        ∑ n ∈ Finset.Icc 2 (Nat.floor y), (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hharm := harmonic_sum_le_log (Nat.floor y)
    have hfloor2 : 2 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy2.le)
    rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ Nat.floor y))] at hharm
    have hfloor_le : ((Nat.floor y : Nat) : ℝ) ≤ y := Nat.floor_le hypos.le
    have hfloor_pos : (0 : ℝ) < (Nat.floor y : ℝ) := by exact_mod_cast (by omega : 0 < Nat.floor y)
    have hlog_le : Real.log (Nat.floor y : ℝ) ≤ Real.log y := Real.log_le_log hfloor_pos hfloor_le
    linarith
  have hlarge : ∑ p ∈ S_large, (1 : ℝ) / (p : ℝ) ≤ 1 / Real.log y := by
    have hterm : ∑ p ∈ S_large, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ S_large, (1 : ℝ) / y := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [S_large, Finset.mem_filter, not_le] at hp
      exact one_div_le_one_div_of_le hypos hp.2.le
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hterm
    have hprod_nat : ∏ p ∈ S_large, p ≤ ∏ p ∈ N.primeFactors, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      intro p hp _
      exact (Nat.prime_of_mem_primeFactors hp).one_le
    have hpow_le : y ^ S_large.card ≤ (N : ℝ) := by
      calc y ^ S_large.card
          = ∏ _p ∈ S_large, y := (Finset.prod_const y).symm
        _ ≤ ∏ p ∈ S_large, (p : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => hypos.le) fun p hp => ?_
            simp only [S_large, Finset.mem_filter, not_le] at hp
            exact hp.2.le
        _ = ((∏ p ∈ S_large, p : Nat) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ ((∏ p ∈ N.primeFactors, p : Nat) : ℝ) := by exact_mod_cast hprod_nat
        _ ≤ (N : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega : 1 ≤ N) (Nat.prod_primeFactors_dvd N)
    have hlog_pow : (S_large.card : ℝ) * Real.log y ≤ y := by
      calc (S_large.card : ℝ) * Real.log y
          = Real.log (y ^ S_large.card) := (Real.log_pow y S_large.card).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (pow_pos hypos _) hpow_le
        _ = y := rfl
    have hdiv_le : (S_large.card : ℝ) / y ≤ 1 / Real.log y := by
      rw [div_le_div_iff₀ hypos hlogy, one_mul]
      exact hlog_pow
    linarith
  linarith

end OMA.P_mo_479067

theorem OMA.solution : type_of% @OMA.S_mo_479067.main :=
  ⟨OMA.P_mo_479067.part1, OMA.P_mo_479067.part2, OMA.P_mo_479067.part3⟩
