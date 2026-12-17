import OMAStatements.S_mo_273556
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field

/-!
# Proof for `mo-273556`: Algebraic $(\mathfrak{g}, B)$-Module Structure on BGG Category $\mathcal{O}$
-/

namespace OMA.P_mo_273556

open OMA.S_mo_273556

/-! ## Section 1: Exponential Integration of Locally Nilpotent Endomorphisms -/

private lemma smul_finset_sum {K M ι : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (s : Finset ι) (c : K) (f : ι → M) :
    c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, smul_add, ih, Finset.sum_insert ha]

private lemma finset_sum_smul {K M ι : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (s : Finset ι) (f : ι → K) (m : M) :
    (∑ i ∈ s, f i) • m = ∑ i ∈ s, f i • m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_smul, ih, Finset.sum_insert ha]

private lemma end_finset_sum_apply {K M ι : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (s : Finset ι) (f : ι → Module.End K M) (m : M) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, LinearMap.add_apply, ih, Finset.sum_insert ha]

private lemma pow_apply_eq_zero_of_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) {m : M} {N k : ℕ} (hN : (E ^ N) m = 0) (hk : N ≤ k) :
    (E ^ k) m = 0 := by
  have hsplit : k = (k - N) + N := by omega
  rw [hsplit, pow_add, Module.End.mul_apply, hN, map_zero]

private lemma expTrunc_eq_of_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) {m : M} {N N' : ℕ} (hN : (E ^ N) m = 0) (hle : N ≤ N') (u : K) :
    expTrunc E N' u m = expTrunc E N u m := by
  unfold expTrunc
  symm
  refine Finset.sum_subset (Finset.range_mono hle) ?_
  intro k _ hk
  have hNk : N ≤ k := by
    rw [Finset.mem_range] at hk
    omega
  rw [pow_apply_eq_zero_of_le E hN hNk, smul_zero]

private lemma expLN_eq_expTrunc {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (u : K) {m : M} {N : ℕ} (hN : (E ^ N) m = 0) :
    expLN E hE u m = expTrunc E N u m := by
  unfold expLN
  have hC : (E ^ (Classical.choose (hE m))) m = 0 := Classical.choose_spec (hE m)
  rw [← expTrunc_eq_of_le E hC (le_max_left (Classical.choose (hE m)) N) u,
    expTrunc_eq_of_le E hN (le_max_right (Classical.choose (hE m)) N) u]

private lemma expLN_zero {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0) (m : M) :
    expLN E hE 0 m = m := by
  rcases hE m with ⟨N, hN⟩
  have hN1 : (E ^ (N + 1)) m = 0 := pow_apply_eq_zero_of_le E hN (by omega)
  rw [expLN_eq_expTrunc E hE 0 hN1, expTrunc, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [zero_pow hk0, zero_div, zero_smul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot

private lemma expLN_add_m {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (u : K) (m₁ m₂ : M) :
    expLN E hE u (m₁ + m₂) = expLN E hE u m₁ + expLN E hE u m₂ := by
  rcases hE m₁ with ⟨N₁, hN₁⟩
  rcases hE m₂ with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 : (E ^ N) m₁ = 0 := pow_apply_eq_zero_of_le E hN₁ (le_max_left N₁ N₂)
  have h2 : (E ^ N) m₂ = 0 := pow_apply_eq_zero_of_le E hN₂ (le_max_right N₁ N₂)
  have h12 : (E ^ N) (m₁ + m₂) = 0 := by rw [map_add, h1, h2, add_zero]
  rw [expLN_eq_expTrunc E hE u h12, expLN_eq_expTrunc E hE u h1, expLN_eq_expTrunc E hE u h2]
  unfold expTrunc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, smul_add]

private lemma expLN_smul_m {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (u c : K) (m : M) :
    expLN E hE u (c • m) = c • expLN E hE u m := by
  rcases hE m with ⟨N, hN⟩
  have hc : (E ^ N) (c • m) = 0 := by rw [map_smul, hN, smul_zero]
  rw [expLN_eq_expTrunc E hE u hc, expLN_eq_expTrunc E hE u hN]
  unfold expTrunc
  rw [smul_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_comm]

private lemma choose_div_factorial {K : Type*} [Field K] [CharZero K]
    {k i : ℕ} (hi : i ≤ k) :
    (k.choose i : K) / (k.factorial : K) =
      (1 : K) / ((i.factorial : K) * ((k - i).factorial : K)) := by
  have hk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hi' : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki : ((k - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  rw [div_eq_div_iff hk (mul_ne_zero hi' hki), one_mul]
  have hnat : k.choose i * i.factorial * (k - i).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have hcast : ((k.choose i * i.factorial * (k - i).factorial : ℕ) : K) = (k.factorial : K) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  rw [← mul_assoc]
  exact hcast

private lemma sum_triangular_eq_sum_square {M : Type*} [AddCommMonoid M]
    (N : ℕ) (F : ℕ → ℕ → M) (hzero : ∀ i j, N ≤ i + j → F i j = 0) :
    (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), F i (k - i)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ _ hne
    have hij : i + j < N := by
      by_contra hge
      exact hne (hzero i j (by omega))
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨hij, by omega⟩
  · intro ⟨i₁, j₁⟩ _ _ ⟨i₂, j₂⟩ _ _ heq
    have h1 : i₁ + j₁ = i₂ + j₂ := congrArg Sigma.fst heq
    have h2 : i₁ = i₂ := by
      have := congrArg Sigma.snd heq
      simpa using this
    exact Sigma.ext h2 (by simp; omega)
  · intro ⟨k, i⟩ hmem hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hmem
    refine ⟨⟨i, k - i⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · exact hne
    · refine Sigma.ext (by dsimp only; omega) ?_
      simp
  · intro ⟨i, j⟩ _ _
    simp

private lemma expLN_add_u {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (u₁ u₂ : K) (m : M) :
    expLN E hE (u₁ + u₂) m = expLN E hE u₁ (expLN E hE u₂ m) := by
  rcases hE m with ⟨N, hN⟩
  have hN_exp : (E ^ N) (expTrunc E N u₂ m) = 0 := by
    unfold expTrunc
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, ← Module.End.mul_apply, ← pow_add, pow_apply_eq_zero_of_le E hN (by omega),
      smul_zero]
  rw [expLN_eq_expTrunc E hE (u₁ + u₂) hN, expLN_eq_expTrunc E hE u₂ hN,
    expLN_eq_expTrunc E hE u₁ hN_exp]
  unfold expTrunc
  have hLHS : ∑ k ∈ Finset.range N, ((u₁ + u₂) ^ k / (k.factorial : K)) • (E ^ k) m =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
        ((u₁ ^ i / (i.factorial : K)) * (u₂ ^ (k - i) / ((k - i).factorial : K))) •
          (E ^ (i + (k - i))) m := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, Finset.sum_div, finset_sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : i + (k - i) = k := by omega
    rw [hadd]
    congr 1
    calc
      u₁ ^ i * u₂ ^ (k - i) * (k.choose i : K) / (k.factorial : K)
        = u₁ ^ i * u₂ ^ (k - i) * ((k.choose i : K) / (k.factorial : K)) := by ring
      _ = u₁ ^ i * u₂ ^ (k - i) * (1 / ((i.factorial : K) * ((k - i).factorial : K))) := by
            rw [choose_div_factorial hik]
      _ = (u₁ ^ i / (i.factorial : K)) * (u₂ ^ (k - i) / ((k - i).factorial : K)) := by ring
  have hRHS : ∑ i ∈ Finset.range N, (u₁ ^ i / (i.factorial : K)) •
        (E ^ i) (∑ j ∈ Finset.range N, (u₂ ^ j / (j.factorial : K)) • (E ^ j) m) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((u₁ ^ i / (i.factorial : K)) * (u₂ ^ j / (j.factorial : K))) • (E ^ (i + j)) m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, smul_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul, ← Module.End.mul_apply, ← pow_add]
  rw [hLHS, hRHS]
  exact sum_triangular_eq_sum_square N
    (fun i j => ((u₁ ^ i / (i.factorial : K)) * (u₂ ^ j / (j.factorial : K))) • (E ^ (i + j)) m)
    (fun i j hij => by rw [pow_apply_eq_zero_of_le E hN hij, smul_zero])

private lemma adPow_eq_zero_of_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E X : Module.End K M) {d j : ℕ} (hd : adPow E d X = 0) (hj : d ≤ j) :
    adPow E j X = 0 := by
  have hsplit : j = d + (j - d) := by omega
  rw [hsplit]
  induction (j - d) with
  | zero => simpa using hd
  | succ r ih =>
    rw [← Nat.add_assoc, adPow, ih, mul_zero, zero_mul, sub_zero]

private lemma pow_mul_eq_sum_adPow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E X : Module.End K M) :
    ∀ n : ℕ, E ^ n * X =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : K) • (adPow E j X * E ^ (n - j))
  | 0 => by simp [adPow]
  | n + 1 => by
    rw [pow_succ', mul_assoc, pow_mul_eq_sum_adPow E X n, Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        E * ((n.choose j : K) • (adPow E j X * E ^ (n - j))) =
          (n.choose j : K) • (adPow E (j + 1) X * E ^ (n - j)) +
          (n.choose j : K) • (adPow E j X * E ^ (n - j + 1)) := by
      intro j _
      rw [mul_smul_comm, ← mul_assoc]
      have hcomm : E * adPow E j X = adPow E (j + 1) X + adPow E j X * E := by
        rw [adPow, sub_add_cancel]
      rw [hcomm, add_mul, mul_assoc, ← pow_succ', smul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => ((n + 1).choose j : K) • (adPow E j X * E ^ (n + 1 - j)))]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [Finset.sum_range_succ (fun j => ((n + 1).choose (j + 1) : K) • (adPow E (j + 1) X * E ^ (n - j)))]
    rw [Finset.sum_range_succ (fun j => (n.choose j : K) • (adPow E (j + 1) X * E ^ (n - j)))]
    rw [Finset.sum_range_succ' (fun j => (n.choose j : K) • (adPow E j X * E ^ (n - j + 1)))]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, pow_zero, mul_one]
    have hmid : ∑ j ∈ Finset.range n, (n.choose j : K) • (adPow E (j + 1) X * E ^ (n - j)) +
        ∑ j ∈ Finset.range n, (n.choose (j + 1) : K) • (adPow E (j + 1) X * E ^ (n - (j + 1) + 1)) =
        ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : K) • (adPow E (j + 1) X * E ^ (n - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      rw [hsub, ← add_smul, Nat.choose_succ_succ, Nat.cast_add, add_comm]
    rw [← add_assoc, add_assoc (∑ j ∈ Finset.range n, _), add_comm (adPow E (n + 1) X),
      ← add_assoc (∑ j ∈ Finset.range n, _), hmid]

private lemma expLN_conj_adPow {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (E : Module.End K M)
    (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (X : Module.End K M) (d : ℕ) (hd : adPow E d X = 0) (u : K) (m : M) :
    expLN E hE u (X (expLN E hE (-u) m)) =
      ∑ j ∈ Finset.range d, (u ^ j / (j.factorial : K)) • adPow E j X m := by
  have hcomm : ∀ m' : M,
      expLN E hE u (X m') =
        ∑ j ∈ Finset.range d, (u ^ j / (j.factorial : K)) • adPow E j X (expLN E hE u m') := by
    intro m'
    rcases hE m' with ⟨N₁, hN₁⟩
    rcases hE (X m') with ⟨N₂, hN₂⟩
    let M₀ := max (N₁ + d) N₂
    have hM₂ : (E ^ M₀) (X m') = 0 := pow_apply_eq_zero_of_le E hN₂ (le_max_right (N₁ + d) N₂)
    have hM₁ : (E ^ M₀) m' = 0 := pow_apply_eq_zero_of_le E hN₁ (by omega)
    rw [expLN_eq_expTrunc E hE u hM₂, expLN_eq_expTrunc E hE u hM₁]
    unfold expTrunc
    have hLHS : ∑ n ∈ Finset.range M₀, (u ^ n / (n.factorial : K)) • (E ^ n) (X m') =
        ∑ n ∈ Finset.range M₀, ∑ j ∈ Finset.range (n + 1),
          ((u ^ j / (j.factorial : K)) * (u ^ (n - j) / ((n - j).factorial : K))) •
            adPow E j X ((E ^ (n - j)) m') := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Module.End.mul_apply, pow_mul_eq_sum_adPow E X n, end_finset_sum_apply, smul_finset_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [LinearMap.smul_apply, Module.End.mul_apply, smul_smul]
      congr 1
      calc
        u ^ n / (n.factorial : K) * (n.choose j : K)
          = u ^ (j + (n - j)) * ((n.choose j : K) / (n.factorial : K)) := by
              have : j + (n - j) = n := by omega
              rw [this]; ring
        _ = (u ^ j * u ^ (n - j)) * (1 / ((j.factorial : K) * ((n - j).factorial : K))) := by
              rw [pow_add, choose_div_factorial hjn]
        _ = (u ^ j / (j.factorial : K)) * (u ^ (n - j) / ((n - j).factorial : K)) := by ring
    have hRHS : ∑ j ∈ Finset.range d, (u ^ j / (j.factorial : K)) •
          adPow E j X (∑ r ∈ Finset.range M₀, (u ^ r / (r.factorial : K)) • (E ^ r) m') =
        ∑ j ∈ Finset.range M₀, ∑ r ∈ Finset.range M₀,
          ((u ^ j / (j.factorial : K)) * (u ^ r / (r.factorial : K))) •
            adPow E j X ((E ^ r) m') := by
      have hsub : d ≤ M₀ := by omega
      have h1 : (∑ j ∈ Finset.range d, (u ^ j / (j.factorial : K)) •
            adPow E j X (∑ r ∈ Finset.range M₀, (u ^ r / (r.factorial : K)) • (E ^ r) m')) =
          ∑ j ∈ Finset.range M₀, (u ^ j / (j.factorial : K)) •
            adPow E j X (∑ r ∈ Finset.range M₀, (u ^ r / (r.factorial : K)) • (E ^ r) m') := by
        refine Finset.sum_subset (Finset.range_mono hsub) ?_
        intro j _ hjd
        have hdj : d ≤ j := by rw [Finset.mem_range] at hjd; omega
        rw [adPow_eq_zero_of_le E X hd hdj, LinearMap.zero_apply, smul_zero]
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, smul_finset_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_smul]
    rw [hLHS, hRHS]
    refine sum_triangular_eq_sum_square M₀
      (fun j r => ((u ^ j / (j.factorial : K)) * (u ^ r / (r.factorial : K))) •
        adPow E j X ((E ^ r) m')) ?_
    intro j r hjr
    by_cases hjd : d ≤ j
    · rw [adPow_eq_zero_of_le E X hd hjd, LinearMap.zero_apply, smul_zero]
    · have hr : N₁ ≤ r := by omega
      rw [pow_apply_eq_zero_of_le E hN₁ hr, map_zero, smul_zero]
  rw [hcomm (expLN E hE (-u) m), ← expLN_add_u E hE u (-u) m, add_neg_cancel, expLN_zero]

private lemma part1_exponential {K : Type} [Field K] [CharZero K]
    {M : Type} [AddCommGroup M] [Module K M] (E : Module.End K M)
    (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0) :
    (∀ m : M, expLN E hE 0 m = m) ∧
    (∀ (u₁ u₂ : K) (m : M), expLN E hE (u₁ + u₂) m = expLN E hE u₁ (expLN E hE u₂ m)) ∧
    (∀ (u : K) (m₁ m₂ : M), expLN E hE u (m₁ + m₂) = expLN E hE u m₁ + expLN E hE u m₂) ∧
    (∀ (u c : K) (m : M), expLN E hE u (c • m) = c • expLN E hE u m) ∧
    (∀ (X : Module.End K M) (d : ℕ), adPow E d X = 0 →
      ∀ (u : K) (m : M),
        expLN E hE u (X (expLN E hE (-u) m)) =
          ∑ j ∈ Finset.range d, (u ^ j / (j.factorial : K)) • adPow E j X m) :=
  ⟨expLN_zero E hE, expLN_add_u E hE, expLN_add_m E hE, expLN_smul_m E hE,
   fun X d hd u m => expLN_conj_adPow E hE X d hd u m⟩

/-! ## Section 2: Semidirect Borel Group $B_{\mathrm{ad}} = K^\times \ltimes K$ Integration -/

private lemma tau_comm_pow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (τ : Kˣ →* (M ≃ₗ[K] M))
    (hτ : ∀ (t : Kˣ) (m : M), τ t (E m) = (t : K) • E (τ t m))
    (t : Kˣ) : ∀ (k : ℕ) (m : M), τ t ((E ^ k) m) = ((t : K) ^ k) • (E ^ k) (τ t m)
  | 0, m => by simp
  | k + 1, m => by
    rw [pow_succ', Module.End.mul_apply, hτ, tau_comm_pow E τ hτ t k m, map_smul, smul_smul,
      ← pow_succ', ← Module.End.mul_apply, ← pow_succ']

private lemma tau_comm_expLN {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (τ : Kˣ →* (M ≃ₗ[K] M))
    (hτ : ∀ (t : Kˣ) (m : M), τ t (E m) = (t : K) • E (τ t m))
    (t : Kˣ) (u : K) (m : M) :
    τ t (expLN E hE u m) = expLN E hE ((t : K) * u) (τ t m) := by
  rcases hE m with ⟨N, hN⟩
  have hNt : (E ^ N) (τ t m) = 0 := by
    have h1 := tau_comm_pow E τ hτ t N m
    rw [hN, map_zero] at h1
    have hnz : (t : K) ^ N ≠ 0 := pow_ne_zero N t.ne_zero
    have h2 := congrArg (((t : K) ^ N)⁻¹ • ·) h1
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hnz, one_smul] at h2
    exact h2.symm
  rw [expLN_eq_expTrunc E hE u hN, expLN_eq_expTrunc E hE ((t : K) * u) hNt]
  unfold expTrunc
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, tau_comm_pow E τ hτ t k m, smul_smul]
  congr 1
  rw [mul_pow]
  ring

private lemma part2_borel_action {K : Type} [Field K] [CharZero K]
    {M : Type} [AddCommGroup M] [Module K M] (E : Module.End K M)
    (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (τ : Kˣ →* (M ≃ₗ[K] M))
    (hτ : ∀ (t : Kˣ) (m : M), τ t (E m) = (t : K) • E (τ t m)) :
    (∀ m : M, borelAct E hE τ (1, 0) m = m) ∧
    (∀ (b₁ b₂ : Kˣ × K) (m : M),
      borelAct E hE τ (borelMul b₁ b₂) m = borelAct E hE τ b₁ (borelAct E hE τ b₂ m)) ∧
    (∀ (X : Module.End K M) (r : ℤ) (d : ℕ),
      (∀ (t : Kˣ) (m : M), τ t (X ((τ t).symm m)) = (t : K) ^ r • X m) →
      adPow E d X = 0 →
      ∀ (b : Kˣ × K) (m : M),
        borelAct E hE τ b (X (borelAct E hE τ (borelInv b) m)) =
          (b.1 : K) ^ r • ∑ j ∈ Finset.range d, (b.2 ^ j / (j.factorial : K)) • adPow E j X m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    unfold borelAct
    rw [map_one]
    exact expLN_zero E hE m
  · intro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ m
    unfold borelAct borelMul
    dsimp only
    rw [map_mul, LinearEquiv.mul_apply, expLN_add_u, ← tau_comm_expLN E hE τ hτ]
  · intro X r d hXr hd ⟨t, u⟩ m
    unfold borelAct borelInv
    dsimp only
    have hinv : expLN E hE (-((t⁻¹ : Kˣ) : K) * u) (τ t⁻¹ m) =
        (τ t).symm (expLN E hE (-u) m) := by
      have hsymm : ∀ y : M, (τ t).symm y = τ t⁻¹ y := by
        intro y
        have h1 : (τ t) (τ t⁻¹ y) = y := by
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl
        exact ((LinearEquiv.eq_symm_apply (τ t)).mpr h1).symm
      rw [hsymm, tau_comm_expLN E hE τ hτ t⁻¹ (-u) m]
      congr 1
      ring
    rw [hinv, hXr t (expLN E hE (-u) m), expLN_smul_m, expLN_conj_adPow E hE X d hd u m]

/-! ## Section 3: Explicit $(\mathfrak{sl}_2, B_{\mathrm{ad}})$-Module on Verma Modules $M(2m)$ -/

private lemma vermaH_single {K : Type*} [Field K] (m : ℤ) (n : ℕ) (c : K) :
    vermaH m (Finsupp.single n c) = Finsupp.single n (((2 * m - 2 * (n : ℤ) : ℤ) : K) * c) := by
  simp only [vermaH, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (by simp)

private lemma vermaF_single {K : Type*} [Field K] (n : ℕ) (c : K) :
    vermaF (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  exact Finsupp.sum_single_index (by simp)

private lemma vermaE_single_zero {K : Type*} [Field K] (m : ℤ) (c : K) :
    vermaE m (Finsupp.single 0 c) = 0 := by
  simp only [vermaE, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index rfl

private lemma vermaE_single_succ {K : Type*} [Field K] (m : ℤ) (k : ℕ) (c : K) :
    vermaE m (Finsupp.single (k + 1) c) =
      Finsupp.single k (((((k + 1 : ℕ) : ℤ) * (2 * m - (k : ℤ)) : ℤ) : K) * c) := by
  simp only [vermaE, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (by simp)

private lemma verma_HE {K : Type*} [Field K] (m : ℤ) :
    vermaH (K := K) m * vermaE m - vermaE m * vermaH m = (2 : K) • vermaE m := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single n c =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
    cases n with
    | zero =>
      rw [vermaE_single_zero, vermaH_single, vermaE_single_zero, map_zero, sub_zero, smul_zero]
    | succ k =>
      rw [vermaE_single_succ, vermaH_single, vermaH_single, vermaE_single_succ, Finsupp.smul_single]
      rw [← Finsupp.single_sub]
      congr 1
      rw [smul_eq_mul]
      push_cast
      ring

private lemma verma_HF {K : Type*} [Field K] (m : ℤ) :
    vermaH (K := K) m * vermaF - vermaF * vermaH m = (-2 : K) • vermaF := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single n c =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
    rw [vermaF_single, vermaH_single, vermaH_single, vermaF_single, Finsupp.smul_single]
    rw [← Finsupp.single_sub]
    congr 1
    rw [smul_eq_mul]
    push_cast
    ring

private lemma verma_EF {K : Type*} [Field K] (m : ℤ) :
    vermaE (K := K) m * vermaF - vermaF * vermaE m = vermaH m := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single n c =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    cases n with
    | zero =>
      rw [vermaF_single, vermaE_single_succ, vermaE_single_zero, map_zero, sub_zero, vermaH_single]
      congr 1; push_cast; ring
    | succ k =>
      rw [vermaF_single, vermaE_single_succ, vermaE_single_succ, vermaF_single, vermaH_single]
      rw [← Finsupp.single_sub]
      congr 1
      push_cast; ring

private lemma verma_casimir {K : Type*} [Field K] (m : ℤ) :
    vermaH (K := K) m * vermaH m + (2 : K) • vermaH m + (4 : K) • (vermaF * vermaE m) =
      (((4 * m * (m + 1) : ℤ) : K)) • (1 : Module.End K (ℕ →₀ K)) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single n c =>
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
    cases n with
    | zero =>
      rw [vermaH_single, vermaH_single, vermaE_single_zero, map_zero, smul_zero, add_zero,
        Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add]
      congr 1
      rw [smul_eq_mul, smul_eq_mul]
      push_cast; ring
    | succ k =>
      rw [vermaH_single, vermaH_single, vermaE_single_succ, vermaF_single,
        Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
        ← Finsupp.single_add, ← Finsupp.single_add]
      congr 1
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
      push_cast; ring

private lemma vermaE_pow_single {K : Type*} [Field K] (m : ℤ) :
    ∀ (n : ℕ) (c : K), ((vermaE (K := K) m) ^ (n + 1)) (Finsupp.single n c) = 0
  | 0, c => by
    rw [pow_one]
    exact vermaE_single_zero m c
  | n + 1, c => by
    rw [pow_succ, Module.End.mul_apply, vermaE_single_succ]
    exact vermaE_pow_single m n _

private lemma vermaE_locally_nilpotent {K : Type*} [Field K] (m : ℤ) :
    ∀ x : ℕ →₀ K, ∃ N : ℕ, ((vermaE (K := K) m) ^ N) x = 0 := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x₁ x₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁⟩
    rcases ih₂ with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, ?_⟩
    rw [map_add, pow_apply_eq_zero_of_le _ hN₁ (le_max_left N₁ N₂),
      pow_apply_eq_zero_of_le _ hN₂ (le_max_right N₁ N₂), add_zero]
  | single n c =>
    exact ⟨n + 1, vermaE_pow_single m n c⟩

private noncomputable def vermaTMap {K : Type*} [Field K] (m : ℤ) (t : Kˣ) :
    Module.End K (ℕ →₀ K) :=
  { toFun := fun x => x.sum fun n c => Finsupp.single n ((t : K) ^ (m - (n : ℤ)) * c)
    map_add' := fun x y => by
      rw [Finsupp.sum_add_index']
      · intro n; simp
      · intro n c₁ c₂; rw [← Finsupp.single_add, mul_add]
    map_smul' := fun r x => by
      dsimp only [RingHom.id_apply]
      rw [Finsupp.sum_smul_index' (fun n => by simp)]
      dsimp only [Finsupp.sum]
      rw [smul_finset_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm] }

private lemma vermaTMap_single {K : Type*} [Field K] (m : ℤ) (t : Kˣ) (n : ℕ) (c : K) :
    vermaTMap m t (Finsupp.single n c) = Finsupp.single n ((t : K) ^ (m - (n : ℤ)) * c) := by
  simp only [vermaTMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (by simp)

private lemma vermaTMap_mul {K : Type*} [Field K] (m : ℤ) (t₁ t₂ : Kˣ) (x : ℕ →₀ K) :
    vermaTMap m (t₁ * t₂) x = vermaTMap m t₁ (vermaTMap m t₂ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single n c =>
    rw [vermaTMap_single, vermaTMap_single, vermaTMap_single, Units.val_mul,
      mul_zpow, mul_assoc]

private lemma vermaTMap_one {K : Type*} [Field K] (m : ℤ) (x : ℕ →₀ K) :
    vermaTMap m 1 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single n c =>
    rw [vermaTMap_single, Units.val_one, one_zpow, one_mul]

private noncomputable def vermaT {K : Type*} [Field K] (m : ℤ) :
    Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) :=
  { toFun := fun t =>
      LinearEquiv.ofLinearMap (vermaTMap m t) (vermaTMap m t⁻¹)
        (by apply LinearMap.ext; intro x; rw [LinearMap.comp_apply, LinearMap.id_apply, ← vermaTMap_mul, mul_inv_cancel, vermaTMap_one])
        (by apply LinearMap.ext; intro x; rw [LinearMap.comp_apply, LinearMap.id_apply, ← vermaTMap_mul, inv_mul_cancel, vermaTMap_one])
    map_one' := by
      apply LinearEquiv.ext
      intro x
      exact vermaTMap_one m x
    map_mul' := fun t₁ t₂ => by
      apply LinearEquiv.ext
      intro x
      exact vermaTMap_mul m t₁ t₂ x }

private lemma vermaT_single {K : Type*} [Field K] (m : ℤ) (t : Kˣ) (n : ℕ) (c : K) :
    vermaT m t (Finsupp.single n c) = Finsupp.single n ((t : K) ^ (m - (n : ℤ)) * c) :=
  vermaTMap_single m t n c

private lemma vermaT_symm_single {K : Type*} [Field K] (m : ℤ) (t : Kˣ) (n : ℕ) (c : K) :
    (vermaT m t).symm (Finsupp.single n c) = Finsupp.single n (((t⁻¹ : Kˣ) : K) ^ (m - (n : ℤ)) * c) :=
  vermaTMap_single m t⁻¹ n c

private lemma part3_verma_sl2 {K : Type} [Field K] [CharZero K] (m : ℤ) :
    (vermaH (K := K) m * vermaE m - vermaE m * vermaH m = (2 : K) • vermaE m) ∧
    (vermaH (K := K) m * vermaF - vermaF * vermaH m = (-2 : K) • vermaF) ∧
    (vermaE (K := K) m * vermaF - vermaF * vermaE m = vermaH m) ∧
    (vermaH (K := K) m * vermaH m + (2 : K) • vermaH m + (4 : K) • (vermaF * vermaE m) =
      (((4 * m * (m + 1) : ℤ) : K)) • (1 : Module.End K (ℕ →₀ K))) ∧
    (∃ (hE : ∀ x : ℕ →₀ K, ∃ N : ℕ, ((vermaE (K := K) m) ^ N) x = 0)
       (τ : Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K))),
      (∀ (t : Kˣ) (n : ℕ), τ t (Finsupp.single n 1) = Finsupp.single n ((t : K) ^ (m - (n : ℤ)))) ∧
      (∀ (b : Kˣ × K) (x : ℕ →₀ K),
        borelAct (vermaE m) hE τ b (vermaE m (borelAct (vermaE m) hE τ (borelInv b) x)) =
          (b.1 : K) • vermaE m x) ∧
      (∀ (b : Kˣ × K) (x : ℕ →₀ K),
        borelAct (vermaE m) hE τ b (vermaH m (borelAct (vermaE m) hE τ (borelInv b) x)) =
          vermaH m x - (2 * b.2) • vermaE m x) ∧
      (∀ (b : Kˣ × K) (x : ℕ →₀ K),
        borelAct (vermaE m) hE τ b (vermaF (borelAct (vermaE m) hE τ (borelInv b) x)) =
          ((b.1⁻¹ : Kˣ) : K) • (vermaF x + b.2 • vermaH m x - (b.2 ^ 2) • vermaE m x))) := by
  refine ⟨verma_HE m, verma_HF m, verma_EF m, verma_casimir m, ?_⟩
  let hE := vermaE_locally_nilpotent (K := K) m
  let τ := vermaT (K := K) m
  have hτE : ∀ (t : Kˣ) (x : ℕ →₀ K), τ t (vermaE m x) = (t : K) • vermaE m (τ t x) := by
    intro t x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
    | single n c =>
      cases n with
      | zero => rw [vermaE_single_zero, vermaT_single, vermaE_single_zero, map_zero, smul_zero]
      | succ k =>
        rw [vermaE_single_succ, vermaT_single, vermaT_single, vermaE_single_succ,
          Finsupp.smul_single, smul_eq_mul]
        congr 1
        have hpow : (t : K) ^ (m - (k : ℤ)) = (t : K) * (t : K) ^ (m - ((k + 1 : ℕ) : ℤ)) := by
          have hexp : m - (k : ℤ) = 1 + (m - ((k + 1 : ℕ) : ℤ)) := by push_cast; ring
          rw [hexp, zpow_add₀ t.ne_zero, zpow_one]
        rw [hpow]; ring
  have hτ_conj_E : ∀ (t : Kˣ) (x : ℕ →₀ K), τ t (vermaE m ((τ t).symm x)) = (t : K) ^ (1 : ℤ) • vermaE m x := by
    intro t x
    rw [hτE, LinearEquiv.apply_symm_apply, zpow_one]
  have hτ_conj_H : ∀ (t : Kˣ) (x : ℕ →₀ K), τ t (vermaH m ((τ t).symm x)) = (t : K) ^ (0 : ℤ) • vermaH m x := by
    intro t x
    rw [zpow_zero, one_smul]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single n c =>
      rw [vermaT_symm_single, vermaH_single, vermaT_single, vermaH_single]
      congr 1
      rw [Units.val_inv_eq_inv_val, inv_zpow]
      have hne : (t : K) ^ (m - (n : ℤ)) ≠ 0 := zpow_ne_zero _ t.ne_zero
      calc
        (t : K) ^ (m - (n : ℤ)) * (((2 * m - 2 * (n : ℤ) : ℤ) : K) * (((t : K) ^ (m - (n : ℤ)))⁻¹ * c))
          = ((t : K) ^ (m - (n : ℤ)) * ((t : K) ^ (m - (n : ℤ)))⁻¹) * (((2 * m - 2 * (n : ℤ) : ℤ) : K) * c) := by ring
        _ = (((2 * m - 2 * (n : ℤ) : ℤ) : K) * c) := by rw [mul_inv_cancel₀ hne, one_mul]
  have hτ_conj_F : ∀ (t : Kˣ) (x : ℕ →₀ K), τ t (vermaF ((τ t).symm x)) = (t : K) ^ (-1 : ℤ) • vermaF x := by
    intro t x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
    | single n c =>
      rw [vermaT_symm_single, vermaF_single, vermaT_single, vermaF_single, Finsupp.smul_single,
        smul_eq_mul, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg_one]
      congr 1
      have hexp : m - ((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (m - (n : ℤ)) := by push_cast; ring
      have hne : (t : K) ^ (m - (n : ℤ)) ≠ 0 := zpow_ne_zero _ t.ne_zero
      rw [hexp, zpow_add₀ t.ne_zero, zpow_neg_one]
      calc
        (t : K)⁻¹ * (t : K) ^ (m - (n : ℤ)) * (((t : K) ^ (m - (n : ℤ)))⁻¹ * c)
          = (t : K)⁻¹ * ((t : K) ^ (m - (n : ℤ)) * ((t : K) ^ (m - (n : ℤ)))⁻¹) * c := by ring
        _ = (t : K)⁻¹ * c := by rw [mul_inv_cancel₀ hne, mul_one]
  have hadE1 : adPow (vermaE (K := K) m) 1 (vermaE m) = 0 := by
    apply LinearMap.ext; intro x; simp [adPow]
  have hadH1 : adPow (vermaE (K := K) m) 1 (vermaH m) = (-2 : K) • vermaE m := by
    apply LinearMap.ext; intro x
    have hx := congrArg (fun f : Module.End K (ℕ →₀ K) => f x) (verma_HE (K := K) m)
    simp only [adPow, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at hx ⊢
    rw [← neg_sub, hx, ← neg_smul]
  have hadH2 : adPow (vermaE (K := K) m) 2 (vermaH m) = 0 := by
    rw [adPow, hadH1]; apply LinearMap.ext; intro x; simp
  have hadF1 : adPow (vermaE (K := K) m) 1 vermaF = vermaH m := by
    rw [adPow, adPow]
    exact verma_EF m
  have hadF2 : adPow (vermaE (K := K) m) 2 vermaF = (-2 : K) • vermaE m := by
    rw [adPow, hadF1]
    exact hadH1
  have hadF3 : adPow (vermaE (K := K) m) 3 vermaF = 0 := by
    rw [adPow, hadF2]; apply LinearMap.ext; intro x; simp
  have hB := (part2_borel_action (vermaE (K := K) m) hE τ hτE).2.2
  refine ⟨hE, τ, ?_, ?_, ?_, ?_⟩
  · intro t n
    rw [vermaT_single, mul_one]
  · intro b x
    rw [hB (vermaE m) 1 1 hτ_conj_E hadE1 b x]
    simp [adPow]
  · intro b x
    rw [hB (vermaH m) 0 2 hτ_conj_H hadH2 b x]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zpow_zero, one_smul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      adPow, pow_one, Nat.factorial_one]
    rw [show vermaE m * vermaH m - vermaH m * vermaE m = (-2 : K) • vermaE m from hadH1]
    rw [LinearMap.smul_apply, smul_smul, show b.2 * (-2 : K) = -(2 * b.2) by ring, neg_smul,
      sub_eq_add_neg]
  · intro b x
    rw [hB vermaF (-1) 3 hτ_conj_F hadF3 b x]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h2 : ((Nat.factorial 2 : ℕ) : K) = 2 := by norm_num
    simp only [zpow_neg_one, Units.val_inv_eq_inv_val, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, pow_one, Nat.factorial_one, h2]
    change (b.1 : K)⁻¹ • (adPow (vermaE m) 0 vermaF x + b.2 • adPow (vermaE m) 1 vermaF x +
        (b.2 ^ 2 / 2) • adPow (vermaE m) 2 vermaF x) = _
    rw [adPow, hadF1, hadF2, LinearMap.smul_apply, smul_smul]
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hdiv : b.2 ^ 2 / (2 : K) * (-2 : K) = -(b.2 ^ 2) := by
      rw [div_mul_eq_mul_div, mul_neg, neg_div, mul_div_cancel_right₀ _ h2ne]
    rw [hdiv, neg_smul, sub_eq_add_neg]

/-! ## Section 4: Submodule Stability & Simple Quotient $L(0) = M(0) / M(-2)$ -/

private lemma part4_simple_quotient {K : Type} [Field K] [CharZero K] :
    ∃ (hE : ∀ x : ℕ →₀ K, ∃ N : ℕ, ((vermaE (K := K) 0) ^ N) x = 0)
      (τ : Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K))),
      (∀ (t : Kˣ) (n : ℕ), τ t (Finsupp.single n 1) = Finsupp.single n ((t : K) ^ (-(n : ℤ)))) ∧
      (∀ x : ℕ →₀ K, x 0 = 0 →
        vermaE 0 x 0 = 0 ∧ vermaH 0 x 0 = 0 ∧ vermaF x 0 = 0 ∧
        ∀ b : Kˣ × K, borelAct (vermaE 0) hE τ b x 0 = 0) ∧
      (∀ (b : Kˣ × K) (x : ℕ →₀ K),
        vermaE 0 x 0 = 0 ∧ vermaH 0 x 0 = 0 ∧ vermaF x 0 = 0 ∧
        borelAct (vermaE 0) hE τ b x 0 = x 0) := by
  let hE := vermaE_locally_nilpotent (K := K) 0
  let τ := vermaT (K := K) 0
  have hE0 : ∀ x : ℕ →₀ K, vermaE 0 x 0 = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
    | single n c =>
      cases n with
      | zero => rw [vermaE_single_zero, Finsupp.zero_apply]
      | succ k =>
        rw [vermaE_single_succ]
        cases k with
        | zero => simp
        | succ j => simp
  have hH0 : ∀ x : ℕ →₀ K, vermaH 0 x 0 = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
    | single n c =>
      rw [vermaH_single]
      cases n with
      | zero => simp
      | succ k => simp
  have hF0 : ∀ x : ℕ →₀ K, vermaF x 0 = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
    | single n c =>
      rw [vermaF_single]
      simp
  have hτ0 : ∀ (t : Kˣ) (x : ℕ →₀ K), τ t x 0 = x 0 := by
    intro t x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂]
    | single n c =>
      rw [vermaT_single]
      cases n with
      | zero => simp
      | succ k => simp
  have hB0 : ∀ (b : Kˣ × K) (x : ℕ →₀ K), borelAct (vermaE 0) hE τ b x 0 = x 0 := by
    intro ⟨t, u⟩ x
    unfold borelAct
    dsimp only
    rcases hE (τ t x) with ⟨N, hN⟩
    have hN1 : ((vermaE 0) ^ (N + 1)) (τ t x) = 0 := pow_apply_eq_zero_of_le _ hN (by omega)
    rw [expLN_eq_expTrunc _ hE u hN1, expTrunc, Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
    · simp [hτ0]
    · intro k _ hk0
      rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨j, rfl⟩
      rw [Finsupp.smul_apply, Nat.succ_eq_add_one, pow_succ' (vermaE 0), Module.End.mul_apply, hE0, smul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot
  refine ⟨hE, τ, ?_, ?_, ?_⟩
  · intro t n
    rw [vermaT_single, zero_sub, mul_one]
  · intro x hx
    exact ⟨hE0 x, hH0 x, hF0 x, fun b => by rw [hB0 b x, hx]⟩
  · intro b x
    exact ⟨hE0 x, hH0 x, hF0 x, hB0 b x⟩

end OMA.P_mo_273556

theorem OMA.solution : type_of% @OMA.S_mo_273556.main :=
  fun {_ _ _} =>
    ⟨fun E hE => OMA.P_mo_273556.part1_exponential E hE,
     fun E hE τ hτ => OMA.P_mo_273556.part2_borel_action E hE τ hτ,
     fun m => OMA.P_mo_273556.part3_verma_sl2 m,
     OMA.P_mo_273556.part4_simple_quotient⟩
