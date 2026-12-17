import OMAStatements.S_mo_337016

open OMA.S_mo_337016

/-! ### Private Helpers: Nilpotent Ideals & Truncated Exponential / Logarithm over `ℚ`-Algebras -/

private lemma pow_eq_zero_of_mem_ideal {R : Type*} [CommRing R] {I : Ideal R} {N : ℕ}
    (hI : I ^ N = 0) {x : R} (hx : x ∈ I) {k : ℕ} (hk : N ≤ k) : x ^ k = 0 := by
  have h1 : x ^ k ∈ I ^ k := Ideal.pow_mem_pow hx k
  have h2 : I ^ k ≤ I ^ N := Ideal.pow_le_pow_right hk
  have h3 : x ^ k ∈ I ^ N := h2 h1
  rw [hI] at h3
  exact Ideal.mem_bot.mp h3

private lemma prime_pow_ge_add_one {p : ℕ} (hp : p.Prime) (k : ℕ) : k + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp2 : 2 ≤ p := hp.two_le
    calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ p * (k + 1) := Nat.mul_le_mul_right (k + 1) hp2
      _ ≤ p * p ^ k := Nat.mul_le_mul_left p ih
      _ = p ^ (k + 1) := by rw [pow_succ']

private lemma pow_sub_pow_mem_ideal {R : Type*} [CommRing R] {I : Ideal R}
    {x y : R} (hx : x ∈ I) (hy : y ∈ I) {r : ℕ} (hxy : x - y ∈ I ^ r)
    {d : ℕ} (hd : 2 ≤ d) : x ^ d - y ^ d ∈ I ^ (r + 1) := by
  have hfac : x ^ d - y ^ d = (x - y) * ∑ i ∈ Finset.range d, x ^ i * y ^ (d - 1 - i) := by
    rw [mul_comm, geom_sum₂_mul]
  rw [hfac, pow_succ]
  apply Ideal.mul_mem_mul hxy
  apply Ideal.sum_mem
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0
    rw [pow_zero, one_mul, Nat.sub_zero]
    exact Ideal.pow_le_self (by omega : d - 1 ≠ 0) (Ideal.pow_mem_pow hy (d - 1))
  · exact Ideal.mul_mem_right _ I (Ideal.pow_le_self hi0 (Ideal.pow_mem_pow hx i))

private lemma truncExp_zero {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (hN : 1 ≤ N) :
    truncExp N (0 : R) = 1 := by
  unfold truncExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    rw [zero_pow hm0, smul_zero]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr hN)

private lemma truncExp_sub_one_mem {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hN : 1 ≤ N) {z : R} (hz : z ∈ I) :
    truncExp N z - 1 ∈ I := by
  unfold truncExp
  cases N with
  | zero => omega
  | succ N' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul, add_sub_cancel_right]
    apply Ideal.sum_mem
    intro m _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left I _ (Ideal.pow_le_self (Nat.succ_ne_zero m) (Ideal.pow_mem_pow hz (m + 1)))

private lemma truncExp_add {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hI : I ^ N = 0) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    truncExp N (x + y) = truncExp N x * truncExp N y := by
  unfold truncExp
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [← Finset.sum_product']
  -- Filter the product finset by `a + b < N`
  have hfilt : ∑ ab ∈ Finset.range N ×ˢ Finset.range N,
      (((1 : ℚ) / (ab.1.factorial : ℚ)) * ((1 : ℚ) / (ab.2.factorial : ℚ))) •
        (x ^ ab.1 * y ^ ab.2) =
      ∑ ab ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ab => ab.1 + ab.2 < N),
        (((1 : ℚ) / (ab.1.factorial : ℚ)) * ((1 : ℚ) / (ab.2.factorial : ℚ))) •
          (x ^ ab.1 * y ^ ab.2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ab _ hab
    simp only [Finset.mem_filter, not_and, not_lt] at hab
    have hge : N ≤ ab.1 + ab.2 := hab ‹_›
    have hmem : x ^ ab.1 * y ^ ab.2 ∈ I ^ (ab.1 + ab.2) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx ab.1) (Ideal.pow_mem_pow hy ab.2)
    have h0 : x ^ ab.1 * y ^ ab.2 = 0 := by
      have hle : I ^ (ab.1 + ab.2) ≤ I ^ N := Ideal.pow_le_pow_right hge
      rw [hI] at hle
      exact Ideal.mem_bot.mp (hle hmem)
    rw [h0, smul_zero]
  rw [hfilt]
  have hbij : ∑ m ∈ Finset.range N, ∑ ab ∈ Finset.antidiagonal m,
      (((1 : ℚ) / (ab.1.factorial : ℚ)) * ((1 : ℚ) / (ab.2.factorial : ℚ))) •
        (x ^ ab.1 * y ^ ab.2) =
      ∑ ab ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ab => ab.1 + ab.2 < N),
        (((1 : ℚ) / (ab.1.factorial : ℚ)) * ((1 : ℚ) / (ab.2.factorial : ℚ))) •
          (x ^ ab.1 * y ^ ab.2) := by
    rw [Finset.sum_sigma' (Finset.range N) Finset.antidiagonal
      (fun _ ab => (((1 : ℚ) / (ab.1.factorial : ℚ)) * ((1 : ℚ) / (ab.2.factorial : ℚ))) •
        (x ^ ab.1 * y ^ ab.2))]
    apply Finset.sum_nbij' (fun p => p.2) (fun q => ⟨q.1 + q.2, q⟩)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨hq.2, trivial⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
      ext
      · exact hp.2
      · rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [← hbij]
  apply Finset.sum_congr rfl
  intro m _
  rw [add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (((1 : ℚ) / (i.factorial : ℚ)) * ((1 : ℚ) / (j.factorial : ℚ))) • (x ^ i * y ^ j))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range_succ_iff] at hk
  rw [Algebra.smul_def, Algebra.smul_def]
  have hcast : ((m.choose k : ℕ) : R) = algebraMap ℚ R (m.choose k : ℚ) := by simp
  rw [hcast]
  have hq : ((1 : ℚ) / (m.factorial : ℚ)) * (m.choose k : ℚ) =
      ((1 : ℚ) / (k.factorial : ℚ)) * ((1 : ℚ) / ((m - k).factorial : ℚ)) := by
    have hcho : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmkf : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    linarith [hcho]
  rw [← hq, map_mul]
  ring

private lemma truncExp_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0)
    {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    truncExp N (∑ i ∈ s, f i) = ∏ i ∈ s, truncExp N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [truncExp_zero hN]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have haI : f a ∈ I := hf a (Finset.mem_insert_self a s)
    have hsI : ∑ i ∈ s, f i ∈ I := Ideal.sum_mem I (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [truncExp_add hI haI hsI, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma truncExp_injective_on_ideal {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0)
    {x y : R} (hx : x ∈ I) (hy : y ∈ I) (h : truncExp N x = truncExp N y) : x = y := by
  have hsub : truncExp N (x - y) = 1 := by
    have h1 : truncExp N (x - y) * truncExp N y = truncExp N x := by
      rw [← truncExp_add hI (I.sub_mem hx hy) hy, sub_add_cancel]
    have h2 : truncExp N (x - y) * truncExp N y = 1 * truncExp N y := by rw [h1, h, one_mul]
    have hinv : truncExp N y * truncExp N (-y) = 1 := by
      rw [← truncExp_add hI hy (I.neg_mem hy), add_neg_cancel, truncExp_zero hN]
    calc truncExp N (x - y)
        = truncExp N (x - y) * (truncExp N y * truncExp N (-y)) := by rw [hinv, mul_one]
      _ = (truncExp N (x - y) * truncExp N y) * truncExp N (-y) := by rw [mul_assoc]
      _ = (1 * truncExp N y) * truncExp N (-y) := by rw [h2]
      _ = 1 := by rw [one_mul, hinv]
  suffices hz : ∀ z ∈ I, truncExp N z = 1 → z = 0 by
    exact sub_eq_zero.mp (hz (x - y) (I.sub_mem hx hy) hsub)
  intro z hz hze
  have hpow : ∀ k : ℕ, z ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      cases N with
      | zero => omega
      | succ N' =>
        have hsum : ∑ m ∈ Finset.range (N' + 1), ((1 : ℚ) / (m.factorial : ℚ)) • z ^ m = 1 := hze
        rw [Finset.sum_range_succ'] at hsum
        simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul] at hsum
        have h0 : ∑ m ∈ Finset.range N', ((1 : ℚ) / ((m + 1).factorial : ℚ)) • z ^ (m + 1) = 0 := by
          linear_combination hsum
        cases N' with
        | zero =>
          have h1 : z ∈ I ^ 1 := by simpa using hz
          rw [hI] at h1
          rw [Ideal.mem_bot.mp h1]
          exact (I ^ (k + 1 + 1)).zero_mem
        | succ N'' =>
          rw [Finset.sum_range_succ'] at h0
          simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one, one_smul] at h0
          have hzeq : z = - ∑ m ∈ Finset.range N'',
              ((1 : ℚ) / ((m + 1 + 1).factorial : ℚ)) • z ^ (m + 1 + 1) := by
            linear_combination h0
          rw [hzeq]
          apply (I ^ (k + 1 + 1)).neg_mem
          apply Ideal.sum_mem
          intro m _
          rw [Algebra.smul_def]
          apply Ideal.mul_mem_left
          have hmem : z ^ (m + 1 + 1) ∈ (I ^ (k + 1)) ^ (m + 1 + 1) := Ideal.pow_mem_pow ih _
          rw [← pow_mul] at hmem
          exact Ideal.pow_le_pow_right (by nlinarith) hmem
  have hNmem : z ∈ I ^ N := Ideal.pow_le_pow_right (by omega) (hpow N)
  rw [hI] at hNmem
  exact Ideal.mem_bot.mp hNmem

private noncomputable def truncLog {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) (a : R) : R :=
  ∑ m ∈ Finset.range N, if m = 0 then 0 else (((-1 : ℚ) ^ (m - 1)) / (m : ℚ)) • a ^ m

private lemma truncLog_mem {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} (N : ℕ) {a : R} (ha : a ∈ I) : truncLog N a ∈ I := by
  unfold truncLog
  apply Ideal.sum_mem
  intro m _
  split_ifs with hm
  · exact I.zero_mem
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_left I _ (Ideal.pow_le_self hm (Ideal.pow_mem_pow ha m))

private lemma poly_comp_eq_one_add_X {N : ℕ} {E L : Polynomial ℚ}
    (hF0 : (E.comp L).coeff 0 = 1) (hL0 : L.coeff 0 = 0)
    (hderiv_e : ∀ j < N - 1, (Polynomial.derivative E).coeff j = E.coeff j)
    (hderiv_l : ∀ j < N - 1,
      ((1 + Polynomial.X) * Polynomial.derivative L).coeff j = (1 : Polynomial ℚ).coeff j) :
    ∀ k < N, (E.comp L).coeff k = (1 + Polynomial.X : Polynomial ℚ).coeff k := by
  have hprod_congr : ∀ (P1 P2 Q1 Q2 : Polynomial ℚ) (n : ℕ),
      (∀ i ≤ n, P1.coeff i = P2.coeff i) → (∀ i ≤ n, Q1.coeff i = Q2.coeff i) →
      (P1 * Q1).coeff n = (P2 * Q2).coeff n := by
    intro P1 P2 Q1 Q2 n hP hQ
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [hP x.1 (by omega), hQ x.2 (by omega)]
  have hcomp_deriv : ∀ j < N - 1,
      ((1 + Polynomial.X) * Polynomial.derivative (E.comp L)).coeff j = (E.comp L).coeff j := by
    intro j hj
    rw [Polynomial.derivative_comp]
    have hrearr : (1 + Polynomial.X) * (Polynomial.derivative L * (Polynomial.derivative E).comp L) =
        (Polynomial.derivative E).comp L * ((1 + Polynomial.X) * Polynomial.derivative L) := by ring
    rw [hrearr]
    have he_eq : ∀ i ≤ j, ((Polynomial.derivative E).comp L).coeff i = (E.comp L).coeff i := by
      intro i hi
      have hdiff : ((Polynomial.derivative E - E).comp L).coeff i = 0 := by
        have hd : ∀ r < N - 1, (Polynomial.derivative E - E).coeff r = 0 := by
          intro r hr
          rw [Polynomial.coeff_sub, hderiv_e r hr, sub_self]
        rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro r _
        by_cases hr : r < N - 1
        · rw [hd r hr, map_zero, zero_mul, Polynomial.coeff_zero]
        · have hpow0 : (L ^ r).coeff i = 0 := by
            have hX : Polynomial.X ∣ L := Polynomial.X_dvd_iff.mpr hL0
            rcases hX with ⟨q, hq⟩
            rw [hq, mul_pow, Polynomial.coeff_X_pow_mul']
            rw [if_neg (by omega)]
          rw [Polynomial.coeff_C_mul, hpow0, mul_zero]
      have hsub : ((Polynomial.derivative E).comp L - E.comp L).coeff i = 0 := by
        rwa [Polynomial.sub_comp] at hdiff
      exact sub_eq_zero.mp (by rwa [Polynomial.coeff_sub] at hsub)
    calc ((Polynomial.derivative E).comp L * ((1 + Polynomial.X) * Polynomial.derivative L)).coeff j
        = (E.comp L * (1 : Polynomial ℚ)).coeff j := by
          apply hprod_congr _ _ _ _ j he_eq
          intro i hi
          exact hderiv_l i (by omega)
      _ = (E.comp L).coeff j := by rw [mul_one]
  intro k hk
  induction k with
  | zero => simpa using hF0
  | succ k ih =>
    have hcd := hcomp_deriv k (by omega)
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at hcd
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, mul_one] at hcd
      rw [hcd, hF0]
      simp [Polynomial.coeff_one]
    | succ k' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hcd
      have hk1 : (E.comp L).coeff (k' + 1) = (1 + Polynomial.X : Polynomial ℚ).coeff (k' + 1) :=
        ih (by omega)
      have hk1' : (E.comp L).coeff (k' + 1) = if k' = 0 then 1 else 0 := by
        rw [hk1]
        cases k' <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
      rw [hk1'] at hcd
      have h0 : (E.comp L).coeff (k' + 2) * ((k' + 2 : ℕ) : ℚ) = 0 := by
        cases k' with
        | zero =>
          simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_one] at hcd
          have h2 : ((2 : ℕ) : ℚ) = 1 + 1 := by norm_num
          rw [h2]
          linear_combination hcd
        | succ k'' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero] at hcd
          have h2 : ((k'' + 1 + 2 : ℕ) : ℚ) = ((k'' + 1 + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
          rw [h2]
          exact hcd
      have hne : ((k' + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hres : (E.comp L).coeff (k' + 2) = 0 := (mul_eq_zero.mp h0).resolve_right hne
      rw [hres]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma truncExp_truncLog {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0) {a : R} (ha : a ∈ I) :
    truncExp N (truncLog N a) = 1 + a := by
  let eP : Polynomial ℚ := ∑ m ∈ Finset.range N, Polynomial.C ((1 : ℚ) / (m.factorial : ℚ)) * Polynomial.X ^ m
  let lP : Polynomial ℚ := ∑ m ∈ Finset.range N,
    if m = 0 then 0 else Polynomial.C (((-1 : ℚ) ^ (m - 1)) / (m : ℚ)) * Polynomial.X ^ m
  have heval_l : Polynomial.aeval a lP = truncLog N a := by
    simp only [lP, truncLog, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs
    · simp
    · simp [Algebra.smul_def]
  have heval_e : Polynomial.aeval a (eP.comp lP) = truncExp N (truncLog N a) := by
    rw [Polynomial.aeval_comp, heval_l]
    simp only [eP, truncExp, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def]
  have hF0 : (eP.comp lP).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    have hl0 : lP.eval 0 = 0 := by
      simp only [lP, Polynomial.eval_finsetSum]
      apply Finset.sum_eq_zero
      intro m _
      split_ifs with hm
      · simp
      · simp [zero_pow hm]
    rw [hl0]
    simp only [eP, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0; simp [zero_pow hm0]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hN)
  have hlP0 : lP.coeff 0 = 0 := by
    simp only [lP, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m _
    split_ifs with hm
    · simp
    · simp [Polynomial.coeff_X_pow, Ne.symm hm]
  have hderiv_e : ∀ j < N - 1, (Polynomial.derivative eP).coeff j = eP.coeff j := by
    intro j hj
    rw [Polynomial.coeff_derivative]
    simp only [eP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (j + 1), Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp
      push_cast
      rfl
    · intro m _ hm; rw [if_neg (Ne.symm hm), mul_zero]
    · intro hj'; exfalso; exact hj' (Finset.mem_range.mpr (by omega))
    · intro m _ hm; rw [if_neg (Ne.symm hm), mul_zero]
    · intro hj'; exfalso; exact hj' (Finset.mem_range.mpr (by omega))
  have hderiv_l : ∀ j < N - 1,
      ((1 + Polynomial.X) * Polynomial.derivative lP).coeff j = (1 : Polynomial ℚ).coeff j := by
    intro j hj
    rw [add_mul, one_mul, Polynomial.coeff_add]
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_one_zero, add_zero]
      simp only [lP, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro m _ hm
        split_ifs
        · simp
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hm]
      · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
    | succ j' =>
      rw [Polynomial.coeff_X_mul]
      simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_derivative]
      simp only [lP]
      have hc : ∀ r, r < N → r ≠ 0 →
          (∑ x ∈ Finset.range N, (if x = 0 then (0 : Polynomial ℚ) else
            Polynomial.C ((-1 : ℚ) ^ (x - 1) / (x : ℚ)) * Polynomial.X ^ x)).coeff r =
          (-1 : ℚ) ^ (r - 1) / (r : ℚ) := by
        intro r hr hr0
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
        · simp [hr0]
        · intro m _ hm
          split_ifs
          · simp
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hm]
        · intro hr'; exfalso; exact hr' (Finset.mem_range.mpr hr)
      rw [hc (j' + 2) (by omega) (by omega), hc (j' + 1) (by omega) (by omega)]
      have h1 : ((j' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((j' + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hsub2 : j' + 2 - 1 = j' + 1 := by omega
      rw [hsub2, pow_succ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  have hcomp_eq : ∀ k < N, (eP.comp lP).coeff k = (1 + Polynomial.X : Polynomial ℚ).coeff k :=
    poly_comp_eq_one_add_X hF0 hlP0 hderiv_e hderiv_l
  rw [← heval_e]
  have hdiff_zero : Polynomial.aeval a (eP.comp lP - (1 + Polynomial.X)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < N
    · rw [Polynomial.coeff_sub, hcomp_eq k hk, sub_self, map_zero, zero_mul]
    · rw [pow_eq_zero_of_mem_ideal hI ha (by omega), mul_zero]
  rw [map_sub, map_add, map_one, Polynomial.aeval_X] at hdiff_zero
  exact sub_eq_zero.mp hdiff_zero

/-! ### Private Helpers for Pillar 1: Witt Vectors over Nilpotent `ℚ`-Algebras -/

private lemma artinHasseLog_mem {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} (p N : ℕ) (hp : p.Prime) {x : R} (hx : x ∈ I) :
    artinHasseLog p N x ∈ I := by
  unfold artinHasseLog
  apply Ideal.sum_mem
  intro k _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left I _ (Ideal.pow_le_self (pow_ne_zero k hp.ne_zero) (Ideal.pow_mem_pow hx (p ^ k)))

private lemma artinHasseExp_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) : artinHasseExp p N (0 : R) = 1 := by
  unfold artinHasseExp artinHasseLog
  have hlog : ∑ k ∈ Finset.range N, ((1 : ℚ) / ((p : ℚ) ^ k)) • (0 : R) ^ (p ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hpos : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    rw [zero_pow hpos, smul_zero]
  rw [hlog, truncExp_zero hN]

private lemma ghostComponent_eq_sum {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (m : ℕ) (ξ : WittVector p R) :
    WittVector.ghostComponent m ξ =
      ∑ i ∈ Finset.range (m + 1), (p : R) ^ i * (ξ.coeff i) ^ (p ^ (m - i)) := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X]

private lemma ghostComponent_mem_ideal {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {I : Ideal R} (m : ℕ) {ξ : WittVector p R} (hξ : ∀ n, ξ.coeff n ∈ I) :
    WittVector.ghostComponent m ξ ∈ I := by
  rw [ghostComponent_eq_sum]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_left I _ (Ideal.pow_le_self (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (Ideal.pow_mem_pow (hξ i) _))

private lemma ghostComponent_eq_zero_of_support {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {I : Ideal R} {N M : ℕ} (hI : I ^ N = 0) {ξ : WittVector p R}
    (hξ : HasNilpSupport p I M ξ) {m : ℕ} (hm : M + N ≤ m) :
    WittVector.ghostComponent m ξ = 0 := by
  rw [ghostComponent_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : M ≤ i
  · rw [hξ.2 i hi, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
  · have hge : N ≤ p ^ (m - i) := by
      have h1 := prime_pow_ge_add_one (Fact.out : p.Prime) (m - i)
      omega
    rw [pow_eq_zero_of_mem_ideal hI (hξ.1 i) hge, mul_zero]

private lemma wittGhostSum_eq_sum_artinHasseLog {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {I : Ideal R} {N M : ℕ} (hI : I ^ N = 0) {ξ : WittVector p R}
    (hξ : HasNilpSupport p I M ξ) :
    wittGhostSum p N M ξ = ∑ n ∈ Finset.range M, artinHasseLog p N (ξ.coeff n) := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold wittGhostSum artinHasseLog
  simp_rw [ghostComponent_eq_sum, Finset.smul_sum]
  have hterm : ∀ m i, i ≤ m →
      ((1 : ℚ) / ((p : ℚ) ^ m)) • ((p : R) ^ i * (ξ.coeff i) ^ (p ^ (m - i))) =
      ((1 : ℚ) / ((p : ℚ) ^ (m - i))) • (ξ.coeff i) ^ (p ^ (m - i)) := by
    intro m i him
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
    congr 1
    have hcast : ((p : R) ^ i) = algebraMap ℚ R ((p : ℚ) ^ i) := by
      simp
    rw [hcast, ← map_mul]
    congr 1
    have hpow : (p : ℚ) ^ m = (p : ℚ) ^ (m - i) * (p : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel him]
    rw [hpow]
    field_simp
  have h1 : ∑ m ∈ Finset.range (M + N), ∑ i ∈ Finset.range (m + 1),
      ((1 : ℚ) / ((p : ℚ) ^ m)) • ((p : R) ^ i * (ξ.coeff i) ^ (p ^ (m - i))) =
      ∑ m ∈ Finset.range (M + N), ∑ i ∈ Finset.range (m + 1),
        ((1 : ℚ) / ((p : ℚ) ^ (m - i))) • (ξ.coeff i) ^ (p ^ (m - i)) := by
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [h1]
  rw [Finset.sum_sigma' (Finset.range (M + N)) (fun m => Finset.range (m + 1))
      (fun m i => ((1 : ℚ) / ((p : ℚ) ^ (m - i))) • (ξ.coeff i) ^ (p ^ (m - i))),
    Finset.sum_sigma' (Finset.range M) (fun _ => Finset.range N)
      (fun n k => ((1 : ℚ) / ((p : ℚ) ^ k)) • (ξ.coeff n) ^ (p ^ k))]
  -- Filter LHS to i < M and m - i < N
  have hlhs : ∑ x ∈ (Finset.range (M + N)).sigma (fun m => Finset.range (m + 1)),
      ((1 : ℚ) / ((p : ℚ) ^ (x.1 - x.2))) • (ξ.coeff x.2) ^ (p ^ (x.1 - x.2)) =
      ∑ x ∈ ((Finset.range (M + N)).sigma (fun m => Finset.range (m + 1))).filter
          (fun x => x.2 < M ∧ x.1 - x.2 < N),
        ((1 : ℚ) / ((p : ℚ) ^ (x.1 - x.2))) • (ξ.coeff x.2) ^ (p ^ (x.1 - x.2)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    simp only [Finset.mem_filter, not_and, not_lt] at hx
    by_cases hi : x.2 < M
    · have hge : N ≤ x.1 - x.2 := hx ‹_› hi
      have hgep : N ≤ p ^ (x.1 - x.2) := le_trans hge (le_trans (Nat.le_succ _) (prime_pow_ge_add_one hp _))
      rw [pow_eq_zero_of_mem_ideal hI (hξ.1 x.2) hgep, smul_zero]
    · rw [hξ.2 x.2 (by omega), zero_pow (pow_ne_zero _ hp.ne_zero), smul_zero]
  rw [hlhs]
  apply Finset.sum_nbij' (fun x => ⟨x.2, x.1 - x.2⟩) (fun y => ⟨y.1 + y.2, y.1⟩)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx ⊢
    exact ⟨hx.2.1, hx.2.2⟩
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, hy.1, by omega⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
    rcases hx with ⟨⟨h1, h2⟩, h3, h4⟩
    ext
    · dsimp only; omega
    · rfl
  · intro y _
    ext
    · rfl
    · exact heq_of_eq (Nat.add_sub_cancel_left y.1 y.2)
  · intro x _
    rfl

private lemma wittExpQ_eq_truncExp_ghostSum {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {I : Ideal R} {N M : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0)
    {ξ : WittVector p R} (hξ : HasNilpSupport p I M ξ) :
    wittExpQ p N M ξ = truncExp N (wittGhostSum p N M ξ) := by
  rw [wittGhostSum_eq_sum_artinHasseLog hI hξ,
    truncExp_sum hN hI _ _ (fun n _ => artinHasseLog_mem p N Fact.out (hξ.1 n))]
  rfl

private lemma coeff_mem_ideal_of_add {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {I : Ideal R} {ξ η : WittVector p R}
    (hξ : ∀ n, ξ.coeff n ∈ I) (hη : ∀ n, η.coeff n ∈ I) :
    ∀ n, (ξ + η).coeff n ∈ I := by
  intro n
  have hq : ∀ z : WittVector p R, (∀ k, z.coeff k ∈ I) ↔ WittVector.map (Ideal.Quotient.mk I) z = 0 := by
    intro z
    rw [WittVector.ext_iff]
    simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
  have h1 : WittVector.map (Ideal.Quotient.mk I) (ξ + η) = 0 := by
    rw [map_add, (hq ξ).mp hξ, (hq η).mp hη, add_zero]
  exact (hq (ξ + η)).mpr h1 n

private lemma coeff_mem_ideal_of_ghost_mem {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {I : Ideal R} {z : WittVector p R}
    (hz : ∀ m, WittVector.ghostComponent m z ∈ I) :
    ∀ n, z.coeff n ∈ I := by
  have hp : p.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hg := ghostComponent_eq_sum n z
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hg
    have hpn : (p : R) ^ n * z.coeff n =
        WittVector.ghostComponent n z -
          ∑ i ∈ Finset.range n, (p : R) ^ i * (z.coeff i) ^ (p ^ (n - i)) := by
      linear_combination -hg
    have hmem : (p : R) ^ n * z.coeff n ∈ I := by
      rw [hpn]
      apply I.sub_mem (hz n)
      apply Ideal.sum_mem
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      exact Ideal.mul_mem_left I _ (Ideal.pow_le_self (pow_ne_zero _ hp.ne_zero) (Ideal.pow_mem_pow (ih i hi') _))
    have hinv : ((1 : ℚ) / ((p : ℚ) ^ n)) • ((p : R) ^ n * z.coeff n) = z.coeff n := by
      rw [Algebra.smul_def, ← mul_assoc]
      have hcast : ((p : R) ^ n) = algebraMap ℚ R ((p : ℚ) ^ n) := by simp
      rw [hcast, ← map_mul]
      have hne : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [one_div, inv_mul_cancel₀ hne, map_one, one_mul]
    rw [← hinv, Algebra.smul_def]
    exact Ideal.mul_mem_left I _ hmem

private lemma coeff_mem_pow_of_ghost_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {I : Ideal R} {K : ℕ} {z : WittVector p R}
    (hzI : ∀ n, z.coeff n ∈ I) (hz0 : ∀ m ≥ K, WittVector.ghostComponent m z = 0) :
    ∀ k : ℕ, ∀ m ≥ K + k, z.coeff m ∈ I ^ (k + 1) := by
  have hp : p.Prime := Fact.out
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hm
    cases k with
    | zero => simpa using hzI m
    | succ k' =>
      have hg := ghostComponent_eq_sum m z
      rw [hz0 m (by omega), Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hg
      have hpm : (p : R) ^ m * z.coeff m =
          - ∑ i ∈ Finset.range m, (p : R) ^ i * (z.coeff i) ^ (p ^ (m - i)) := by
        linear_combination -hg
      have hmem : (p : R) ^ m * z.coeff m ∈ I ^ (k' + 2) := by
        rw [hpm]
        apply (I ^ (k' + 2)).neg_mem
        apply Ideal.sum_mem
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        apply Ideal.mul_mem_left
        by_cases hiK : i < K
        · have hge : k' + 2 ≤ p ^ (m - i) := by
            have h1 := prime_pow_ge_add_one hp (m - i)
            omega
          exact Ideal.pow_le_pow_right hge (Ideal.pow_mem_pow (hzI i) _)
        · by_cases hiKk : i < K + k'
          · let j := i - K
            have hj : j < k' + 1 := by omega
            have hzi : z.coeff i ∈ I ^ (j + 1) := ih j hj i (by omega)
            have hpow : (z.coeff i) ^ (p ^ (m - i)) ∈ (I ^ (j + 1)) ^ (p ^ (m - i)) :=
              Ideal.pow_mem_pow hzi _
            rw [← pow_mul] at hpow
            have hd : k' + 2 - j ≤ p ^ (m - i) := by
              have h1 := prime_pow_ge_add_one hp (m - i)
              omega
            have h1 : 1 ≤ k' + 2 - j := by omega
            have hmul : k' + 2 ≤ (j + 1) * p ^ (m - i) := by
              calc k' + 2 = j * 1 + (k' + 2 - j) := by omega
                _ ≤ j * (k' + 2 - j) + (k' + 2 - j) := Nat.add_le_add_right (Nat.mul_le_mul_left j h1) _
                _ = (j + 1) * (k' + 2 - j) := by ring
                _ ≤ (j + 1) * p ^ (m - i) := Nat.mul_le_mul_left _ hd
            exact Ideal.pow_le_pow_right hmul hpow
          · have hzi : z.coeff i ∈ I ^ (k' + 1) := ih k' (Nat.lt_succ_self k') i (by omega)
            have hpow : (z.coeff i) ^ (p ^ (m - i)) ∈ (I ^ (k' + 1)) ^ (p ^ (m - i)) :=
              Ideal.pow_mem_pow hzi _
            rw [← pow_mul] at hpow
            have hp2 : 2 ≤ p ^ (m - i) := by
              have h1 := prime_pow_ge_add_one hp (m - i)
              omega
            exact Ideal.pow_le_pow_right (by nlinarith) hpow
      have hinv : ((1 : ℚ) / ((p : ℚ) ^ m)) • ((p : R) ^ m * z.coeff m) = z.coeff m := by
        rw [Algebra.smul_def, ← mul_assoc]
        have hcast : ((p : R) ^ m) = algebraMap ℚ R ((p : ℚ) ^ m) := by simp
        rw [hcast, ← map_mul]
        have hne : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
        rw [one_div, inv_mul_cancel₀ hne, map_one, one_mul]
      rw [← hinv, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hmem

private lemma coeff_eq_zero_of_ghost_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {I : Ideal R} {N K : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0)
    {z : WittVector p R} (hzI : ∀ n, z.coeff n ∈ I)
    (hz0 : ∀ m ≥ K, WittVector.ghostComponent m z = 0) :
    ∀ m ≥ K + N, z.coeff m = 0 := by
  intro m hm
  have hmem := coeff_mem_pow_of_ghost_zero hzI hz0 (N - 1) m (by omega)
  have hN1 : N - 1 + 1 = N := by omega
  rw [hN1, hI] at hmem
  exact Ideal.mem_bot.mp hmem

private lemma sub_verschiebung_injective {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {ξ : WittVector p R} (h : ξ - WittVector.verschiebung ξ = 0) : ξ = 0 := by
  have heq : ξ = WittVector.verschiebung ξ := sub_eq_zero.mp h
  ext n
  induction n with
  | zero =>
    calc ξ.coeff 0 = (WittVector.verschiebung ξ).coeff 0 := congrArg (fun z => z.coeff 0) heq
      _ = 0 := WittVector.verschiebung_coeff_zero ξ
      _ = (0 : WittVector p R).coeff 0 := (WittVector.zero_coeff p R 0).symm
  | succ n ih =>
    calc ξ.coeff (n + 1) = (WittVector.verschiebung ξ).coeff (n + 1) :=
          congrArg (fun z => z.coeff (n + 1)) heq
      _ = ξ.coeff n := WittVector.verschiebung_coeff_succ ξ n
      _ = (0 : WittVector p R).coeff n := ih
      _ = 0 := WittVector.zero_coeff p R n
      _ = (0 : WittVector p R).coeff (n + 1) := (WittVector.zero_coeff p R (n + 1)).symm

private lemma artinHasse_section {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0) :
    ∃ s : R → WittVector p R,
      (∀ a ∈ I, HasNilpSupport p I 1 (s a) ∧ wittExpQ p N 1 (s a) = 1 + a) ∧
      (∀ a ∈ I, ∀ b ∈ I, wittExpQ p N (1 + 2 * N) (s a + s b) - 1 = a + b + a * b) := by
  have hp : p.Prime := Fact.out
  let step : R → R → R := fun a x =>
    truncLog N a - ∑ k ∈ Finset.range (N - 1), ((1 : ℚ) / ((p : ℚ) ^ (k + 1))) • x ^ (p ^ (k + 1))
  let invAH : R → R := fun a => (step a)^[N] 0
  have hstep_mem : ∀ a ∈ I, ∀ x ∈ I, step a x ∈ I := by
    intro a ha x hx
    apply I.sub_mem (truncLog_mem N ha)
    apply Ideal.sum_mem
    intro k _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left I _ (Ideal.pow_le_self (pow_ne_zero _ hp.ne_zero) (Ideal.pow_mem_pow hx _))
  have hiter_mem : ∀ a ∈ I, ∀ r : ℕ, (step a)^[r] 0 ∈ I := by
    intro a ha r
    induction r with
    | zero => exact I.zero_mem
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_mem a ha _ ih
  have hiter_diff : ∀ a ∈ I, ∀ r : ℕ, (step a)^[r + 1] 0 - (step a)^[r] 0 ∈ I ^ (r + 1) := by
    intro a ha r
    induction r with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, sub_zero, pow_one]
      exact hstep_mem a ha 0 I.zero_mem
    | succ r ih =>
      have hstep_eq : (step a)^[r + 1 + 1] 0 - (step a)^[r + 1] 0 =
          step a ((step a)^[r + 1] 0) - step a ((step a)^[r] 0) := by
        rw [Function.iterate_succ_apply' (step a) (r + 1)]
        congr 1
        exact Function.iterate_succ_apply' (step a) r 0
      rw [hstep_eq]
      have hsub : step a ((step a)^[r + 1] 0) - step a ((step a)^[r] 0) =
          - ∑ k ∈ Finset.range (N - 1),
              ((1 : ℚ) / ((p : ℚ) ^ (k + 1))) •
                (((step a)^[r + 1] 0) ^ (p ^ (k + 1)) - ((step a)^[r] 0) ^ (p ^ (k + 1))) := by
        dsimp only [step]
        rw [sub_sub_sub_cancel_left, ← neg_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [← smul_sub]
      rw [hsub]
      apply (I ^ (r + 1 + 1)).neg_mem
      apply Ideal.sum_mem
      intro k _
      rw [Algebra.smul_def]
      apply Ideal.mul_mem_left
      have hp2 : 2 ≤ p ^ (k + 1) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      exact pow_sub_pow_mem_ideal (hiter_mem a ha (r + 1)) (hiter_mem a ha r) ih hp2
  have hfix : ∀ a ∈ I, step a (invAH a) = invAH a := by
    intro a ha
    have hd := hiter_diff a ha N
    have hle : I ^ (N + 1) ≤ I ^ N := Ideal.pow_le_pow_right (Nat.le_succ N)
    rw [hI] at hle
    have h0 : (step a)^[N + 1] 0 - (step a)^[N] 0 = 0 := Ideal.mem_bot.mp (hle hd)
    rw [Function.iterate_succ_apply'] at h0
    exact sub_eq_zero.mp h0
  have hah : ∀ a ∈ I, artinHasseLog p N (invAH a) = truncLog N a := by
    intro a ha
    unfold artinHasseLog
    cases N with
    | zero => omega
    | succ N' =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, div_one, pow_one, one_smul]
      have hf := hfix a ha
      dsimp only [step] at hf
      rw [Nat.add_sub_cancel] at hf
      linear_combination -hf
  let s : R → WittVector p R := fun a => singleWitt p (invAH a)
  have hs_supp : ∀ a ∈ I, HasNilpSupport p I 1 (s a) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · intro n
      dsimp only [s, singleWitt]
      rw [WittVector.coeff_mk]
      split_ifs
      · exact hiter_mem a ha N
      · exact I.zero_mem
    · intro n hn
      dsimp only [s, singleWitt]
      rw [WittVector.coeff_mk, if_neg (by omega)]
  have hs_exp : ∀ a ∈ I, wittExpQ p N 1 (s a) = 1 + a := by
    intro a ha
    unfold wittExpQ
    rw [Finset.prod_range_one]
    dsimp only [s, singleWitt]
    rw [WittVector.coeff_mk, if_pos rfl]
    unfold artinHasseExp
    rw [hah a ha, truncExp_truncLog hN hI ha]
  refine ⟨s, fun a ha => ⟨hs_supp a ha, hs_exp a ha⟩, ?_⟩
  intro a ha b hb
  have hadd_supp : HasNilpSupport p I (1 + 2 * N) (s a + s b) := by
    refine ⟨coeff_mem_ideal_of_add (hs_supp a ha).1 (hs_supp b hb).1, ?_⟩
    intro m hm
    exact coeff_eq_zero_of_ghost_zero hN hI
      (coeff_mem_ideal_of_add (hs_supp a ha).1 (hs_supp b hb).1) (K := 1 + N)
      (fun k hk => by
        rw [map_add, ghostComponent_eq_zero_of_support hI (hs_supp a ha) hk,
          ghostComponent_eq_zero_of_support hI (hs_supp b hb) hk, add_zero])
      m (by omega)
  have hmul : wittExpQ p N (1 + 2 * N) (s a + s b) =
      wittExpQ p N 1 (s a) * wittExpQ p N 1 (s b) := by
    rw [wittExpQ_eq_truncExp_ghostSum hN hI hadd_supp,
      wittExpQ_eq_truncExp_ghostSum hN hI (hs_supp a ha),
      wittExpQ_eq_truncExp_ghostSum hN hI (hs_supp b hb)]
    have hsum_eq : wittGhostSum p N (1 + 2 * N) (s a + s b) =
        wittGhostSum p N 1 (s a) + wittGhostSum p N 1 (s b) := by
      unfold wittGhostSum
      have hsplit : ∀ (z : WittVector p R), HasNilpSupport p I 1 z →
          ∑ m ∈ Finset.range (1 + 2 * N + N), ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m z =
          ∑ m ∈ Finset.range (1 + N), ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m z := by
        intro z hz
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro m _ hm
        rw [Finset.mem_range, not_lt] at hm
        rw [ghostComponent_eq_zero_of_support hI hz hm, smul_zero]
      simp_rw [map_add, smul_add, Finset.sum_add_distrib]
      rw [hsplit (s a) (hs_supp a ha), hsplit (s b) (hs_supp b hb)]
    rw [hsum_eq]
    have hg1 : wittGhostSum p N 1 (s a) ∈ I :=
      Ideal.sum_mem I (fun m _ => by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal m (hs_supp a ha).1))
    have hg2 : wittGhostSum p N 1 (s b) ∈ I :=
      Ideal.sum_mem I (fun m _ => by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal m (hs_supp b hb).1))
    exact truncExp_add hI hg1 hg2
  rw [hmul, hs_exp a ha, hs_exp b hb]
  ring

/-! ### Private Helpers for Pillar 2: Cube-Zero Integral Witt Addition (`wittAdd` mod `I_X³`) -/

private lemma mvpoly_monomial_ideal_cube {σ : Type*} {f : MvPolynomial σ ℤ}
    (h : ∀ d : σ →₀ ℕ, d.sum (fun _ k => k) < 3 → MvPolynomial.coeff d f = 0)
    {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0) (v : σ → R) (hv : ∀ s, v s ∈ I) :
    MvPolynomial.aeval v f = 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply Finset.sum_eq_zero
  intro d hd
  have hne : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hge : 3 ≤ d.sum (fun _ k => k) := by
    by_contra hlt
    exact hne (h d (Nat.lt_of_not_ge hlt))
  have hprod : ∏ s ∈ d.support, v s ^ d s ∈ I ^ (d.sum (fun _ k => k)) := by
    rw [Finsupp.sum]
    have hprod_mem : ∀ (t : Finset σ),
        ∏ s ∈ t, v s ^ d s ∈ I ^ (∑ s ∈ t, d s) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hv a) (d a)) ih
    exact hprod_mem d.support
  have h0 : ∏ s ∈ d.support, v s ^ d s = 0 := by
    have hle : I ^ (d.sum (fun _ k => k)) ≤ I ^ 3 := Ideal.pow_le_pow_right hge
    rw [hI] at hle
    exact Ideal.mem_bot.mp (hle hprod)
  rw [h0, mul_zero]

private lemma coeff_eq_zero_of_mul_int_eq_zero {σ : Type*} {f : MvPolynomial σ ℤ}
    {c : ℤ} (hc : c ≠ 0) {d : σ →₀ ℕ} (h : MvPolynomial.coeff d (MvPolynomial.C c * f) = 0) :
    MvPolynomial.coeff d f = 0 := by
  rw [MvPolynomial.coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

private lemma mvpoly_pow_coeff_zero_lt_three {σ : Type*} [DecidableEq σ] {f : MvPolynomial σ ℤ}
    (hf0 : MvPolynomial.coeff 0 f = 0) {k : ℕ} (hk : 3 ≤ k)
    {d : σ →₀ ℕ} (hd : d.sum (fun _ m => m) < 3) :
    MvPolynomial.coeff d (f ^ k) = 0 := by
  -- Every monomial in f has total degree ≥ 1, so every monomial in f^k has total degree ≥ k ≥ 3
  have hdeg : ∀ (n : ℕ) (g : MvPolynomial σ ℤ),
      (∀ e : σ →₀ ℕ, e.sum (fun _ m => m) < n → MvPolynomial.coeff e g = 0) →
      ∀ e : σ →₀ ℕ, e.sum (fun _ m => m) < n + 1 → MvPolynomial.coeff e (f * g) = 0 := by
    intro n g hg e he
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 = 0
    · rw [ha, hf0, zero_mul]
    · have ha1 : 1 ≤ ab.1.sum (fun _ m => m) := by
        rcases Finsupp.support_nonempty_iff.mpr ha with ⟨s, hs⟩
        have hpos : 1 ≤ ab.1 s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
        rw [Finsupp.sum]
        exact le_trans hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs)
      have hsum : ab.1.sum (fun _ m => m) + ab.2.sum (fun _ m => m) = e.sum (fun _ m => m) := by
        rw [← hab]
        exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
      rw [hg ab.2 (by omega), mul_zero]
  have hpow : ∀ n : ℕ, ∀ e : σ →₀ ℕ, e.sum (fun _ m => m) < n → MvPolynomial.coeff e (f ^ n) = 0 := by
    intro n
    induction n with
    | zero => intro _ he; omega
    | succ n ih =>
      rw [pow_succ']
      exact hdeg n (f ^ n) ih
  exact hpow k d (by omega)

private lemma wittAdd_coeff_zero_zero (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial.coeff 0 (WittVector.wittAdd p n) = 0 := by
  rw [← MvPolynomial.constantCoeff_eq]
  exact WittVector.constantCoeff_wittAdd p n

private lemma wittAdd_odd_mod_cube (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ∀ d : Fin 2 × ℕ →₀ ℕ, d.sum (fun _ m => m) < 3 →
      MvPolynomial.coeff d (WittVector.wittAdd p n - (MvPolynomial.X (0, n) + MvPolynomial.X (1, n))) = 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  induction n using Nat.strong_induction_on with
  | h n _ =>
    intro d hd
    have hbind : MvPolynomial.bind₁ (WittVector.wittAdd p) (wittPolynomial p ℤ n) =
        MvPolynomial.rename (Prod.mk 0) (wittPolynomial p ℤ n) +
        MvPolynomial.rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
      rw [WittVector.wittAdd, wittStructureInt_prop]
      simp [map_add, MvPolynomial.bind₁_X_right]
    have hlhs : MvPolynomial.bind₁ (WittVector.wittAdd p) (wittPolynomial p ℤ n) =
        ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * (WittVector.wittAdd p i) ^ (p ^ (n - i)) := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_mul, map_pow, MvPolynomial.bind₁_X_right]
    have hrhs : ∀ j : Fin 2, MvPolynomial.rename (Prod.mk j) (wittPolynomial p ℤ n) =
        ∑ i ∈ Finset.range (n + 1),
          MvPolynomial.C ((p : ℤ) ^ i) * (MvPolynomial.X (j, i)) ^ (p ^ (n - i)) := by
      intro j
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_mul, map_pow, MvPolynomial.rename_X]
    rw [hlhs, hrhs 0, hrhs 1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
    simp only [Nat.sub_self, pow_zero, pow_one] at hbind
    have heq : MvPolynomial.C ((p : ℤ) ^ n) *
        (WittVector.wittAdd p n - (MvPolynomial.X (0, n) + MvPolynomial.X (1, n))) =
        ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) *
          ((MvPolynomial.X (0, i)) ^ (p ^ (n - i)) + (MvPolynomial.X (1, i)) ^ (p ^ (n - i)) -
            (WittVector.wittAdd p i) ^ (p ^ (n - i))) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linear_combination hbind
    apply coeff_eq_zero_of_mul_int_eq_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero))
    rw [heq, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add]
    have hge : 3 ≤ p ^ (n - i) := le_trans hp3 (le_trans (le_of_eq (pow_one p).symm)
      (Nat.pow_le_pow_right hp.pos (by omega)))
    have hX0 : MvPolynomial.coeff 0 (MvPolynomial.X (0, i) : MvPolynomial (Fin 2 × ℕ) ℤ) = 0 := by
      simp [MvPolynomial.coeff_X]
    have hX1 : MvPolynomial.coeff 0 (MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × ℕ) ℤ) = 0 := by
      simp [MvPolynomial.coeff_X]
    rw [mvpoly_pow_coeff_zero_lt_three hX0 hge hd,
      mvpoly_pow_coeff_zero_lt_three hX1 hge hd,
      mvpoly_pow_coeff_zero_lt_three (wittAdd_coeff_zero_zero p i) hge hd]
    ring

private lemma wittAdd_two_mod_cube (n : ℕ) :
    ∀ d : Fin 2 × ℕ →₀ ℕ, d.sum (fun _ m => m) < 3 →
      MvPolynomial.coeff d (WittVector.wittAdd 2 n -
        (if n = 0 then MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0)
         else MvPolynomial.X (0, n) + MvPolynomial.X (1, n) -
           MvPolynomial.X (0, n - 1) * MvPolynomial.X (1, n - 1))) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd
    have hbind : MvPolynomial.bind₁ (WittVector.wittAdd 2) (wittPolynomial 2 ℤ n) =
        MvPolynomial.rename (Prod.mk 0) (wittPolynomial 2 ℤ n) +
        MvPolynomial.rename (Prod.mk 1) (wittPolynomial 2 ℤ n) := by
      rw [WittVector.wittAdd, wittStructureInt_prop]
      simp [map_add, MvPolynomial.bind₁_X_right]
    have hlhs : MvPolynomial.bind₁ (WittVector.wittAdd 2) (wittPolynomial 2 ℤ n) =
        ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((2 : ℤ) ^ i) * (WittVector.wittAdd 2 i) ^ (2 ^ (n - i)) := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_mul, map_pow, map_ofNat, MvPolynomial.bind₁_X_right]
    have hrhs : ∀ j : Fin 2, MvPolynomial.rename (Prod.mk j) (wittPolynomial 2 ℤ n) =
        ∑ i ∈ Finset.range (n + 1),
          MvPolynomial.C ((2 : ℤ) ^ i) * (MvPolynomial.X (j, i)) ^ (2 ^ (n - i)) := by
      intro j
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_mul, map_pow, map_ofNat, MvPolynomial.rename_X]
    rw [hlhs, hrhs 0, hrhs 1] at hbind
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, map_one, one_mul, pow_one, ↓reduceIte] at hbind ⊢
      rw [hbind, sub_self, MvPolynomial.coeff_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
      simp only [Nat.sub_self, pow_zero, pow_one, Nat.add_sub_cancel_left] at hbind
      have hC : (MvPolynomial.C ((2 : ℤ) ^ (m + 1)) : MvPolynomial (Fin 2 × ℕ) ℤ) =
          MvPolynomial.C ((2 : ℤ) ^ m) * MvPolynomial.C 2 := by
        rw [← map_mul, pow_succ]
      have heq : MvPolynomial.C ((2 : ℤ) ^ (m + 1)) *
          (WittVector.wittAdd 2 (m + 1) - (MvPolynomial.X (0, m + 1) + MvPolynomial.X (1, m + 1) -
            MvPolynomial.X (0, m) * MvPolynomial.X (1, m))) =
          MvPolynomial.C ((2 : ℤ) ^ m) *
            ((MvPolynomial.X (0, m) + MvPolynomial.X (1, m)) ^ 2 - (WittVector.wittAdd 2 m) ^ 2) +
          ∑ i ∈ Finset.range m, MvPolynomial.C ((2 : ℤ) ^ i) *
            ((MvPolynomial.X (0, i)) ^ (2 ^ (m + 1 - i)) + (MvPolynomial.X (1, i)) ^ (2 ^ (m + 1 - i)) -
              (WittVector.wittAdd 2 i) ^ (2 ^ (m + 1 - i))) := by
        have h2C : (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) = 2 := by simp
        rw [hC, h2C] at hbind ⊢
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        linear_combination hbind
      apply coeff_eq_zero_of_mul_int_eq_zero (pow_ne_zero (m + 1) (by decide : (2 : ℤ) ≠ 0))
      rw [heq, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      have htail : ∑ i ∈ Finset.range m,
          MvPolynomial.coeff d (MvPolynomial.C ((2 : ℤ) ^ i) *
            ((MvPolynomial.X (0, i)) ^ (2 ^ (m + 1 - i)) + (MvPolynomial.X (1, i)) ^ (2 ^ (m + 1 - i)) -
              (WittVector.wittAdd 2 i) ^ (2 ^ (m + 1 - i)))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add]
        have hge : 3 ≤ 2 ^ (m + 1 - i) := by
          have : 4 ≤ 2 ^ (m + 1 - i) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (m + 1 - i) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hX0 : MvPolynomial.coeff 0 (MvPolynomial.X (0, i) : MvPolynomial (Fin 2 × ℕ) ℤ) = 0 := by
          simp [MvPolynomial.coeff_X]
        have hX1 : MvPolynomial.coeff 0 (MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × ℕ) ℤ) = 0 := by
          simp [MvPolynomial.coeff_X]
        rw [mvpoly_pow_coeff_zero_lt_three hX0 hge hd,
          mvpoly_pow_coeff_zero_lt_three hX1 hge hd,
          mvpoly_pow_coeff_zero_lt_three (wittAdd_coeff_zero_zero 2 i) hge hd]
        ring
      rw [htail, add_zero]
      -- Show coeff d ((X(0,m) + X(1,m))^2 - (wittAdd 2 m)^2) = 0 for deg d < 3
      have hsq : MvPolynomial.coeff d
          ((MvPolynomial.X (0, m) + MvPolynomial.X (1, m)) ^ 2 - (WittVector.wittAdd 2 m) ^ 2) = 0 := by
        let L : MvPolynomial (Fin 2 × ℕ) ℤ := MvPolynomial.X (0, m) + MvPolynomial.X (1, m)
        have hfac : L ^ 2 - (WittVector.wittAdd 2 m) ^ 2 = (L - WittVector.wittAdd 2 m) * (L + WittVector.wittAdd 2 m) := by ring
        rw [hfac, MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro ab hab
        rw [Finset.mem_antidiagonal] at hab
        have hsum : ab.1.sum (fun _ k => k) + ab.2.sum (fun _ k => k) = d.sum (fun _ k => k) := by
          rw [← hab]
          exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
        by_cases h2 : ab.2 = 0
        · rw [h2, MvPolynomial.coeff_add, wittAdd_coeff_zero_zero 2 m, add_zero]
          have hL0 : MvPolynomial.coeff 0 L = 0 := by
            simp [L, MvPolynomial.coeff_X]
          rw [hL0, mul_zero]
        · have hb1 : 1 ≤ ab.2.sum (fun _ k => k) := by
            rcases Finsupp.support_nonempty_iff.mpr h2 with ⟨s, hs⟩
            rw [Finsupp.sum]
            exact le_trans (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs)
          have ha2 : ab.1.sum (fun _ k => k) < 2 := by omega
          have hih := ih m (Nat.lt_succ_self m) ab.1 (by omega)
          have hD0 : MvPolynomial.coeff ab.1 (L - WittVector.wittAdd 2 m) = 0 := by
            cases m with
            | zero =>
              simp only [↓reduceIte] at hih
              have hneg : MvPolynomial.coeff ab.1 (L - WittVector.wittAdd 2 0) =
                  - MvPolynomial.coeff ab.1 (WittVector.wittAdd 2 0 - L) := by
                rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]; ring
              rw [hneg, hih, neg_zero]
            | succ m' =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hih
              have hquad : MvPolynomial.coeff ab.1
                  ((MvPolynomial.X (0, m') : MvPolynomial (Fin 2 × ℕ) ℤ) * MvPolynomial.X (1, m')) = 0 := by
                rw [MvPolynomial.coeff_X_mul']
                split_ifs with hmem
                · rw [MvPolynomial.coeff_X]
                  split_ifs with heq'
                  · exfalso
                    have hsub_add : ab.1 = Finsupp.single (0, m') 1 + Finsupp.single (1, m') 1 := by
                      rw [heq', add_comm, tsub_add_cancel_of_le]
                      intro x
                      by_cases hx : x = (0, m')
                      · subst hx; simp [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
                      · simp [Ne.symm hx]
                    rw [hsub_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at ha2
                    omega
                  · rfl
                · rfl
              have h1 : MvPolynomial.coeff ab.1 (WittVector.wittAdd 2 (m' + 1) - L) = 0 := by
                have h2' : WittVector.wittAdd 2 (m' + 1) - (L - MvPolynomial.X (0, m') * MvPolynomial.X (1, m')) =
                    (WittVector.wittAdd 2 (m' + 1) - L) + MvPolynomial.X (0, m') * MvPolynomial.X (1, m') := by ring
                rw [h2', MvPolynomial.coeff_add, hquad, add_zero] at hih
                exact hih
              have hneg : MvPolynomial.coeff ab.1 (L - WittVector.wittAdd 2 (m' + 1)) =
                  - MvPolynomial.coeff ab.1 (WittVector.wittAdd 2 (m' + 1) - L) := by
                rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]; ring
              rw [hneg, h1, neg_zero]
          rw [hD0, zero_mul]
      rw [hsq, mul_zero]

private lemma wittAdd_odd_cube_coeff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    (ξ η : WittVector p R) (hξ : ∀ n, ξ.coeff n ∈ I) (hη : ∀ n, η.coeff n ∈ I) (n : ℕ) :
    (ξ + η).coeff n = ξ.coeff n + η.coeff n := by
  rw [WittVector.add_coeff]
  unfold WittVector.peval
  let v : Fin 2 × ℕ → R := Function.uncurry ![ξ.coeff, η.coeff]
  have hv : ∀ s, v s ∈ I := by
    intro ⟨i, k⟩
    fin_cases i
    · exact hξ k
    · exact hη k
  have h0 := mvpoly_monomial_ideal_cube (wittAdd_odd_mod_cube p hp2 n) hI v hv
  rw [map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h0
  exact sub_eq_zero.mp h0

private lemma wittAdd_two_cube_coeff {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    (ξ η : WittVector 2 R) (hξ : ∀ n, ξ.coeff n ∈ I) (hη : ∀ n, η.coeff n ∈ I) :
    (ξ + η).coeff 0 = ξ.coeff 0 + η.coeff 0 ∧
    ∀ n, (ξ + η).coeff (n + 1) = ξ.coeff (n + 1) + η.coeff (n + 1) - ξ.coeff n * η.coeff n := by
  let v : Fin 2 × ℕ → R := Function.uncurry ![ξ.coeff, η.coeff]
  have hv : ∀ s, v s ∈ I := by
    intro ⟨i, k⟩
    fin_cases i
    · exact hξ k
    · exact hη k
  constructor
  · rw [WittVector.add_coeff]
    unfold WittVector.peval
    have h0 := mvpoly_monomial_ideal_cube (wittAdd_two_mod_cube 0) hI v hv
    simp only [↓reduceIte, map_sub, map_add, MvPolynomial.aeval_X] at h0
    exact sub_eq_zero.mp h0
  · intro n
    rw [WittVector.add_coeff]
    unfold WittVector.peval
    have h0 := mvpoly_monomial_ideal_cube (wittAdd_two_mod_cube (n + 1)) hI v hv
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_sub, map_add, map_mul,
      MvPolynomial.aeval_X] at h0
    exact sub_eq_zero.mp h0

private lemma cube_mul_zero {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    {a b c : R} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) : a * b * c = 0 := by
  have hmem : a * b * c ∈ I ^ 3 := by
    rw [pow_succ, pow_succ, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc
  rw [hI] at hmem
  exact Ideal.mem_bot.mp hmem

private lemma wittExp2Cube_eq_sum {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    (M : ℕ) (ξ : WittVector 2 R) (hξ : ∀ n, ξ.coeff n ∈ I) :
    wittExp2Cube M ξ =
      1 + (∑ n ∈ Finset.range M, ξ.coeff n) +
        (∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2) +
        (∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) := by
  induction M with
  | zero => simp [wittExp2Cube]
  | succ M ih =>
    unfold wittExp2Cube at ih ⊢
    rw [Finset.prod_range_succ, ih]
    set S := ∑ n ∈ Finset.range M, ξ.coeff n
    set Q := ∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2
    set C := ∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k
    set x := ξ.coeff M
    have hS : S ∈ I := Ideal.sum_mem I (fun n _ => hξ n)
    have hQ : Q ∈ I ^ 2 := Ideal.sum_mem (I ^ 2) (fun n _ => Ideal.pow_mem_pow (hξ n) 2)
    have hC : C ∈ I ^ 2 := by
      apply Ideal.sum_mem (I ^ 2)
      intro n _
      rw [pow_two]
      exact Ideal.mul_mem_mul (hξ n) (Ideal.sum_mem I (fun k _ => hξ k))
    have hx : x ∈ I := hξ M
    have hQx : Q * x = 0 := by
      have hmem : Q * x ∈ I ^ 3 := by rw [pow_succ]; exact Ideal.mul_mem_mul hQ hx
      rw [hI] at hmem; exact Ideal.mem_bot.mp hmem
    have hCx : C * x = 0 := by
      have hmem : C * x ∈ I ^ 3 := by rw [pow_succ]; exact Ideal.mul_mem_mul hC hx
      rw [hI] at hmem; exact Ideal.mem_bot.mp hmem
    have hQx2 : Q * x ^ 2 = 0 := by
      rw [pow_two, ← mul_assoc, hQx, zero_mul]
    have hCx2 : C * x ^ 2 = 0 := by
      rw [pow_two, ← mul_assoc, hCx, zero_mul]
    have hSx2 : S * x ^ 2 = 0 := by
      rw [pow_two, ← mul_assoc]; exact cube_mul_zero hI hS hx hx
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination hQx + hCx + hQx2 + hCx2 + hSx2


private lemma wittExp2Cube_add {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    (M : ℕ) (ξ η : WittVector 2 R)
    (hξ : HasNilpSupport 2 I M ξ) (hη : HasNilpSupport 2 I M η) :
    HasNilpSupport 2 I (M + 1) (ξ + η) ∧
    wittExp2Cube (M + 1) (ξ + η) = wittExp2Cube M ξ * wittExp2Cube M η := by
  have hadd := fun a b ha hb => wittAdd_two_cube_coeff hI a b ha hb
  have haddI : ∀ n, (ξ + η).coeff n ∈ I := coeff_mem_ideal_of_add hξ.1 hη.1
  have hadd_supp : HasNilpSupport 2 I (M + 1) (ξ + η) := by
    refine ⟨haddI, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [(hadd ξ η hξ.1 hη.1).2 n, hξ.2 (n + 1) (by omega), hη.2 (n + 1) (by omega),
        hξ.2 n (by omega), hη.2 n (by omega)]
      ring
  refine ⟨hadd_supp, ?_⟩
  rw [wittExp2Cube_eq_sum hI (M + 1) (ξ + η) haddI,
    wittExp2Cube_eq_sum hI M ξ hξ.1,
    wittExp2Cube_eq_sum hI M η hη.1]
  have hS_add : ∑ n ∈ Finset.range (M + 1), (ξ + η).coeff n =
      (∑ n ∈ Finset.range M, ξ.coeff n) + (∑ n ∈ Finset.range M, η.coeff n) -
      (∑ n ∈ Finset.range M, ξ.coeff n * η.coeff n) := by
    rw [Finset.sum_range_succ', (hadd ξ η hξ.1 hη.1).1]
    have htail : ∑ n ∈ Finset.range M, (ξ + η).coeff (n + 1) =
        (∑ n ∈ Finset.range M, ξ.coeff (n + 1)) + (∑ n ∈ Finset.range M, η.coeff (n + 1)) -
        (∑ n ∈ Finset.range M, ξ.coeff n * η.coeff n) := by
      simp_rw [(hadd ξ η hξ.1 hη.1).2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [htail]
    have hshift : ∀ z : WittVector 2 R, (∀ n ≥ M, z.coeff n = 0) →
        z.coeff 0 + ∑ n ∈ Finset.range M, z.coeff (n + 1) = ∑ n ∈ Finset.range M, z.coeff n := by
      intro z hz
      have h1 := Finset.sum_range_succ' z.coeff M
      have h2 := Finset.sum_range_succ z.coeff M
      rw [hz M (le_refl M), add_zero] at h2
      linear_combination h2 - h1
    rw [← hshift ξ hξ.2, ← hshift η hη.2]
    ring
  have hQ_add : ∑ n ∈ Finset.range (M + 1), ((ξ + η).coeff n) ^ 2 =
      (∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2) + (∑ n ∈ Finset.range M, (η.coeff n) ^ 2) +
      2 * (∑ n ∈ Finset.range M, ξ.coeff n * η.coeff n) := by
    rw [Finset.sum_range_succ', (hadd ξ η hξ.1 hη.1).1]
    have hsq : ∀ n, ((ξ + η).coeff (n + 1)) ^ 2 =
        (ξ.coeff (n + 1) + η.coeff (n + 1)) ^ 2 := by
      intro n
      rw [(hadd ξ η hξ.1 hη.1).2 n]
      have hc1 : (ξ.coeff (n + 1) + η.coeff (n + 1)) * ξ.coeff n * η.coeff n = 0 :=
        cube_mul_zero hI (I.add_mem (hξ.1 _) (hη.1 _)) (hξ.1 n) (hη.1 n)
      have hc2 : ξ.coeff n * η.coeff n * ξ.coeff n * η.coeff n = 0 := by
        rw [cube_mul_zero hI (hξ.1 n) (hη.1 n) (hξ.1 n), zero_mul]
      linear_combination -2 * hc1 + hc2
    simp_rw [hsq]
    have hshift : ∀ f : ℕ → R, f M = 0 →
        f 0 + ∑ n ∈ Finset.range M, f (n + 1) = ∑ n ∈ Finset.range M, f n := by
      intro f hf
      have h1 := Finset.sum_range_succ' f M
      have h2 := Finset.sum_range_succ f M
      rw [hf, add_zero] at h2
      linear_combination h2 - h1
    have hcomb := hshift (fun n => (ξ.coeff n + η.coeff n) ^ 2) (by
      rw [hξ.2 M (le_refl M), hη.2 M (le_refl M)]; ring)
    rw [add_comm (∑ n ∈ Finset.range M, (ξ.coeff (n + 1) + η.coeff (n + 1)) ^ 2), hcomb]
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hC_add : ∑ n ∈ Finset.range (M + 1), (ξ + η).coeff n * ∑ k ∈ Finset.range n, (ξ + η).coeff k =
      (∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) +
      (∑ n ∈ Finset.range M, η.coeff n * ∑ k ∈ Finset.range n, η.coeff k) +
      (∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, η.coeff k) +
      (∑ n ∈ Finset.range M, η.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) := by
    have hterm : ∀ n, (ξ + η).coeff n * ∑ k ∈ Finset.range n, (ξ + η).coeff k =
        (ξ.coeff n + η.coeff n) * ∑ k ∈ Finset.range n, (ξ.coeff k + η.coeff k) := by
      intro n
      have h1 : ∀ r, (ξ + η).coeff r - (ξ.coeff r + η.coeff r) ∈ I ^ 2 := by
        intro r
        cases r with
        | zero => rw [(hadd ξ η hξ.1 hη.1).1, sub_self]; exact (I ^ 2).zero_mem
        | succ r =>
          rw [(hadd ξ η hξ.1 hη.1).2 r]
          have : ξ.coeff (r + 1) + η.coeff (r + 1) - ξ.coeff r * η.coeff r -
              (ξ.coeff (r + 1) + η.coeff (r + 1)) = -(ξ.coeff r * η.coeff r) := by ring
          rw [this]
          apply (I ^ 2).neg_mem
          rw [pow_two]
          exact Ideal.mul_mem_mul (hξ.1 r) (hη.1 r)
      have hA : (ξ + η).coeff n - (ξ.coeff n + η.coeff n) ∈ I ^ 2 := h1 n
      have hB : (∑ k ∈ Finset.range n, (ξ + η).coeff k) -
          (∑ k ∈ Finset.range n, (ξ.coeff k + η.coeff k)) ∈ I ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Ideal.sum_mem (I ^ 2) (fun k _ => h1 k)
      have hS1 : ∑ k ∈ Finset.range n, (ξ + η).coeff k ∈ I := Ideal.sum_mem I (fun k _ => haddI k)
      have hS2 : ξ.coeff n + η.coeff n ∈ I := I.add_mem (hξ.1 n) (hη.1 n)
      have hz1 : ((ξ + η).coeff n - (ξ.coeff n + η.coeff n)) *
          (∑ k ∈ Finset.range n, (ξ + η).coeff k) = 0 := by
        have hm : ((ξ + η).coeff n - (ξ.coeff n + η.coeff n)) *
            (∑ k ∈ Finset.range n, (ξ + η).coeff k) ∈ I ^ 3 := by
          rw [pow_succ]; exact Ideal.mul_mem_mul hA hS1
        rw [hI] at hm; exact Ideal.mem_bot.mp hm
      have hz2 : (ξ.coeff n + η.coeff n) *
          ((∑ k ∈ Finset.range n, (ξ + η).coeff k) -
            (∑ k ∈ Finset.range n, (ξ.coeff k + η.coeff k))) = 0 := by
        have hm : (ξ.coeff n + η.coeff n) *
            ((∑ k ∈ Finset.range n, (ξ + η).coeff k) -
              (∑ k ∈ Finset.range n, (ξ.coeff k + η.coeff k))) ∈ I ^ 3 := by
          rw [pow_succ']; exact Ideal.mul_mem_mul hS2 hB
        rw [hI] at hm; exact Ideal.mem_bot.mp hm
      linear_combination hz1 + hz2
    simp_rw [hterm]
    rw [Finset.sum_range_succ, hξ.2 M (le_refl M), hη.2 M (le_refl M), add_zero, zero_mul, add_zero]
    simp_rw [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [hS_add, hQ_add, hC_add]
  set S1 := ∑ n ∈ Finset.range M, ξ.coeff n
  set S2 := ∑ n ∈ Finset.range M, η.coeff n
  set Q1 := ∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2
  set Q2 := ∑ n ∈ Finset.range M, (η.coeff n) ^ 2
  set C1 := ∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k
  set C2 := ∑ n ∈ Finset.range M, η.coeff n * ∑ k ∈ Finset.range n, η.coeff k
  have hS1 : S1 ∈ I := Ideal.sum_mem I (fun n _ => hξ.1 n)
  have hS2 : S2 ∈ I := Ideal.sum_mem I (fun n _ => hη.1 n)
  have hQ1 : Q1 ∈ I ^ 2 := Ideal.sum_mem (I ^ 2) (fun n _ => Ideal.pow_mem_pow (hξ.1 n) 2)
  have hQ2 : Q2 ∈ I ^ 2 := Ideal.sum_mem (I ^ 2) (fun n _ => Ideal.pow_mem_pow (hη.1 n) 2)
  have hC1 : C1 ∈ I ^ 2 := Ideal.sum_mem (I ^ 2) (fun n _ => by
    rw [pow_two]; exact Ideal.mul_mem_mul (hξ.1 n) (Ideal.sum_mem I (fun k _ => hξ.1 k)))
  have hC2 : C2 ∈ I ^ 2 := Ideal.sum_mem (I ^ 2) (fun n _ => by
    rw [pow_two]; exact Ideal.mul_mem_mul (hη.1 n) (Ideal.sum_mem I (fun k _ => hη.1 k)))
  have hcross_gen : ∀ K : ℕ,
      (∑ n ∈ Finset.range K, ξ.coeff n) * (∑ n ∈ Finset.range K, η.coeff n) =
      (∑ n ∈ Finset.range K, ξ.coeff n * η.coeff n) +
      (∑ n ∈ Finset.range K, ξ.coeff n * ∑ k ∈ Finset.range n, η.coeff k) +
      (∑ n ∈ Finset.range K, η.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ih
  have hcross : S1 * S2 =
      (∑ n ∈ Finset.range M, ξ.coeff n * η.coeff n) +
      (∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, η.coeff k) +
      (∑ n ∈ Finset.range M, η.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) := hcross_gen M
  have hkill : ∀ {a b : R}, a ∈ I ^ 2 → b ∈ I → a * b = 0 := by
    intro a b ha hb
    have hm : a * b ∈ I ^ 3 := by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb
    rw [hI] at hm; exact Ideal.mem_bot.mp hm
  have hkill2 : ∀ {a b : R}, a ∈ I ^ 2 → b ∈ I ^ 2 → a * b = 0 := by
    intro a b ha hb
    exact hkill ha (Ideal.pow_le_self (by decide) hb)
  have hz1 := hkill hQ1 hS2
  have hz2 := hkill hC1 hS2
  have hz3 := hkill hQ2 hS1
  have hz4 := hkill hC2 hS1
  have hz5 := hkill2 hQ1 hQ2
  have hz6 := hkill2 hQ1 hC2
  have hz7 := hkill2 hC1 hQ2
  have hz8 := hkill2 hC1 hC2
  linear_combination -hcross - hz1 - hz2 - hz3 - hz4 - hz5 - hz6 - hz7 - hz8

private lemma wittExpOddCube_eq_sum {p : ℕ} {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    (u2 : Rˣ) (hu2 : (u2 : R) = 2) (M : ℕ) (ξ : WittVector p R) (hξ : ∀ n, ξ.coeff n ∈ I) :
    wittExpOddCube p M u2 ξ =
      1 + (∑ n ∈ Finset.range M, ξ.coeff n) + u2.inv * (∑ n ∈ Finset.range M, ξ.coeff n) ^ 2 := by
  have h2inv : (2 : R) * u2.inv = 1 := by rw [← hu2]; exact u2.val_inv
  induction M with
  | zero => simp [wittExpOddCube]
  | succ M ih =>
    unfold wittExpOddCube at ih ⊢
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ]
    set S := ∑ n ∈ Finset.range M, ξ.coeff n
    set x := ξ.coeff M
    have hS : S ∈ I := Ideal.sum_mem I (fun n _ => hξ n)
    have hx : x ∈ I := hξ M
    have hS2x : S ^ 2 * x = 0 := by rw [pow_two]; exact cube_mul_zero hI hS hS hx
    have hSx2 : S * x ^ 2 = 0 := by rw [pow_two, ← mul_assoc]; exact cube_mul_zero hI hS hx hx
    have hS2x2 : S ^ 2 * x ^ 2 = 0 := by rw [pow_two x, ← mul_assoc, hS2x, zero_mul]
    linear_combination u2.inv * hS2x + u2.inv * hSx2 + u2.inv * u2.inv * hS2x2 - S * x * h2inv

/-! ### Main Theorem Proof -/

theorem OMA.solution : type_of% @OMA.S_mo_337016.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Pillar 1: Exact display sequence & formal group law reconstruction over any nilpotent ℚ-algebra
    intro p hp R _ _ I N hN hI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1a. Ghost-component formula & landing in Ĝ_m(I)
      intro M ξ hξ
      have hEq := wittExpQ_eq_truncExp_ghostSum hN hI hξ
      refine ⟨hEq, ?_⟩
      unfold IsFormalGm
      rw [hEq]
      apply truncExp_sub_one_mem hN
      apply Ideal.sum_mem
      intro m _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal m hξ.1)
    · -- 1b. Support-independence of wittExpQ
      intro M1 M2 ξ h1 h2
      wlog hle : M1 ≤ M2 generalizing M1 M2
      · exact (this M2 M1 h2 h1 (by omega)).symm
      unfold wittExpQ
      apply Finset.prod_subset (Finset.range_mono hle)
      intro n _ hn
      rw [Finset.mem_range, not_lt] at hn
      rw [h1.2 n hn, artinHasseExp_zero hp.out hN]
    · -- 1c. Homomorphism on Ŵ_p(I)
      intro M ξ η hξ hη
      have haddI : ∀ n, (ξ + η).coeff n ∈ I := coeff_mem_ideal_of_add hξ.1 hη.1
      have hadd_supp : HasNilpSupport p I (M + 2 * N) (ξ + η) := by
        refine ⟨haddI, fun m hm => coeff_eq_zero_of_ghost_zero hN hI haddI (K := M + N) ?_ m (by omega)⟩
        intro k hk
        rw [map_add, ghostComponent_eq_zero_of_support hI hξ hk,
          ghostComponent_eq_zero_of_support hI hη hk, add_zero]
      refine ⟨hadd_supp, ?_⟩
      rw [wittExpQ_eq_truncExp_ghostSum hN hI hadd_supp,
        wittExpQ_eq_truncExp_ghostSum hN hI hξ,
        wittExpQ_eq_truncExp_ghostSum hN hI hη]
      have hsum : wittGhostSum p N (M + 2 * N) (ξ + η) =
          wittGhostSum p N M ξ + wittGhostSum p N M η := by
        unfold wittGhostSum
        simp_rw [map_add, smul_add, Finset.sum_add_distrib]
        have htrunc : ∀ z : WittVector p R, HasNilpSupport p I M z →
            ∑ m ∈ Finset.range (M + 2 * N + N),
              ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m z =
            ∑ m ∈ Finset.range (M + N),
              ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m z := by
          intro z hz
          symm
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro m _ hm
          rw [Finset.mem_range, not_lt] at hm
          rw [ghostComponent_eq_zero_of_support hI hz hm, smul_zero]
        rw [htrunc ξ hξ, htrunc η hη]
      rw [hsum]
      apply truncExp_add hI
      · exact Ideal.sum_mem I (fun m _ => by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal m hξ.1))
      · exact Ideal.sum_mem I (fun m _ => by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal m hη.1))
    · -- 1d. Injectivity of (id - V)
      intro ξ _ h0
      exact sub_verschiebung_injective h0
    · -- 1e. Exactness at Ŵ_p(I): ker(Φ) = Im(id - V)
      intro M ξ hξ
      have hpinv : Invertible (p : R) :=
        ⟨algebraMap ℚ R ((1 : ℚ) / (p : ℚ)), by
          have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          have hc : (p : R) = algebraMap ℚ R (p : ℚ) := by simp
          rw [hc, ← map_mul, one_div, inv_mul_cancel₀ hne, map_one], by
          have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          have hc : (p : R) = algebraMap ℚ R (p : ℚ) := by simp
          rw [hc, ← map_mul, one_div, mul_inv_cancel₀ hne, map_one]⟩
      constructor
      · intro hexp
        rw [wittExpQ_eq_truncExp_ghostSum hN hI hξ] at hexp
        have hgI : wittGhostSum p N M ξ ∈ I :=
          Ideal.sum_mem I (fun m _ => by
            rw [Algebra.smul_def]; exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal m hξ.1))
        have hg0 : wittGhostSum p N M ξ = 0 :=
          truncExp_injective_on_ideal hN hI hgI I.zero_mem (hexp.trans (truncExp_zero hN).symm)
        -- Construct η via ghostEquiv.symm
        let wη : ℕ → R := fun m =>
          - ((p : R) ^ m * ∑ j ∈ Finset.Ico (m + 1) (M + N),
              ((1 : ℚ) / ((p : ℚ) ^ j)) • WittVector.ghostComponent j ξ)
        let η : WittVector p R := (WittVector.ghostEquiv p R).symm wη
        have hwη : ∀ m, WittVector.ghostComponent m η = wη m := by
          intro m
          have h1 := (WittVector.ghostEquiv p R).apply_symm_apply wη
          exact congrFun h1 m
        have hη_mem : ∀ m, WittVector.ghostComponent m η ∈ I := by
          intro m
          rw [hwη m]
          apply I.neg_mem
          apply Ideal.mul_mem_left
          apply Ideal.sum_mem
          intro j _
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left I _ (ghostComponent_mem_ideal j hξ.1)
        have hηI : ∀ n, η.coeff n ∈ I := coeff_mem_ideal_of_ghost_mem hη_mem
        have hη_supp : ∀ m ≥ M + N + N, η.coeff m = 0 := by
          apply coeff_eq_zero_of_ghost_zero hN hI hηI
          intro m hm
          rw [hwη m]
          dsimp only [wη]
          rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, neg_zero]
        refine ⟨η, ⟨hηI, M + N + N, hη_supp⟩, ?_⟩
        apply (WittVector.ghostEquiv p R).injective
        ext m
        change WittVector.ghostComponent m ξ = WittVector.ghostComponent m (η - WittVector.verschiebung η)
        rw [map_sub, hwη m]
        cases m with
        | zero =>
          rw [WittVector.ghostComponent_zero_verschiebung, sub_zero]
          dsimp only [wη]
          rw [pow_zero, one_mul]
          have hsplit : ∑ j ∈ Finset.range (M + N),
              ((1 : ℚ) / ((p : ℚ) ^ j)) • WittVector.ghostComponent j ξ =
              WittVector.ghostComponent 0 ξ +
              ∑ j ∈ Finset.Ico 1 (M + N),
                ((1 : ℚ) / ((p : ℚ) ^ j)) • WittVector.ghostComponent j ξ := by
            have h0lt : 0 < M + N := by omega
            rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0lt]
            simp only [pow_zero, div_one, one_smul]
          unfold wittGhostSum at hg0
          rw [hsplit] at hg0
          simp only [Nat.zero_add]
          linear_combination hg0
        | succ m' =>
          rw [WittVector.ghostComponent_verschiebung, hwη m']
          dsimp only [wη]
          by_cases hm' : m' + 1 < M + N
          · have hsplit : ∑ j ∈ Finset.Ico (m' + 1) (M + N),
                ((1 : ℚ) / ((p : ℚ) ^ j)) • WittVector.ghostComponent j ξ =
                ((1 : ℚ) / ((p : ℚ) ^ (m' + 1))) • WittVector.ghostComponent (m' + 1) ξ +
                ∑ j ∈ Finset.Ico (m' + 2) (M + N),
                  ((1 : ℚ) / ((p : ℚ) ^ j)) • WittVector.ghostComponent j ξ := by
              rw [Finset.sum_eq_sum_Ico_succ_bot hm']
            rw [hsplit, mul_add]
            have hcancel : (p : R) * ((p : R) ^ m' *
                (((1 : ℚ) / ((p : ℚ) ^ (m' + 1))) • WittVector.ghostComponent (m' + 1) ξ)) =
                WittVector.ghostComponent (m' + 1) ξ := by
              rw [← mul_assoc, ← pow_succ', Algebra.smul_def, ← mul_assoc]
              have hcast : (p : R) ^ (m' + 1) = algebraMap ℚ R ((p : ℚ) ^ (m' + 1)) := by simp
              rw [hcast, ← map_mul]
              have hne : (p : ℚ) ^ (m' + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
              rw [one_div, mul_inv_cancel₀ hne, map_one, one_mul]
            rw [pow_succ']
            linear_combination -hcancel
          · have hgm : WittVector.ghostComponent (m' + 1) ξ = 0 :=
              ghostComponent_eq_zero_of_support hI hξ (by omega)
            simp [hgm, Finset.Ico_eq_empty (by omega : ¬ m' + 1 < M + N),
              Finset.Ico_eq_empty (by omega : ¬ m' + 2 < M + N)]
      · rintro ⟨η, ⟨hηI, Mη, hηM⟩, rfl⟩
        have hV_supp : HasNilpSupport p I (Mη + 1) (WittVector.verschiebung η) := by
          refine ⟨?_, ?_⟩
          · intro n
            cases n with
            | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
            | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
          · intro n hn
            cases n with
            | zero => omega
            | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηM n (by omega)
        rw [wittExpQ_eq_truncExp_ghostSum hN hI hξ]
        have hK : max M (Mη + 1) + N ≥ M + N := by omega
        have hsum_eq : wittGhostSum p N M (η - WittVector.verschiebung η) = 0 := by
          let K := max M (Mη + 1)
          have h1 : wittGhostSum p N M (η - WittVector.verschiebung η) =
              ∑ m ∈ Finset.range (K + N),
                ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m (η - WittVector.verschiebung η) := by
            unfold wittGhostSum
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro m _ hm
            rw [Finset.mem_range, not_lt] at hm
            rw [ghostComponent_eq_zero_of_support hI hξ hm, smul_zero]
          rw [h1]
          simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib]
          have hVsum : ∑ m ∈ Finset.range (K + N),
              ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m (WittVector.verschiebung η) =
              ∑ m ∈ Finset.range (K + N),
                ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m η := by
            have hKN : 1 ≤ K + N := by omega
            cases hKN' : K + N with
            | zero => omega
            | succ L =>
              rw [Finset.sum_range_succ', WittVector.ghostComponent_zero_verschiebung, smul_zero, add_zero]
              have hshift : ∀ m : ℕ,
                  ((1 : ℚ) / ((p : ℚ) ^ (m + 1))) • WittVector.ghostComponent (m + 1) (WittVector.verschiebung η) =
                  ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m η := by
                intro m
                rw [WittVector.ghostComponent_verschiebung, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
                congr 1
                have hc : (p : R) = algebraMap ℚ R (p : ℚ) := by simp
                rw [hc, ← map_mul]
                congr 1
                have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
                rw [pow_succ]
                field_simp
              simp_rw [hshift]
              rw [Finset.sum_range_succ]
              have hlast : WittVector.ghostComponent L η = 0 := by
                apply ghostComponent_eq_zero_of_support hI ⟨hηI, hηM⟩
                omega
              rw [hlast, smul_zero, add_zero]
          rw [hVsum, sub_self]
        rw [hsum_eq, truncExp_zero hN]
    · -- 1f. Surjectivity & formal group law reconstruction
      exact artinHasse_section hN hI
  · -- Pillar 2a: Integral cube-zero display sequence for p = 2
    intro R _ I hI
    have hadd := fun ξ η hξ hη => wittAdd_two_cube_coeff hI ξ η hξ hη
    refine ⟨hadd, ?_, ?_, ?_⟩
    · -- Homomorphism on Ŵ_2(I)
      intro M ξ η hξ hη
      exact wittExp2Cube_add hI M ξ η hξ hη
    · -- Exactness at Ŵ_2(I)
      intro M ξ hξ
      refine ⟨?_, ?_⟩
      · unfold IsFormalGm
        rw [wittExp2Cube_eq_sum hI M ξ hξ.1]
        have h1 : 1 + (∑ n ∈ Finset.range M, ξ.coeff n) + (∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2) +
            (∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) - 1 =
            (∑ n ∈ Finset.range M, ξ.coeff n) + (∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2) +
            (∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) := by ring
        rw [h1]
        refine I.add_mem (I.add_mem (Ideal.sum_mem I (fun n _ => hξ.1 n)) ?_) ?_
        · exact Ideal.sum_mem I (fun n _ => by rw [pow_two]; exact Ideal.mul_mem_left I _ (hξ.1 n))
        · exact Ideal.sum_mem I (fun n _ => Ideal.mul_mem_right _ I (hξ.1 n))
      · constructor
        · intro hexp
          -- Define η recursively: η 0 = ξ 0, η 1 = ξ 1 + η 0, η (n+2) = ξ (n+2) + η (n+1) - ξ (n+1) * η n
          let recSeq : ℕ → R := fun n =>
            match n with
            | 0 => ξ.coeff 0
            | 1 => ξ.coeff 1 + ξ.coeff 0
            | k + 2 =>
              -- Use explicit closed form: ∑_{i ≤ k+2} ξ_i - ∑_{0 ≤ j < i ≤ k+1} ξ_j ξ_i
              (∑ i ∈ Finset.range (k + 3), ξ.coeff i) -
              (∑ i ∈ Finset.range (k + 2), ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j)
          have hrec_eq : ∀ n, recSeq n =
              (∑ i ∈ Finset.range (n + 1), ξ.coeff i) -
              (∑ i ∈ Finset.range n, ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j) := by
            intro n
            match n with
            | 0 => simp [recSeq]
            | 1 => simp [recSeq, Finset.sum_range_succ]; ring
            | k + 2 => rfl
          have hrec_mem : ∀ n, recSeq n ∈ I := by
            intro n
            rw [hrec_eq n]
            exact I.sub_mem (Ideal.sum_mem I (fun i _ => hξ.1 i))
              (Ideal.sum_mem I (fun i _ => Ideal.mul_mem_right _ I (hξ.1 i)))
          let η : WittVector 2 R := WittVector.mk 2 recSeq
          have hηI : ∀ n, η.coeff n ∈ I := fun n => by
            dsimp only [η]; rw [WittVector.coeff_mk]; exact hrec_mem n
          have hηV : ξ + WittVector.verschiebung η = η := by
            have hVI : ∀ n, (WittVector.verschiebung η).coeff n ∈ I := fun n => by
              cases n with
              | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
              | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
            ext n
            cases n with
            | zero =>
              rw [(hadd ξ (WittVector.verschiebung η) hξ.1 hVI).1,
                WittVector.verschiebung_coeff_zero, add_zero]
              dsimp only [η]; rw [WittVector.coeff_mk]
            | succ n =>
              rw [(hadd ξ (WittVector.verschiebung η) hξ.1 hVI).2 n,
                WittVector.verschiebung_coeff_succ]
              dsimp only [η]
              rw [WittVector.coeff_mk]
              cases n with
              | zero =>
                rw [WittVector.verschiebung_coeff_zero, mul_zero, sub_zero]
              | succ k =>
                rw [WittVector.verschiebung_coeff_succ]
                rw [WittVector.coeff_mk, hrec_eq (k + 2), hrec_eq (k + 1), hrec_eq k]
                rw [Finset.sum_range_succ (fun i => ξ.coeff i) (k + 2),
                  Finset.sum_range_succ (fun i => ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j) (k + 1)]
                have hzero : ξ.coeff (k + 1) *
                    (∑ i ∈ Finset.range k, ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j) = 0 := by
                  have hQ : (∑ i ∈ Finset.range k, ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j) ∈ I ^ 2 :=
                    Ideal.sum_mem (I ^ 2) (fun i _ => by
                      rw [pow_two]; exact Ideal.mul_mem_mul (hξ.1 i) (Ideal.sum_mem I (fun j _ => hξ.1 j)))
                  have hm : ξ.coeff (k + 1) *
                      (∑ i ∈ Finset.range k, ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j) ∈ I ^ 3 := by
                    rw [pow_succ']; exact Ideal.mul_mem_mul (hξ.1 (k + 1)) hQ
                  rw [hI] at hm; exact Ideal.mem_bot.mp hm
                linear_combination hzero
          -- Show recSeq n = 0 for all n ≥ M using hexp
          have hηM_zero : recSeq M = 0 := by
            rw [hrec_eq M]
            rw [Finset.sum_range_succ, hξ.2 M (le_refl M), add_zero]
            rw [wittExp2Cube_eq_sum hI M ξ hξ.1] at hexp
            set S := ∑ n ∈ Finset.range M, ξ.coeff n
            set Q := ∑ n ∈ Finset.range M, (ξ.coeff n) ^ 2
            set C := ∑ n ∈ Finset.range M, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k
            have hSsq_gen : ∀ K : ℕ,
                (∑ n ∈ Finset.range K, ξ.coeff n) ^ 2 =
                (∑ n ∈ Finset.range K, (ξ.coeff n) ^ 2) +
                2 * (∑ n ∈ Finset.range K, ξ.coeff n * ∑ k ∈ Finset.range n, ξ.coeff k) := by
              intro K
              induction K with
              | zero => simp
              | succ K ih =>
                rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
                linear_combination ih
            have hSsq : S ^ 2 = Q + 2 * C := hSsq_gen M
            have hS : S ∈ I := Ideal.sum_mem I (fun n _ => hξ.1 n)
            have hQC : Q + C ∈ I ^ 2 := (I ^ 2).add_mem
              (Ideal.sum_mem (I ^ 2) (fun n _ => Ideal.pow_mem_pow (hξ.1 n) 2))
              (Ideal.sum_mem (I ^ 2) (fun n _ => by
                rw [pow_two]; exact Ideal.mul_mem_mul (hξ.1 n) (Ideal.sum_mem I (fun k _ => hξ.1 k))))
            have hSC : S + (Q + C) = 0 := by linear_combination hexp
            have hS_in_I2 : S ∈ I ^ 2 := by
              have : S = -(Q + C) := by linear_combination hSC
              rw [this]; exact (I ^ 2).neg_mem hQC
            have hSsq0 : S ^ 2 = 0 := by
              rw [pow_two]
              have hm : S * S ∈ I ^ 3 := by rw [pow_succ]; exact Ideal.mul_mem_mul hS_in_I2 hS
              rw [hI] at hm; exact Ideal.mem_bot.mp hm
            linear_combination hSC + hSsq - hSsq0
          have hη_supp : ∀ n ≥ M, η.coeff n = 0 := by
            intro n hn
            dsimp only [η]; rw [WittVector.coeff_mk]
            induction n, hn using Nat.le_induction with
            | base => exact hηM_zero
            | succ k hk ih =>
              rw [hrec_eq (k + 1), Finset.sum_range_succ (fun i => ξ.coeff i) (k + 1),
                hξ.2 (k + 1) (by omega), add_zero]
              rw [Finset.sum_range_succ (fun i => ξ.coeff i * ∑ j ∈ Finset.range i, ξ.coeff j) k,
                hξ.2 k hk, zero_mul, add_zero]
              rw [← hrec_eq k, ih]
          exact ⟨η, ⟨hηI, M, hη_supp⟩, eq_sub_of_add_eq hηV⟩
        · rintro ⟨η, ⟨hηI, Mη, hηM⟩, rfl⟩
          have hV_supp : HasNilpSupport 2 I (Mη + 1) (WittVector.verschiebung η) := by
            refine ⟨?_, ?_⟩
            · intro n
              cases n with
              | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
              | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
            · intro n hn
              cases n with
              | zero => omega
              | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηM n (by omega)
          let K := max M (Mη + 1)
          have hξK : HasNilpSupport 2 I K (η - WittVector.verschiebung η) :=
            ⟨hξ.1, fun n hn => hξ.2 n (by omega)⟩
          have hVK : HasNilpSupport 2 I K (WittVector.verschiebung η) :=
            ⟨hV_supp.1, fun n hn => hV_supp.2 n (by omega)⟩
          have hηK : HasNilpSupport 2 I K η := ⟨hηI, fun n hn => hηM n (by omega)⟩
          have hprod_eq : ∀ (z : WittVector 2 R) (M1 M2 : ℕ),
              HasNilpSupport 2 I M1 z → M1 ≤ M2 → wittExp2Cube M1 z = wittExp2Cube M2 z := by
            intro z M1 M2 hz hle
            unfold wittExp2Cube
            apply Finset.prod_subset (Finset.range_mono hle)
            intro n _ hn
            rw [Finset.mem_range, not_lt] at hn
            rw [hz.2 n hn]
            ring
          have hV_inv : wittExp2Cube (Mη + 1) (WittVector.verschiebung η) = wittExp2Cube Mη η := by
            unfold wittExp2Cube
            rw [Finset.prod_range_succ', WittVector.verschiebung_coeff_zero]
            simp [WittVector.verschiebung_coeff_succ]
          have hmul_eq := (wittExp2Cube_add hI K (η - WittVector.verschiebung η)
            (WittVector.verschiebung η) hξK hVK).2
          rw [sub_add_cancel] at hmul_eq
          have hLHS : wittExp2Cube (K + 1) η = wittExp2Cube Mη η :=
            (hprod_eq η Mη (K + 1) ⟨hηI, hηM⟩ (by omega)).symm
          have hV_K : wittExp2Cube K (WittVector.verschiebung η) = wittExp2Cube Mη η :=
            (hprod_eq (WittVector.verschiebung η) (Mη + 1) K hV_supp (by omega)).symm.trans hV_inv
          have hξ_K : wittExp2Cube K (η - WittVector.verschiebung η) =
              wittExp2Cube M (η - WittVector.verschiebung η) :=
            (hprod_eq (η - WittVector.verschiebung η) M K hξ (by omega)).symm
          rw [hLHS, hV_K, hξ_K] at hmul_eq
          -- wittExp2Cube Mη η = 1 + z with z ∈ I is invertible via 1 - z + z^2!
          set u := wittExp2Cube Mη η
          have huI : u - 1 ∈ I := by
            dsimp only [u]
            rw [wittExp2Cube_eq_sum hI Mη η hηI]
            have h1 : 1 + (∑ n ∈ Finset.range Mη, η.coeff n) +
                (∑ n ∈ Finset.range Mη, (η.coeff n) ^ 2) +
                (∑ n ∈ Finset.range Mη, η.coeff n * ∑ k ∈ Finset.range n, η.coeff k) - 1 =
                (∑ n ∈ Finset.range Mη, η.coeff n) + (∑ n ∈ Finset.range Mη, (η.coeff n) ^ 2) +
                (∑ n ∈ Finset.range Mη, η.coeff n * ∑ k ∈ Finset.range n, η.coeff k) := by ring
            rw [h1]
            refine I.add_mem (I.add_mem (Ideal.sum_mem I (fun n _ => hηI n)) ?_) ?_
            · exact Ideal.sum_mem I (fun n _ => by rw [pow_two]; exact Ideal.mul_mem_left I _ (hηI n))
            · exact Ideal.sum_mem I (fun n _ => Ideal.mul_mem_right _ I (hηI n))
          have hinv : u * (1 - (u - 1) + (u - 1) ^ 2) = 1 := by
            have hz3 : (u - 1) * (u - 1) * (u - 1) = 0 := cube_mul_zero hI huI huI huI
            linear_combination hz3
          calc wittExp2Cube M (η - WittVector.verschiebung η)
              = wittExp2Cube M (η - WittVector.verschiebung η) * (u * (1 - (u - 1) + (u - 1) ^ 2)) := by
                rw [hinv, mul_one]
            _ = (wittExp2Cube M (η - WittVector.verschiebung η) * u) * (1 - (u - 1) + (u - 1) ^ 2) := by
                rw [mul_assoc]
            _ = u * (1 - (u - 1) + (u - 1) ^ 2) := by rw [← hmul_eq]
            _ = 1 := hinv
    · -- Section & formal group law reconstruction for p = 2
      intro a ha b hb
      have hs : ∀ x ∈ I, wittExp2Cube 1 (singleWitt 2 (x - x ^ 2)) = 1 + x := by
        intro x hx
        unfold wittExp2Cube singleWitt
        rw [Finset.prod_range_one, WittVector.coeff_mk, if_pos rfl]
        have hx3 : x * x * x = 0 := cube_mul_zero hI hx hx hx
        have hx4 : x ^ 4 = 0 := by
          have : x ^ 4 = x * x * x * x := by ring
          rw [this, hx3, zero_mul]
        linear_combination -2 * hx3 + hx4
      refine ⟨hs a ha, ?_⟩
      have h1 : ∀ n, (singleWitt 2 (a - a ^ 2)).coeff n ∈ I := fun n => by
        dsimp only [singleWitt]; rw [WittVector.coeff_mk]
        split_ifs
        · exact I.sub_mem ha (by rw [pow_two]; exact Ideal.mul_mem_left I _ ha)
        · exact I.zero_mem
      have h2 : ∀ n, (singleWitt 2 (b - b ^ 2)).coeff n ∈ I := fun n => by
        dsimp only [singleWitt]; rw [WittVector.coeff_mk]
        split_ifs
        · exact I.sub_mem hb (by rw [pow_two]; exact Ideal.mul_mem_left I _ hb)
        · exact I.zero_mem
      unfold wittExp2Cube
      rw [Finset.prod_range_succ, Finset.prod_range_one,
        (hadd _ _ h1 h2).1, (hadd _ _ h1 h2).2 0]
      simp only [singleWitt, WittVector.coeff_mk, ↓reduceIte, Nat.add_one_ne_zero, add_zero, zero_sub]
      have ha3 : a * a * a = 0 := cube_mul_zero hI ha ha ha
      have hb3 : b * b * b = 0 := cube_mul_zero hI hb hb hb
      have ha2b : a * a * b = 0 := cube_mul_zero hI ha ha hb
      have hab2 : a * b * b = 0 := cube_mul_zero hI ha hb hb
      -- Every monomial of degree ≥ 3 in a, b vanishes!
      have hdeg3 : ∀ r s : ℕ, 3 ≤ r + s → a ^ r * b ^ s = 0 := by
        intro r s hrs
        have hm : a ^ r * b ^ s ∈ I ^ (r + s) := by
          rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha r) (Ideal.pow_mem_pow hb s)
        have hle : I ^ (r + s) ≤ I ^ 3 := Ideal.pow_le_pow_right hrs
        rw [hI] at hle; exact Ideal.mem_bot.mp (hle hm)
      have h1' : (1 + (a - a ^ 2 + (b - b ^ 2)) + (a - a ^ 2 + (b - b ^ 2)) ^ 2) =
          1 + a + b + 2 * (a * b) := by
        linear_combination -2 * hdeg3 3 0 (by omega) + hdeg3 4 0 (by omega)
          - 2 * hdeg3 2 1 (by omega) - 2 * hdeg3 1 2 (by omega)
          + 2 * hdeg3 2 2 (by omega) - 2 * hdeg3 0 3 (by omega) + hdeg3 0 4 (by omega)
      have h2' : (1 + -((a - a ^ 2) * (b - b ^ 2)) + (-((a - a ^ 2) * (b - b ^ 2))) ^ 2) =
          1 - a * b := by
        linear_combination hdeg3 2 1 (by omega) + hdeg3 1 2 (by omega) - hdeg3 2 2 (by omega)
          + hdeg3 2 2 (by omega) - 2 * hdeg3 3 2 (by omega) + hdeg3 4 2 (by omega)
          - 2 * hdeg3 2 3 (by omega) + 4 * hdeg3 3 3 (by omega) - 2 * hdeg3 4 3 (by omega)
          + hdeg3 2 4 (by omega) - 2 * hdeg3 3 4 (by omega) + hdeg3 4 4 (by omega)
      rw [h1', h2']
      linear_combination -hdeg3 2 1 (by omega) - hdeg3 1 2 (by omega) - 2 * hdeg3 2 2 (by omega)
  · -- Pillar 2b: Integral cube-zero display sequence for odd primes p ≥ 3
    intro p hp hp2 R _ u2 hu2 I hI
    have hadd := fun ξ η hξ hη => wittAdd_odd_cube_coeff hp2 hI ξ η hξ hη
    have h2inv : (2 : R) * u2.inv = 1 := by rw [← hu2]; exact u2.val_inv
    refine ⟨hadd, ?_, ?_, ?_⟩
    · -- Homomorphism on Ŵ_p(I)
      intro M ξ η hξ hη
      have haddI : ∀ n, (ξ + η).coeff n ∈ I := coeff_mem_ideal_of_add hξ.1 hη.1
      have hadd_supp : HasNilpSupport p I M (ξ + η) := by
        refine ⟨haddI, fun n hn => ?_⟩
        rw [hadd ξ η hξ.1 hη.1 n, hξ.2 n hn, hη.2 n hn, add_zero]
      refine ⟨hadd_supp, ?_⟩
      rw [wittExpOddCube_eq_sum hI u2 hu2 M (ξ + η) haddI,
        wittExpOddCube_eq_sum hI u2 hu2 M ξ hξ.1,
        wittExpOddCube_eq_sum hI u2 hu2 M η hη.1]
      have hsum : ∑ n ∈ Finset.range M, (ξ + η).coeff n =
          (∑ n ∈ Finset.range M, ξ.coeff n) + (∑ n ∈ Finset.range M, η.coeff n) := by
        simp_rw [hadd ξ η hξ.1 hη.1, Finset.sum_add_distrib]
      rw [hsum]
      set S1 := ∑ n ∈ Finset.range M, ξ.coeff n
      set S2 := ∑ n ∈ Finset.range M, η.coeff n
      have hS1 : S1 ∈ I := Ideal.sum_mem I (fun n _ => hξ.1 n)
      have hS2 : S2 ∈ I := Ideal.sum_mem I (fun n _ => hη.1 n)
      have hz1 : S1 ^ 2 * S2 = 0 := by rw [pow_two]; exact cube_mul_zero hI hS1 hS1 hS2
      have hz2 : S1 * S2 ^ 2 = 0 := by rw [pow_two, ← mul_assoc]; exact cube_mul_zero hI hS1 hS2 hS2
      have hz3 : S1 ^ 2 * S2 ^ 2 = 0 := by rw [pow_two S2, ← mul_assoc, hz1, zero_mul]
      linear_combination S1 * S2 * h2inv - u2.inv * hz1 - u2.inv * hz2 - u2.inv * u2.inv * hz3
    · -- Exactness at Ŵ_p(I)
      intro M ξ hξ
      refine ⟨?_, ?_⟩
      · unfold IsFormalGm
        rw [wittExpOddCube_eq_sum hI u2 hu2 M ξ hξ.1]
        have hS : ∑ n ∈ Finset.range M, ξ.coeff n ∈ I := Ideal.sum_mem I (fun n _ => hξ.1 n)
        have h1 : 1 + (∑ n ∈ Finset.range M, ξ.coeff n) +
            u2.inv * (∑ n ∈ Finset.range M, ξ.coeff n) ^ 2 - 1 =
            (∑ n ∈ Finset.range M, ξ.coeff n) +
            u2.inv * (∑ n ∈ Finset.range M, ξ.coeff n) ^ 2 := by ring
        rw [h1]
        exact I.add_mem hS (Ideal.mul_mem_left I _ (by rw [pow_two]; exact Ideal.mul_mem_left I _ hS))
      · constructor
        · intro hexp
          rw [wittExpOddCube_eq_sum hI u2 hu2 M ξ hξ.1] at hexp
          set S := ∑ n ∈ Finset.range M, ξ.coeff n
          have hS : S ∈ I := Ideal.sum_mem I (fun n _ => hξ.1 n)
          have hS0 : S = 0 := by
            have h1 : S + u2.inv * S ^ 2 = 0 := by linear_combination hexp
            have hS_I2 : S ∈ I ^ 2 := by
              have : S = -(u2.inv * S ^ 2) := by linear_combination h1
              rw [this]; exact (I ^ 2).neg_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hS 2))
            have hSsq0 : S ^ 2 = 0 := by
              rw [pow_two]
              have hm : S * S ∈ I ^ 3 := by rw [pow_succ]; exact Ideal.mul_mem_mul hS_I2 hS
              rw [hI] at hm; exact Ideal.mem_bot.mp hm
            linear_combination h1 - u2.inv * hSsq0
          let η : WittVector p R := WittVector.mk p (fun n => ∑ i ∈ Finset.range (n + 1), ξ.coeff i)
          have hηI : ∀ n, η.coeff n ∈ I := fun n => by
            dsimp only [η]; rw [WittVector.coeff_mk]
            exact Ideal.sum_mem I (fun i _ => hξ.1 i)
          have hηM : ∀ n ≥ M, η.coeff n = 0 := fun n hn => by
            dsimp only [η]; rw [WittVector.coeff_mk]
            have hsub : ∑ i ∈ Finset.range (n + 1), ξ.coeff i = ∑ i ∈ Finset.range M, ξ.coeff i := by
              symm
              apply Finset.sum_subset (Finset.range_mono (by omega))
              intro i _ hi
              rw [Finset.mem_range, not_lt] at hi
              exact hξ.2 i hi
            rw [hsub]
            exact hS0
          have hVI : ∀ n, (WittVector.verschiebung η).coeff n ∈ I := fun n => by
            cases n with
            | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
            | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
          have hηV : ξ + WittVector.verschiebung η = η := by
            ext n
            rw [hadd ξ (WittVector.verschiebung η) hξ.1 hVI n]
            cases n with
            | zero =>
              rw [WittVector.verschiebung_coeff_zero, add_zero]
              dsimp only [η]; rw [WittVector.coeff_mk, Finset.sum_range_one]
            | succ n =>
              rw [WittVector.verschiebung_coeff_succ]
              dsimp only [η]; rw [WittVector.coeff_mk, Finset.sum_range_succ (fun i => ξ.coeff i) (n + 1), add_comm]
          exact ⟨η, ⟨hηI, M, hηM⟩, eq_sub_of_add_eq hηV⟩
        · rintro ⟨η, ⟨hηI, Mη, hηM⟩, rfl⟩
          rw [wittExpOddCube_eq_sum hI u2 hu2 M (η - WittVector.verschiebung η) hξ.1]
          have hVI : ∀ n, (WittVector.verschiebung η).coeff n ∈ I := fun n => by
            cases n with
            | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
            | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
          have hsub_coeff : ∀ n, (η - WittVector.verschiebung η).coeff n =
              η.coeff n - (WittVector.verschiebung η).coeff n := by
            intro n
            have h1 := hadd (η - WittVector.verschiebung η) (WittVector.verschiebung η) hξ.1 hVI n
            rw [sub_add_cancel] at h1
            linear_combination -h1
          let K := max M (Mη + 1)
          have hS0 : ∑ n ∈ Finset.range M, (η - WittVector.verschiebung η).coeff n = 0 := by
            have h1 : ∑ n ∈ Finset.range M, (η - WittVector.verschiebung η).coeff n =
                ∑ n ∈ Finset.range K, (η - WittVector.verschiebung η).coeff n := by
              apply Finset.sum_subset (Finset.range_mono (le_max_left M (Mη + 1)))
              intro n _ hn
              rw [Finset.mem_range, not_lt] at hn
              exact hξ.2 n hn
            rw [h1]
            simp_rw [hsub_coeff, Finset.sum_sub_distrib]
            have hK1 : 1 ≤ K := by omega
            cases hK' : K with
            | zero => omega
            | succ L =>
              rw [Finset.sum_range_succ' (fun n => (WittVector.verschiebung η).coeff n) L,
                WittVector.verschiebung_coeff_zero, add_zero]
              simp_rw [WittVector.verschiebung_coeff_succ]
              rw [Finset.sum_range_succ (fun n => η.coeff n) L, hηM L (by omega), add_zero, sub_self]
          rw [hS0]
          ring
    · -- Section & formal group law reconstruction for odd primes p ≥ 3
      intro a ha b hb
      have hs : ∀ x ∈ I, wittExpOddCube p 1 u2 (singleWitt p (x - u2.inv * x ^ 2)) = 1 + x := by
        intro x hx
        unfold wittExpOddCube singleWitt
        rw [Finset.prod_range_one, WittVector.coeff_mk, if_pos rfl]
        have hx3 : x * x * x = 0 := cube_mul_zero hI hx hx hx
        have hx4 : x ^ 4 = 0 := by
          have : x ^ 4 = x * x * x * x := by ring
          rw [this, hx3, zero_mul]
        linear_combination -2 * u2.inv * u2.inv * hx3 + u2.inv * u2.inv * u2.inv * hx4
      refine ⟨hs a ha, ?_⟩
      have h1 : ∀ n, (singleWitt p (a - u2.inv * a ^ 2)).coeff n ∈ I := fun n => by
        dsimp only [singleWitt]; rw [WittVector.coeff_mk]
        split_ifs
        · exact I.sub_mem ha (Ideal.mul_mem_left I _ (by rw [pow_two]; exact Ideal.mul_mem_left I _ ha))
        · exact I.zero_mem
      have h2 : ∀ n, (singleWitt p (b - u2.inv * b ^ 2)).coeff n ∈ I := fun n => by
        dsimp only [singleWitt]; rw [WittVector.coeff_mk]
        split_ifs
        · exact I.sub_mem hb (Ideal.mul_mem_left I _ (by rw [pow_two]; exact Ideal.mul_mem_left I _ hb))
        · exact I.zero_mem
      unfold wittExpOddCube
      rw [Finset.prod_range_one, hadd _ _ h1 h2 0]
      simp only [singleWitt, WittVector.coeff_mk, ↓reduceIte]
      have hdeg3 : ∀ r s : ℕ, 3 ≤ r + s → a ^ r * b ^ s = 0 := by
        intro r s hrs
        have hm : a ^ r * b ^ s ∈ I ^ (r + s) := by
          rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha r) (Ideal.pow_mem_pow hb s)
        have hle : I ^ (r + s) ≤ I ^ 3 := Ideal.pow_le_pow_right hrs
        rw [hI] at hle; exact Ideal.mem_bot.mp (hle hm)
      linear_combination a * b * h2inv
        - 2 * u2.inv * u2.inv * hdeg3 3 0 (by omega)
        - 2 * u2.inv * u2.inv * hdeg3 2 1 (by omega)
        - 2 * u2.inv * u2.inv * hdeg3 1 2 (by omega)
        - 2 * u2.inv * u2.inv * hdeg3 0 3 (by omega)
        + u2.inv * u2.inv * u2.inv * hdeg3 4 0 (by omega)
        + 2 * u2.inv * u2.inv * u2.inv * hdeg3 2 2 (by omega)
        + u2.inv * u2.inv * u2.inv * hdeg3 0 4 (by omega)
  · -- Pillar 3: Concrete instantiation on N = p (ℤ / p³ℤ)
    intro p hp
    constructor
    · rw [Ideal.span_singleton_pow]
      have hp3 : ((p : ZMod (p ^ 3)) ^ 3) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hp3, Ideal.span_singleton_zero]
      rfl
    · intro hp2
      have hcop : Nat.Coprime 2 (p ^ 3) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          intro hd
          have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
          exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2p).symm)
      exact ⟨ZMod.unitOfCoprime 2 hcop, by simp [ZMod.coe_unitOfCoprime]⟩
