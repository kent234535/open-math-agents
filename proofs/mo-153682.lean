import OMAStatements.S_mo_153682

namespace OMA.P_mo_153682

open OMA.S_mo_153682

private lemma pairMinDeg_eq_max_div {d₁ d₂ : ℕ} :
    pairMinDeg d₁ d₂ = max (d₂ / Nat.gcd d₁ d₂) (d₁ / Nat.gcd d₁ d₂) := by
  unfold pairMinDeg
  set g := Nat.gcd d₁ d₂
  rcases le_total d₁ d₂ with h | h
  · rw [max_eq_right h, max_eq_left (Nat.div_le_div_right h)]
  · rw [max_eq_left h, max_eq_right (Nat.div_le_div_right h)]

private lemma natDegree_C_mul_X_pow_of_ne {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (m : ℕ) :
    (Polynomial.C c * Polynomial.X ^ m).natDegree = m := by
  rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]

private lemma natDegree_C_mul_X_pow_le {K : Type*} [Field K] (c : K) (m : ℕ) :
    (Polynomial.C c * Polynomial.X ^ m).natDegree ≤ m := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [natDegree_C_mul_X_pow_of_ne hc]

private lemma part1 {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (d : Fin n → ℕ)
    (γ : Fin n → Polynomial K)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 2 ≤ d i)
    (hon : OnDiagHypersurface a d γ) (hnc : IsNonConstCurve γ) :
    (∃ i j : Fin n, i ≠ j ∧
      1 ≤ (γ i).natDegree ∧ 1 ≤ (γ j).natDegree ∧
      d i * (γ i).natDegree = d j * (γ j).natDegree ∧
      (d j / Nat.gcd (d i) (d j)) ∣ (γ i).natDegree ∧
      (d i / Nat.gcd (d i) (d j)) ∣ (γ j).natDegree ∧
      pairMinDeg (d i) (d j) ≤ curveDeg γ) ∧
    (Function.Injective d → 2 ≤ curveDeg γ) := by
  rcases hnc with ⟨k₀, hk₀⟩
  set M : ℕ := Finset.univ.sup (fun k => d k * (γ k).natDegree)
  have hM_ge : 2 ≤ M := by
    have h1 : 2 ≤ d k₀ * (γ k₀).natDegree := by
      have h2 := hd k₀
      calc 2 = 2 * 1 := (mul_one 2).symm
        _ ≤ d k₀ * (γ k₀).natDegree := Nat.mul_le_mul h2 hk₀
    exact le_trans h1 (Finset.le_sup (f := fun k => d k * (γ k).natDegree) (Finset.mem_univ k₀))
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) hM_ge
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  rcases Finset.exists_mem_eq_sup Finset.univ huniv_ne (fun k => d k * (γ k).natDegree) with
    ⟨i, _, hi⟩
  have hi_eq : d i * (γ i).natDegree = M := hi.symm
  have hj_ex : ∃ j : Fin n, j ≠ i ∧ d j * (γ j).natDegree = M := by
    by_contra hno
    push Not at hno
    let T : Fin n → Polynomial K := fun k => Polynomial.C (a k) * (γ k) ^ (d k)
    have hT_other : ∀ k : Fin n, k ≠ i → (T k).coeff M = 0 := by
      intro k hk
      have hle : d k * (γ k).natDegree ≤ M :=
        Finset.le_sup (f := fun r => d r * (γ r).natDegree) (Finset.mem_univ k)
      have hlt : d k * (γ k).natDegree < M := lt_of_le_of_ne hle (hno k hk)
      by_cases hγk : γ k = 0
      · have hdk : d k ≠ 0 := by have := hd k; omega
        have hTk : T k = 0 := by simp [T, hγk, zero_pow hdk]
        simp [hTk]
      · have hdeg : (T k).natDegree = d k * (γ k).natDegree := by
          simp only [T]
          rw [Polynomial.natDegree_C_mul (ha k), Polynomial.natDegree_pow]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hlt)
    have hγi_pos : 0 < (γ i).natDegree := by
      have : 0 < d i * (γ i).natDegree := hi_eq.symm ▸ hM_pos
      exact Nat.pos_of_mul_pos_left this
    have hγi_ne : γ i ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hγi_pos
      exact Nat.lt_irrefl 0 hγi_pos
    have hTi_ne : T i ≠ 0 := by
      simp only [T]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (ha i)) (pow_ne_zero (d i) hγi_ne)
    have hTi_deg : (T i).natDegree = M := by
      simp only [T]
      rw [Polynomial.natDegree_C_mul (ha i), Polynomial.natDegree_pow, hi_eq]
    have hTi_coeff_ne : (T i).coeff M ≠ 0 := by
      rw [← hTi_deg, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hTi_ne
    have hsum0 : (∑ k : Fin n, T k).coeff M = 0 := by
      have : ∑ k : Fin n, T k = 0 := hon
      rw [this, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hsum0
    have hsum_eq : ∑ k : Fin n, (T k).coeff M = (T i).coeff M :=
      Finset.sum_eq_single i (fun k _ hk => hT_other k hk) (fun h => absurd (Finset.mem_univ i) h)
    rw [hsum_eq] at hsum0
    exact hTi_coeff_ne hsum0
  rcases hj_ex with ⟨j, hji, hj_eq⟩
  have hij : i ≠ j := hji.symm
  have hmi_pos : 1 ≤ (γ i).natDegree := by
    have : 0 < d i * (γ i).natDegree := hi_eq.symm ▸ hM_pos
    exact Nat.pos_of_mul_pos_left this
  have hmj_pos : 1 ≤ (γ j).natDegree := by
    have : 0 < d j * (γ j).natDegree := hj_eq.symm ▸ hM_pos
    exact Nat.pos_of_mul_pos_left this
  have hprod : d i * (γ i).natDegree = d j * (γ j).natDegree := hi_eq.trans hj_eq.symm
  set g : ℕ := Nat.gcd (d i) (d j)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (d j) (by have := hd i; omega)
  have hcop : Nat.Coprime (d i / g) (d j / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul_red : (d i / g) * (γ i).natDegree = (d j / g) * (γ j).natDegree := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * ((d i / g) * (γ i).natDegree)
        = (g * (d i / g)) * (γ i).natDegree := (mul_assoc _ _ _).symm
      _ = d i * (γ i).natDegree := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (d i) (d j))]
      _ = d j * (γ j).natDegree := hprod
      _ = (g * (d j / g)) * (γ j).natDegree := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right (d i) (d j))]
      _ = g * ((d j / g) * (γ j).natDegree) := mul_assoc _ _ _
  have hdvd_i : (d j / g) ∣ (γ i).natDegree := by
    have h1 : (d j / g) ∣ (d i / g) * (γ i).natDegree := ⟨(γ j).natDegree, hmul_red⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hdvd_j : (d i / g) ∣ (γ j).natDegree := by
    have h1 : (d i / g) ∣ (d j / g) * (γ j).natDegree := ⟨(γ i).natDegree, hmul_red.symm⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hle_i : d j / g ≤ (γ i).natDegree := Nat.le_of_dvd hmi_pos hdvd_i
  have hle_j : d i / g ≤ (γ j).natDegree := Nat.le_of_dvd hmj_pos hdvd_j
  have hpair_le : pairMinDeg (d i) (d j) ≤ curveDeg γ := by
    rw [pairMinDeg_eq_max_div]
    exact max_le
      (le_trans hle_i (Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ i)))
      (le_trans hle_j (Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ j)))
  refine ⟨⟨i, j, hij, hmi_pos, hmj_pos, hprod, hdvd_i, hdvd_j, hpair_le⟩, ?_⟩
  intro hinj
  have hne : d i ≠ d j := fun heq => hij (hinj heq)
  have hpair_ge2 : 2 ≤ pairMinDeg (d i) (d j) := by
    rw [pairMinDeg_eq_max_div]
    by_contra hlt
    have hmax : max (d j / g) (d i / g) ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge hlt)
    have h1 : d j / g ≤ 1 := le_trans (le_max_left _ _) hmax
    have h2 : d i / g ≤ 1 := le_trans (le_max_right _ _) hmax
    have hdj_le : d j ≤ g := by
      calc d j = g * (d j / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (d i) (d j))).symm
        _ ≤ g * 1 := Nat.mul_le_mul_left g h1
        _ = g := mul_one g
    have hdi_le : d i ≤ g := by
      calc d i = g * (d i / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (d i) (d j))).symm
        _ ≤ g * 1 := Nat.mul_le_mul_left g h2
        _ = g := mul_one g
    have hgle_i : g ≤ d i := Nat.gcd_le_left (d j) (by have := hd i; omega)
    have hgle_j : g ≤ d j := Nat.gcd_le_right (d i) (by have := hd j; omega)
    exact hne (le_antisymm (le_trans hdi_le hgle_j) (le_trans hdj_le hgle_i))
  exact le_trans hpair_ge2 hpair_le

private lemma part2 {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (a : Fin n → K) (d : Fin n → ℕ)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 2 ≤ d i)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ γ : Fin n → Polynomial K,
      OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
      curveDeg γ = pairMinDeg (d i) (d j) := by
  let P : Polynomial K := Polynomial.X ^ (d j) - Polynomial.C (-a i / a j)
  have hP_deg : P.degree ≠ 0 := by
    have hX : (Polynomial.X ^ (d j) : Polynomial K).natDegree = d j := Polynomial.natDegree_X_pow (d j)
    have hC : (Polynomial.C (-a i / a j) : Polynomial K).natDegree = 0 := Polynomial.natDegree_C _
    have hlt : (Polynomial.C (-a i / a j) : Polynomial K).natDegree <
        (Polynomial.X ^ (d j) : Polynomial K).natDegree := by
      rw [hX, hC]; have := hd j; omega
    have hP_nat : P.natDegree = d j := by
      simp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hX]
    intro h0
    have hnat0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hd j
    omega
  rcases IsAlgClosed.exists_root P hP_deg with ⟨r, hr⟩
  have hr_pow : r ^ (d j) = -a i / a j := by
    have hev : P.eval r = 0 := hr
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact sub_eq_zero.mp hev
  have hsum_coef : a i + a j * r ^ (d j) = 0 := by
    rw [hr_pow, mul_div_cancel₀ (-a i) (ha j)]
    ring
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hdj : d j ≠ 0 := by have := hd j; omega
    rw [hr0, zero_pow hdj] at hr_pow
    have := congr_arg (fun z => a j * z) hr_pow.symm
    simp [mul_div_cancel₀ (-a i) (ha j)] at this
    exact ha i this
  set g : ℕ := Nat.gcd (d i) (d j)
  set u : ℕ := d j / g
  set v : ℕ := d i / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (d j) (by have := hd i; omega)
  have hu_pos : 1 ≤ u := Nat.div_pos (Nat.gcd_le_right (d i) (by have := hd j; omega)) hg_pos
  have hv_pos : 1 ≤ v := Nat.div_pos (Nat.gcd_le_left (d j) (by have := hd i; omega)) hg_pos
  have huv_eq : u * d i = v * d j := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (u * d i) = (g * u) * d i := (mul_assoc _ _ _).symm
      _ = d j * d i := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right (d i) (d j))]
      _ = d i * d j := mul_comm _ _
      _ = (g * v) * d j := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (d i) (d j))]
      _ = g * (v * d j) := mul_assoc _ _ _
  let γ : Fin n → Polynomial K := fun k =>
    if k = i then Polynomial.X ^ u
    else if k = j then Polynomial.C r * Polynomial.X ^ v
    else 0
  refine ⟨γ, ?_, ?_, ?_⟩
  · unfold OnDiagHypersurface
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, j} : Finset (Fin n)) →
        Polynomial.C (a k) * (γ k) ^ (d k) = 0 := by
      intro k _ hk
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      have hdk : d k ≠ 0 := by have := hd k; omega
      simp [γ, hki, hkj, zero_pow hdk]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hij]
    have hji : j ≠ i := hij.symm
    simp only [γ, ite_true, hji, ite_false]
    rw [← pow_mul, mul_pow, ← map_pow, ← pow_mul, huv_eq]
    calc Polynomial.C (a i) * Polynomial.X ^ (v * d j) +
          Polynomial.C (a j) * (Polynomial.C (r ^ d j) * Polynomial.X ^ (v * d j))
        = (Polynomial.C (a i) + Polynomial.C (a j) * Polynomial.C (r ^ d j)) *
            Polynomial.X ^ (v * d j) := by ring
      _ = Polynomial.C (a i + a j * r ^ d j) * Polynomial.X ^ (v * d j) := by
            rw [← map_mul, ← map_add]
      _ = 0 := by rw [hsum_coef, map_zero, zero_mul]
  · refine ⟨i, ?_⟩
    simp only [γ, ite_true, Polynomial.natDegree_X_pow]
    exact hu_pos
  · rw [pairMinDeg_eq_max_div]
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      by_cases hki : k = i
      · simp only [γ, hki, ite_true, Polynomial.natDegree_X_pow]
        exact le_max_left u v
      · by_cases hkj : k = j
        · have hji : j ≠ i := hij.symm
          simp only [γ, hkj, hji, ite_false, ite_true, natDegree_C_mul_X_pow_of_ne hr_ne]
          exact le_max_right u v
        · simp [γ, hki, hkj]
    · apply max_le
      · have h1 : (γ i).natDegree = u := by simp [γ]
        exact le_trans (le_of_eq h1.symm)
          (Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ i))
      · have h2 : (γ j).natDegree = v := by
          have hji : j ≠ i := hij.symm
          simp [γ, hji, natDegree_C_mul_X_pow_of_ne hr_ne]
        exact le_trans (le_of_eq h2.symm)
          (Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ j))

private lemma part3 {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (d : Fin n → ℕ) (D : ℕ)
    (p : Fin n → K)
    (hd : ∀ i, 2 ≤ d i) (hD : 0 < D) (hdD : ∀ i, d i ∣ D)
    (hp : diagEval a d p = 0) (hpne : ∃ i, p i ≠ 0) :
    let w : Fin n → ℕ := fun i => D / d i
    let γ := monomialCurve p w
    OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
    curveDeg γ ≤ Finset.univ.sup w ∧
    (∀ i, 2 * w i ≤ D) ∧
    (∀ t : K, diagEval a d (fun i => (γ i).eval t) = 0) ∧
    (∀ i₀ : Fin n, d i₀ = D → w i₀ = 1) := by
  intro w γ
  have hw_mul : ∀ i : Fin n, w i * d i = D := fun i => Nat.div_mul_cancel (hdD i)
  have hon : OnDiagHypersurface a d γ := by
    unfold OnDiagHypersurface
    have hterm : ∀ i : Fin n,
        Polynomial.C (a i) * (γ i) ^ (d i) =
          Polynomial.C (a i * (p i) ^ (d i)) * Polynomial.X ^ D := by
      intro i
      simp only [γ, monomialCurve]
      rw [mul_pow, ← map_pow, ← pow_mul, hw_mul i, ← mul_assoc, ← map_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← map_sum]
    have hsum : ∑ i : Fin n, a i * (p i) ^ (d i) = 0 := hp
    rw [hsum, map_zero, zero_mul]
  refine ⟨hon, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hpne with ⟨i, hpi⟩
    refine ⟨i, ?_⟩
    simp only [γ, monomialCurve, natDegree_C_mul_X_pow_of_ne hpi]
    have hdi_le : d i ≤ D := Nat.le_of_dvd hD (hdD i)
    exact Nat.div_pos hdi_le (by have := hd i; omega)
  · apply Finset.sup_le
    intro i _
    exact le_trans (natDegree_C_mul_X_pow_le (p i) (w i))
      (Finset.le_sup (f := w) (Finset.mem_univ i))
  · intro i
    calc 2 * w i ≤ d i * w i := Nat.mul_le_mul_right (w i) (hd i)
      _ = w i * d i := mul_comm _ _
      _ = D := hw_mul i
  · intro t
    have hev := congr_arg (Polynomial.eval t) hon
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hev
    unfold diagEval
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] using hev
  · intro i₀ hi₀
    simp only [w, hi₀]
    exact Nat.div_self hD

private lemma part4 :
    let d632 : Fin 3 → ℕ := fun i => if i = 0 then 6 else if i = 1 then 3 else 2
    (∀ {K : Type*} [Field K] (a : Fin 3 → K) (γ : Fin 3 → Polynomial K),
      (∀ i, a i ≠ 0) → OnDiagHypersurface a d632 γ → IsNonConstCurve γ →
      2 ≤ curveDeg γ) ∧
    (∀ a₃ : ℚ,
      let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then -1 else a₃
      ∃ γ : Fin 3 → Polynomial ℚ,
        OnDiagHypersurface a d632 γ ∧ IsNonConstCurve γ ∧ curveDeg γ = 2) ∧
    (let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 1 else -2
     let p : Fin 3 → ℚ := fun _ => 1
     let w : Fin 3 → ℕ := fun i => 6 / d632 i
     let γ := monomialCurve p w
     OnDiagHypersurface a d632 γ ∧
     (∀ i : Fin 3, 1 ≤ (γ i).natDegree) ∧
     curveDeg γ = 3) := by
  intro d632
  have hd_ge2 : ∀ i : Fin 3, 2 ≤ d632 i := by
    intro i; fin_cases i <;> decide
  have hd_inj : Function.Injective d632 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d632]
  refine ⟨?_, ?_, ?_⟩
  · intro K _ a γ ha hon hnc
    exact (part1 a d632 γ ha hd_ge2 hon hnc).2 hd_inj
  · intro a₃
    let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then -1 else a₃
    let γ : Fin 3 → Polynomial ℚ := fun i =>
      if i = 0 then Polynomial.X
      else if i = 1 then Polynomial.X ^ 2
      else 0
    refine ⟨γ, ?_, ?_, ?_⟩
    · unfold OnDiagHypersurface
      rw [Fin.sum_univ_three]
      simp [γ, d632]
      ring
    · refine ⟨0, ?_⟩
      simp [γ]
    · apply le_antisymm
      · apply Finset.sup_le
        intro i _
        fin_cases i <;> simp [γ]
      · have h1 : (γ 1).natDegree = 2 := by simp [γ]
        rw [← h1]
        exact Finset.le_sup (f := fun i => (γ i).natDegree) (Finset.mem_univ (1 : Fin 3))
  · let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 1 else -2
    let p : Fin 3 → ℚ := fun _ => 1
    let w : Fin 3 → ℕ := fun i => 6 / d632 i
    let γ := monomialCurve p w
    have hdD : ∀ i : Fin 3, d632 i ∣ 6 := by
      intro i; fin_cases i <;> decide
    have hp : diagEval a d632 p = 0 := by
      unfold diagEval
      rw [Fin.sum_univ_three]
      simp [a, d632, p]
      norm_num
    have hp3 := part3 a d632 6 p hd_ge2 (by decide : 0 < 6) hdD hp ⟨0, one_ne_zero⟩
    refine ⟨hp3.1, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [monomialCurve, d632]
    · apply le_antisymm
      · apply Finset.sup_le
        intro i _
        fin_cases i <;> simp [monomialCurve, d632]
      · have h2 : (γ 2).natDegree = 3 := by simp [γ, monomialCurve, p, w, d632]
        exact le_trans (le_of_eq h2.symm)
          (Finset.le_sup (f := fun i => (γ i).natDegree) (Finset.mem_univ (2 : Fin 3)))

end OMA.P_mo_153682

theorem OMA.solution : type_of% @OMA.S_mo_153682.main :=
  ⟨fun a d γ ha hd hon hnc => OMA.P_mo_153682.part1 a d γ ha hd hon hnc,
   fun a d ha hd i j hij => OMA.P_mo_153682.part2 a d ha hd i j hij,
   fun a d D p hd hD hdD hp hpne => OMA.P_mo_153682.part3 a d D p hd hD hdD hp hpne,
   OMA.P_mo_153682.part4⟩
