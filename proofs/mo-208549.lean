import OMAStatements.S_mo_208549
import Mathlib.Analysis.Real.Sqrt

namespace OMA.P_mo_208549

section GaloisAverageAndKrasner

private lemma mem_range_algebraMap_of_forall_aut_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {x : L}
    (hx : ∀ σ : L ≃ₐ[K] L, σ x = x) : x ∈ Set.range (algebraMap K L) := by
  have hmem : x ∈ IntermediateField.fixedField (⊥ : IntermediateField K L).fixingSubgroup := by
    intro ⟨σ, _⟩
    exact hx σ
  rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)] at hmem
  exact IntermediateField.mem_bot.mp hmem

private lemma ultrametric_sum_le {L ι : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hultra : ∀ x y : L, v (x + y) ≤ max (v x) (v y)) (s : Finset ι) (f : ι → L)
    {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ i ∈ s, v (f i) ≤ ε) :
    v (∑ i ∈ s, f i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hε
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (hultra _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma part1 (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ) (p : Fin n → L) :
    ∃ q : Fin n → K,
      (∀ (v : AbsoluteValue L ℝ) (ε : ℝ),
        v (Module.finrank K L : L) = (Module.finrank K L : ℝ) →
        (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
        ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε) ∧
      (∀ (v : AbsoluteValue L ℝ),
        (∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
        v (Module.finrank K L : L) = 1 →
        (∀ (ε : ℝ), 0 ≤ ε →
          (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
          ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε) ∧
        ((∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
          ∀ (r : Fin n → K) (j : Fin n),
            v (p j - algebraMap K L (q j)) ≤ v (p j - algebraMap K L (r j)))) ∧
      (∀ (v : AbsoluteValue L ℝ) (r : Fin n → K) (ε : ℝ),
        (∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
        (∀ j : Fin n, v (p j - algebraMap K L (r j)) ≤ ε) →
        (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ 2 * ε) ∧
        ((∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
          ∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε)) := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let d : ℕ := Module.finrank K L
  have hcard : Fintype.card (L ≃ₐ[K] L) = d := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K L
  have hd_pos : 0 < d := Module.finrank_pos
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hdL_ne : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let avg : Fin n → L := fun j => (d : L)⁻¹ * ∑ σ : L ≃ₐ[K] L, σ (p j)
  have havg_fix : ∀ (j : Fin n) (τ : L ≃ₐ[K] L), τ (avg j) = avg j := by
    intro j τ
    simp only [avg, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    have hcomp : ∀ σ : L ≃ₐ[K] L, τ (σ (p j)) = (τ * σ) (p j) := fun _ => rfl
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : L ≃ₐ[K] L => σ (p j))
  have havg_mem : ∀ j : Fin n, avg j ∈ Set.range (algebraMap K L) :=
    fun j => mem_range_algebraMap_of_forall_aut_eq (havg_fix j)
  let q : Fin n → K := fun j => Classical.choose (havg_mem j)
  have hq : ∀ j : Fin n, algebraMap K L (q j) = avg j :=
    fun j => Classical.choose_spec (havg_mem j)
  have hdiff : ∀ j : Fin n,
      p j - algebraMap K L (q j) = (d : L)⁻¹ * ∑ σ : L ≃ₐ[K] L, (p j - σ (p j)) := by
    intro j
    rw [hq j]
    simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hdL_ne, one_mul]
  have hconv : ∀ (v : AbsoluteValue L ℝ) (r : Fin n → K) (ε : ℝ),
      (∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
      (∀ j : Fin n, v (p j - algebraMap K L (r j)) ≤ ε) →
      (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ 2 * ε) ∧
      ((∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
        ∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) := by
    intro v r ε hinv hr
    have hsplit : ∀ (σ : L ≃ₐ[K] L) (j : Fin n),
        σ (p j) - p j = σ (p j - algebraMap K L (r j)) + (-(p j - algebraMap K L (r j))) := by
      intro σ j
      rw [map_sub, AlgEquiv.commutes]
      ring
    constructor
    · intro σ j
      rw [hsplit σ j]
      calc
        v (σ (p j - algebraMap K L (r j)) + -(p j - algebraMap K L (r j)))
            ≤ v (σ (p j - algebraMap K L (r j))) + v (-(p j - algebraMap K L (r j))) :=
          v.add_le _ _
        _ = v (p j - algebraMap K L (r j)) + v (p j - algebraMap K L (r j)) := by
          rw [hinv, map_neg_eq_map]
        _ ≤ ε + ε := add_le_add (hr j) (hr j)
        _ = 2 * ε := by ring
    · intro hultra σ j
      rw [hsplit σ j]
      refine le_trans (hultra _ _) (max_le ?_ ?_)
      · rw [hinv]; exact hr j
      · rw [map_neg_eq_map]; exact hr j
  refine ⟨q, ?_, ?_, hconv⟩
  · intro v ε hvd hσ j
    rw [hdiff j, map_mul, map_inv₀, hvd]
    have hsum : v (∑ σ : L ≃ₐ[K] L, (p j - σ (p j))) ≤
        ∑ σ : L ≃ₐ[K] L, v (p j - σ (p j)) := v.sum_le _ _
    have hterm : ∑ σ : L ≃ₐ[K] L, v (p j - σ (p j)) ≤ (d : ℝ) * ε := by
      calc
        ∑ σ : L ≃ₐ[K] L, v (p j - σ (p j))
            ≤ ∑ _σ : L ≃ₐ[K] L, ε := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [show p j - σ (p j) = -(σ (p j) - p j) by ring, map_neg_eq_map]
          exact hσ σ j
        _ = (d : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    calc
      (d : ℝ)⁻¹ * v (∑ σ : L ≃ₐ[K] L, (p j - σ (p j)))
          ≤ (d : ℝ)⁻¹ * ((d : ℝ) * ε) := by
        exact mul_le_mul_of_nonneg_left (le_trans hsum hterm) (inv_nonneg.mpr (le_of_lt hdR_pos))
      _ = ε := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hdR_pos), one_mul]
  · intro v hultra hvd
    have hultra_bound : ∀ (ε : ℝ), 0 ≤ ε →
        (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
        ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε := by
      intro ε hε hσ j
      rw [hdiff j, map_mul, map_inv₀, hvd, inv_one, one_mul]
      refine ultrametric_sum_le v hultra Finset.univ (fun σ : L ≃ₐ[K] L => p j - σ (p j)) hε ?_
      intro σ _
      rw [show p j - σ (p j) = -(σ (p j) - p j) by ring, map_neg_eq_map]
      exact hσ σ j
    refine ⟨hultra_bound, ?_⟩
    intro hinv r j
    rw [hdiff j, map_mul, map_inv₀, hvd, inv_one, one_mul]
    have hε : 0 ≤ v (p j - algebraMap K L (r j)) := v.nonneg _
    refine ultrametric_sum_le v hultra Finset.univ (fun σ : L ≃ₐ[K] L => p j - σ (p j)) hε ?_
    intro σ _
    rw [show p j - σ (p j) = -(σ (p j) - p j) by ring, map_neg_eq_map]
    have hsplit : σ (p j) - p j =
        σ (p j - algebraMap K L (r j)) + (-(p j - algebraMap K L (r j))) := by
      rw [map_sub, AlgEquiv.commutes]
      ring
    rw [hsplit]
    refine le_trans (hultra _ _) (max_le ?_ ?_)
    · rw [hinv]
    · rw [map_neg_eq_map]

private lemma part2 (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (v : AbsoluteValue L ℝ)
    (hultra : ∀ x y : L, v (x + y) ≤ max (v x) (v y))
    (hinv : ∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x)
    (x y : L) (hkras : ∀ σ : L ≃ₐ[K] L, σ x ≠ x → v (y - x) < v (σ x - x)) :
    x ∈ IntermediateField.adjoin K ({y} : Set L) := by
  let E : IntermediateField K L := IntermediateField.adjoin K ({y} : Set L)
  change x ∈ E
  rw [← IsGalois.fixedField_fixingSubgroup E]
  intro ⟨σ, hσ⟩
  by_contra hne
  have hy_mem : y ∈ E := IntermediateField.subset_adjoin K ({y} : Set L) (Set.mem_singleton y)
  have hσy : σ y = y := hσ ⟨y, hy_mem⟩
  have hsplit : σ x - x = σ (x - y) + (y - x) := by
    rw [map_sub, hσy]
    ring
  have hle : v (σ x - x) ≤ v (y - x) := by
    rw [hsplit]
    refine le_trans (hultra _ _) (max_le ?_ le_rfl)
    rw [hinv, show x - y = -(y - x) by ring, map_neg_eq_map]
  exact not_lt_of_ge hle (hkras σ hne)

private lemma part3 (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (v : AbsoluteValue L ℝ) (x : L) :
    x ∈ Set.range (algebraMap K L) ↔
      ∀ ε : ℝ, 0 < ε → ∀ σ : L ≃ₐ[K] L, v (σ x - x) < ε := by
  constructor
  · rintro ⟨a, rfl⟩ ε hε σ
    rw [AlgEquiv.commutes, sub_self, map_zero]
    exact hε
  · intro h
    apply mem_range_algebraMap_of_forall_aut_eq
    intro σ
    by_contra hne
    have hsub : σ x - x ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < v (σ x - x) := v.pos hsub
    exact lt_irrefl _ (h (v (σ x - x)) hpos σ)

end GaloisAverageAndKrasner

section Part4ExplicitAlmostRational

private lemma prime_not_sq_rat {r : ℕ} (hr : Nat.Prime r) (t : ℚ) : t ^ 2 ≠ (r : ℚ) := by
  intro ht
  have hnum : (t.num : ℚ) ^ 2 = (r : ℚ) * (t.den : ℚ) ^ 2 := by
    have htd : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    have hrat : (t.num : ℚ) / (t.den : ℚ) = t := Rat.num_div_den t
    rw [← hrat, div_pow, div_eq_iff (pow_ne_zero 2 htd)] at ht
    exact ht
  have hZ : (t.num) ^ 2 = (r : ℤ) * (t.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hN : t.num.natAbs ^ 2 = r * t.den ^ 2 := by
    have h1 : ((t.num.natAbs ^ 2 : ℕ) : ℤ) = ((r * t.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hZ
    exact_mod_cast h1
  have hr_num : r ∣ t.num.natAbs := hr.dvd_of_dvd_pow ⟨t.den ^ 2, hN⟩
  rcases hr_num with ⟨k, hk⟩
  have hden2 : r * t.den ^ 2 = r * (r * k ^ 2) := by
    calc
      r * t.den ^ 2 = t.num.natAbs ^ 2 := hN.symm
      _ = (r * k) ^ 2 := by rw [hk]
      _ = r * (r * k ^ 2) := by ring
  have hden_sq : t.den ^ 2 = r * k ^ 2 := Nat.eq_of_mul_eq_mul_left hr.pos hden2
  have hr_den : r ∣ t.den := hr.dvd_of_dvd_pow ⟨k ^ 2, hden_sq⟩
  have hr_gcd : r ∣ Nat.gcd t.num.natAbs t.den := Nat.dvd_gcd ⟨k, hk⟩ hr_den
  rw [t.reduced] at hr_gcd
  exact hr.not_dvd_one hr_gcd

private lemma part4 (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (α : ℝ) (c : ℚ),
      α ^ 2 = (c : ℝ) ∧
      (∀ r : ℚ, (r : ℝ) ≠ α) ∧
      |(-α) - α| < ε ∧
      ∀ q ∈ S, ∃ a b : ℤ,
        b ≠ 0 ∧ (4 * c : ℚ) = (a : ℚ) / (b : ℚ) ∧
        (q : ℤ) ^ (2 * N) ∣ a ∧ ¬ ((q : ℤ) ∣ b) := by
  let B : ℕ := S.sup id + 2
  rcases Nat.exists_infinite_primes B with ⟨r₁, hr₁B, hr₁p⟩
  rcases Nat.exists_infinite_primes (r₁ + 1) with ⟨r₂, hr₂gt, hr₂p⟩
  let M : ℕ := ∏ q ∈ S, q ^ N
  have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hS q hq).pos N
  have hr₁_gt1 : (1 : ℝ) < (r₁ : ℝ) := by
    have : 1 < r₁ := hr₁p.one_lt
    exact_mod_cast this
  rcases exists_nat_gt ((2 * (M : ℝ) * (r₂ : ℝ)) / ε) with ⟨K, hKnat⟩
  have hK_lt_pow2 : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  have hr₁_ge2 : (2 : ℝ) ≤ (r₁ : ℝ) := by
    have : 2 ≤ r₁ := hr₁p.two_le
    exact_mod_cast this
  have hK : (2 * (M : ℝ) * (r₂ : ℝ)) / ε < (r₁ : ℝ) ^ K :=
    lt_of_lt_of_le (lt_trans hKnat (hK_lt_pow2 K)) (pow_le_pow_left₀ (by norm_num) hr₁_ge2 K)
  let c : ℚ := ((M : ℚ) / (r₁ : ℚ) ^ K) ^ 2 * (r₂ : ℚ)
  let α : ℝ := ((M : ℝ) / (r₁ : ℝ) ^ K) * Real.sqrt (r₂ : ℝ)
  have hr₁K_pos : (0 : ℝ) < (r₁ : ℝ) ^ K := pow_pos (lt_trans zero_lt_one hr₁_gt1) K
  have hα_nonneg : 0 ≤ α := by
    dsimp only [α]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg M) (le_of_lt hr₁K_pos)) (Real.sqrt_nonneg _)
  refine ⟨α, c, ?_, ?_, ?_, ?_⟩
  · dsimp only [α, c]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r₂)]
    push_cast
    rfl
  · intro r hr
    have hsqR : ((r ^ 2 : ℚ) : ℝ) = (c : ℝ) := by
      push_cast
      rw [hr]
      dsimp only [α, c]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r₂)]
      push_cast
      rfl
    have hsqQ : r ^ 2 = c := Rat.cast_injective hsqR
    have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
    have hr₁K_ne : ((r₁ : ℚ) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hr₁p.ne_zero)
    let t : ℚ := r * (r₁ : ℚ) ^ K / (M : ℚ)
    have ht : t ^ 2 = (r₂ : ℚ) := by
      dsimp only [t]
      rw [div_pow, mul_pow, hsqQ]
      dsimp only [c]
      field_simp [hM_ne, hr₁K_ne]
    exact prime_not_sq_rat hr₂p t ht
  · have hsqrt_le : Real.sqrt (r₂ : ℝ) ≤ (r₂ : ℝ) := by
      have hr₂_ge1 : (1 : ℝ) ≤ (r₂ : ℝ) := by
        have : 1 ≤ r₂ := hr₂p.one_le
        exact_mod_cast this
      calc
        Real.sqrt (r₂ : ℝ) ≤ Real.sqrt ((r₂ : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        _ = (r₂ : ℝ) := Real.sqrt_sq (Nat.cast_nonneg r₂)
    have habs : |(-α) - α| = 2 * α := by
      rw [show (-α) - α = -(2 * α) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [habs]
    have hle : 2 * α ≤ (2 * (M : ℝ) * (r₂ : ℝ)) / (r₁ : ℝ) ^ K := by
      dsimp only [α]
      have hfac : 2 * ((M : ℝ) / (r₁ : ℝ) ^ K * Real.sqrt (r₂ : ℝ)) =
          (2 * (M : ℝ) / (r₁ : ℝ) ^ K) * Real.sqrt (r₂ : ℝ) := by ring
      have hfac2 : (2 * (M : ℝ) * (r₂ : ℝ)) / (r₁ : ℝ) ^ K =
          (2 * (M : ℝ) / (r₁ : ℝ) ^ K) * (r₂ : ℝ) := by ring
      rw [hfac, hfac2]
      exact mul_le_mul_of_nonneg_left hsqrt_le
        (div_nonneg (by positivity) (le_of_lt hr₁K_pos))
    have hlt : (2 * (M : ℝ) * (r₂ : ℝ)) / (r₁ : ℝ) ^ K < ε := by
      rw [div_lt_iff₀ hr₁K_pos]
      have hK' : 2 * (M : ℝ) * (r₂ : ℝ) < (r₁ : ℝ) ^ K * ε := (div_lt_iff₀ hε).mp hK
      linarith
    exact lt_of_le_of_lt hle hlt
  · intro q hq
    refine ⟨4 * (M : ℤ) ^ 2 * (r₂ : ℤ), ((r₁ : ℤ) ^ K) ^ 2, ?_, ?_, ?_, ?_⟩
    · exact pow_ne_zero 2 (pow_ne_zero K (Int.natCast_ne_zero.mpr hr₁p.ne_zero))
    · dsimp only [c]
      push_cast
      ring
    · have hqN : q ^ N ∣ M := Finset.dvd_prod_of_mem (fun x => x ^ N) hq
      have hq2N : q ^ (2 * N) ∣ M ^ 2 := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hqN 2
      have hq2N_Z : (q : ℤ) ^ (2 * N) ∣ (M : ℤ) ^ 2 := by exact_mod_cast hq2N
      rcases hq2N_Z with ⟨k, hk⟩
      refine ⟨4 * k * (r₂ : ℤ), ?_⟩
      calc
        4 * (M : ℤ) ^ 2 * (r₂ : ℤ) = 4 * ((q : ℤ) ^ (2 * N) * k) * (r₂ : ℤ) := by rw [hk]
        _ = (q : ℤ) ^ (2 * N) * (4 * k * (r₂ : ℤ)) := by ring
    · intro hdvd
      have hdvdN : q ∣ (r₁ ^ K) ^ 2 := by exact_mod_cast hdvd
      have hq_r1K : q ∣ r₁ ^ K := (hS q hq).dvd_of_dvd_pow hdvdN
      have hq_r1 : q ∣ r₁ := (hS q hq).dvd_of_dvd_pow hq_r1K
      have hq_eq : q = r₁ := ((Nat.dvd_prime hr₁p).mp hq_r1).resolve_left (hS q hq).ne_one
      have hle_sup : q ≤ S.sup id := Finset.le_sup (f := id) hq
      omega

end Part4ExplicitAlmostRational

end OMA.P_mo_208549

theorem OMA.solution : type_of% @OMA.S_mo_208549.main :=
  ⟨fun K L _ _ _ _ _ _ n p => OMA.P_mo_208549.part1 K L n p,
   fun K L _ _ _ _ _ v hultra hinv x y hkras =>
     OMA.P_mo_208549.part2 K L v hultra hinv x y hkras,
   fun K L _ _ _ _ _ v x => OMA.P_mo_208549.part3 K L v x,
   fun S hS N ε hε => OMA.P_mo_208549.part4 S hS N ε hε⟩
