import OMAStatements.S_mo_510134

/-!
# Proof for MathOverflow 510134: E_n- and E_infty-Algebra Structure on O Without Bott Periodicity

We prove `OMA.S_mo_510134.main` in full:
1. Continuity, homomorphism laws, disjoint-block commutativity, and injectivity
   of `orthDirectSum` and `orthStab` on `Matrix.orthogonalGroup (Fin n) ℝ`.
2. Continuity of the 2-block rotation path `blockRot n`, its block-swapping
   conjugation at `θ = π / 2`, and the explicit continuous homotopies `H` and `K`
   in `O(n + n)` connecting stabilized group multiplication to block direct sum
   and swapping blocks without Bott periodicity.
3. Full `E_infty` injection-operad laws for `pushOrth` on `IsInfOrth`, pairwise
   commutativity on disjoint embeddings, `Σ_k`-equivariance of the `k`-ary
   operadic product for every arity `k`, and faithful group embeddings
   `embedOrth n : O(n) → O` for all `n`.
-/

namespace OMA.P_mo_510134

open OMA.S_mo_510134

/-! ### Part 1: Finite block-diagonal direct sum and stabilization -/

private lemma continuous_matrix_entry {k : ℕ} (i j : Fin k) :
    Continuous (fun A : Matrix.orthogonalGroup (Fin k) ℝ => A.1 i j) := by
  have h : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact h.comp continuous_subtype_val

private lemma continuous_orthDirectSum (m n : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      orthDirectSum p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
    Matrix.fromBlocks p.1.1 0 0 p.2.1 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  cases hi : finSumFinEquiv.symm i with
  | inl i' =>
    cases hj : finSumFinEquiv.symm j with
    | inl j' =>
      simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_matrix_entry i' j').comp continuous_fst
    | inr j' =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact continuous_const
  | inr i' =>
    cases hj : finSumFinEquiv.symm j with
    | inl j' =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact continuous_const
    | inr j' =>
      simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_matrix_entry i' j').comp continuous_snd

private lemma orthDirectSum_one (m n : ℕ) :
    orthDirectSum (1 : Matrix.orthogonalGroup (Fin m) ℝ)
      (1 : Matrix.orthogonalGroup (Fin n) ℝ) = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = 1
  rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private lemma orthDirectSum_mul {m n : ℕ}
    (A₁ A₂ : Matrix.orthogonalGroup (Fin m) ℝ)
    (B₁ B₂ : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthDirectSum (A₁ * A₂) (B₁ * B₂) =
      orthDirectSum A₁ B₁ * orthDirectSum A₂ B₂ := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A₁.1 * A₂.1) 0 0 (B₁.1 * B₂.1)) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁.1 0 0 B₁.1) *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₂.1 0 0 B₂.1)
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
  simp

private lemma orthStab_injective (m n : ℕ) : Function.Injective (orthStab m n) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hval := congrArg (fun M : Matrix.orthogonalGroup (Fin (m + n)) ℝ =>
    M.1 (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) h
  simpa [orthStab, orthDirectSum, Matrix.reindex_apply] using hval

/-! ### Part 2: Explicit 2-block rotation homotopies in O(2n) -/

private lemma continuous_blockRot (n : ℕ) : Continuous (blockRot n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun θ : ℝ =>
    Matrix.fromBlocks
      (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((-Real.sin θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  cases hi : finSumFinEquiv.symm i with
  | inl i' =>
    cases hj : finSumFinEquiv.symm j with
    | inl j' =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_cos.mul continuous_const
    | inr j' =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_sin.neg.mul continuous_const
  | inr i' =>
    cases hj : finSumFinEquiv.symm j with
    | inl j' =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_sin.mul continuous_const
    | inr j' =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_cos.mul continuous_const

private lemma blockRot_zero (n : ℕ) : blockRot n 0 = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (Real.cos 0 • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-Real.sin 0) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.sin 0 • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.cos 0 • (1 : Matrix (Fin n) (Fin n) ℝ))) = 1
  simp [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private lemma blockRot_mul_neg (n : ℕ) (θ : ℝ) :
    blockRot n θ * blockRot n (-θ) = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-Real.sin θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))) *
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (Real.cos (-θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((-Real.sin (-θ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.sin (-θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.cos (-θ) • (1 : Matrix (Fin n) (Fin n) ℝ))) = 1
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
  simp only [Real.cos_neg, Real.sin_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, smul_smul, ← add_smul]
  have h11 : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have h := Real.cos_sq_add_sin_sq θ
    linarith [sq (Real.cos θ), sq (Real.sin θ)]
  have h12 : Real.sin θ * Real.cos θ + Real.cos θ * -Real.sin θ = 0 := by ring
  have h21 : Real.cos θ * Real.sin θ + -Real.sin θ * Real.cos θ = 0 := by ring
  have h11' : Real.cos θ * Real.cos θ + -Real.sin θ * -Real.sin θ = 1 := by linarith
  have h22' : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by linarith
  rw [h11', h12, h21, h22', one_smul, zero_smul, Matrix.fromBlocks_one,
    Matrix.submatrix_one_equiv]

private lemma blockRot_inv (n : ℕ) (θ : ℝ) : (blockRot n θ)⁻¹ = blockRot n (-θ) :=
  inv_eq_of_mul_eq_one_right (blockRot_mul_neg n θ)

private lemma blockRot_pi_div_two_conj (n : ℕ)
    (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    blockRot n (Real.pi / 2) * orthDirectSum A B * (blockRot n (Real.pi / 2))⁻¹ =
      orthDirectSum B A := by
  have hcomm : blockRot n (Real.pi / 2) * orthDirectSum A B =
      orthDirectSum B A * blockRot n (Real.pi / 2) := by
    apply Subtype.ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (Real.cos (Real.pi / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
          ((-Real.sin (Real.pi / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Real.sin (Real.pi / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Real.cos (Real.pi / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B.1 0 0 A.1) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (Real.cos (Real.pi / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
          ((-Real.sin (Real.pi / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Real.sin (Real.pi / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Real.cos (Real.pi / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hcomm, mul_inv_cancel_right]

private lemma continuous_orthMul (k : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin k) ℝ × Matrix.orthogonalGroup (Fin k) ℝ =>
      p.1 * p.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun p : Matrix.orthogonalGroup (Fin k) ℝ × Matrix.orthogonalGroup (Fin k) ℝ =>
    ∑ l : Fin k, p.1.1 i l * p.2.1 l j)
  apply continuous_finsetSum
  intro l _
  exact ((continuous_matrix_entry i l).comp continuous_fst).mul
    ((continuous_matrix_entry l j).comp continuous_snd)

/-! ### Part 3: E_infty injection-operad action on O = colim O(n) -/

private lemma single_eq_smul_single_one (i : ℕ) (a : ℝ) :
    Finsupp.single i a = a • Finsupp.single i (1 : ℝ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma infDot_zero_left (y : ℕ →₀ ℝ) : infDot 0 y = 0 := by
  simp [infDot]

private lemma infDot_zero_right (x : ℕ →₀ ℝ) : infDot x 0 = 0 := by
  simp [infDot]

private lemma infDot_add_left (x₁ x₂ y : ℕ →₀ ℝ) :
    infDot (x₁ + x₂) y = infDot x₁ y + infDot x₂ y := by
  unfold infDot
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private lemma infDot_add_right (x y₁ y₂ : ℕ →₀ ℝ) :
    infDot x (y₁ + y₂) = infDot x y₁ + infDot x y₂ := by
  unfold infDot
  simp only [Finsupp.coe_add, Pi.add_apply, mul_add]
  exact Finsupp.sum_add

private lemma infDot_smul_left (c : ℝ) (x y : ℕ →₀ ℝ) :
    infDot (c • x) y = c * infDot x y := by
  unfold infDot
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => by ring

private lemma infDot_smul_right (c : ℝ) (x y : ℕ →₀ ℝ) :
    infDot x (c • y) = c * infDot x y := by
  unfold infDot
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => by ring

private lemma infDot_single_left (i : ℕ) (a : ℝ) (y : ℕ →₀ ℝ) :
    infDot (Finsupp.single i a) y = a * y i := by
  unfold infDot
  exact Finsupp.sum_single_index (by simp)

private lemma infDot_single_right (x : ℕ →₀ ℝ) (j : ℕ) (b : ℝ) :
    infDot x (Finsupp.single j b) = x j * b := by
  unfold infDot
  rw [Finsupp.sum]
  by_cases hj : j ∈ x.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Finsupp.single_eq_of_ne hij, mul_zero]
    · intro h
      exact absurd hj h
  · have hxj : x j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [hxj, zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [Finsupp.single_eq_of_ne hij, mul_zero]

private lemma infDot_embDomain (ι : ℕ ↪ ℕ) (x y : ℕ →₀ ℝ) :
    infDot (Finsupp.embDomain ι x) (Finsupp.embDomain ι y) = infDot x y := by
  unfold infDot
  rw [Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.embDomain_apply_self]

private lemma infDot_embDomain_single_of_not_mem (ι : ℕ ↪ ℕ) (x : ℕ →₀ ℝ)
    {j : ℕ} (hj : j ∉ Set.range ι) (b : ℝ) :
    infDot (Finsupp.embDomain ι x) (Finsupp.single j b) = 0 := by
  rw [infDot_single_right, Finsupp.embDomain_of_notMem_range _ _ _ hj, zero_mul]

private lemma infDot_single_embDomain_of_not_mem (ι : ℕ ↪ ℕ) (y : ℕ →₀ ℝ)
    {j : ℕ} (hj : j ∉ Set.range ι) (a : ℝ) :
    infDot (Finsupp.single j a) (Finsupp.embDomain ι y) = 0 := by
  rw [infDot_single_left, Finsupp.embDomain_of_notMem_range _ _ _ hj, mul_zero]

private lemma pushOrth_single_apply (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (m : ℕ) :
    pushOrth ι T (Finsupp.single (ι m) 1) = Finsupp.embDomain ι (T (Finsupp.single m 1)) := by
  classical
  simp [pushOrth]

private lemma pushOrth_single_of_not_mem (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ))
    {j : ℕ} (hj : j ∉ Set.range ι) :
    pushOrth ι T (Finsupp.single j 1) = Finsupp.single j 1 := by
  classical
  have h : ¬ ∃ k : ℕ, ι k = j := hj
  simp [pushOrth, h]

private lemma pushOrth_embDomain (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (x : ℕ →₀ ℝ) :
    pushOrth ι T (Finsupp.embDomain ι x) = Finsupp.embDomain ι (T x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [Finsupp.embDomain_add, map_add, map_add, Finsupp.embDomain_add, hx₁, hx₂]
  | single m a =>
    rw [Finsupp.embDomain_single, single_eq_smul_single_one (ι m) a,
      single_eq_smul_single_one m a, map_smul, map_smul, pushOrth_single_apply,
      Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]

private lemma pushOrth_isInfOrth (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ))
    (hT : IsInfOrth T) : IsInfOrth (pushOrth ι T) := by
  obtain ⟨hdot, N, hN⟩ := hT
  constructor
  · intro x y
    induction x using Finsupp.induction_linear generalizing y with
    | zero => simp [infDot_zero_left]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, infDot_add_left, infDot_add_left, hx₁, hx₂]
    | single i a =>
      induction y using Finsupp.induction_linear with
      | zero => simp [infDot_zero_right]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, infDot_add_right, infDot_add_right, hy₁, hy₂]
      | single j b =>
        rw [single_eq_smul_single_one i a, single_eq_smul_single_one j b,
          map_smul, map_smul, infDot_smul_left, infDot_smul_right,
          infDot_smul_left, infDot_smul_right]
        congr 2
        by_cases hi : i ∈ Set.range ι
        · obtain ⟨m, rfl⟩ := hi
          rw [pushOrth_single_apply]
          by_cases hj : j ∈ Set.range ι
          · obtain ⟨n, rfl⟩ := hj
            rw [pushOrth_single_apply, infDot_embDomain, hdot,
              infDot_single_left, infDot_single_left, Finsupp.single_apply,
              Finsupp.single_apply]
            simp [ι.injective.eq_iff]
          · rw [pushOrth_single_of_not_mem ι T hj,
              infDot_embDomain_single_of_not_mem ι _ hj,
              infDot_single_left, Finsupp.single_apply]
            have hne : j ≠ ι m := fun h => hj ⟨m, h.symm⟩
            simp [hne]
        · rw [pushOrth_single_of_not_mem ι T hi]
          by_cases hj : j ∈ Set.range ι
          · obtain ⟨n, rfl⟩ := hj
            rw [pushOrth_single_apply,
              infDot_single_embDomain_of_not_mem ι _ hi,
              infDot_single_left, Finsupp.single_apply]
            have hne : ι n ≠ i := fun h => hi ⟨n, h⟩
            simp [hne]
          · rw [pushOrth_single_of_not_mem ι T hj]
  · refine ⟨(Finset.range N).sup ι + 1, fun k hk => ?_⟩
    by_cases hmem : k ∈ Set.range ι
    · obtain ⟨m, rfl⟩ := hmem
      have hm : N ≤ m := by
        by_contra hlt
        have hlt' : m < N := Nat.lt_of_not_ge hlt
        have hle : ι m ≤ (Finset.range N).sup ι :=
          Finset.le_sup (f := ι) (Finset.mem_range.mpr hlt')
        omega
      rw [pushOrth_single_apply, hN m hm, Finsupp.embDomain_single]
    · exact pushOrth_single_of_not_mem ι T hmem

private lemma pushOrth_one (ι : ℕ ↪ ℕ) : pushOrth ι 1 = 1 := by
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hj
    simp [pushOrth_single_apply, Finsupp.embDomain_single]
  · simp [pushOrth_single_of_not_mem ι 1 hj]

private lemma pushOrth_mul (ι : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)) :
    pushOrth ι (T₁ * T₂) = pushOrth ι T₁ * pushOrth ι T₂ := by
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hj
    change pushOrth ι (T₁ ∘ₗ T₂) (Finsupp.single (ι m) 1) =
      pushOrth ι T₁ (pushOrth ι T₂ (Finsupp.single (ι m) 1))
    rw [pushOrth_single_apply, pushOrth_single_apply, pushOrth_embDomain]
    rfl
  · change pushOrth ι (T₁ ∘ₗ T₂) (Finsupp.single j 1) =
      pushOrth ι T₁ (pushOrth ι T₂ (Finsupp.single j 1))
    rw [pushOrth_single_of_not_mem ι _ hj, pushOrth_single_of_not_mem ι _ hj,
      pushOrth_single_of_not_mem ι _ hj]

private lemma pushOrth_refl (T : Module.End ℝ (ℕ →₀ ℝ)) :
    pushOrth (Function.Embedding.refl ℕ) T = T := by
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  have h := pushOrth_single_apply (Function.Embedding.refl ℕ) T j
  simpa using h

private lemma pushOrth_trans (ι₁ ι₂ : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) :
    pushOrth (ι₁.trans ι₂) T = pushOrth ι₂ (pushOrth ι₁ T) := by
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  change pushOrth (ι₁.trans ι₂) T (Finsupp.single j 1) =
    pushOrth ι₂ (pushOrth ι₁ T) (Finsupp.single j 1)
  by_cases h12 : j ∈ Set.range (ι₁.trans ι₂)
  · obtain ⟨m, rfl⟩ := h12
    rw [pushOrth_single_apply (ι₁.trans ι₂) T m]
    change Finsupp.embDomain (ι₁.trans ι₂) (T (Finsupp.single m 1)) =
      pushOrth ι₂ (pushOrth ι₁ T) (Finsupp.single (ι₂ (ι₁ m)) 1)
    rw [pushOrth_single_apply ι₂ (pushOrth ι₁ T) (ι₁ m),
      pushOrth_single_apply ι₁ T m]
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
      Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    rfl
  · rw [pushOrth_single_of_not_mem (ι₁.trans ι₂) T h12]
    by_cases h2 : j ∈ Set.range ι₂
    · obtain ⟨n, rfl⟩ := h2
      have hn : n ∉ Set.range ι₁ := fun ⟨m, hm⟩ => h12 ⟨m, by simp [hm]⟩
      rw [pushOrth_single_apply ι₂ (pushOrth ι₁ T) n,
        pushOrth_single_of_not_mem ι₁ T hn, Finsupp.embDomain_single]
    · rw [pushOrth_single_of_not_mem ι₂ (pushOrth ι₁ T) h2]

private lemma pushOrth_comm_of_disjoint (ι₁ ι₂ : ℕ ↪ ℕ)
    (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ))
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) :
    pushOrth ι₁ T₁ * pushOrth ι₂ T₂ = pushOrth ι₂ T₂ * pushOrth ι₁ T₁ := by
  have hfix : ∀ (ιA ιB : ℕ ↪ ℕ) (TB : Module.End ℝ (ℕ →₀ ℝ)),
      Disjoint (Set.range ιA) (Set.range ιB) →
      ∀ x : ℕ →₀ ℝ, pushOrth ιB TB (Finsupp.embDomain ιA x) = Finsupp.embDomain ιA x := by
    intro ιA ιB TB hAB x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [Finsupp.embDomain_add, map_add, hx₁, hx₂]
    | single m a =>
      have hm : ιA m ∉ Set.range ιB :=
        Set.disjoint_left.mp hAB ⟨m, rfl⟩
      rw [Finsupp.embDomain_single, single_eq_smul_single_one (ιA m) a,
        map_smul, pushOrth_single_of_not_mem ιB TB hm]
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  change pushOrth ι₁ T₁ (pushOrth ι₂ T₂ (Finsupp.single j 1)) =
    pushOrth ι₂ T₂ (pushOrth ι₁ T₁ (Finsupp.single j 1))
  by_cases h1 : j ∈ Set.range ι₁
  · obtain ⟨m, rfl⟩ := h1
    have h2 : ι₁ m ∉ Set.range ι₂ := Set.disjoint_left.mp hdisj ⟨m, rfl⟩
    rw [pushOrth_single_of_not_mem ι₂ T₂ h2, pushOrth_single_apply ι₁ T₁ m,
      hfix ι₁ ι₂ T₂ hdisj]
  · by_cases h2 : j ∈ Set.range ι₂
    · obtain ⟨n, rfl⟩ := h2
      rw [pushOrth_single_of_not_mem ι₁ T₁ h1, pushOrth_single_apply ι₂ T₂ n,
        hfix ι₂ ι₁ T₁ hdisj.symm]
    · rw [pushOrth_single_of_not_mem ι₂ T₂ h2, pushOrth_single_of_not_mem ι₁ T₁ h1,
        pushOrth_single_of_not_mem ι₂ T₂ h2]

private lemma isInfOrth_one : IsInfOrth (1 : Module.End ℝ (ℕ →₀ ℝ)) :=
  ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩

private lemma isInfOrth_mul {T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)}
    (h₁ : IsInfOrth T₁) (h₂ : IsInfOrth T₂) : IsInfOrth (T₁ * T₂) := by
  obtain ⟨hd₁, N₁, hN₁⟩ := h₁
  obtain ⟨hd₂, N₂, hN₂⟩ := h₂
  refine ⟨fun x y => (hd₁ _ _).trans (hd₂ x y), max N₁ N₂, fun k hk => ?_⟩
  change T₁ (T₂ (Finsupp.single k 1)) = Finsupp.single k 1
  rw [hN₂ k (le_trans (le_max_right _ _) hk), hN₁ k (le_trans (le_max_left _ _) hk)]

private lemma list_perm_prod_of_comm {M : Type} [Monoid M]
    {l₁ l₂ : List M} (hp : l₁.Perm l₂)
    (hcomm : ∀ a ∈ l₁, ∀ b ∈ l₁, a * b = b * a) :
    l₁.prod = l₂.prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.prod_cons]
    congr 1
    exact ih (fun a ha b hb => hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
  | swap x y l =>
    simp only [List.prod_cons, ← mul_assoc]
    have hxy : y * x = x * y :=
      hcomm y (by simp) x (by simp)
    rw [hxy]
  | trans hp₁ _ ih₁ ih₂ =>
    have hcomm' : ∀ a ∈ _, ∀ b ∈ _, a * b = b * a :=
      fun a ha b hb => hcomm a (hp₁.mem_iff.mpr ha) b (hp₁.mem_iff.mpr hb)
    exact (ih₁ hcomm).trans (ih₂ hcomm')

private lemma list_ofFn_comp_perm {α : Type} {k : ℕ} (f : Fin k → α) (σ : Equiv.Perm (Fin k)) :
    (List.ofFn (fun i : Fin k => f (σ i))).Perm (List.ofFn f) := by
  classical
  rw [List.perm_iff_count]
  intro a
  have h1 : ∀ g : Fin k → α, (List.ofFn g).count a = (Finset.univ.filter fun i => g i = a).card := by
    intro g
    rw [List.count_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
    have hcomp : ((fun x => x == a) ∘ g) = (fun i => decide (g i = a)) := by
      funext i
      by_cases h : g i = a <;> simp [h]
    rw [hcomp, ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    congr 1
    ext i
    simp
  rw [h1 (fun i => f (σ i)), h1 f]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simpa using hj

private lemma embedOrth_single_lt (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {j : ℕ} (hj : j < n) :
    embedOrth n A (Finsupp.single j 1) =
      ∑ i : Fin n, A.1 i ⟨j, hj⟩ • Finsupp.single (i : ℕ) (1 : ℝ) := by
  simp [embedOrth, hj]

private lemma embedOrth_single_ge (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {j : ℕ} (hj : n ≤ j) :
    embedOrth n A (Finsupp.single j 1) = Finsupp.single j 1 := by
  have hnot : ¬ j < n := Nat.not_lt_of_ge hj
  simp [embedOrth, hnot]

private lemma embedOrth_isInfOrth (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsInfOrth (embedOrth n A) := by
  have hAtA : A.1.transpose * A.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp A.2
  refine ⟨?_, n, fun k hk => embedOrth_single_ge n A hk⟩
  intro x y
  induction x using Finsupp.induction_linear generalizing y with
  | zero => simp [infDot_zero_left]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, infDot_add_left, infDot_add_left, hx₁, hx₂]
  | single j a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [infDot_zero_right]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, infDot_add_right, infDot_add_right, hy₁, hy₂]
    | single l b =>
      rw [single_eq_smul_single_one j a, single_eq_smul_single_one l b,
        map_smul, map_smul, infDot_smul_left, infDot_smul_right,
        infDot_smul_left, infDot_smul_right]
      congr 2
      have hdot_sum : ∀ (u v : Fin n → ℝ),
          infDot (∑ i : Fin n, u i • Finsupp.single (i : ℕ) (1 : ℝ))
                 (∑ r : Fin n, v r • Finsupp.single (r : ℕ) (1 : ℝ)) =
            ∑ i : Fin n, u i * v i := by
        intro u v
        have hleft : ∀ (s : Finset (Fin n)) (w : ℕ →₀ ℝ),
            infDot (∑ i ∈ s, u i • Finsupp.single (i : ℕ) (1 : ℝ)) w =
              ∑ i ∈ s, u i * w i := by
          intro s w
          classical
          induction s using Finset.induction with
          | empty => simp [infDot_zero_left]
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, infDot_add_left,
              infDot_smul_left, infDot_single_left, one_mul, ih]
        rw [hleft]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.sum_apply', Finset.sum_eq_single i]
        · simp
        · intro r _ hri
          have hne : (i : ℕ) ≠ (r : ℕ) := fun h => hri (Fin.ext h.symm)
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      by_cases hj : j < n
      · rw [embedOrth_single_lt n A hj]
        by_cases hl : l < n
        · rw [embedOrth_single_lt n A hl, hdot_sum]
          have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M ⟨j, hj⟩ ⟨l, hl⟩) hAtA
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
          rw [hentry, infDot_single_left, Finsupp.single_apply, one_mul]
          by_cases hjl : j = l
          · subst hjl
            simp
          · have hfin : (⟨j, hj⟩ : Fin n) ≠ ⟨l, hl⟩ := fun h => hjl (congrArg Fin.val h)
            simp [hfin, Ne.symm hjl]
        · have hge : n ≤ l := Nat.le_of_not_lt hl
          rw [embedOrth_single_ge n A hge]
          have hne : l ≠ j := by omega
          rw [infDot_single_right, infDot_single_right, Finsupp.single_eq_of_ne hne, zero_mul,
            Finset.sum_apply', Finset.sum_eq_zero]
          · ring
          · intro i _
            have hil : l ≠ (i : ℕ) := by omega
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hil, smul_zero]
      · have hgej : n ≤ j := Nat.le_of_not_lt hj
        rw [embedOrth_single_ge n A hgej]
        by_cases hl : l < n
        · rw [embedOrth_single_lt n A hl]
          have hne : l ≠ j := by omega
          rw [infDot_single_left, infDot_single_left, Finsupp.single_apply, if_neg hne,
            one_mul, one_mul, Finset.sum_apply', Finset.sum_eq_zero]
          intro i _
          have hij : j ≠ (i : ℕ) := by omega
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hij, smul_zero]
        · rw [embedOrth_single_ge n A (Nat.le_of_not_lt hl)]

private lemma embedOrth_one (n : ℕ) : embedOrth n 1 = 1 := by
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  change embedOrth n 1 (Finsupp.single j 1) = Finsupp.single j 1
  by_cases hj : j < n
  · rw [embedOrth_single_lt n 1 hj]
    change ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨j, hj⟩ • Finsupp.single (i : ℕ) (1 : ℝ) =
      Finsupp.single j 1
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp
    · intro i _ hij
      simp [Matrix.one_apply_ne hij]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [embedOrth_single_ge n 1 (Nat.le_of_not_lt hj)]

private lemma embedOrth_mul (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    embedOrth n (A * B) = embedOrth n A * embedOrth n B := by
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  change embedOrth n (A * B) (Finsupp.single j 1) =
    embedOrth n A (embedOrth n B (Finsupp.single j 1))
  by_cases hj : j < n
  · rw [embedOrth_single_lt n (A * B) hj, embedOrth_single_lt n B hj, map_sum]
    simp_rw [map_smul, embedOrth_single_lt n A (Fin.isLt _), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    change (A.1 * B.1) i ⟨j, hj⟩ = ∑ k : Fin n, B.1 k ⟨j, hj⟩ * A.1 i k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have hge : n ≤ j := Nat.le_of_not_lt hj
    rw [embedOrth_single_ge n (A * B) hge, embedOrth_single_ge n B hge,
      embedOrth_single_ge n A hge]

private lemma embedOrth_injective (n : ℕ) : Function.Injective (embedOrth n) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hval := congrArg (fun T : Module.End ℝ (ℕ →₀ ℝ) => T (Finsupp.single (j : ℕ) 1) (i : ℕ)) h
  rw [embedOrth_single_lt n A j.isLt, embedOrth_single_lt n B j.isLt] at hval
  have heval : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∑ r : Fin n, M r j • Finsupp.single (r : ℕ) (1 : ℝ)) (i : ℕ) = M i j := by
    intro M
    rw [Finset.sum_apply', Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      have hne : (i : ℕ) ≠ (r : ℕ) := fun h => hri (Fin.ext h.symm)
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [heval A.1, heval B.1] at hval
  exact hval

private theorem main_proof :
    (∀ (m n : ℕ),
      Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        orthDirectSum p.1 p.2) ∧
      orthDirectSum (1 : Matrix.orthogonalGroup (Fin m) ℝ)
        (1 : Matrix.orthogonalGroup (Fin n) ℝ) = 1 ∧
      (∀ (A₁ A₂ : Matrix.orthogonalGroup (Fin m) ℝ) (B₁ B₂ : Matrix.orthogonalGroup (Fin n) ℝ),
        orthDirectSum (A₁ * A₂) (B₁ * B₂) =
          orthDirectSum A₁ B₁ * orthDirectSum A₂ B₂) ∧
      (∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (B : Matrix.orthogonalGroup (Fin n) ℝ),
        orthDirectSum A 1 * orthDirectSum 1 B = orthDirectSum A B ∧
        orthDirectSum 1 B * orthDirectSum A 1 = orthDirectSum A B) ∧
      Continuous (orthStab m n) ∧
      Function.Injective (orthStab m n)) ∧
    (∀ (n : ℕ),
      Continuous (blockRot n) ∧
      blockRot n 0 = 1 ∧
      (∀ (A B : Matrix.orthogonalGroup (Fin n) ℝ),
        blockRot n (Real.pi / 2) * orthDirectSum A B * (blockRot n (Real.pi / 2))⁻¹ =
          orthDirectSum B A) ∧
      (∃ H : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
          Matrix.orthogonalGroup (Fin (n + n)) ℝ,
        Continuous H ∧
        (∀ A B, H (0, A, B) = orthDirectSum (A * B) 1) ∧
        (∀ A B, H (1, A, B) = orthDirectSum A B)) ∧
      (∃ K : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
          Matrix.orthogonalGroup (Fin (n + n)) ℝ,
        Continuous K ∧
        (∀ A B, K (0, A, B) = orthDirectSum A B) ∧
        (∀ A B, K (1, A, B) = orthDirectSum B A))) ∧
    ((∀ (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)),
        IsInfOrth T → IsInfOrth (pushOrth ι T)) ∧
     (∀ (ι : ℕ ↪ ℕ), pushOrth ι 1 = 1) ∧
     (∀ (ι : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)),
        pushOrth ι (T₁ * T₂) = pushOrth ι T₁ * pushOrth ι T₂) ∧
     (∀ (T : Module.End ℝ (ℕ →₀ ℝ)),
        pushOrth (Function.Embedding.refl ℕ) T = T) ∧
     (∀ (ι₁ ι₂ : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)),
        pushOrth (ι₁.trans ι₂) T = pushOrth ι₂ (pushOrth ι₁ T)) ∧
     (∀ (ι₁ ι₂ : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)),
        Disjoint (Set.range ι₁) (Set.range ι₂) →
        pushOrth ι₁ T₁ * pushOrth ι₂ T₂ = pushOrth ι₂ T₂ * pushOrth ι₁ T₁) ∧
     (∀ (k : ℕ) (φ : Fin k → (ℕ ↪ ℕ)) (T : Fin k → Module.End ℝ (ℕ →₀ ℝ)),
        (∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) →
        (∀ i, IsInfOrth (T i)) →
        IsInfOrth ((List.ofFn fun i : Fin k => pushOrth (φ i) (T i)).prod) ∧
        ∀ σ : Equiv.Perm (Fin k),
          (List.ofFn fun i : Fin k => pushOrth (φ (σ i)) (T (σ i))).prod =
          (List.ofFn fun i : Fin k => pushOrth (φ i) (T i)).prod) ∧
     (∀ (n : ℕ),
        (∀ A : Matrix.orthogonalGroup (Fin n) ℝ, IsInfOrth (embedOrth n A)) ∧
        embedOrth n 1 = 1 ∧
        (∀ A B : Matrix.orthogonalGroup (Fin n) ℝ,
          embedOrth n (A * B) = embedOrth n A * embedOrth n B) ∧
        Function.Injective (embedOrth n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    refine ⟨continuous_orthDirectSum m n, orthDirectSum_one m n,
      fun A₁ A₂ B₁ B₂ => orthDirectSum_mul A₁ A₂ B₁ B₂,
      fun A B => ⟨by rw [← orthDirectSum_mul, mul_one, one_mul],
                  by rw [← orthDirectSum_mul, one_mul, mul_one]⟩,
      (continuous_orthDirectSum m n).comp (continuous_id.prodMk continuous_const),
      orthStab_injective m n⟩
  · intro n
    have hrot : Continuous (blockRot n) := continuous_blockRot n
    have hmul : Continuous (fun p : Matrix.orthogonalGroup (Fin (n + n)) ℝ ×
        Matrix.orthogonalGroup (Fin (n + n)) ℝ => p.1 * p.2) := continuous_orthMul (n + n)
    have hds : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.1 p.2) := continuous_orthDirectSum n n
    have hθ : Continuous (fun q : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => (q.1 : ℝ) * (Real.pi / 2)) :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_const
    have hRpos : Continuous (fun q : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => blockRot n ((q.1 : ℝ) * (Real.pi / 2))) :=
      hrot.comp hθ
    have hRneg : Continuous (fun q : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => blockRot n (-((q.1 : ℝ) * (Real.pi / 2)))) :=
      hrot.comp hθ.neg
    refine ⟨hrot, blockRot_zero n, blockRot_pi_div_two_conj n, ?_, ?_⟩
    · refine ⟨fun q => orthDirectSum q.2.1 1 * blockRot n ((q.1 : ℝ) * (Real.pi / 2)) *
          orthDirectSum q.2.2 1 * blockRot n (-((q.1 : ℝ) * (Real.pi / 2))), ?_, ?_, ?_⟩
      · have hA : Continuous (fun q : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum q.2.1 1) :=
          hds.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)
        have hB : Continuous (fun q : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum q.2.2 1) :=
          hds.comp ((continuous_snd.comp continuous_snd).prodMk continuous_const)
        exact hmul.comp ((hmul.comp ((hmul.comp (hA.prodMk hRpos)).prodMk hB)).prodMk hRneg)
      · intro A B
        simp [blockRot_zero, ← orthDirectSum_mul]
      · intro A B
        have h1 : ((1 : unitInterval) : ℝ) * (Real.pi / 2) = Real.pi / 2 := one_mul _
        dsimp only
        rw [h1, ← blockRot_inv, mul_assoc (orthDirectSum A 1), mul_assoc (orthDirectSum A 1),
          blockRot_pi_div_two_conj, ← orthDirectSum_mul, mul_one, one_mul]
    · refine ⟨fun q => blockRot n ((q.1 : ℝ) * (Real.pi / 2)) *
          orthDirectSum q.2.1 q.2.2 * blockRot n (-((q.1 : ℝ) * (Real.pi / 2))), ?_, ?_, ?_⟩
      · have hAB : Continuous (fun q : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum q.2.1 q.2.2) :=
          hds.comp continuous_snd
        exact hmul.comp ((hmul.comp (hRpos.prodMk hAB)).prodMk hRneg)
      · intro A B
        simp [blockRot_zero]
      · intro A B
        have h1 : ((1 : unitInterval) : ℝ) * (Real.pi / 2) = Real.pi / 2 := one_mul _
        dsimp only
        rw [h1, ← blockRot_inv, blockRot_pi_div_two_conj]
  · refine ⟨pushOrth_isInfOrth, pushOrth_one, pushOrth_mul, pushOrth_refl, pushOrth_trans,
      pushOrth_comm_of_disjoint, ?_, ?_⟩
    · intro k φ T hdisj hT
      have hlist_orth : ∀ l : List (Module.End ℝ (ℕ →₀ ℝ)),
          (∀ f ∈ l, IsInfOrth f) → IsInfOrth l.prod := by
        intro l hl
        induction l with
        | nil => exact isInfOrth_one
        | cons x xs ih =>
          rw [List.prod_cons]
          exact isInfOrth_mul (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
      constructor
      · apply hlist_orth
        intro f hf
        rw [List.mem_ofFn] at hf
        obtain ⟨i, rfl⟩ := hf
        exact pushOrth_isInfOrth (φ i) (T i) (hT i)
      · intro σ
        apply list_perm_prod_of_comm (list_ofFn_comp_perm (fun i => pushOrth (φ i) (T i)) σ)
        intro a ha b hb
        rw [List.mem_ofFn] at ha hb
        obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        by_cases hij : σ i = σ j
        · rw [hij]
        · exact pushOrth_comm_of_disjoint (φ (σ i)) (φ (σ j)) (T (σ i)) (T (σ j))
            (hdisj (σ i) (σ j) hij)
    · intro n
      exact ⟨embedOrth_isInfOrth n, embedOrth_one n, embedOrth_mul n, embedOrth_injective n⟩

end OMA.P_mo_510134

theorem OMA.solution : type_of% @OMA.S_mo_510134.main :=
  OMA.P_mo_510134.main_proof
