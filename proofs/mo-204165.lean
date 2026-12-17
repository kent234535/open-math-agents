import OMAStatements.S_mo_204165

/-!
# Proof for MathOverflow 204165: Importance of the Shifted Level k + h^vee

We prove all three parts of the main theorem:
1. Adjoint Casimir eigenvalue `adCasimir b eStar x = (2 * hDual) • x` via dual-basis
   expansion and the trace formula for `killingForm`.
2. Stabilization and exact Sugawara commutation theorem
   `[S_n, ρ(y, m)] v = -((k + hDual) * m) • ρ(y, m + n) v` via bilinear-sum invariance,
   finite telescoping of normal-ordered sums, skew-symmetry of `ad_y` with respect to
   `B`, and the adjoint Casimir eigenvalue, together with the non-critical normalization
   (`k + hDual ≠ 0`) and critical-level commutativity (`k = -hDual`).
3. Explicit Killing form `killingForm K (sl (Fin n) K) X Y = (2 * n) * (X * Y).trace`
   for all `n ≥ 2`, using the trace decomposition `Matrix (Fin n) (Fin n) K ≃ₗ[K] sl (Fin n) K × K`
   and the standard matrix basis `Matrix.stdBasis`.
-/

namespace OMA.P_mo_204165

open OMA.S_mo_204165

section DualBasisAndCasimir

private lemma basis_repr_eq_B {K L ι : Type} [Field K] [AddCommGroup L] [Module K L]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (x : L) (i : ι) :
    b.repr x i = B x (eStar i) := by
  have hx : x = ∑ j : ι, b.repr x j • b j := (b.sum_repr x).symm
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    smul_eq_mul, hDualBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma eq_sum_B_eStar {K L ι : Type} [Field K] [AddCommGroup L] [Module K L]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (x : L) :
    x = ∑ i : ι, B x (eStar i) • b i := by
  calc
    x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
    _ = ∑ i : ι, B x (eStar i) • b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [basis_repr_eq_B b eStar B hDualBasis]

private lemma B_eq_of_forall {K L ι : Type} [Field K] [AddCommGroup L] [Module K L]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    {x₁ x₂ : L} (h : ∀ y, B x₁ y = B x₂ y) :
    x₁ = x₂ := by
  rw [eq_sum_B_eStar b eStar B hDualBasis x₁, eq_sum_B_eStar b eStar B hDualBasis x₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (eStar i)]

private lemma eq_sum_B_b {K L ι : Type} [Field K] [AddCommGroup L] [Module K L]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hBsym : ∀ x y, B x y = B y x)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (x : L) :
    x = ∑ i : ι, B (b i) x • eStar i := by
  apply B_eq_of_forall b eStar B hDualBasis
  intro y
  rw [hBsym x y, hBsym (∑ i : ι, B (b i) x • eStar i) y]
  have hy : y = ∑ j : ι, b.repr y j • b j := (b.sum_repr y).symm
  rw [hy]
  simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    smul_eq_mul, hDualBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma trace_eq_sum_B {K L ι : Type} [Field K] [AddCommGroup L] [Module K L]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (f : L →ₗ[K] L) :
    LinearMap.trace K L f = ∑ i : ι, B (f (b i)) (eStar i) := by
  rw [LinearMap.trace_eq_matrix_trace K b f, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_repr_eq_B b eStar B hDualBasis]

private lemma adCasimir_eq_smul {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L) (hDual : K)
    (hBsym : ∀ x y, B x y = B y x)
    (hBinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (hKill : killingForm K L = (2 * hDual) • B)
    (x : L) :
    adCasimir (K := K) b eStar x = (2 * hDual) • x := by
  apply B_eq_of_forall b eStar B hDualBasis
  intro y
  have h1 : B (adCasimir (K := K) b eStar x) y =
      ∑ i : ι, B ⁅b i, ⁅eStar i, x⁆⁆ y := by
    simp only [adCasimir, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply, map_sum]
  have h2 : ∀ i : ι, B ⁅b i, ⁅eStar i, x⁆⁆ y =
      B (((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y)) (b i)) (eStar i) := by
    intro i
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    calc
      B ⁅b i, ⁅eStar i, x⁆⁆ y = B y ⁅b i, ⁅eStar i, x⁆⁆ := hBsym _ _
      _ = B ⁅y, b i⁆ ⁅eStar i, x⁆ := (hBinv _ _ _).symm
      _ = B ⁅eStar i, x⁆ ⁅y, b i⁆ := hBsym _ _
      _ = B (eStar i) ⁅x, ⁅y, b i⁆⁆ := hBinv _ _ _
      _ = B ⁅x, ⁅y, b i⁆⁆ (eStar i) := hBsym _ _
  calc
    B (adCasimir (K := K) b eStar x) y
        = ∑ i : ι, B (((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y)) (b i)) (eStar i) := by
          rw [h1]
          exact Finset.sum_congr rfl fun i _ => h2 i
    _ = LinearMap.trace K L ((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y)) :=
          (trace_eq_sum_B b eStar B hDualBasis _).symm
    _ = killingForm K L x y := (killingForm_apply_apply K L x y).symm
    _ = ((2 * hDual) • B) x y := by rw [hKill]
    _ = B ((2 * hDual) • x) y := by
          simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]

private lemma sum_B_bracket_eStar_b_eq_zero {K L ι : Type} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hBsym : ∀ x y, B x y = B y x)
    (hBinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (y : L) :
    ∑ i : ι, B ⁅eStar i, y⁆ (b i) = 0 := by
  set S : K := ∑ i : ι, B ⁅eStar i, y⁆ (b i)
  have hS1 : S = ∑ i : ι, ∑ j : ι, B (eStar i) (eStar j) * B ⁅y, b i⁆ (b j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep : B ⁅eStar i, y⁆ (b i) = B ⁅y, b i⁆ (eStar i) := by
      rw [hBinv (eStar i) y (b i), hBsym (eStar i) ⁅y, b i⁆]
    rw [hstep]
    conv_lhs => rw [eq_sum_B_eStar b eStar B hDualBasis (eStar i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hSneg : S = -S := by
    calc
      S = ∑ i : ι, ∑ j : ι, B (eStar i) (eStar j) * B ⁅y, b i⁆ (b j) := hS1
      _ = ∑ j : ι, ∑ i : ι, B (eStar i) (eStar j) * B ⁅y, b i⁆ (b j) := Finset.sum_comm
      _ = ∑ j : ι, ∑ i : ι, -(B (eStar j) (eStar i) * B ⁅y, b j⁆ (b i)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hskew : B ⁅y, b i⁆ (b j) = -B ⁅y, b j⁆ (b i) := by
          calc
            B ⁅y, b i⁆ (b j) = B (-⁅b i, y⁆) (b j) := by rw [lie_skew]
            _ = -B ⁅b i, y⁆ (b j) := by simp only [map_neg, LinearMap.neg_apply]
            _ = -B (b i) ⁅y, b j⁆ := by rw [hBinv]
            _ = -B ⁅y, b j⁆ (b i) := by rw [hBsym]
        rw [hBsym (eStar i) (eStar j), hskew, mul_neg]
      _ = -(∑ j : ι, ∑ i : ι, B (eStar j) (eStar i) * B ⁅y, b j⁆ (b i)) := by
        simp only [Finset.sum_neg_distrib]
      _ = -S := by rw [← hS1]
  have h2 : (2 : K) * S = 0 := by
    calc
      (2 : K) * S = S + S := two_mul S
      _ = S + -S := by nth_rw 2 [hSneg]
      _ = 0 := add_neg_cancel S
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end DualBasisAndCasimir

section SugawaraConstruction

private lemma rho_zero {K L V : Type} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup V] [Module K V]
    (ρ : L → ℤ → Module.End K V)
    (hSmul : ∀ m (c : K) x, ρ (c • x) m = c • ρ x m)
    (m : ℤ) :
    ρ 0 m = 0 := by
  have h := hSmul m 0 0
  simpa only [zero_smul] using h

private lemma rho_sum {K L V α : Type} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup V] [Module K V]
    (ρ : L → ℤ → Module.End K V)
    (hAdd : ∀ m x y, ρ (x + y) m = ρ x m + ρ y m)
    (hSmul : ∀ m (c : K) x, ρ (c • x) m = c • ρ x m)
    (s : Finset α) (f : α → L) (m : ℤ) :
    ρ (∑ i ∈ s, f i) m = ∑ i ∈ s, ρ (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, rho_zero ρ hSmul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hAdd, ih]

private lemma sum_rho_bracket_left_eq_neg_right {K L V ι : Type} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hBsym : ∀ x y, B x y = B y x)
    (hBinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (ρ : L → ℤ → Module.End K V)
    (hAdd : ∀ m x y, ρ (x + y) m = ρ x m + ρ y m)
    (hSmul : ∀ m (c : K) x, ρ (c • x) m = c • ρ x m)
    (y : L) (r s : ℤ) :
    ∑ i : ι, ρ ⁅b i, y⁆ r * ρ (eStar i) s =
      -(∑ i : ι, ρ (b i) r * ρ ⁅eStar i, y⁆ s) := by
  calc
    ∑ i : ι, ρ ⁅b i, y⁆ r * ρ (eStar i) s
        = ∑ i : ι, (∑ j : ι, B ⁅b i, y⁆ (eStar j) • ρ (b j) r) * ρ (eStar i) s := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [eq_sum_B_eStar b eStar B hDualBasis ⁅b i, y⁆]
          rw [rho_sum ρ hAdd hSmul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => hSmul r _ _
    _ = ∑ i : ι, ∑ j : ι, B ⁅b i, y⁆ (eStar j) • (ρ (b j) r * ρ (eStar i) s) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
    _ = ∑ j : ι, ∑ i : ι, -(B (b i) ⁅eStar j, y⁆ • (ρ (b j) r * ρ (eStar i) s)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hcoeff : B ⁅b i, y⁆ (eStar j) = -B (b i) ⁅eStar j, y⁆ := by
            have hsk : ⁅y, eStar j⁆ = -⁅eStar j, y⁆ := (lie_skew y (eStar j)).symm
            rw [hBinv (b i) y (eStar j), hsk, map_neg]
          rw [hcoeff, neg_smul]
    _ = -(∑ j : ι, ρ (b j) r * (∑ i : ι, B (b i) ⁅eStar j, y⁆ • ρ (eStar i) s)) := by
          simp only [Finset.sum_neg_distrib, Finset.mul_sum, mul_smul_comm]
    _ = -(∑ j : ι, ρ (b j) r * ρ ⁅eStar j, y⁆ s) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          conv_rhs => rw [eq_sum_B_b b eStar B hBsym hDualBasis ⁅eStar j, y⁆]
          rw [rho_sum ρ hAdd hSmul]
          refine Finset.sum_congr rfl fun i _ => (hSmul s _ _).symm

private lemma sum_rho_bracket_right_eq_neg_left {K L V ι : Type} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L)
    (hBsym : ∀ x y, B x y = B y x)
    (hBinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (ρ : L → ℤ → Module.End K V)
    (hAdd : ∀ m x y, ρ (x + y) m = ρ x m + ρ y m)
    (hSmul : ∀ m (c : K) x, ρ (c • x) m = c • ρ x m)
    (y : L) (r s : ℤ) :
    ∑ i : ι, ρ (eStar i) s * ρ ⁅b i, y⁆ r =
      -(∑ i : ι, ρ ⁅eStar i, y⁆ s * ρ (b i) r) := by
  calc
    ∑ i : ι, ρ (eStar i) s * ρ ⁅b i, y⁆ r
        = ∑ i : ι, ρ (eStar i) s * (∑ j : ι, B ⁅b i, y⁆ (eStar j) • ρ (b j) r) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [eq_sum_B_eStar b eStar B hDualBasis ⁅b i, y⁆]
          rw [rho_sum ρ hAdd hSmul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => hSmul r _ _
    _ = ∑ i : ι, ∑ j : ι, B ⁅b i, y⁆ (eStar j) • (ρ (eStar i) s * ρ (b j) r) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
    _ = ∑ j : ι, ∑ i : ι, -(B (b i) ⁅eStar j, y⁆ • (ρ (eStar i) s * ρ (b j) r)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hcoeff : B ⁅b i, y⁆ (eStar j) = -B (b i) ⁅eStar j, y⁆ := by
            have hsk : ⁅y, eStar j⁆ = -⁅eStar j, y⁆ := (lie_skew y (eStar j)).symm
            rw [hBinv (b i) y (eStar j), hsk, map_neg]
          rw [hcoeff, neg_smul]
    _ = -(∑ j : ι, (∑ i : ι, B (b i) ⁅eStar j, y⁆ • ρ (eStar i) s) * ρ (b j) r) := by
          simp only [Finset.sum_neg_distrib, Finset.sum_mul, smul_mul_assoc]
    _ = -(∑ j : ι, ρ ⁅eStar j, y⁆ s * ρ (b j) r) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          conv_rhs => rw [eq_sum_B_b b eStar B hBsym hDualBasis ⁅eStar j, y⁆]
          rw [rho_sum ρ hAdd hSmul]
          refine Finset.sum_congr rfl fun i _ => (hSmul s _ _).symm

private lemma sugawara_stabilizes {K L V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    (e eStar : ι → L) (ρ : L → ℤ → Module.End K V)
    (hSmooth : ∀ v : V, ∃ N : ℕ, ∀ x : L, ∀ m : ℤ, (N : ℤ) ≤ m → ρ x m v = 0)
    (n : ℤ) (v : V) :
    ∃ M₀ : ℕ, ∀ M₁ M₂ : ℕ, M₀ ≤ M₁ → M₀ ≤ M₂ →
      sugawaraSum ρ e eStar n M₁ v = sugawaraSum ρ e eStar n M₂ v := by
  obtain ⟨N, hN⟩ := hSmooth v
  refine ⟨N + n.natAbs + 1, ?_⟩
  have hvanish : ∀ M : ℕ, N + n.natAbs + 1 ≤ M →
      sugawaraSum ρ e eStar n M v = sugawaraSum ρ e eStar n (N + n.natAbs + 1) v := by
    intro M hM
    simp only [sugawaraSum, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
    congr 1
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j _ hjnot
      rw [Finset.mem_Icc] at hjnot
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold normalOrderTerm
      split_ifs with hlt
      · simp only [LinearMap.comp_apply]
        have hge : (N : ℤ) ≤ n - j := by omega
        rw [hN (eStar i) (n - j) hge, map_zero]
      · simp only [LinearMap.comp_apply]
        have hge : (N : ℤ) ≤ j := by omega
        rw [hN (e i) j hge, map_zero]
  intro M₁ M₂ h₁ h₂
  rw [hvanish M₁ h₁, hvanish M₂ h₂]

private lemma sum_Icc_shift_sub {G : Type} [AddCommGroup G]
    (f : ℤ → G) (a b m : ℤ) :
    ∑ j ∈ Finset.Icc a b, (f j - f (j + m)) =
      (∑ j ∈ Finset.Icc a b, f j) - ∑ j ∈ Finset.Icc (a + m) (b + m), f j := by
  rw [Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_bij (fun j _ => j + m) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro j hj
    refine ⟨j - m, ?_, by ring⟩
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j _
    rfl

private lemma sum_Icc_split {G : Type} [AddCommGroup G]
    (f : ℤ → G) (a c b : ℤ) (hac : a ≤ c + 1) (hcb : c ≤ b) :
    ∑ j ∈ Finset.Icc a b, f j =
      (∑ j ∈ Finset.Icc a c, f j) + ∑ j ∈ Finset.Icc (c + 1) b, f j := by
  rw [← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega

private lemma sugawara_comm_eq {K L V ι : Type} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (eStar : ι → L) (B : LinearMap.BilinForm K L) (hDual : K)
    (hBsym : ∀ x y, B x y = B y x)
    (hBinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hDualBasis : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (hKill : killingForm K L = (2 * hDual) • B)
    (k : K) (ρ : L → ℤ → Module.End K V)
    (hAdd : ∀ m x y, ρ (x + y) m = ρ x m + ρ y m)
    (hSmul : ∀ m (c : K) x, ρ (c • x) m = c • ρ x m)
    (hComm : ∀ x y m n,
      ρ x m * ρ y n - ρ y n * ρ x m =
        ρ ⁅x, y⁆ (m + n) +
        (if m + n = 0 then (m : K) * k * B x y else 0) • (1 : Module.End K V))
    (hSmooth : ∀ v : V, ∃ N : ℕ, ∀ x : L, ∀ m : ℤ, (N : ℤ) ≤ m → ρ x m v = 0)
    (n m : ℤ) (y : L) (v : V) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      sugawaraSum ρ b eStar n M (ρ y m v) - ρ y m (sugawaraSum ρ b eStar n M v) =
        -((k + hDual) * (m : K)) • ρ y (m + n) v := by
  obtain ⟨N₁, hN₁⟩ := hSmooth v
  refine ⟨N₁ + n.natAbs + 2 * m.natAbs + 2, ?_⟩
  intro M hM
  let A : ℤ → Module.End K V := fun j => ∑ i : ι, ρ (b i) j * ρ ⁅eStar i, y⁆ (n + m - j)
  let C : ℤ → Module.End K V := fun j => ∑ i : ι, ρ ⁅eStar i, y⁆ (n + m - j) * ρ (b i) j
  let cent : ℤ → Module.End K V := fun j =>
    (if j = -m then (-(m : K) * k) • ρ y (m + n) else 0) +
    (if j = m + n then (-(m : K) * k) • ρ y (m + n) else 0)
  have hCent1 : ∀ j : ℤ,
      ∑ i : ι,
        ((if j + m = 0 then (j : K) * k * B (b i) y else 0) • (1 : Module.End K V)) *
          ρ (eStar i) (n - j) =
      if j = -m then (-(m : K) * k) • ρ y (m + n) else 0 := by
    intro j
    by_cases hj : j = -m
    · subst hj
      simp only [neg_add_cancel, ↓reduceIte, Int.cast_neg, smul_mul_assoc, one_mul]
      have hidx : n - -m = m + n := by ring
      rw [hidx]
      calc
        ∑ i : ι, (-(m : K) * k * B (b i) y) • ρ (eStar i) (m + n)
            = (-(m : K) * k) • ∑ i : ι, B (b i) y • ρ (eStar i) (m + n) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_smul]
        _ = (-(m : K) * k) • ρ (∑ i : ι, B (b i) y • eStar i) (m + n) := by
              rw [rho_sum ρ hAdd hSmul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => (hSmul _ _ _).symm
        _ = (-(m : K) * k) • ρ y (m + n) := by
              rw [← eq_sum_B_b b eStar B hBsym hDualBasis y]
    · have hj' : j + m ≠ 0 := by omega
      simp only [hj, hj', ↓reduceIte, zero_smul, zero_mul, Finset.sum_const_zero]
  have hCent1' : ∀ j : ℤ,
      ∑ i : ι,
        ρ (eStar i) (n - j) *
          ((if j + m = 0 then (j : K) * k * B (b i) y else 0) • (1 : Module.End K V)) =
      if j = -m then (-(m : K) * k) • ρ y (m + n) else 0 := by
    intro j
    have heq : ∀ i : ι,
        ρ (eStar i) (n - j) *
          ((if j + m = 0 then (j : K) * k * B (b i) y else 0) • (1 : Module.End K V)) =
        ((if j + m = 0 then (j : K) * k * B (b i) y else 0) • (1 : Module.End K V)) *
          ρ (eStar i) (n - j) := by
      intro i
      simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    simp_rw [heq]
    exact hCent1 j
  have hCent2 : ∀ j : ℤ,
      ∑ i : ι,
        ρ (b i) j *
          ((if n - j + m = 0 then ((n - j : ℤ) : K) * k * B (eStar i) y else 0) •
            (1 : Module.End K V)) =
      if j = m + n then (-(m : K) * k) • ρ y (m + n) else 0 := by
    intro j
    by_cases hj : j = m + n
    · subst hj
      have hsub : n - (m + n) = -m := by ring
      rw [hsub]
      simp only [neg_add_cancel, ↓reduceIte, Int.cast_neg, mul_smul_comm, mul_one]
      calc
        ∑ i : ι, (-(m : K) * k * B (eStar i) y) • ρ (b i) (m + n)
            = (-(m : K) * k) • ∑ i : ι, B y (eStar i) • ρ (b i) (m + n) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hBsym (eStar i) y, mul_smul]
        _ = (-(m : K) * k) • ρ (∑ i : ι, B y (eStar i) • b i) (m + n) := by
              rw [rho_sum ρ hAdd hSmul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => (hSmul _ _ _).symm
        _ = (-(m : K) * k) • ρ y (m + n) := by
              rw [← eq_sum_B_eStar b eStar B hDualBasis y]
    · have hj' : n - j + m ≠ 0 := by omega
      simp only [hj, hj', ↓reduceIte, zero_smul, mul_zero, Finset.sum_const_zero]
  have hCent2' : ∀ j : ℤ,
      ∑ i : ι,
        ((if n - j + m = 0 then ((n - j : ℤ) : K) * k * B (eStar i) y else 0) •
          (1 : Module.End K V)) * ρ (b i) j =
      if j = m + n then (-(m : K) * k) • ρ y (m + n) else 0 := by
    intro j
    have heq : ∀ i : ι,
        ((if n - j + m = 0 then ((n - j : ℤ) : K) * k * B (eStar i) y else 0) •
          (1 : Module.End K V)) * ρ (b i) j =
        ρ (b i) j *
          ((if n - j + m = 0 then ((n - j : ℤ) : K) * k * B (eStar i) y else 0) •
            (1 : Module.End K V)) := by
      intro i
      simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    simp_rw [heq]
    exact hCent2 j
  have hTermNeg : ∀ j : ℤ, j < 0 →
      ∑ i : ι, (normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
        ρ y m * normalOrderTerm ρ (b i) (eStar i) n j) =
      cent j + (A j - A (j + m)) := by
    intro j hj
    have hderiv : ∀ i : ι,
        normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
          ρ y m * normalOrderTerm ρ (b i) (eStar i) n j =
        (ρ (b i) j * ρ y m - ρ y m * ρ (b i) j) * ρ (eStar i) (n - j) +
          ρ (b i) j * (ρ (eStar i) (n - j) * ρ y m - ρ y m * ρ (eStar i) (n - j)) := by
      intro i
      simp only [normalOrderTerm, hj, ↓reduceIte]
      change (ρ (b i) j * ρ (eStar i) (n - j)) * ρ y m -
        ρ y m * (ρ (b i) j * ρ (eStar i) (n - j)) = _
      noncomm_ring
    simp_rw [hderiv, hComm, add_mul, mul_add, Finset.sum_add_distrib]
    rw [hCent1 j, hCent2 j]
    have hbr : ∑ i : ι, ρ ⁅b i, y⁆ (j + m) * ρ (eStar i) (n - j) = -A (j + m) := by
      rw [sum_rho_bracket_left_eq_neg_right b eStar B hBsym hBinv hDualBasis ρ hAdd hSmul]
      have hidx : n - j = n + m - (j + m) := by ring
      simp only [A, hidx]
    have hbr2 : ∑ i : ι, ρ (b i) j * ρ ⁅eStar i, y⁆ (n - j + m) = A j := by
      have hidx : n - j + m = n + m - j := by ring
      simp only [A, hidx]
    rw [hbr, hbr2]
    simp only [cent]
    abel
  have hTermNonneg : ∀ j : ℤ, ¬ j < 0 →
      ∑ i : ι, (normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
        ρ y m * normalOrderTerm ρ (b i) (eStar i) n j) =
      cent j + (C j - C (j + m)) := by
    intro j hj
    have hderiv : ∀ i : ι,
        normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
          ρ y m * normalOrderTerm ρ (b i) (eStar i) n j =
        (ρ (eStar i) (n - j) * ρ y m - ρ y m * ρ (eStar i) (n - j)) * ρ (b i) j +
          ρ (eStar i) (n - j) * (ρ (b i) j * ρ y m - ρ y m * ρ (b i) j) := by
      intro i
      simp only [normalOrderTerm, hj, ↓reduceIte]
      change (ρ (eStar i) (n - j) * ρ (b i) j) * ρ y m -
        ρ y m * (ρ (eStar i) (n - j) * ρ (b i) j) = _
      noncomm_ring
    simp_rw [hderiv, hComm, add_mul, mul_add, Finset.sum_add_distrib]
    rw [hCent1' j, hCent2' j]
    have hbr : ∑ i : ι, ρ (eStar i) (n - j) * ρ ⁅b i, y⁆ (j + m) = -C (j + m) := by
      rw [sum_rho_bracket_right_eq_neg_left b eStar B hBsym hBinv hDualBasis ρ hAdd hSmul]
      have hidx : n - j = n + m - (j + m) := by ring
      simp only [C, hidx]
    have hbr2 : ∑ i : ι, ρ ⁅eStar i, y⁆ (n - j + m) * ρ (b i) j = C j := by
      have hidx : n - j + m = n + m - j := by ring
      simp only [C, hidx]
    rw [hbr, hbr2]
    simp only [cent]
    abel
  have hCA : ∀ j : ℤ, C j - A j = -(2 * hDual) • ρ y (m + n) := by
    intro j
    calc
      C j - A j
          = ∑ i : ι, (ρ ⁅eStar i, y⁆ (n + m - j) * ρ (b i) j -
              ρ (b i) j * ρ ⁅eStar i, y⁆ (n + m - j)) := by
            simp only [C, A, Finset.sum_sub_distrib]
      _ = ∑ i : ι, (ρ ⁅⁅eStar i, y⁆, b i⁆ (n + m - j + j) +
            (if n + m - j + j = 0 then ((n + m - j : ℤ) : K) * k * B ⁅eStar i, y⁆ (b i)
             else 0) • (1 : Module.End K V)) := by
            refine Finset.sum_congr rfl fun i _ => hComm _ _ _ _
      _ = (∑ i : ι, ρ ⁅⁅eStar i, y⁆, b i⁆ (m + n)) +
            (∑ i : ι, (if n + m = 0 then ((n + m - j : ℤ) : K) * k * B ⁅eStar i, y⁆ (b i)
             else 0) • (1 : Module.End K V)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hidx : n + m - j + j = m + n := by ring
              rw [hidx]
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hidx : n + m - j + j = n + m := by ring
              rw [hidx]
      _ = ρ (∑ i : ι, ⁅⁅eStar i, y⁆, b i⁆) (m + n) + 0 := by
            congr 1
            · rw [rho_sum ρ hAdd hSmul]
            · by_cases hnm : n + m = 0
              · simp only [if_pos hnm, ← Finset.sum_smul]
                have hzero : ∑ i : ι, ((n + m - j : ℤ) : K) * k * B ⁅eStar i, y⁆ (b i) = 0 := by
                  rw [← Finset.mul_sum,
                    sum_B_bracket_eStar_b_eq_zero b eStar B hBsym hBinv hDualBasis y, mul_zero]
                rw [hzero, zero_smul]
              · simp only [if_neg hnm, zero_smul, Finset.sum_const_zero]
      _ = -(2 * hDual) • ρ y (m + n) := by
            rw [add_zero]
            have hcas : ∑ i : ι, ⁅⁅eStar i, y⁆, b i⁆ = -(2 * hDual) • y := by
              have h1 : ∑ i : ι, ⁅⁅eStar i, y⁆, b i⁆ = -adCasimir (K := K) b eStar y := by
                simp only [adCasimir, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
                  LieAlgebra.ad_apply, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => (lie_skew ⁅eStar i, y⁆ (b i)).symm
              rw [h1, adCasimir_eq_smul b eStar B hDual hBsym hBinv hDualBasis hKill y, neg_smul]
            rw [hcas, hSmul]
  have hAvanish : ∀ j : ℤ, j ≤ -(M : ℤ) + m.natAbs → A j v = 0 := by
    intro j hj
    simp only [A, LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hge : (N₁ : ℤ) ≤ n + m - j := by omega
    rw [hN₁ ⁅eStar i, y⁆ (n + m - j) hge, map_zero]
  have hCvanish : ∀ j : ℤ, (M : ℤ) - m.natAbs ≤ j → C j v = 0 := by
    intro j hj
    simp only [C, LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hge : (N₁ : ℤ) ≤ j := by omega
    rw [hN₁ (b i) j hge, map_zero]
  have hLHS :
      sugawaraSum ρ b eStar n M (ρ y m v) - ρ y m (sugawaraSum ρ b eStar n M v) =
      (2 : K)⁻¹ • ((∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cent j v) +
        ((∑ j ∈ Finset.Icc (-(M : ℤ)) (-1), (A j v - A (j + m) v)) +
         (∑ j ∈ Finset.Icc 0 (M : ℤ), (C j v - C (j + m) v)))) := by
    have hsub :
        sugawaraSum ρ b eStar n M (ρ y m v) - ρ y m (sugawaraSum ρ b eStar n M v) =
        (2 : K)⁻¹ • ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (∑ i : ι, (normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
            ρ y m * normalOrderTerm ρ (b i) (eStar i) n j)) v := by
      simp only [sugawaraSum, LinearMap.smul_apply, map_smul, ← smul_sub, LinearMap.coe_sum,
        Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib, LinearMap.sub_apply,
        Module.End.mul_apply]
    rw [hsub]
    congr 1
    rw [sum_Icc_split _ (-(M : ℤ)) (-1) (M : ℤ) (by omega) (by omega),
      sum_Icc_split (fun j => cent j v) (-(M : ℤ)) (-1) (M : ℤ) (by omega) (by omega)]
    have hneg :
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (-1),
          (∑ i : ι, (normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
            ρ y m * normalOrderTerm ρ (b i) (eStar i) n j)) v =
        (∑ j ∈ Finset.Icc (-(M : ℤ)) (-1), cent j v) +
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (-1), (A j v - A (j + m) v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hTermNeg j (by omega), LinearMap.add_apply, LinearMap.sub_apply]
    have hpos :
        ∑ j ∈ Finset.Icc 0 (M : ℤ),
          (∑ i : ι, (normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
            ρ y m * normalOrderTerm ρ (b i) (eStar i) n j)) v =
        (∑ j ∈ Finset.Icc 0 (M : ℤ), cent j v) +
          ∑ j ∈ Finset.Icc 0 (M : ℤ), (C j v - C (j + m) v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hTermNonneg j (by omega), LinearMap.add_apply, LinearMap.sub_apply]
    have h0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [h0, hneg, hpos]
    abel
  have hCentSum :
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cent j v =
      (2 * (-(m : K) * k)) • ρ y (m + n) v := by
    have h1 : -m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have h2 : m + n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]; omega
    simp only [cent, LinearMap.add_apply, Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if j = -m then (-(m : K) * k) • ρ y (m + n) else 0) v =
        (-(m : K) * k) • ρ y (m + n) v := by
      have : ∀ j, (if j = -m then (-(m : K) * k) • ρ y (m + n) else 0) v =
          if j = -m then (-(m : K) * k) • ρ y (m + n) v else 0 := by
        intro j; split_ifs <;> simp
      simp_rw [this]
      simp [h1]
    have hs2 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if j = m + n then (-(m : K) * k) • ρ y (m + n) else 0) v =
        (-(m : K) * k) • ρ y (m + n) v := by
      have : ∀ j, (if j = m + n then (-(m : K) * k) • ρ y (m + n) else 0) v =
          if j = m + n then (-(m : K) * k) • ρ y (m + n) v else 0 := by
        intro j; split_ifs <;> simp
      simp_rw [this]
      simp [h2]
    rw [hs1, hs2, ← add_smul, ← two_mul]
  have hTele :
      (∑ j ∈ Finset.Icc (-(M : ℤ)) (-1), (A j v - A (j + m) v)) +
      (∑ j ∈ Finset.Icc 0 (M : ℤ), (C j v - C (j + m) v)) =
      -(2 * hDual * (m : K)) • ρ y (m + n) v := by
    rw [sum_Icc_shift_sub (fun j => A j v), sum_Icc_shift_sub (fun j => C j v)]
    by_cases hm : 0 ≤ m
    · have hA1 := sum_Icc_split (fun j => A j v) (-(M : ℤ)) (-(M : ℤ) + m - 1) (-1)
        (by omega) (by omega)
      have hA2 := sum_Icc_split (fun j => A j v) (-(M : ℤ) + m) (-1) (-1 + m)
        (by omega) (by omega)
      have hAzero : ∑ j ∈ Finset.Icc (-(M : ℤ)) (-(M : ℤ) + m - 1), A j v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact hAvanish j (by omega)
      have hC1 := sum_Icc_split (fun j => C j v) 0 (m - 1) (M : ℤ)
        (by omega) (by omega)
      have hC2 := sum_Icc_split (fun j => C j v) (0 + m) (M : ℤ) ((M : ℤ) + m)
        (by omega) (by omega)
      have hCzero : ∑ j ∈ Finset.Icc ((M : ℤ) + 1) ((M : ℤ) + m), C j v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact hCvanish j (by omega)
      have heq1 : -(M : ℤ) + m - 1 + 1 = -(M : ℤ) + m := by ring
      have heq2 : (-1 : ℤ) + 1 = 0 := by ring
      have heq3 : m - 1 + 1 = m := by ring
      have heq4 : (0 : ℤ) + m = m := by ring
      have heq5 : (-1 : ℤ) + m = m - 1 := by ring
      rw [heq1, hAzero, zero_add] at hA1
      rw [heq2, heq5] at hA2
      rw [heq3] at hC1
      rw [heq4, hCzero, add_zero] at hC2
      have hcomb :
          ((∑ j ∈ Finset.Icc (-(M : ℤ)) (-1), A j v) -
            ∑ j ∈ Finset.Icc (-(M : ℤ) + m) (-1 + m), A j v) +
          ((∑ j ∈ Finset.Icc 0 (M : ℤ), C j v) -
            ∑ j ∈ Finset.Icc (0 + m) ((M : ℤ) + m), C j v) =
          ∑ j ∈ Finset.Icc 0 (m - 1), (C j v - A j v) := by
        rw [heq5, heq4, hA1, hA2, hC1, hC2, Finset.sum_sub_distrib]
        abel
      rw [hcomb]
      have hterm : ∀ j : ℤ, C j v - A j v = -(2 * hDual) • ρ y (m + n) v := by
        intro j
        rw [← LinearMap.sub_apply, hCA j, LinearMap.smul_apply]
      simp_rw [hterm]
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul]
      have hcard : ((Finset.Icc (0 : ℤ) (m - 1)).card : K) = (m : K) := by
        rw [Int.card_Icc]
        have hsub : m - 1 + 1 - 0 = m := by ring
        rw [hsub]
        exact_mod_cast Int.toNat_of_nonneg hm
      rw [hcard]
      congr 1
      ring
    · have hA1 := sum_Icc_split (fun j => A j v) (-(M : ℤ)) (m - 1) (-1)
        (by omega) (by omega)
      have hA2 := sum_Icc_split (fun j => A j v) (-(M : ℤ) + m) (-(M : ℤ) - 1) (-1 + m)
        (by omega) (by omega)
      have hAzero : ∑ j ∈ Finset.Icc (-(M : ℤ) + m) (-(M : ℤ) - 1), A j v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact hAvanish j (by omega)
      have hC1 := sum_Icc_split (fun j => C j v) 0 ((M : ℤ) + m) (M : ℤ)
        (by omega) (by omega)
      have hC2 := sum_Icc_split (fun j => C j v) (0 + m) (-1) ((M : ℤ) + m)
        (by omega) (by omega)
      have hCzero : ∑ j ∈ Finset.Icc ((M : ℤ) + m + 1) (M : ℤ), C j v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact hCvanish j (by omega)
      have heq1 : -(M : ℤ) - 1 + 1 = -(M : ℤ) := by ring
      have heq2 : (-1 : ℤ) + 1 = 0 := by ring
      have heq3 : m - 1 + 1 = m := by ring
      have heq4 : (0 : ℤ) + m = m := by ring
      have heq5 : (-1 : ℤ) + m = m - 1 := by ring
      rw [heq3] at hA1
      rw [heq1, heq5, hAzero, zero_add] at hA2
      rw [hCzero, add_zero] at hC1
      rw [heq2, heq4] at hC2
      have hcomb :
          ((∑ j ∈ Finset.Icc (-(M : ℤ)) (-1), A j v) -
            ∑ j ∈ Finset.Icc (-(M : ℤ) + m) (-1 + m), A j v) +
          ((∑ j ∈ Finset.Icc 0 (M : ℤ), C j v) -
            ∑ j ∈ Finset.Icc (0 + m) ((M : ℤ) + m), C j v) =
          -(∑ j ∈ Finset.Icc m (-1), (C j v - A j v)) := by
        rw [heq5, heq4, hA1, hA2, hC1, hC2, Finset.sum_sub_distrib]
        abel
      rw [hcomb]
      have hterm : ∀ j : ℤ, C j v - A j v = -(2 * hDual) • ρ y (m + n) v := by
        intro j
        rw [← LinearMap.sub_apply, hCA j, LinearMap.smul_apply]
      simp_rw [hterm]
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul, ← neg_smul]
      have hcard : ((Finset.Icc m (-1 : ℤ)).card : K) = -(m : K) := by
        rw [Int.card_Icc]
        have hsub : (-1 : ℤ) + 1 - m = -m := by ring
        rw [hsub]
        have hnegm : 0 ≤ -m := by omega
        exact_mod_cast Int.toNat_of_nonneg hnegm
      rw [hcard]
      congr 1
      ring
  rw [hLHS, hCentSum, hTele, ← add_smul, smul_smul]
  congr 1
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  field_simp [h2]
  ring

end SugawaraConstruction

section SpecialLinearKillingForm

private lemma sl_killingForm_eq {K : Type} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n)
    (X Y : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    killingForm K (LieAlgebra.SpecialLinear.sl (Fin n) K) X Y =
      (2 * (n : K)) * Matrix.trace (X.1 * Y.1) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let slType := LieAlgebra.SpecialLinear.sl (Fin n) K
  let Tsl : slType →ₗ[K] slType :=
    (LieAlgebra.ad K slType X).comp (LieAlgebra.ad K slType Y)
  let Tmat : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M => X.1 * (Y.1 * M - M * Y.1) - (Y.1 * M - M * Y.1) * X.1
      map_add' := fun M₁ M₂ => by noncomm_ring
      map_smul' := fun c M => by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub] }
  have hTmat_apply : ∀ M : Matrix (Fin n) (Fin n) K,
      Tmat M = X.1 * (Y.1 * M - M * Y.1) - (Y.1 * M - M * Y.1) * X.1 := by
    intro M
    rfl
  have hTmat_one : Tmat (1 : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [hTmat_apply]
    simp only [mul_one, one_mul, sub_self, mul_zero, zero_mul]
  have hTmat_sl : ∀ Z : slType, Tmat Z.1 = (Tsl Z).1 := by
    intro Z
    rfl
  have htr_one : Matrix.trace (1 : Matrix (Fin n) (Fin n) K) = (n : K) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  let e : Matrix (Fin n) (Fin n) K ≃ₗ[K] slType × K :=
    { toFun := fun M =>
        (⟨M - ((n : K)⁻¹ * M.trace) • (1 : Matrix (Fin n) (Fin n) K), by
          change Matrix.trace (M - ((n : K)⁻¹ * M.trace) • (1 : Matrix (Fin n) (Fin n) K)) = 0
          rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_one]
          field_simp [hn0]
          ring⟩, M.trace)
      map_add' := fun M₁ M₂ => by
        refine Prod.ext (Subtype.ext ?_) (Matrix.trace_add M₁ M₂)
        change M₁ + M₂ - ((n : K)⁻¹ * (M₁ + M₂).trace) • 1 =
          (M₁ - ((n : K)⁻¹ * M₁.trace) • 1) + (M₂ - ((n : K)⁻¹ * M₂.trace) • 1)
        rw [Matrix.trace_add, mul_add, add_smul]
        abel
      map_smul' := fun c M => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change c • M - ((n : K)⁻¹ * (c • M).trace) • 1 =
            c • (M - ((n : K)⁻¹ * M.trace) • 1)
          rw [Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
          congr 2
          ring
        · exact Matrix.trace_smul c M
      invFun := fun p => p.1.1 + ((n : K)⁻¹ * p.2) • (1 : Matrix (Fin n) (Fin n) K)
      left_inv := fun M => by
        simp only [sub_add_cancel]
      right_inv := fun p => by
        have hp : Matrix.trace p.1.1 = 0 := p.1.2
        have htr : Matrix.trace (p.1.1 + ((n : K)⁻¹ * p.2) • (1 : Matrix (Fin n) (Fin n) K)) =
            p.2 := by
          rw [Matrix.trace_add, hp, zero_add, Matrix.trace_smul, smul_eq_mul, htr_one]
          field_simp [hn0]
        refine Prod.ext (Subtype.ext ?_) htr
        change p.1.1 + ((n : K)⁻¹ * p.2) • 1 -
            ((n : K)⁻¹ * (p.1.1 + ((n : K)⁻¹ * p.2) • 1).trace) • 1 = p.1.1
        rw [htr, add_sub_cancel_right] }
  have hconj : e.conj Tmat = LinearMap.prodMap Tsl (0 : K →ₗ[K] K) := by
    refine LinearMap.ext fun p => ?_
    rcases p with ⟨Z, c⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (e (Tmat (Z.1 + ((n : K)⁻¹ * c) • (1 : Matrix (Fin n) (Fin n) K)))).1.1 = (Tsl Z).1
      rw [map_add, map_smul, hTmat_one, smul_zero, add_zero, hTmat_sl]
      have htr : Matrix.trace (Tsl Z).1 = 0 := (Tsl Z).2
      change (Tsl Z).1 - ((n : K)⁻¹ * Matrix.trace (Tsl Z).1) • (1 : Matrix (Fin n) (Fin n) K) =
        (Tsl Z).1
      rw [htr, mul_zero, zero_smul, sub_zero]
    · change Matrix.trace (Tmat (Z.1 + ((n : K)⁻¹ * c) • (1 : Matrix (Fin n) (Fin n) K))) = 0
      rw [map_add, map_smul, hTmat_one, smul_zero, add_zero, hTmat_sl]
      exact (Tsl Z).2
  have htr_eq : LinearMap.trace K slType Tsl = LinearMap.trace K (Matrix (Fin n) (Fin n) K) Tmat := by
    have h1 := LinearMap.trace_conj' Tmat e
    rw [hconj] at h1
    have h2 := LinearMap.congr_fun (LinearMap.trace_prodMap K slType K) (Tsl, (0 : K →ₗ[K] K))
    simp only [LinearMap.comp_apply, LinearMap.prodMapLinear_apply, LinearMap.prodMap_apply,
      LinearMap.coprod_apply, LinearMap.id_apply, map_zero, add_zero] at h2
    rw [← h2, h1]
  have htr_mat :
      LinearMap.trace K (Matrix (Fin n) (Fin n) K) Tmat =
      (2 * (n : K)) * Matrix.trace (X.1 * Y.1) := by
    rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K (Fin n) (Fin n)) Tmat, Matrix.trace]
    have hrepr : ∀ (M : Matrix (Fin n) (Fin n) K) (p : Fin n × Fin n),
        (Matrix.stdBasis K (Fin n) (Fin n)).repr M p = M p.1 p.2 := by
      intro M p
      simp [Matrix.stdBasis]
    have hdiag : ∀ p : Fin n × Fin n,
        Matrix.diag (LinearMap.toMatrix (Matrix.stdBasis K (Fin n) (Fin n))
          (Matrix.stdBasis K (Fin n) (Fin n)) Tmat) p =
        (X.1 * Y.1) p.1 p.1 - X.1 p.1 p.1 * Y.1 p.2 p.2 -
          Y.1 p.1 p.1 * X.1 p.2 p.2 + (Y.1 * X.1) p.2 p.2 := by
      intro ⟨i, j⟩
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, Matrix.stdBasis_eq_single]
      rw [hTmat_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul,
        mul_one, one_mul, mul_zero, zero_mul, and_true, true_and, ite_and, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h1 : (∑ k : Fin n, X.1 i k * Y.1 k i) = (X.1 * Y.1) i i := rfl
      have h2 : (∑ k : Fin n, Y.1 j k * X.1 k j) = (Y.1 * X.1) j j := rfl
      rw [h1, h2]
      ring
    simp_rw [hdiag]
    rw [Fintype.sum_prod_type]
    have hXtr : ∑ i : Fin n, X.1 i i = 0 := X.2
    have hYtr : ∑ j : Fin n, Y.1 j j = 0 := Y.2
    have hsum1 : ∑ i : Fin n, ∑ _j : Fin n, (X.1 * Y.1) i i =
        (n : K) * Matrix.trace (X.1 * Y.1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
    have hsum2 : ∑ i : Fin n, ∑ j : Fin n, X.1 i i * Y.1 j j = 0 := by
      simp only [← Finset.mul_sum, hYtr, mul_zero, Finset.sum_const_zero]
    have hsum3 : ∑ i : Fin n, ∑ j : Fin n, Y.1 i i * X.1 j j = 0 := by
      simp only [← Finset.mul_sum, hXtr, mul_zero, Finset.sum_const_zero]
    have hsum4 : ∑ _i : Fin n, ∑ j : Fin n, (Y.1 * X.1) j j =
        (n : K) * Matrix.trace (X.1 * Y.1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htrYX : ∑ j : Fin n, (Y.1 * X.1) j j = Matrix.trace (Y.1 * X.1) := rfl
      rw [htrYX, Matrix.trace_mul_comm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, hsum2, hsum3, hsum4]
    ring
  rw [killingForm_apply_apply]
  exact htr_eq.trans htr_mat

end SpecialLinearKillingForm

end OMA.P_mo_204165

theorem OMA.solution : type_of% @OMA.S_mo_204165.main := by
  refine ⟨?_, ?_⟩
  · intro K L ι _ _ _ _ _ _ b eStar B hDual hBsym hBinv hDualBasis hKill
    refine ⟨?_, ?_⟩
    · exact OMA.P_mo_204165.adCasimir_eq_smul b eStar B hDual hBsym hBinv hDualBasis hKill
    · intro V _ _ k ρ hAdd hSmul hComm hSmooth
      have hSug := OMA.P_mo_204165.sugawara_comm_eq b eStar B hDual hBsym hBinv hDualBasis hKill
        k ρ hAdd hSmul hComm hSmooth
      refine ⟨OMA.P_mo_204165.sugawara_stabilizes b eStar ρ hSmooth, hSug, ?_, ?_⟩
      · intro hne n m y v
        obtain ⟨M₀, hM₀⟩ := hSug n m y v
        refine ⟨M₀, fun M hM => ?_⟩
        dsimp only
        rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, hM₀ M hM, smul_smul]
        congr 1
        field_simp [hne]
      · intro hcrit n m y v
        obtain ⟨M₀, hM₀⟩ := hSug n m y v
        refine ⟨M₀, fun M hM => ?_⟩
        have hdiff := hM₀ M hM
        rw [hcrit, neg_add_cancel, zero_mul, neg_zero, zero_smul] at hdiff
        exact sub_eq_zero.mp hdiff
  · intro K _ _ n hn X Y
    exact OMA.P_mo_204165.sl_killingForm_eq n hn X Y
