import OMAStatements.S_mo_387043
import Mathlib

/-!
# Proof for MathOverflow 387043

Source: https://mathoverflow.net/questions/387043

We prove the equivalence in `OMA.S_mo_387043.main` by diagonalizing `A = U D_A U*` and
`B = V D_B V*` via `Matrix.IsHermitian.spectral_theorem`. Defining `W = U* V` and
`M(t) = exp((t/2) D_A) W exp((t/2) D_B)`, unitary conjugation invariance and the C*-identity
`‖M* M‖ = ‖M‖²` in the `L2Operator` norm yield
`‖exp((t/2) B) exp(t A) exp((t/2) B)‖ = ‖M(t)‖²`, while `M(t) i j = exp((t/2)(α_i + β_j)) W i j`.
If `α_i + β_j ≤ 0` whenever `W i j ≠ 0`, every entry of `M(t)` has modulus at most `1` for
`t ≥ 0`, giving `‖M(t)‖² ≤ n²`; conversely, uniform boundedness forces `|M(t) i j|² ≤ C` for all
`t ≥ 0`, preventing `α_i + β_j > 0` whenever `W i j ≠ 0`.
-/

namespace OMA.P_mo_387043

open Matrix NormedSpace WithLp
open scoped Matrix.Norms.L2Operator

private lemma exp_pi_real {n : ℕ} (v : Fin n → ℝ) :
    exp v = fun i => Real.exp (v i) := by
  ext i
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum (𝕂 := ℝ), exp_eq_tsum (𝕂 := ℝ)]
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (v ^ k))) := by
    rw [Pi.summable]
    intro j
    simpa [div_eq_inv_mul, smul_eq_mul, mul_comm] using Real.summable_pow_div_factorial (v j)
  dsimp only
  rw [tsum_apply hsum]
  simp [Pi.pow_apply, smul_eq_mul]

private lemma unitary_l2_norm_le_one {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ =
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self]
    have hmul : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [hmul]
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by norm_num
  nlinarith [norm_nonneg (U : Matrix (Fin n) (Fin n) ℝ)]

private lemma unitary_conj_l2_norm {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖(V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)‖ = ‖X‖ := by
  have hV := unitary_l2_norm_le_one V
  have hVs := unitary_l2_norm_le_one (star V)
  change ‖(star V : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 at hVs
  refine le_antisymm ?_ ?_
  · calc ‖(V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)‖
        ≤ ‖(V : Matrix (Fin n) (Fin n) ℝ) * X‖ * ‖star (V : Matrix (Fin n) (Fin n) ℝ)‖ :=
          l2_opNorm_mul _ _
      _ ≤ (‖(V : Matrix (Fin n) (Fin n) ℝ)‖ * ‖X‖) * ‖star (V : Matrix (Fin n) (Fin n) ℝ)‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖X‖) * 1 := by gcongr
      _ = ‖X‖ := by ring
  · have heq : X = star (V : Matrix (Fin n) (Fin n) ℝ) *
        ((V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)) *
        (V : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [← mul_assoc]
      rw [Unitary.coe_star_mul_self V, one_mul, mul_assoc, Unitary.coe_star_mul_self V, mul_one]
    calc ‖X‖ = ‖star (V : Matrix (Fin n) (Fin n) ℝ) *
          ((V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)) *
          (V : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [← heq]
      _ ≤ ‖star (V : Matrix (Fin n) (Fin n) ℝ) *
          ((V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ))‖ *
          ‖(V : Matrix (Fin n) (Fin n) ℝ)‖ := l2_opNorm_mul _ _
      _ ≤ (‖star (V : Matrix (Fin n) (Fin n) ℝ)‖ *
          ‖(V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)‖) *
          ‖(V : Matrix (Fin n) (Fin n) ℝ)‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖(V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)‖) * 1 := by gcongr
      _ = ‖(V : Matrix (Fin n) (Fin n) ℝ) * X * star (V : Matrix (Fin n) (Fin n) ℝ)‖ := by ring

private lemma l2_opNorm_le_of_abs_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : ‖M‖ ≤ (n : ℝ) := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n) fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  have hrow : ∀ i : Fin n, ‖(toEuclideanCLM (𝕜 := ℝ) M x) i‖ ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    intro i
    have hi : (toEuclideanCLM (𝕜 := ℝ) M x) i = ∑ j : Fin n, M i j * x j := by
      simp [Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, hi]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => x j)
    have h1 : (∑ j : Fin n, M i j ^ 2) ≤ (n : ℝ) := by
      calc (∑ j : Fin n, M i j ^ 2)
          ≤ ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            nlinarith [abs_le.mp (hM i j)]
        _ = (n : ℝ) := by simp
    have hx : (∑ j : Fin n, x j ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hx] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  calc (∑ i : Fin n, ‖(toEuclideanCLM (𝕜 := ℝ) M x) i‖ ^ 2)
      ≤ ∑ _i : Fin n, (n : ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (n : ℝ) ^ 2 * ‖x‖ ^ 2 := by simp; ring

private lemma abs_entry_le_l2_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let x : EuclideanSpace ℝ (Fin n) := toLp 2 (Pi.single j (1 : ℝ))
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, Pi.single_apply]
    nlinarith [norm_nonneg x]
  have h1 : |M i j| = ‖(toEuclideanCLM (𝕜 := ℝ) M x) i‖ := by
    simp [x, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have h2 : ‖(toEuclideanCLM (𝕜 := ℝ) M x) i‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) M x‖ :=
    PiLp.norm_apply_le _ i
  have h3 : ‖toEuclideanCLM (𝕜 := ℝ) M x‖ ≤ ‖M‖ * ‖x‖ := by
    rw [cstar_norm_def]
    exact (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x
  rw [hx, mul_one] at h3
  exact le_trans (le_of_eq h1) (le_trans h2 h3)

private lemma exp_smul_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (t : ℝ) :
    exp (t • A) = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => Real.exp (t * hA.eigenvalues i)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let uA : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨U, star U, Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩
  have hU_inv : U⁻¹ = star U := (Matrix.coe_units_inv uA).symm
  have hspec : A = U * diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsmul : t • A = U * diagonal (fun i => t * hA.eigenvalues i) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hspec]
    ext i j
    simp [U, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum]
    ring
  rw [hsmul, Matrix.exp_conj U _ ⟨uA, rfl⟩, Matrix.exp_diagonal, exp_pi_real, hU_inv]

private theorem mo_387043_proof : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  let W : Matrix (Fin n) (Fin n) ℝ := star U * V
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) * W *
      diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j))
  have hM_entry : ∀ t i j, M t i j =
      Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) * W i j := by
    intro t i j
    simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_add, Real.exp_add]
    ring
  have hnorm_eq : ∀ t : ℝ,
      ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ = ‖M t‖ ^ 2 := by
    intro t
    rw [exp_smul_hermitian hB (t / 2), exp_smul_hermitian hA t]
    have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hstarV : star V * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    have hdiag_t : diagonal (fun i => Real.exp (t * hA.eigenvalues i)) =
        diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) *
        diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [← Real.exp_add]
        ring_nf
      · simp [hij]
    have hMstar : (M t)ᴴ * M t =
        diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) * star V * U *
        diagonal (fun i => Real.exp (t * hA.eigenvalues i)) * star U * V *
        diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) := by
      have hMd : (M t)ᴴ =
          diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) * (star V * U) *
          diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) := by
        simp only [M, W, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, star_trivial,
          mul_assoc]
        have hV1 : Vᴴ = star V := rfl
        have hU1 : (star U)ᴴ = U := star_star U
        rw [hV1, hU1]
      rw [hMd, hdiag_t]
      dsimp only [M, W]
      simp only [mul_assoc]
    have hexpr : V * diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) * star V *
        (U * diagonal (fun i => Real.exp (t * hA.eigenvalues i)) * star U) *
        (V * diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) * star V) =
        V * ((M t)ᴴ * M t) * star V := by
      rw [hMstar]
      simp only [mul_assoc]
    change ‖V * diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) * star V *
        (U * diagonal (fun i => Real.exp (t * hA.eigenvalues i)) * star U) *
        (V * diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) * star V)‖ = ‖M t‖ ^ 2
    rw [hexpr, unitary_conj_l2_norm hB.eigenvectorUnitary, l2_opNorm_conjTranspose_mul_self, sq]
  constructor
  · rintro ⟨C, hC⟩ i j hij
    by_contra hpos
    push Not at hpos
    have hle : ∀ t : ℝ, 0 ≤ t → (M t i j) ^ 2 ≤ C := fun t ht => by
      have habs := abs_entry_le_l2_opNorm (M t) i j
      have hsq : (M t i j) ^ 2 ≤ ‖M t‖ ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (M t i j)]) habs
      exact le_trans hsq (by rw [← hnorm_eq t]; exact hC t ht)
    have hWpos : 0 < W i j ^ 2 := sq_pos_of_ne_zero hij
    have hCpos : 0 ≤ C := le_trans (sq_nonneg _) (hle 0 le_rfl)
    obtain ⟨t₀, ht₀⟩ := (Filter.tendsto_atTop.mp Real.tendsto_exp_atTop
      ((C + 1) / W i j ^ 2 + 1)).exists
    have ht₀_lt : (C + 1) / W i j ^ 2 < Real.exp t₀ := by
      linarith [ht₀]
    have hsum_pos : 0 < hA.eigenvalues i + hB.eigenvalues j := hpos
    let t := max 0 (t₀ / (hA.eigenvalues i + hB.eigenvalues j))
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have h_arg : t₀ ≤ t * (hA.eigenvalues i + hB.eigenvalues j) := by
      have ht_ge : t₀ / (hA.eigenvalues i + hB.eigenvalues j) ≤ t := le_max_right _ _
      calc t₀ = (t₀ / (hA.eigenvalues i + hB.eigenvalues j)) *
            (hA.eigenvalues i + hB.eigenvalues j) := by
            field_simp [hsum_pos.ne']
        _ ≤ t * (hA.eigenvalues i + hB.eigenvalues j) :=
            mul_le_mul_of_nonneg_right ht_ge hsum_pos.le
    have hexp_sq : (Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))) ^ 2 =
        Real.exp (t * (hA.eigenvalues i + hB.eigenvalues j)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hgt : C < (M t i j) ^ 2 := by
      rw [hM_entry t i j, mul_pow, hexp_sq]
      have hexp_gt : (C + 1) / W i j ^ 2 < Real.exp (t * (hA.eigenvalues i + hB.eigenvalues j)) :=
        lt_of_lt_of_le ht₀_lt (Real.exp_le_exp.mpr h_arg)
      have hmul := (div_lt_iff₀ hWpos).mp hexp_gt
      linarith
    linarith [hle t ht_nonneg]
  · intro hspec
    refine ⟨(n : ℝ) ^ 2, fun t ht => ?_⟩
    rw [hnorm_eq t]
    have hW_entry : ∀ i j, |W i j| ≤ 1 := by
      intro i j
      have hWu : W ∈ Matrix.unitaryGroup (Fin n) ℝ :=
        Submonoid.mul_mem _ (Unitary.star_mem hA.eigenvectorUnitary.2) hB.eigenvectorUnitary.2
      simpa using entry_norm_bound_of_unitary hWu i j
    have hM_le : ∀ i j, |M t i j| ≤ 1 := by
      intro i j
      rw [hM_entry t i j, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hij : W i j = 0
      · simp [hij]
      · have hle0 := hspec i j hij
        have hexp : Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hle0)
        calc Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) * |W i j|
            ≤ 1 * 1 := mul_le_mul hexp (hW_entry i j) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hnormM := l2_opNorm_le_of_abs_le_one (M t) hM_le
    exact sq_le_sq' (by linarith [norm_nonneg (M t), Nat.cast_nonneg (α := ℝ) n]) hnormM

end OMA.P_mo_387043

open OMA.P_mo_387043

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := mo_387043_proof
