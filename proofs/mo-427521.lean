import OMAStatements.S_mo_427521

/-!
# Proof for MathOverflow 427521

Proves `OMA.S_mo_427521.main`: the `N × N` matrix `A k n = ∫ x in [0, 1], f(x) (x + k)^n dx`
factors as `A = V * U`, where `V = Matrix.vandermonde (fun k : Fin N => (k.val : ℝ))` and `U`
is upper triangular with `(j, n)`-entry `(n.choose j : ℝ) * ∫ x in [0, 1], f(x) x^(n - j) dx`.
Its diagonal entries are all `∫ x in [0, 1], f(x) dx`, so `det U = (∫ f)^N` and `det A = (∫ f)^N * det V`.
-/

namespace OMA.P_mo_427521

open MeasureTheory Set

private noncomputable def upperMoments (f : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j n =>
    (Nat.choose n.val j.val : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j.val)

private lemma upperMoments_isUpperTriangular (f : ℝ → ℝ) (N : ℕ) :
    (upperMoments f N).IsUpperTriangular := by
  intro j n hnj
  have hlt : n.val < j.val := hnj
  simp [upperMoments, Nat.choose_eq_zero_of_lt hlt]

private lemma det_upperMoments (f : ℝ → ℝ) (N : ℕ) :
    (upperMoments f N).det = (∫ x in Icc (0 : ℝ) 1, f x) ^ N := by
  rw [Matrix.det_of_isUpperTriangular (upperMoments_isUpperTriangular f N)]
  simp [upperMoments]

private lemma integrableOn_mul_pow {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (m : ℕ) :
    IntegrableOn (fun x => f x * x ^ m) (Icc (0 : ℝ) 1) := by
  refine hf.mul_bdd (c := 1) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  exact pow_le_one₀ (abs_nonneg x) habs

private lemma vandermonde_mul_upperMoments (f : ℝ → ℝ)
    (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (N : ℕ) :
    Matrix.vandermonde (fun k : Fin N => (k.val : ℝ)) * upperMoments f N =
      fun k n => ∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val := by
  ext k n
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, upperMoments, Matrix.of_apply]
  have hrange :
      ∑ j : Fin N, (k.val : ℝ) ^ j.val *
          ((Nat.choose n.val j.val : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j.val)) =
        ∑ j ∈ Finset.range N, (k.val : ℝ) ^ j *
          ((Nat.choose n.val j : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j)) :=
    (Finset.sum_range (fun j => (k.val : ℝ) ^ j *
      ((Nat.choose n.val j : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j)))).symm
  rw [hrange]
  have hsub :
      ∑ j ∈ Finset.range N, (k.val : ℝ) ^ j *
          ((Nat.choose n.val j : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j)) =
        ∑ j ∈ Finset.range (n.val + 1), (k.val : ℝ) ^ j *
          ((Nat.choose n.val j : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j)) := by
    refine (Finset.sum_subset (Finset.range_mono n.isLt) fun j _ hj => ?_).symm
    have hlt : n.val < j := by
      simpa [Finset.mem_range, not_lt] using hj
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hsub]
  have hpull :
      ∑ j ∈ Finset.range (n.val + 1), (k.val : ℝ) ^ j *
          ((Nat.choose n.val j : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j)) =
        ∑ j ∈ Finset.range (n.val + 1),
          ∫ x in Icc (0 : ℝ) 1, ((k.val : ℝ) ^ j * (Nat.choose n.val j : ℝ)) *
            (f x * x ^ (n.val - j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← integral_const_mul]
  rw [hpull, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    calc
      ∑ j ∈ Finset.range (n.val + 1),
          ((k.val : ℝ) ^ j * (Nat.choose n.val j : ℝ)) * (f x * x ^ (n.val - j))
          = f x * ∑ j ∈ Finset.range (n.val + 1),
              (k.val : ℝ) ^ j * x ^ (n.val - j) * (Nat.choose n.val j : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = f x * ((k.val : ℝ) + x) ^ n.val := by rw [← add_pow]
      _ = f x * (x + (k.val : ℝ)) ^ n.val := by rw [add_comm]
  · intro j _
    exact (integrableOn_mul_pow hf (n.val - j)).const_mul _

end OMA.P_mo_427521

/-- Proves `OMA.S_mo_427521.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N A
  have hA : A = Matrix.vandermonde (fun k : Fin N => (k.val : ℝ)) *
      OMA.P_mo_427521.upperMoments f N :=
    (OMA.P_mo_427521.vandermonde_mul_upperMoments f hf N).symm
  rw [hA, Matrix.det_mul, Matrix.det_vandermonde, OMA.P_mo_427521.det_upperMoments, mul_comm]
