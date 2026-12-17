import OMAStatements.S_mo_86444
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace OMA.S_mo_86444

open scoped Matrix

/-! ### Section 1: Non-backtracking Hecke / Chebyshev polynomials and Ramanujan bound -/

private def chebP (l : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k + 2 => x * chebP l x (k + 1) - (l : ℝ) * chebP l x k

private def cyclicPoly (l : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | 2 => x * x - ((l : ℝ) + 1)
  | k + 3 => x * cyclicPoly l x (k + 2) - (l : ℝ) * cyclicPoly l x (k + 1)

private lemma cyclicPoly_eq_chebP_sub (l : ℕ) (x : ℝ) :
    ∀ k : ℕ, 2 ≤ k → cyclicPoly l x k = chebP l x k - chebP l x (k - 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      match k with
      | 0 => omega
      | 1 => omega
      | 2 =>
          simp only [cyclicPoly, chebP, Nat.sub_self]
          ring
      | 3 =>
          simp only [cyclicPoly, chebP, show (3 : ℕ) - 2 = 1 by rfl]
          ring
      | k + 4 =>
          have h1 := ih (k + 3) (by omega) (by omega)
          have h2 := ih (k + 2) (by omega) (by omega)
          simp only [cyclicPoly, chebP, show k + 4 - 2 = k + 2 by omega] at h1 h2 ⊢
          rw [h1, h2]
          simp only [show k + 3 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega]
          ring

private lemma chebP_at_two_sqrt (l : ℕ) :
    ∀ k : ℕ, chebP l (2 * Real.sqrt (l : ℝ)) k = ((k + 1 : ℕ) : ℝ) * (Real.sqrt (l : ℝ)) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp [chebP]
      | 1 => simp [chebP]
      | k + 2 =>
          have h1 := ih (k + 1) (by omega)
          have h0 := ih k (by omega)
          simp only [chebP, h1, h0]
          have hsq : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg l)
          push_cast
          calc
            2 * Real.sqrt (l : ℝ) * (((k : ℝ) + 1 + 1) * (Real.sqrt (l : ℝ)) ^ (k + 1)) -
                (l : ℝ) * (((k : ℝ) + 1) * (Real.sqrt (l : ℝ)) ^ k)
                = (2 * (Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)) * ((k : ℝ) + 2) -
                    (l : ℝ) * ((k : ℝ) + 1)) * (Real.sqrt (l : ℝ)) ^ k := by ring
            _ = (2 * (l : ℝ) * ((k : ℝ) + 2) - (l : ℝ) * ((k : ℝ) + 1)) * (Real.sqrt (l : ℝ)) ^ k := by
                  rw [hsq]
            _ = ((k : ℝ) + 2 + 1) * ((l : ℝ) * (Real.sqrt (l : ℝ)) ^ k) := by ring
            _ = ((k : ℝ) + 2 + 1) * ((Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)) * (Real.sqrt (l : ℝ)) ^ k) := by
                  rw [hsq]
            _ = ((k : ℝ) + 2 + 1) * (Real.sqrt (l : ℝ)) ^ (k + 2) := by ring

private lemma chebP_at_neg_two_sqrt (l : ℕ) :
    ∀ k : ℕ, chebP l (-(2 * Real.sqrt (l : ℝ))) k =
      (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (Real.sqrt (l : ℝ)) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp [chebP]
      | 1 => simp [chebP]
      | k + 2 =>
          have h1 := ih (k + 1) (by omega)
          have h0 := ih k (by omega)
          simp only [chebP, h1, h0]
          have hsq : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg l)
          push_cast
          calc
            -(2 * Real.sqrt (l : ℝ)) * ((-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1 + 1) * (Real.sqrt (l : ℝ)) ^ (k + 1)) -
                (l : ℝ) * ((-1 : ℝ) ^ k * ((k : ℝ) + 1) * (Real.sqrt (l : ℝ)) ^ k)
                = (-1 : ℝ) ^ k * (2 * (Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)) * ((k : ℝ) + 2) -
                    (l : ℝ) * ((k : ℝ) + 1)) * (Real.sqrt (l : ℝ)) ^ k := by ring
            _ = (-1 : ℝ) ^ k * (2 * (l : ℝ) * ((k : ℝ) + 2) - (l : ℝ) * ((k : ℝ) + 1)) * (Real.sqrt (l : ℝ)) ^ k := by
                  rw [hsq]
            _ = (-1 : ℝ) ^ (k + 2) * ((k : ℝ) + 2 + 1) * ((l : ℝ) * (Real.sqrt (l : ℝ)) ^ k) := by ring
            _ = (-1 : ℝ) ^ (k + 2) * ((k : ℝ) + 2 + 1) *
                  ((Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)) * (Real.sqrt (l : ℝ)) ^ k) := by
                  rw [hsq]
            _ = (-1 : ℝ) ^ (k + 2) * ((k : ℝ) + 2 + 1) * (Real.sqrt (l : ℝ)) ^ (k + 2) := by ring

private lemma chebP_cos (l : ℕ) (θ : ℝ) :
    ∀ k : ℕ, chebP l (2 * Real.sqrt (l : ℝ) * Real.cos θ) k * Real.sin θ =
      (Real.sqrt (l : ℝ)) ^ k * Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp [chebP]
      | 1 =>
          simp only [chebP, pow_one]
          push_cast
          rw [Real.sin_two_mul]
          ring
      | k + 2 =>
          have h1 := ih (k + 1) (by omega)
          have h0 := ih k (by omega)
          simp only [chebP]
          have hsq : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg l)
          have htrig : 2 * Real.cos θ * Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
              Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
              Real.sin (((k + 3 : ℕ) : ℝ) * θ) := by
            have ha : Real.sin (((k + 3 : ℕ) : ℝ) * θ) =
                Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ +
                Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := by
              rw [show (((k + 3 : ℕ) : ℝ) * θ) = (((k + 2 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
                  Real.sin_add]
            have hb : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
                Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ -
                Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := by
              rw [show (((k + 1 : ℕ) : ℝ) * θ) = (((k + 2 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
                  Real.sin_sub]
            linarith
          calc
            (2 * Real.sqrt (l : ℝ) * Real.cos θ *
                chebP l (2 * Real.sqrt (l : ℝ) * Real.cos θ) (k + 1) -
                (l : ℝ) * chebP l (2 * Real.sqrt (l : ℝ) * Real.cos θ) k) * Real.sin θ
                = 2 * Real.sqrt (l : ℝ) * Real.cos θ *
                    (chebP l (2 * Real.sqrt (l : ℝ) * Real.cos θ) (k + 1) * Real.sin θ) -
                  (l : ℝ) * (chebP l (2 * Real.sqrt (l : ℝ) * Real.cos θ) k * Real.sin θ) := by
                    ring
            _ = 2 * Real.sqrt (l : ℝ) * Real.cos θ *
                    ((Real.sqrt (l : ℝ)) ^ (k + 1) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) -
                  (l : ℝ) * ((Real.sqrt (l : ℝ)) ^ k * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
                    rw [h1, h0]
            _ = (Real.sqrt (l : ℝ)) ^ (k + 2) *
                  (2 * Real.cos θ * Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
                    Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
                    have hpow1 : Real.sqrt (l : ℝ) * (Real.sqrt (l : ℝ)) ^ (k + 1) =
                        (Real.sqrt (l : ℝ)) ^ (k + 2) := by ring
                    have hpow2 : (l : ℝ) * (Real.sqrt (l : ℝ)) ^ k =
                        (Real.sqrt (l : ℝ)) ^ (k + 2) := by
                      calc
                        (l : ℝ) * (Real.sqrt (l : ℝ)) ^ k
                            = (Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ)) * (Real.sqrt (l : ℝ)) ^ k := by
                              rw [hsq]
                        _ = (Real.sqrt (l : ℝ)) ^ (k + 2) := by ring
                    calc
                      2 * Real.sqrt (l : ℝ) * Real.cos θ *
                          ((Real.sqrt (l : ℝ)) ^ (k + 1) * Real.sin (((k + 2 : ℕ) : ℝ) * θ)) -
                        (l : ℝ) * ((Real.sqrt (l : ℝ)) ^ k * Real.sin (((k + 1 : ℕ) : ℝ) * θ))
                          = 2 * (Real.sqrt (l : ℝ) * (Real.sqrt (l : ℝ)) ^ (k + 1)) * Real.cos θ *
                              Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
                            ((l : ℝ) * (Real.sqrt (l : ℝ)) ^ k) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
                              ring
                      _ = (Real.sqrt (l : ℝ)) ^ (k + 2) *
                            (2 * Real.cos θ * Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
                              Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
                              rw [hpow1, hpow2]; ring
            _ = (Real.sqrt (l : ℝ)) ^ (k + 2) * Real.sin (((k + 3 : ℕ) : ℝ) * θ) := by
                    rw [htrig]

private lemma abs_sin_nat_mul_le (θ : ℝ) :
    ∀ n : ℕ, |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show (((n + 1 : ℕ) : ℝ) * θ) = (n : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
      have h1 : |Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ| ≤
          |Real.sin ((n : ℝ) * θ) * Real.cos θ| + |Real.cos ((n : ℝ) * θ) * Real.sin θ| :=
        abs_add_le _ _
      rw [abs_mul, abs_mul] at h1
      have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hc2 : |Real.cos ((n : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((n : ℝ) * θ)| :=
        mul_le_of_le_one_right (abs_nonneg _) hc1
      have h3 : |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| ≤ |Real.sin θ| :=
        mul_le_of_le_one_left (abs_nonneg _) hc2
      push_cast
      linarith

private lemma abs_chebP_le {l : ℕ} (hl : 2 ≤ l) {x : ℝ} (hx : |x| ≤ 2 * Real.sqrt (l : ℝ))
    (k : ℕ) :
    |chebP l x k| ≤ ((k + 1 : ℕ) : ℝ) * (Real.sqrt (l : ℝ)) ^ k := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hl_pos
  have h2sq_pos : 0 < 2 * Real.sqrt (l : ℝ) := by positivity
  by_cases hpos : x = 2 * Real.sqrt (l : ℝ)
  · rw [hpos, chebP_at_two_sqrt]
    rw [abs_of_nonneg (by positivity)]
  · by_cases hneg : x = -(2 * Real.sqrt (l : ℝ))
    · rw [hneg, chebP_at_neg_two_sqrt, abs_mul, abs_mul]
      simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul,
                 abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
                 abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt (l : ℝ)) ^ k), le_refl]
    · have hlt : |x| < 2 * Real.sqrt (l : ℝ) := by
        rcases lt_or_eq_of_le hx with h | h
        · exact h
        · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
          · exact absurd rfl hpos
          · exact absurd rfl hneg
      let t : ℝ := x / (2 * Real.sqrt (l : ℝ))
      have ht_abs : |t| < 1 := by
        dsimp [t]
        rw [abs_div, abs_of_pos h2sq_pos, div_lt_one h2sq_pos]
        exact hlt
      have ht_lo : -1 < t := (abs_lt.mp ht_abs).1
      have ht_hi : t < 1 := (abs_lt.mp ht_abs).2
      let θ : ℝ := Real.arccos t
      have hθ_pos : 0 < θ := Real.arccos_pos.mpr ht_hi
      have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr ht_lo
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hx_eq : x = 2 * Real.sqrt (l : ℝ) * Real.cos θ := by
        dsimp [θ]
        rw [Real.cos_arccos ht_lo.le ht_hi.le]
        dsimp [t]
        field_simp [h2sq_pos.ne']
      have hmul := chebP_cos l θ k
      rw [← hx_eq] at hmul
      have habs : |chebP l x k| * Real.sin θ ≤
          (((k + 1 : ℕ) : ℝ) * (Real.sqrt (l : ℝ)) ^ k) * Real.sin θ := by
        calc
          |chebP l x k| * Real.sin θ = |chebP l x k * Real.sin θ| := by
            rw [abs_mul, abs_of_pos hsin_pos]
          _ = |(Real.sqrt (l : ℝ)) ^ k * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
            rw [hmul]
          _ = (Real.sqrt (l : ℝ)) ^ k * |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (Real.sqrt (l : ℝ)) ^ k * (((k + 1 : ℕ) : ℝ) * |Real.sin θ|) := by
            gcongr
            exact abs_sin_nat_mul_le θ (k + 1)
          _ = (((k + 1 : ℕ) : ℝ) * (Real.sqrt (l : ℝ)) ^ k) * Real.sin θ := by
            rw [abs_of_pos hsin_pos]; ring
      exact le_of_mul_le_mul_right habs hsin_pos

private lemma abs_cyclicPoly_le {l : ℕ} (hl : 2 ≤ l) {x : ℝ} (hx : |x| ≤ 2 * Real.sqrt (l : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    |cyclicPoly l x k| ≤ 2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa [cyclicPoly] using hx
  · have hk2 : 2 ≤ k := by omega
    rw [cyclicPoly_eq_chebP_sub l x k hk2]
    have h1 := abs_chebP_le hl hx k
    have h2 := abs_chebP_le hl hx (k - 2)
    have hsq_ge : (1 : ℝ) ≤ Real.sqrt (l : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ l))
    have hpow_le : (Real.sqrt (l : ℝ)) ^ (k - 2) ≤ (Real.sqrt (l : ℝ)) ^ k :=
      pow_le_pow_right₀ hsq_ge (Nat.sub_le k 2)
    have htri : |chebP l x k - chebP l x (k - 2)| ≤ |chebP l x k| + |chebP l x (k - 2)| :=
      abs_sub _ _
    have hsub_cast : (((k - 2 + 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
      have : k - 2 + 1 = k - 1 := by omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h2' : |chebP l x (k - 2)| ≤ ((k : ℝ) - 1) * (Real.sqrt (l : ℝ)) ^ k := by
      calc
        |chebP l x (k - 2)| ≤ (((k - 2 + 1 : ℕ) : ℝ)) * (Real.sqrt (l : ℝ)) ^ (k - 2) := h2
        _ = ((k : ℝ) - 1) * (Real.sqrt (l : ℝ)) ^ (k - 2) := by rw [hsub_cast]
        _ ≤ ((k : ℝ) - 1) * (Real.sqrt (l : ℝ)) ^ k := by
          gcongr
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
    push_cast at h1
    linarith

private lemma cyclicPoly_at_deg (l : ℕ) :
    ∀ k : ℕ, 1 ≤ k → cyclicPoly l ((l : ℝ) + 1) k = (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      match k with
      | 0 => omega
      | 1 => simp [cyclicPoly]
      | 2 => simp [cyclicPoly]; ring
      | k + 3 =>
          have h2 := ih (k + 2) (by omega) (by omega)
          have h1 := ih (k + 1) (by omega) (by omega)
          simp only [cyclicPoly, h2, h1, show k + 2 - 1 = k + 1 by omega,
                     show k + 1 - 1 = k by omega, show k + 3 - 1 = k + 2 by omega]
          ring

/-! ### Section 2: Matrix conjugation, row sums, and eigenvector action -/

private lemma cyclicIsogenyMat_mulVec_eigen {h : ℕ} (l : ℕ) (M : Matrix (Fin h) (Fin h) ℝ)
    (v : Fin h → ℝ) (c : ℝ) (hv : M *ᵥ v = c • v) :
    ∀ k : ℕ, cyclicIsogenyMat l M k *ᵥ v = cyclicPoly l c k • v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp [cyclicIsogenyMat, cyclicPoly]
      | 1 => simpa [cyclicIsogenyMat, cyclicPoly] using hv
      | 2 =>
          simp only [cyclicIsogenyMat, cyclicPoly, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
                     Matrix.smul_mulVec, Matrix.one_mulVec, hv, Matrix.mulVec_smul, smul_smul,
                     sub_smul]
      | k + 3 =>
          have h2 := ih (k + 2) (by omega)
          have h1 := ih (k + 1) (by omega)
          simp only [cyclicIsogenyMat, cyclicPoly, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
                     Matrix.smul_mulVec, h2, h1, Matrix.mulVec_smul, hv, smul_smul, sub_smul]
          rw [mul_comm (cyclicPoly l c (k + 2)) c]

private lemma cyclicIsogenyMat_row_sum {h : ℕ} (l : ℕ) (A : Matrix (Fin h) (Fin h) ℝ)
    (hreg : ∀ i : Fin h, ∑ j : Fin h, A i j = (l : ℝ) + 1)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin h) :
    ∑ j : Fin h, cyclicIsogenyMat l A k i j = (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by
  have hone : A *ᵥ (fun _ : Fin h => (1 : ℝ)) = ((l : ℝ) + 1) • (fun _ : Fin h => (1 : ℝ)) := by
    ext j
    simp [Matrix.mulVec, dotProduct, hreg j]
  have hact := cyclicIsogenyMat_mulVec_eigen l A (fun _ => 1) ((l : ℝ) + 1) hone k
  have hi := congrFun hact i
  simpa [Matrix.mulVec, dotProduct, cyclicPoly_at_deg l k hk] using hi

private lemma symmBrandt_isHermitian {h : ℕ} (w : Fin h → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix (Fin h) (Fin h) ℝ)
    (hbal : ∀ i j : Fin h, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) :
    (symmBrandt w A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symmBrandt, Matrix.of_apply]
  have hwi : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
  have hwj : 0 < Real.sqrt (w j) := Real.sqrt_pos.mpr (hw j)
  have hsqi : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i).le
  have hsqj : Real.sqrt (w j) * Real.sqrt (w j) = w j := Real.mul_self_sqrt (hw j).le
  have hbal' : w j * A i j = w i * A j i := by
    have h := hbal i j
    have hwi0 : w i ≠ 0 := (hw i).ne'
    have hwj0 : w j ≠ 0 := (hw j).ne'
    field_simp [hwi0, hwj0] at h
    linarith
  field_simp [hwi.ne', hwj.ne']
  rw [Real.sq_sqrt (hw i).le, Real.sq_sqrt (hw j).le]
  linarith [hbal']

private lemma cyclicIsogenyMat_conj {h : ℕ} (l : ℕ) (w : Fin h → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix (Fin h) (Fin h) ℝ) :
    ∀ k : ℕ, ∀ i j : Fin h,
      cyclicIsogenyMat l A k i j =
        Real.sqrt (w i) * cyclicIsogenyMat l (symmBrandt w A) k i j * (Real.sqrt (w j))⁻¹ := by
  let D : Matrix (Fin h) (Fin h) ℝ := Matrix.diagonal (fun i => Real.sqrt (w i))
  let Dinv : Matrix (Fin h) (Fin h) ℝ := Matrix.diagonal (fun i => (Real.sqrt (w i))⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [(Real.sqrt_pos.mpr (hw i)).ne']
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [(Real.sqrt_pos.mpr (hw i)).ne']
    · simp [hij]
  have hAeq : A = D * symmBrandt w A * Dinv := by
    ext i j
    simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, symmBrandt, Matrix.of_apply]
    have hwi : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    have hwj : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    field_simp [hwi, hwj]
  have hmat : ∀ k : ℕ, cyclicIsogenyMat l A k = D * cyclicIsogenyMat l (symmBrandt w A) k * Dinv := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        match k with
        | 0 =>
            simp only [cyclicIsogenyMat, Matrix.mul_one, hDDinv]
        | 1 =>
            simpa [cyclicIsogenyMat] using hAeq
        | 2 =>
            simp only [cyclicIsogenyMat]
            conv_lhs => rw [hAeq]
            have hsq : D * symmBrandt w A * Dinv * (D * symmBrandt w A * Dinv) =
                D * (symmBrandt w A * symmBrandt w A) * Dinv := by
              calc
                D * symmBrandt w A * Dinv * (D * symmBrandt w A * Dinv)
                    = D * symmBrandt w A * (Dinv * D) * symmBrandt w A * Dinv := by
                      simp only [Matrix.mul_assoc]
                _ = D * (symmBrandt w A * symmBrandt w A) * Dinv := by
                      rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            rw [hsq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, hDDinv]
        | k + 3 =>
            have h2 := ih (k + 2) (by omega)
            have h1 := ih (k + 1) (by omega)
            simp only [cyclicIsogenyMat]
            rw [h2, h1]
            conv_lhs => arg 1; arg 1; rw [hAeq]
            have hprod : D * symmBrandt w A * Dinv *
                (D * cyclicIsogenyMat l (symmBrandt w A) (k + 2) * Dinv) =
                D * (symmBrandt w A * cyclicIsogenyMat l (symmBrandt w A) (k + 2)) * Dinv := by
              calc
                D * symmBrandt w A * Dinv *
                    (D * cyclicIsogenyMat l (symmBrandt w A) (k + 2) * Dinv)
                    = D * symmBrandt w A * (Dinv * D) *
                        cyclicIsogenyMat l (symmBrandt w A) (k + 2) * Dinv := by
                      simp only [Matrix.mul_assoc]
                _ = D * (symmBrandt w A * cyclicIsogenyMat l (symmBrandt w A) (k + 2)) * Dinv := by
                      rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            rw [hprod, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  intro k i j
  rw [hmat k]
  simp [D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-! ### Section 3: Spectral equidistribution and asymptotic positivity -/

private lemma equidistribution_bound {h l : ℕ} (hl : 2 ≤ l)
    (w : Fin h → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix (Fin h) (Fin h) ℝ)
    (hreg : ∀ i : Fin h, ∑ j : Fin h, A i j = (l : ℝ) + 1)
    (hbal : ∀ i j : Fin h, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hram : ∀ v : Fin h → ℝ, (∑ i : Fin h, (Real.sqrt (w i))⁻¹ * v i = 0) →
      |∑ i : Fin h, ∑ j : Fin h, v i * symmBrandt w A i j * v j| ≤
        2 * Real.sqrt (l : ℝ) * ∑ i : Fin h, (v i) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (i j : Fin h) :
    |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
        eichlerStationary w j| ≤
      Real.sqrt (w i / w j) *
        (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
  let S := symmBrandt w A
  have hS : S.IsHermitian := symmBrandt_isHermitian w hw A hbal
  let M : ℝ := eichlerMass w
  have hM_pos : 0 < M :=
    Finset.sum_pos (fun m _ => inv_pos.mpr (hw m)) ⟨i, Finset.mem_univ i⟩
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  -- Unit Eisenstein eigenvector u0 of S with eigenvalue l + 1
  let u0 : EuclideanSpace ℝ (Fin h) :=
    WithLp.toLp 2 (fun m : Fin h => (Real.sqrt (w m))⁻¹ / Real.sqrt M)
  have hu0_norm_sq : ∑ m : Fin h, (u0 m) ^ 2 = 1 := by
    have hterm : ∀ m : Fin h, (u0 m) ^ 2 = (w m)⁻¹ / M := by
      intro m
      simp only [u0, div_pow, inv_pow, Real.sq_sqrt (hw m).le, Real.sq_sqrt hM_pos.le]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hM_pos.ne'
  have hu0_eig : S *ᵥ u0.ofLp = ((l : ℝ) + 1) • u0.ofLp := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, S, symmBrandt,
               Matrix.of_apply, u0]
    have hterm : ∀ n : Fin h,
        (Real.sqrt (w m))⁻¹ * A m n * Real.sqrt (w n) * ((Real.sqrt (w n))⁻¹ / Real.sqrt M) =
          ((Real.sqrt (w m))⁻¹ / Real.sqrt M) * A m n := by
      intro n
      have hwn : Real.sqrt (w n) ≠ 0 := (Real.sqrt_pos.mpr (hw n)).ne'
      field_simp [hwn]
    simp_rw [hterm, ← Finset.mul_sum, hreg m]
    ring
  -- Orthonormal eigenbasis of the real symmetric matrix S
  let B : OrthonormalBasis (Fin h) ℝ (EuclideanSpace ℝ (Fin h)) := hS.eigenvectorBasis
  let lam : Fin h → ℝ := hS.eigenvalues
  -- Standard basis vector ej and its orthogonal projection xperp perpendicular to u0
  let ej : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let c0 : ℝ := ∑ m : Fin h, u0 m * ej m
  have hc0 : c0 = u0 j := by
    simp [c0, ej, Pi.single_apply]
  let xperp : EuclideanSpace ℝ (Fin h) := ej - c0 • u0
  have hxperp_orth : ∑ m : Fin h, u0 m * xperp m = 0 := by
    simp only [xperp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
               ← mul_assoc]
    have h1 : ∑ m : Fin h, u0 m * ej m = c0 := rfl
    have h2 : ∑ m : Fin h, u0 m * c0 * u0 m = c0 * ∑ m : Fin h, (u0 m) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [h1, h2, hu0_norm_sq, mul_one, sub_self]
  have hxperp_norm_sq : ∑ m : Fin h, (xperp m) ^ 2 ≤ 1 := by
    have hpyth : ∑ m : Fin h, (xperp m) ^ 2 = ∑ m : Fin h, (ej m) ^ 2 - c0 ^ 2 := by
      have hexp : ∀ m : Fin h, (xperp m) ^ 2 =
          (ej m) ^ 2 - 2 * c0 * (u0 m * ej m) + c0 ^ 2 * (u0 m) ^ 2 := by
        intro m
        simp only [xperp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hu0_norm_sq]
      change ∑ m, (ej m) ^ 2 - 2 * c0 * c0 + c0 ^ 2 * 1 = ∑ m, (ej m) ^ 2 - c0 ^ 2
      ring
    have hej_norm : ∑ m : Fin h, (ej m) ^ 2 = 1 := by
      simp [ej, Pi.single_apply]
    rw [hpyth, hej_norm]
    nlinarith [sq_nonneg c0]
  -- Spectral gap: l + 1 > 2 * sqrt l for l ≥ 2
  have hgap : 2 * Real.sqrt (l : ℝ) < (l : ℝ) + 1 := by
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hsq : (Real.sqrt (l : ℝ)) ^ 2 = (l : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (l : ℝ) - 1), Real.sqrt_nonneg (l : ℝ)]
  -- For every eigenbasis vector B r, either |lam r| ≤ 2√l or ⟪B r, xperp⟫ = 0
  have heig_dichot : ∀ r : Fin h,
      |lam r| ≤ 2 * Real.sqrt (l : ℝ) ∨ (∑ m : Fin h, (B r) m * xperp m = 0) := by
    intro r
    have hBr_eig : S *ᵥ (B r).ofLp = lam r • (B r).ofLp := hS.mulVec_eigenvectorBasis r
    have hBr_norm : ∑ m : Fin h, ((B r) m) ^ 2 = 1 := by
      have h1 : ‖B r‖ = 1 := B.orthonormal.1 r
      have h2 : ‖B r‖ ^ 2 = ∑ m : Fin h, ((B r) m) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro m _
        simp [Real.norm_eq_abs, sq_abs]
      rw [← h2, h1, one_pow]
    -- Check inner product of B r with u0
    let a : ℝ := ∑ m : Fin h, u0 m * (B r) m
    by_cases ha : a = 0
    · left
      have horth : ∑ m : Fin h, (Real.sqrt (w m))⁻¹ * (B r) m = 0 := by
        have hmul : (Real.sqrt M)⁻¹ * ∑ m : Fin h, (Real.sqrt (w m))⁻¹ * (B r) m = a := by
          dsimp [a, u0]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
        rw [ha] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hsqM_pos.ne')
      have hquad : ∑ m : Fin h, ∑ n : Fin h, (B r) m * S m n * (B r) n = lam r := by
        have hstep : ∀ m : Fin h,
            ∑ n : Fin h, (B r) m * S m n * (B r) n = lam r * ((B r) m) ^ 2 := by
          intro m
          have hm := congrFun hBr_eig m
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm
          calc
            ∑ n : Fin h, (B r) m * S m n * (B r) n
                = (B r) m * ∑ n : Fin h, S m n * (B r) n := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro n _; ring
            _ = (B r) m * (lam r * (B r) m) := by rw [hm]
            _ = lam r * ((B r) m) ^ 2 := by ring
        simp_rw [hstep, ← Finset.mul_sum, hBr_norm, mul_one]
      have hbnd := hram (B r).ofLp horth
      rw [hquad, hBr_norm, mul_one] at hbnd
      exact hbnd
    · right
      -- Since a ≠ 0, symmetry of S forces lam r = l + 1
      have hlam_eq : lam r = (l : ℝ) + 1 := by
        have hsym : lam r * a = ((l : ℝ) + 1) * a := by
          have hlhs : lam r * a = ∑ m : Fin h, ∑ n : Fin h, u0 m * S m n * (B r) n := by
            calc
              lam r * a = ∑ m : Fin h, u0 m * (lam r * (B r) m) := by
                dsimp [a]; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro m _; ring
              _ = ∑ m : Fin h, u0 m * (S *ᵥ (B r).ofLp) m := by
                apply Finset.sum_congr rfl; intro m _
                rw [congrFun hBr_eig m]; simp
              _ = ∑ m : Fin h, ∑ n : Fin h, u0 m * S m n * (B r) n := by
                apply Finset.sum_congr rfl; intro m _
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          have hrhs : ((l : ℝ) + 1) * a = ∑ m : Fin h, ∑ n : Fin h, u0 m * S m n * (B r) n := by
            calc
              ((l : ℝ) + 1) * a = ∑ n : Fin h, ((l : ℝ) + 1) * u0 n * (B r) n := by
                dsimp [a]; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro n _; ring
              _ = ∑ n : Fin h, (S *ᵥ u0.ofLp) n * (B r) n := by
                apply Finset.sum_congr rfl; intro n _
                rw [congrFun hu0_eig n]; simp
              _ = ∑ n : Fin h, ∑ m : Fin h, S n m * u0 m * (B r) n := by
                apply Finset.sum_congr rfl; intro n _
                simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
              _ = ∑ m : Fin h, ∑ n : Fin h, u0 m * S m n * (B r) n := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro m _
                apply Finset.sum_congr rfl; intro n _
                have hSnm : S n m = S m n := by
                  have h := congrFun (congrFun hS m) n
                  simpa [Matrix.conjTranspose_apply] using h
                rw [hSnm]; ring
          linarith
        exact mul_right_cancel₀ ha hsym
      -- Hence v := B r - a • u0 is orthogonal to u0 and has S v = (l + 1) v, forcing v = 0
      let v : Fin h → ℝ := fun m => (B r) m - a * u0 m
      have hv_orth : ∑ m : Fin h, (Real.sqrt (w m))⁻¹ * v m = 0 := by
        have h0 : ∑ m : Fin h, u0 m * v m = 0 := by
          simp only [v, mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ m : Fin h, u0 m * (a * u0 m) = a * ∑ m : Fin h, (u0 m) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          rw [h1, hu0_norm_sq, mul_one]
          exact sub_self a
        have hmul : (Real.sqrt M)⁻¹ * ∑ m : Fin h, (Real.sqrt (w m))⁻¹ * v m =
            ∑ m : Fin h, u0 m * v m := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
          simp only [u0]; ring
        rw [h0] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hsqM_pos.ne')
      have hv_eig : S *ᵥ v = ((l : ℝ) + 1) • v := by
        have hv_eq : v = (B r).ofLp - a • u0.ofLp := rfl
        rw [hv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hBr_eig, hu0_eig, hlam_eq]
        ext m; simp; ring
      have hv_quad : ∑ m : Fin h, ∑ n : Fin h, v m * S m n * v n =
          ((l : ℝ) + 1) * ∑ m : Fin h, (v m) ^ 2 := by
        have hstep : ∀ m : Fin h, ∑ n : Fin h, v m * S m n * v n = ((l : ℝ) + 1) * (v m) ^ 2 := by
          intro m
          have hm := congrFun hv_eig m
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm
          calc
            ∑ n : Fin h, v m * S m n * v n = v m * ∑ n : Fin h, S m n * v n := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
            _ = v m * (((l : ℝ) + 1) * v m) := by rw [hm]
            _ = ((l : ℝ) + 1) * (v m) ^ 2 := by ring
        simp_rw [hstep, ← Finset.mul_sum]
      have hv_bnd := hram v hv_orth
      rw [hv_quad, abs_of_nonneg (by positivity)] at hv_bnd
      have hv_norm0 : ∑ m : Fin h, (v m) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ m : Fin h, (v m) ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
        nlinarith
      have hv_zero : ∀ m : Fin h, v m = 0 := fun m => by
        have hle : (v m) ^ 2 ≤ ∑ n : Fin h, (v n) ^ 2 :=
          Finset.single_le_sum (fun n _ => sq_nonneg (v n)) (Finset.mem_univ m)
        nlinarith [sq_nonneg (v m)]
      have hBr_eq : ∀ m : Fin h, (B r) m = a * u0 m := fun m => sub_eq_zero.mp (hv_zero m)
      simp_rw [hBr_eq, mul_assoc, ← Finset.mul_sum, hxperp_orth, mul_zero]
  -- Expand xperp in the orthonormal eigenbasis B and apply cyclicIsogenyMat l S k
  let y : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 (cyclicIsogenyMat l S k *ᵥ xperp.ofLp)
  have hdecomp : xperp = ∑ r : Fin h, (B.repr xperp r) • B r := (B.sum_repr xperp).symm
  have hrepr_eq : ∀ r : Fin h, B.repr xperp r = ∑ m : Fin h, (B r) m * xperp m := by
    intro r
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hy_decomp : y = ∑ r : Fin h, (cyclicPoly l (lam r) k * B.repr xperp r) • B r := by
    have hvec : y.ofLp = (∑ r : Fin h, (cyclicPoly l (lam r) k * B.repr xperp r) • B r).ofLp := by
      calc
        y.ofLp = cyclicIsogenyMat l S k *ᵥ (∑ r : Fin h, (B.repr xperp r) • B r).ofLp := by
          dsimp [y]; rw [← hdecomp]
        _ = ∑ r : Fin h, (B.repr xperp r) • (cyclicIsogenyMat l S k *ᵥ (B r).ofLp) := by
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ r : Fin h, (cyclicPoly l (lam r) k * B.repr xperp r) • (B r).ofLp := by
          apply Finset.sum_congr rfl
          intro r _
          rw [cyclicIsogenyMat_mulVec_eigen l S (B r).ofLp (lam r) (hS.mulVec_eigenvectorBasis r) k,
              smul_smul, mul_comm]
        _ = (∑ r : Fin h, (cyclicPoly l (lam r) k * B.repr xperp r) • B r).ofLp := by
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
    exact WithLp.ofLp_injective 2 hvec
  -- Bound ‖y‖^2 via Parseval on the orthonormal basis B
  have hy_norm_sq : ‖y‖ ^ 2 ≤ (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 := by
    have hparseval_y : ‖y‖ ^ 2 = ∑ r : Fin h, (cyclicPoly l (lam r) k * B.repr xperp r) ^ 2 := by
      have hrepr_y : ∀ r : Fin h, B.repr y r = cyclicPoly l (lam r) k * B.repr xperp r := by
        intro r
        rw [hy_decomp, map_sum]
        simp [map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
      rw [← B.repr.norm_map y, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro r _
      rw [hrepr_y r, Real.norm_eq_abs, sq_abs]
    have hparseval_x : ∑ r : Fin h, (B.repr xperp r) ^ 2 ≤ 1 := by
      have h1 : ‖xperp‖ ^ 2 = ∑ r : Fin h, (B.repr xperp r) ^ 2 := by
        rw [← B.repr.norm_map xperp, EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl; intro r _; simp [Real.norm_eq_abs, sq_abs]
      have h2 : ‖xperp‖ ^ 2 = ∑ m : Fin h, (xperp m) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl; intro m _; simp [Real.norm_eq_abs, sq_abs]
      linarith
    rw [hparseval_y]
    have hterm_le : ∀ r : Fin h,
        (cyclicPoly l (lam r) k * B.repr xperp r) ^ 2 ≤
          (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 * (B.repr xperp r) ^ 2 := by
      intro r
      rcases heig_dichot r with hlam | horth
      · rw [mul_pow]
        have hpoly := abs_cyclicPoly_le hl hlam hk
        have hsq_le : (cyclicPoly l (lam r) k) ^ 2 ≤ (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 := by
          rw [← sq_abs (cyclicPoly l (lam r) k)]
          exact pow_le_pow_left₀ (abs_nonneg _) hpoly 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      · simp [hrepr_eq r, horth]
    calc
      ∑ r : Fin h, (cyclicPoly l (lam r) k * B.repr xperp r) ^ 2
          ≤ ∑ r : Fin h, (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 * (B.repr xperp r) ^ 2 :=
            Finset.sum_le_sum fun r _ => hterm_le r
      _ = (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 * ∑ r : Fin h, (B.repr xperp r) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hparseval_x (sq_nonneg _)
      _ = (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 := mul_one _
  -- Extract the i-th coordinate bound |y i| ≤ 2 * k * (√l)^k
  have hyi_le : |y i| ≤ 2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k := by
    have hsq_i : (y i) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have := Finset.single_le_sum (f := fun m : Fin h => ‖y m‖ ^ 2)
        (fun m _ => sq_nonneg _) (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hsq_le : (y i) ^ 2 ≤ (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k) ^ 2 := le_trans hsq_i hy_norm_sq
    rw [← sq_abs (y i)] at hsq_le
    nlinarith [abs_nonneg (y i), show 0 ≤ 2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k by positivity]
  -- Relate y i to cyclicIsogenyMat l A k i j - deg * eichlerStationary w j
  have hS_ij : cyclicIsogenyMat l S k i j -
      ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) * (u0 i * u0 j) = y i := by
    have hmul_ej : (cyclicIsogenyMat l S k *ᵥ ej.ofLp) i = cyclicIsogenyMat l S k i j := by
      simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmul_u0 : (cyclicIsogenyMat l S k *ᵥ u0.ofLp) i =
        ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) * u0 i := by
      have h := congrFun (cyclicIsogenyMat_mulVec_eigen l S u0.ofLp ((l : ℝ) + 1) hu0_eig k) i
      simpa [cyclicPoly_at_deg l k hk] using h
    have hy_i : y i = (cyclicIsogenyMat l S k *ᵥ ej.ofLp) i -
        c0 * (cyclicIsogenyMat l S k *ᵥ u0.ofLp) i := by
      change (cyclicIsogenyMat l S k *ᵥ (ej.ofLp - c0 • u0.ofLp)) i = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp
    rw [hy_i, hmul_ej, hmul_u0, hc0]
    ring
  have hdeg_pos : 0 < (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by positivity
  have hA_diff : cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
      eichlerStationary w j =
      Real.sqrt (w i / w j) * (y i / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
    rw [cyclicIsogenyMat_conj l w hw A k i j, ← hS_ij, Real.sqrt_div (hw i).le]
    have hwi : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    have hwj : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    have hu_prod : Real.sqrt (w i) * (u0 i * u0 j) * (Real.sqrt (w j))⁻¹ = eichlerStationary w j := by
      simp only [u0, eichlerStationary, M]
      field_simp [hwi, hwj, hsqM_pos.ne', hM_pos.ne', (hw j).ne']
      rw [Real.sq_sqrt hM_pos.le, Real.sq_sqrt (hw j).le]
    have hconj : Real.sqrt (w i) * (cyclicIsogenyMat l S k i j -
        (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) * (u0 i * u0 j)) * (Real.sqrt (w j))⁻¹ =
        Real.sqrt (w i) * cyclicIsogenyMat l S k i j * (Real.sqrt (w j))⁻¹ -
          (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) * eichlerStationary w j := by
      rw [← hu_prod]
      ring
    have hdiv : (Real.sqrt (w i) * cyclicIsogenyMat l S k i j * (Real.sqrt (w j))⁻¹ -
        (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) * eichlerStationary w j) /
        ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) =
        Real.sqrt (w i) * cyclicIsogenyMat l S k i j * (Real.sqrt (w j))⁻¹ /
          ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) - eichlerStationary w j := by
      field_simp [hdeg_pos.ne']
    rw [← hdiv, ← hconj]
    field_simp [hwj, hdeg_pos.ne']
  rw [hA_diff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_pos hdeg_pos]
  gcongr

private lemma exists_eventually_pos {h l : ℕ} (hl : 2 ≤ l)
    (w : Fin h → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix (Fin h) (Fin h) ℝ)
    (hreg : ∀ i : Fin h, ∑ j : Fin h, A i j = (l : ℝ) + 1)
    (hbal : ∀ i j : Fin h, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i)
    (hram : ∀ v : Fin h → ℝ, (∑ i : Fin h, (Real.sqrt (w i))⁻¹ * v i = 0) →
      |∑ i : Fin h, ∑ j : Fin h, v i * symmBrandt w A i j * v j| ≤
        2 * Real.sqrt (l : ℝ) * ∑ i : Fin h, (v i) ^ 2) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i j : Fin h, 0 < cyclicIsogenyMat l A k i j := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact ⟨0, fun _ _ i => i.elim0⟩
  have hne : (Finset.univ : Finset (Fin h × Fin h)).Nonempty :=
    ⟨(⟨0, hh⟩, ⟨0, hh⟩), Finset.mem_univ _⟩
  let ratio : Fin h × Fin h → ℝ := fun p => Real.sqrt (w p.1 / w p.2) / eichlerStationary w p.2
  obtain ⟨C, hC⟩ := exists_nat_gt (Finset.univ.sup' hne ratio)
  -- Elementary exponential growth: for all m ≥ 1, (2 : ℕ)^m ≥ m^2 when m ≥ 4;
  -- specifically for k = 2m or 2m+1, (√2)^k ≥ 2^(k/2), and 2^m ≥ 2*m + 1 for m ≥ 3,
  -- even simpler: 2^m > 4 * (C + 1) * (2 * m + 1) for large m.
  -- Prove 2^n ≥ n^2 for all n ≥ 4 by induction, then pick K = 2 * max 4 (16 * (C + 1)).
  have htwo_pow : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        by_cases hn4 : n < 4
        · have : n = 3 := by omega
          subst this; norm_num
        · have hprev := ih (by omega)
          have hstep : (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
          calc
            (n + 1) * (n + 1) ≤ 2 * (n * n) := hstep
            _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hprev
            _ = 2 ^ (n + 1) := by rw [pow_succ']
  let K : ℕ := 2 * max 4 (16 * (C + 1))
  refine ⟨K, fun k hk i j => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hbnd := equidistribution_bound hl w hw A hreg hbal hram hk1 i j
  have hM_pos : 0 < eichlerMass w :=
    Finset.sum_pos (fun m _ => inv_pos.mpr (hw m)) ⟨j, Finset.mem_univ j⟩
  have hpi_pos : 0 < eichlerStationary w j := div_pos (inv_pos.mpr (hw j)) hM_pos
  have hdeg_pos : 0 < (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by positivity
  -- Show the error term is strictly less than eichlerStationary w j
  have hrat_le : Real.sqrt (w i / w j) / eichlerStationary w j < (C : ℝ) :=
    lt_of_le_of_lt (Finset.le_sup' ratio (Finset.mem_univ (i, j))) hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg _) hpi_pos.le) hrat_le
  have hsq_ge : Real.sqrt 2 ≤ Real.sqrt (l : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hl)
  have hpow_simp : (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) ≤
      1 / (Real.sqrt 2) ^ k := by
    have hsq_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h2_pos : 0 < (Real.sqrt 2) ^ k := by positivity
    have hlk : (l : ℝ) ^ k = (Real.sqrt (l : ℝ)) ^ k * (Real.sqrt (l : ℝ)) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    have hlk1 : (l : ℝ) ^ (k - 1) * (l : ℝ) = (l : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hle1 : (l : ℝ) ^ k ≤ (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by
      rw [← hlk1]; gcongr; linarith
    have hpow2 : (Real.sqrt 2) ^ k ≤ (Real.sqrt (l : ℝ)) ^ k :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsq_ge k
    rw [div_le_div_iff₀ hdeg_pos h2_pos, one_mul]
    calc
      (Real.sqrt (l : ℝ)) ^ k * (Real.sqrt 2) ^ k
          ≤ (Real.sqrt (l : ℝ)) ^ k * (Real.sqrt (l : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = (l : ℝ) ^ k := hlk.symm
      _ ≤ (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := hle1
  have herr_small : 2 * (k : ℝ) / (Real.sqrt 2) ^ k < (C : ℝ)⁻¹ := by
    let m : ℕ := k / 2
    have hm4 : 4 ≤ m := by omega
    have hmC : 16 * (C + 1) ≤ m := by omega
    have hk_le : k ≤ 2 * m + 1 := by omega
    have h2m_le : (2 : ℝ) ^ m ≤ (Real.sqrt 2) ^ k := by
      have hsq2 : (2 : ℝ) ^ m = (Real.sqrt 2) ^ (2 * m) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq2]
      exact pow_le_pow_right₀ (by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)) (by omega)
    have hnat : 2 * (C + 1) * k < 2 ^ m := by
      have h1 := htwo_pow m hm4
      have h2 : 2 * (C + 1) * (2 * m + 1) < m * m := by nlinarith
      have h3 : 2 * (C + 1) * k ≤ 2 * (C + 1) * (2 * m + 1) :=
        Nat.mul_le_mul_left _ hk_le
      omega
    have hreal : 2 * (C : ℝ) * (k : ℝ) < (Real.sqrt 2) ^ k := by
      have hnatR : (2 : ℝ) * ((C : ℝ) + 1) * (k : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hnat
      nlinarith [h2m_le]
    rw [div_lt_iff₀ (by positivity : 0 < (Real.sqrt 2) ^ k)]
    rw [mul_comm ((C : ℝ)⁻¹), ← div_eq_mul_inv, lt_div_iff₀ hC_pos]
    linarith
  have herr_lt : Real.sqrt (w i / w j) *
      (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) <
      eichlerStationary w j := by
    have h1 : 2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) ≤
        2 * (k : ℝ) / (Real.sqrt 2) ^ k := by
      calc
        2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))
            = 2 * (k : ℝ) * ((Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
              ring
        _ ≤ 2 * (k : ℝ) * (1 / (Real.sqrt 2) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_simp (by positivity)
        _ = 2 * (k : ℝ) / (Real.sqrt 2) ^ k := by ring
    have h2 : Real.sqrt (w i / w j) < (C : ℝ) * eichlerStationary w j := by
      rwa [div_lt_iff₀ hpi_pos] at hrat_le
    have h3 : 2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) <
        (C : ℝ)⁻¹ := lt_of_le_of_lt h1 herr_small
    have hsq_pos : 0 < Real.sqrt (w i / w j) := Real.sqrt_pos.mpr (div_pos (hw i) (hw j))
    calc
      Real.sqrt (w i / w j) *
          (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)))
          < Real.sqrt (w i / w j) * (C : ℝ)⁻¹ := mul_lt_mul_of_pos_left h3 hsq_pos
      _ < ((C : ℝ) * eichlerStationary w j) * (C : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_right h2 (inv_pos.mpr hC_pos)
      _ = eichlerStationary w j := by field_simp [hC_pos.ne']
  have hpos_div : 0 < cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) := by
    have hlow := (abs_sub_le_iff.mp hbnd).2
    linarith
  exact (div_pos_iff_of_pos_right hdeg_pos).mp hpos_div

end OMA.S_mo_86444

theorem OMA.solution : type_of% @OMA.S_mo_86444.main := by
  intro h l hl w hw A hreg hbal hram
  exact ⟨fun _ hk i => OMA.S_mo_86444.cyclicIsogenyMat_row_sum l A hreg hk i,
    fun _ hk i j => OMA.S_mo_86444.equidistribution_bound hl w hw A hreg hbal hram hk i j,
    OMA.S_mo_86444.exists_eventually_pos hl w hw A hreg hbal hram⟩
