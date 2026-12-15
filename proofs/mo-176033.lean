import OMAStatements.S_mo_176033
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Proof for `mo-176033`: Space of Reduced Positive Definite Quadratic Forms
-/

namespace OMA.P_mo_176033

open OMA.S_mo_176033

/-! ## Section 1: Part 1 — Positive definite cone `𝒫_n` & `GL_n(ℤ)`-invariance -/

private lemma quadForm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm (c • A) x = c * quadForm A x := by
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma quadForm_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  unfold quadForm
  rw [Matrix.add_mulVec, dotProduct_add]

private lemma quadForm_congrAct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    quadForm (congrAct A U) x = quadForm A ((U.map Int.cast).mulVec x) := by
  unfold quadForm congrAct
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma map_intCast_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  exact h.symm

private lemma mulVec_ne_zero_of_det_unit {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hdet : U.det = 1 ∨ U.det = -1) {x : Fin n → ℝ} (hx : x ≠ 0) :
    (U.map (Int.cast : ℤ → ℝ)).mulVec x ≠ 0 := by
  intro hzero
  let M : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast
  have hMdet : M.det = 1 ∨ M.det = -1 := by
    rw [map_intCast_det]
    rcases hdet with h | h <;> rw [h]
    · left; norm_num
    · right; norm_num
  have hdet_ne : M.det ≠ 0 := by
    rcases hMdet with h | h <;> rw [h] <;> norm_num
  have hmul : (M.adjugate * M).mulVec x = M.det • x := by
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero] at hmul
  have hx0 : x = 0 := by
    funext i
    have hi : M.det * x i = 0 := by
      have := congrFun hmul.symm i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    exact (mul_eq_zero.mp hi).resolve_left hdet_ne
  exact hx hx0

private lemma part1_posDef_cone_and_gln :
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      0 < c → IsPosDef A → IsPosDef (c • A)) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
      IsPosDef A → IsPosDef B → IsPosDef (A + B)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ),
      IsPosDef A → (U.det = 1 ∨ U.det = -1) →
      IsPosDef (congrAct A U) ∧ (congrAct A U).det = A.det) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n A c hc hA
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.transpose_smul, hA.1]
    · rw [quadForm_smul]
      exact mul_pos hc (hA.2 x hx)
  · intro n A B hA hB
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.transpose_add, hA.1, hB.1]
    · rw [quadForm_add]
      exact add_pos (hA.2 x hx) (hB.2 x hx)
  · intro n A U hA hdet
    refine ⟨⟨?_, fun x hx => ?_⟩, ?_⟩
    · unfold congrAct
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hA.1, Matrix.mul_assoc]
    · rw [quadForm_congrAct]
      exact hA.2 _ (mulVec_ne_zero_of_det_unit U hdet hx)
    · unfold congrAct
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_intCast_det]
      rcases hdet with h | h <;> rw [h] <;> simp

/-! ## Section 2: Part 2 — Minkowski reduction domain `ℳ_n` in arbitrary dimension `n` -/

private lemma dotProduct_single_mulVec_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) :
    dotProduct (Pi.single a 1) (A.mulVec (Pi.single b 1)) = A a b := by
  unfold dotProduct Matrix.mulVec
  simp [Pi.single_apply]

private lemma quadForm_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadForm A (Pi.single i 1) = A i i :=
  dotProduct_single_mulVec_single A i i

private lemma quadForm_single_add_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : A.transpose = A) (i j : Fin n) (s : ℝ) :
    quadForm A (Pi.single j 1 + s • Pi.single i 1) =
      A j j + 2 * s * A i j + s ^ 2 * A i i := by
  have hij : A j i = A i j := by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  unfold quadForm
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_single_mulVec_single, dotProduct_single_mulVec_single,
    dotProduct_single_mulVec_single, dotProduct_single_mulVec_single, hij]
  simp only [smul_eq_mul]
  rw [sq, two_mul, add_mul, add_assoc, ← add_assoc (s * A i j), mul_assoc, ← add_assoc]

private lemma tailPrimitive_single {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    IsTailPrimitive i (Pi.single j (1 : ℤ)) := by
  refine ⟨Pi.single j 1, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp [hij]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma tailPrimitive_single_add_single {n : ℕ} {i j : Fin n} (hij : i < j) (s : ℤ) :
    IsTailPrimitive j (Pi.single j (1 : ℤ) + s • Pi.single i (1 : ℤ)) := by
  refine ⟨Pi.single j 1, ?_⟩
  have hne : j ≠ i := ne_of_gt hij
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_of_ne hne]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma part2_minkowski_cone_and_bounds :
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      0 < c → IsMinkowskiReduced A → IsMinkowskiReduced (c • A)) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
      IsMinkowskiReduced A → IsMinkowskiReduced B → IsMinkowskiReduced (A + B)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), IsMinkowskiReduced A →
      (∀ i : Fin n, 0 < A i i) ∧
      (∀ i j : Fin n, i ≤ j → A i i ≤ A j j) ∧
      (∀ i j : Fin n, i < j → -A i i ≤ 2 * A i j ∧ 2 * A i j ≤ A i i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n A c hc hA
    refine ⟨part1_posDef_cone_and_gln.1 A c hc hA.1, fun k v hv => ?_, fun k hk => ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, quadForm_smul]
      exact mul_le_mul_of_nonneg_left (hA.2.1 k v hv) (le_of_lt hc)
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (le_of_lt hc) (hA.2.2 k hk)
  · intro n A B hA hB
    refine ⟨part1_posDef_cone_and_gln.2.1 A B hA.1 hB.1, fun k v hv => ?_, fun k hk => ?_⟩
    · rw [Matrix.add_apply, quadForm_add]
      exact add_le_add (hA.2.1 k v hv) (hB.2.1 k v hv)
    · rw [Matrix.add_apply]
      exact add_nonneg (hA.2.2 k hk) (hB.2.2 k hk)
  · intro n A hA
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
        intro h
        have hi := congrFun h i
        simp at hi
      have hpos := hA.1.2 (Pi.single i 1) hne
      rwa [quadForm_single] at hpos
    · have hv := hA.2.1 i (Pi.single j 1) (tailPrimitive_single hij)
      have hcast : (fun k => (((Pi.single j (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℝ)) =
          Pi.single j 1 := by
        funext k; by_cases h : k = j <;> simp [h]
      rw [hcast, quadForm_single] at hv
      exact hv
    · have hpos := hA.2.1 j (Pi.single j 1 + (1 : ℤ) • Pi.single i 1)
        (tailPrimitive_single_add_single hij 1)
      have hneg := hA.2.1 j (Pi.single j 1 + (-1 : ℤ) • Pi.single i 1)
        (tailPrimitive_single_add_single hij (-1))
      have hcast1 :
          (fun k => ((((Pi.single j (1 : ℤ) + (1 : ℤ) • Pi.single i (1 : ℤ) : Fin n → ℤ) k) : ℤ) : ℝ)) =
          Pi.single j 1 + (1 : ℝ) • Pi.single i 1 := by
        funext k; by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp [Pi.single_apply, h1, h2]
      have hcast2 :
          (fun k => ((((Pi.single j (1 : ℤ) + (-1 : ℤ) • Pi.single i (1 : ℤ) : Fin n → ℤ) k) : ℤ) : ℝ)) =
          Pi.single j 1 + (-1 : ℝ) • Pi.single i 1 := by
        funext k; by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp [Pi.single_apply, h1, h2]
      rw [hcast1, quadForm_single_add_single A hA.1.1 i j 1] at hpos
      rw [hcast2, quadForm_single_add_single A hA.1.1 i j (-1)] at hneg
      simp only [mul_one, one_pow, one_mul, mul_neg, neg_sq] at hpos hneg
      constructor
      · have : 0 ≤ 2 * A i j + A i i := by
          have := sub_nonneg.mpr hpos
          rwa [add_assoc, add_sub_cancel_left] at this
        have := sub_le_sub_right this (A i i)
        simpa [sub_eq_add_neg, add_assoc] using this
      · have : 0 ≤ -(2 * A i j) + A i i := by
          have := sub_nonneg.mpr hneg
          rw [add_assoc, add_sub_cancel_left] at this
          rwa [neg_mul] at this
        have := add_le_add_left this (2 * A i j)
        simpa [add_assoc] using this

/-! ## Section 3: Part 3 — Complete `n = 2` Lagrange–Gauss reduction & sharp Hermite bound -/

private lemma quadForm_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hsym : A.transpose = A)
    (x : Fin 2 → ℝ) :
    quadForm A x = A 0 0 * (x 0) ^ 2 + 2 * A 0 1 * (x 0 * x 1) + A 1 1 * (x 1) ^ 2 := by
  have h10 : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  unfold quadForm Matrix.mulVec
  simp only [dotProduct, Fin.sum_univ_two, h10]
  rw [sq, sq, two_mul]
  have : x 0 * (A 0 0 * x 0 + A 0 1 * x 1) + x 1 * (A 0 1 * x 0 + A 1 1 * x 1) =
      A 0 0 * (x 0 * x 0) + (A 0 1 + A 0 1) * (x 0 * x 1) + A 1 1 * (x 1 * x 1) := by
    simp only [mul_add, add_mul]
    have t1 : x 0 * (A 0 0 * x 0) = A 0 0 * (x 0 * x 0) := by
      rw [← mul_assoc, mul_comm (x 0) (A 0 0), mul_assoc]
    have t2 : x 0 * (A 0 1 * x 1) = A 0 1 * (x 0 * x 1) := by
      rw [← mul_assoc, mul_comm (x 0) (A 0 1), mul_assoc]
    have t3 : x 1 * (A 0 1 * x 0) = A 0 1 * (x 0 * x 1) := by
      rw [← mul_assoc, mul_comm (x 1) (A 0 1), mul_assoc, mul_comm (x 1) (x 0)]
    have t4 : x 1 * (A 1 1 * x 1) = A 1 1 * (x 1 * x 1) := by
      rw [← mul_assoc, mul_comm (x 1) (A 1 1), mul_assoc]
    rw [t1, t2, t3, t4, add_assoc, ← add_assoc (A 0 1 * (x 0 * x 1)), ← add_assoc]
  exact this

private lemma det_two_symm (A : Matrix (Fin 2) (Fin 2) ℝ) (hsym : A.transpose = A) :
    A.det = A 0 0 * A 1 1 - (A 0 1) ^ 2 := by
  have h10 : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.det_fin_two, h10, sq]

private lemma posDef_two_diag_det (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsPosDef A) :
    0 < A 0 0 ∧ 0 < A 1 1 ∧ 0 < A.det := by
  have ha : 0 < A 0 0 := by
    have hne : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    simpa [quadForm_single] using hA.2 (Pi.single 0 1) hne
  have hc : 0 < A 1 1 := by
    have hne : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this
    simpa [quadForm_single] using hA.2 (Pi.single 1 1) hne
  have hdet : 0 < A.det := by
    let v : Fin 2 → ℝ := ![-(A 0 1), A 0 0]
    have hvne : v ≠ 0 := by
      intro h
      have h1 : A 0 0 = 0 := by simpa [v] using congrFun h 1
      exact ne_of_gt ha h1
    have hq := hA.2 v hvne
    rw [quadForm_two A hA.1 v] at hq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq
    have hid : A 0 0 * (-A 0 1) ^ 2 + 2 * A 0 1 * (-A 0 1 * A 0 0) + A 1 1 * (A 0 0) ^ 2 =
        A 0 0 * A.det := by
      rw [det_two_symm A hA.1, mul_sub, neg_sq, sq, sq, two_mul, add_mul, neg_mul, mul_neg]
      have s1 : A 0 0 * (A 0 1 * A 0 1) + -(A 0 1 * (A 0 1 * A 0 0)) = 0 := by
        rw [mul_comm (A 0 0) (A 0 1 * A 0 1), ← mul_assoc, add_neg_cancel]
      have s2 : A 1 1 * (A 0 0 * A 0 0) = A 0 0 * (A 0 0 * A 1 1) := by
        rw [mul_comm (A 1 1), mul_assoc, mul_comm (A 0 0) (A 1 1)]
      have s3 : A 0 1 * (A 0 1 * A 0 0) = A 0 0 * (A 0 1 * A 0 1) := by
        rw [← mul_assoc, mul_comm (A 0 1 * A 0 1) (A 0 0)]
      rw [← add_assoc (A 0 0 * (A 0 1 * A 0 1)), s1, zero_add, add_comm, s2, s3, ← sub_eq_add_neg]
    rw [hid] at hq
    exact pos_of_mul_pos_right hq (le_of_lt ha)
  exact ⟨ha, hc, hdet⟩

private lemma part3_m2_iff :
    ∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsPosDef A →
      (IsMinkowskiReduced A ↔ A 0 0 ≤ A 1 1 ∧ 0 ≤ 2 * A 0 1 ∧ 2 * A 0 1 ≤ A 0 0) := by
  intro A hA
  constructor
  · intro hred
    rcases part2_minkowski_cone_and_bounds.2.2 A hred with ⟨_, hdiag, hoff⟩
    have h01_nn : 0 ≤ A 0 1 := hred.2.2 0 (by decide)
    exact ⟨hdiag 0 1 (by decide), mul_nonneg (by norm_num) h01_nn, (hoff 0 1 (by decide)).2⟩
  · rintro ⟨hac, hb0, hba⟩
    have ha : 0 < A 0 0 := (posDef_two_diag_det A hA).1
    refine ⟨hA, fun k v hv => ?_, fun k hk => ?_⟩
    · match k with
      | ⟨0, _⟩ =>
        rcases hv with ⟨w, hw⟩
        have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra h
          push Not at h
          rw [Fin.sum_univ_two] at hw
          simp [h.1, h.2] at hw
        change A 0 0 ≤ quadForm A (fun i => (v i : ℝ))
        rw [quadForm_two A hA.1]
        have hstep : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
            A 0 0 ≤ A 0 0 * (x : ℝ) ^ 2 + 2 * A 0 1 * ((x : ℝ) * (y : ℝ)) + A 1 1 * (y : ℝ) ^ 2 := by
          intro x y hxy
          have hxy_abs : 0 ≤ |(x : ℝ) * (y : ℝ)| := abs_nonneg _
          have h2b : -(A 0 0 * |(x : ℝ) * (y : ℝ)|) ≤ 2 * A 0 1 * ((x : ℝ) * (y : ℝ)) := by
            have h1 : -(2 * A 0 1 * |(x : ℝ) * (y : ℝ)|) ≤ 2 * A 0 1 * ((x : ℝ) * (y : ℝ)) := by
              have hle := neg_abs_le ((x : ℝ) * (y : ℝ))
              have := mul_le_mul_of_nonneg_left hle hb0
              rwa [mul_neg] at this
            have h2 : -(A 0 0 * |(x : ℝ) * (y : ℝ)|) ≤ -(2 * A 0 1 * |(x : ℝ) * (y : ℝ)|) :=
              neg_le_neg (mul_le_mul_of_nonneg_right hba hxy_abs)
            exact h2.trans h1
          have hcy : A 0 0 * (y : ℝ) ^ 2 ≤ A 1 1 * (y : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hac (sq_nonneg _)
          have hlb : A 0 0 * ((x : ℝ) ^ 2 - |(x : ℝ) * (y : ℝ)| + (y : ℝ) ^ 2) ≤
              A 0 0 * (x : ℝ) ^ 2 + 2 * A 0 1 * ((x : ℝ) * (y : ℝ)) + A 1 1 * (y : ℝ) ^ 2 := by
            have h1 := add_le_add (add_le_add (le_refl (A 0 0 * (x : ℝ) ^ 2)) h2b) hcy
            have h2 : A 0 0 * ((x : ℝ) ^ 2 - |(x : ℝ) * (y : ℝ)| + (y : ℝ) ^ 2) =
                A 0 0 * (x : ℝ) ^ 2 + -(A 0 0 * |(x : ℝ) * (y : ℝ)|) + A 0 0 * (y : ℝ) ^ 2 := by
              rw [mul_add, mul_sub, sub_eq_add_neg]
            rwa [h2]
          have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ 2 - |(x : ℝ) * (y : ℝ)| + (y : ℝ) ^ 2 := by
            have hsq : (x : ℝ) ^ 2 - |(x : ℝ) * (y : ℝ)| + (y : ℝ) ^ 2 =
                (|(x : ℝ)| - |(y : ℝ)|) ^ 2 + |(x : ℝ)| * |(y : ℝ)| := by
              rw [abs_mul, sub_sq, sq_abs, sq_abs]
              have : (x : ℝ) ^ 2 - 2 * |(x : ℝ)| * |(y : ℝ)| + (y : ℝ) ^ 2 +
                  |(x : ℝ)| * |(y : ℝ)| = (x : ℝ) ^ 2 - |(x : ℝ)| * |(y : ℝ)| + (y : ℝ) ^ 2 := by
                rw [two_mul, add_mul, sub_add_eq_sub_sub, add_right_comm, sub_add_cancel]
              exact this.symm
            by_cases hx0 : x = 0
            · rcases hxy with h | hy0
              · exact (h hx0).elim
              · have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
                  have : (1 : ℤ) ≤ |y| := Int.one_le_abs hy0
                  exact_mod_cast this
                have hysq : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by
                  rw [← sq_abs]
                  simpa [sq] using mul_le_mul hy1 hy1 zero_le_one (abs_nonneg _)
                simpa [hx0] using hysq
            · by_cases hy0 : y = 0
              · have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
                  have : (1 : ℤ) ≤ |x| := Int.one_le_abs hx0
                  exact_mod_cast this
                have hxsq : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by
                  rw [← sq_abs]
                  simpa [sq] using mul_le_mul hx1 hx1 zero_le_one (abs_nonneg _)
                simpa [hy0] using hxsq
              · have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
                  have : (1 : ℤ) ≤ |x| := Int.one_le_abs hx0
                  exact_mod_cast this
                have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
                  have : (1 : ℤ) ≤ |y| := Int.one_le_abs hy0
                  exact_mod_cast this
                rw [hsq]
                have hmul : (1 : ℝ) ≤ |(x : ℝ)| * |(y : ℝ)| := by
                  have := mul_le_mul hx1 hy1 zero_le_one (abs_nonneg _)
                  simpa using this
                exact hmul.trans (le_add_of_nonneg_left (sq_nonneg _))
          have ha1 : A 0 0 ≤ A 0 0 * ((x : ℝ) ^ 2 - |(x : ℝ) * (y : ℝ)| + (y : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hge1 (le_of_lt ha)
            simpa using this
          exact ha1.trans hlb
        exact hstep (v 0) (v 1) hvne
      | ⟨1, _⟩ =>
        rcases hv with ⟨w, hw⟩
        change (∑ j : Fin 2, if (1 : Fin 2) ≤ j then w j * v j else 0) = 1 at hw
        rw [Fin.sum_univ_two] at hw
        simp only [show ¬ ((1 : Fin 2) ≤ 0) by decide, ↓reduceIte, le_refl, zero_add] at hw
        have hv1_abs : |v 1| = 1 := by
          have hd : v 1 ∣ 1 := ⟨w 1, by rw [mul_comm]; exact hw.symm⟩
          rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h <;> simp [h]
        have hv1_sq : ((v 1 : ℝ)) ^ 2 = 1 := by
          rw [← sq_abs, ← Int.cast_abs, hv1_abs]
          simp
        change A 1 1 ≤ quadForm A (fun i => (v i : ℝ))
        rw [quadForm_two A hA.1, hv1_sq, mul_one]
        have hx_le : |(v 0 : ℝ)| ≤ (v 0 : ℝ) ^ 2 := by
          rw [← sq_abs]
          by_cases hx0 : v 0 = 0
          · simp [hx0]
          · have hx1 : (1 : ℝ) ≤ |(v 0 : ℝ)| := by
              have : (1 : ℤ) ≤ |v 0| := Int.one_le_abs hx0
              exact_mod_cast this
            have := mul_le_mul_of_nonneg_right hx1 (abs_nonneg (v 0 : ℝ))
            simpa [sq] using this
        have h2b : -(A 0 0 * (v 0 : ℝ) ^ 2) ≤ 2 * A 0 1 * ((v 0 : ℝ) * (v 1 : ℝ)) := by
          have habs : |(v 0 : ℝ) * (v 1 : ℝ)| = |(v 0 : ℝ)| := by
            rw [abs_mul, show |(v 1 : ℝ)| = 1 by rw [← Int.cast_abs, hv1_abs]; simp, mul_one]
          have h1 : -(2 * A 0 1 * |(v 0 : ℝ)|) ≤ 2 * A 0 1 * ((v 0 : ℝ) * (v 1 : ℝ)) := by
            have hle := neg_abs_le ((v 0 : ℝ) * (v 1 : ℝ))
            rw [habs] at hle
            have := mul_le_mul_of_nonneg_left hle hb0
            rwa [mul_neg] at this
          have h2 : -(A 0 0 * |(v 0 : ℝ)|) ≤ -(2 * A 0 1 * |(v 0 : ℝ)|) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
          have h3 : -(A 0 0 * (v 0 : ℝ) ^ 2) ≤ -(A 0 0 * |(v 0 : ℝ)|) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hx_le (le_of_lt ha))
          exact h3.trans (h2.trans h1)
        have hnn : 0 ≤ A 0 0 * (v 0 : ℝ) ^ 2 + 2 * A 0 1 * ((v 0 : ℝ) * (v 1 : ℝ)) := by
          have := add_le_add (le_refl (A 0 0 * (v 0 : ℝ) ^ 2)) h2b
          simpa using this
        exact le_add_of_nonneg_left hnn
    · match k with
      | ⟨0, _⟩ =>
        have h2 : (0 : ℝ) < 2 := by norm_num
        exact nonneg_of_mul_nonneg_right hb0 h2
      | ⟨1, _⟩ => simp at hk

private noncomputable def listMinBy (f : ℤ × ℤ → ℝ) : (ℤ × ℤ) → List (ℤ × ℤ) → ℤ × ℤ
  | best, [] => best
  | best, p :: ps => if f p < f best then listMinBy f p ps else listMinBy f best ps

private lemma listMinBy_mem (f : ℤ × ℤ → ℝ) (best : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    listMinBy f best l = best ∨ listMinBy f best l ∈ l := by
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    unfold listMinBy
    split_ifs
    · rcases ih p with h | h
      · exact Or.inr (h.symm ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem p h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem p h)

private lemma listMinBy_le (f : ℤ × ℤ → ℝ) (best : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    f (listMinBy f best l) ≤ f best ∧ ∀ p ∈ l, f (listMinBy f best l) ≤ f p := by
  induction l generalizing best with
  | nil => exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p ps ih =>
    unfold listMinBy
    split_ifs with hlt
    · rcases ih p with ⟨h1, h2⟩
      refine ⟨h1.trans (le_of_lt hlt), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h1
      · exact h2 q hq'
    · rcases ih best with ⟨h1, h2⟩
      refine ⟨h1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h1.trans (not_lt.mp hlt)
      · exact h2 q hq'

private lemma exists_global_min_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsPosDef A) :
    ∃ v₀ : ℤ × ℤ, v₀ ≠ (0, 0) ∧
      ∀ v : ℤ × ℤ, v ≠ (0, 0) →
        quadForm A ![(v₀.1 : ℝ), (v₀.2 : ℝ)] ≤ quadForm A ![(v.1 : ℝ), (v.2 : ℝ)] := by
  rcases posDef_two_diag_det A hA with ⟨ha, hc, hdet⟩
  let a := A 0 0
  let b := A 0 1
  let c := A 1 1
  let Δ := A.det
  let N : ℕ := max (Int.toNat ⌈a * a / Δ⌉) (Int.toNat ⌈c * a / Δ⌉) + 1
  let coords : List ℤ := (List.range (2 * N + 1)).map (fun (k : ℕ) => (k : ℤ) - (N : ℤ))
  let box : List (ℤ × ℤ) :=
    (coords.flatMap fun x => coords.map fun y => (x, y)).filter (fun p => p != (0, 0))
  let f : ℤ × ℤ → ℝ := fun p => quadForm A ![(p.1 : ℝ), (p.2 : ℝ)]
  let v₀ := listMinBy f (1, 0) box
  have hmem_coords : ∀ z : ℤ, -((N : ℤ)) ≤ z → z ≤ (N : ℤ) → z ∈ coords := by
    intro z hlo hhi
    simp only [coords, List.mem_map, List.mem_range]
    refine ⟨Int.toNat (z + N), ?_, ?_⟩
    · omega
    · omega
  have hv₀_ne : v₀ ≠ (0, 0) := by
    rcases listMinBy_mem f (1, 0) box with h | h
    · show listMinBy f (1, 0) box ≠ (0, 0)
      rw [h]; decide
    · simp only [box, List.mem_filter, bne_iff_ne, ne_eq] at h
      exact h.2
  have hv₀_le_e0 : f v₀ ≤ a := by
    have h := (listMinBy_le f (1, 0) box).1
    have hf10 : f (1, 0) = a := by
      simp only [f, quadForm_two A hA.1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, one_pow, mul_one, mul_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero]
      rfl
    rwa [hf10] at h
  refine ⟨v₀, hv₀_ne, fun v hv => ?_⟩
  by_cases hbox : -((N : ℤ)) ≤ v.1 ∧ v.1 ≤ (N : ℤ) ∧ -((N : ℤ)) ≤ v.2 ∧ v.2 ≤ (N : ℤ)
  · have hmem : v ∈ box := by
      simp only [box, List.mem_filter, List.mem_flatMap, List.mem_map, bne_iff_ne, ne_eq]
      exact ⟨⟨v.1, hmem_coords v.1 hbox.1 hbox.2.1, v.2, hmem_coords v.2 hbox.2.2.1 hbox.2.2.2,
        rfl⟩, hv⟩
    exact (listMinBy_le f (1, 0) box).2 v hmem
  · refine hv₀_le_e0.trans ?_
    have hq_id_y : a * f v = (a * (v.1 : ℝ) + b * (v.2 : ℝ)) ^ 2 + Δ * (v.2 : ℝ) ^ 2 := by
      simp only [f, quadForm_two A hA.1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Δ, det_two_symm A hA.1]
      change a * (a * (v.1 : ℝ) ^ 2 + 2 * b * ((v.1 : ℝ) * (v.2 : ℝ)) + c * (v.2 : ℝ) ^ 2) =
        (a * (v.1 : ℝ) + b * (v.2 : ℝ)) ^ 2 + (a * c - b ^ 2) * (v.2 : ℝ) ^ 2
      rw [add_sq, mul_pow, mul_pow, mul_add, mul_add, sub_mul]
      have t0 : a * (a * (v.1 : ℝ) ^ 2) = a ^ 2 * (v.1 : ℝ) ^ 2 := by
        rw [← mul_assoc, ← sq]
      have t1 : a * (2 * b * ((v.1 : ℝ) * (v.2 : ℝ))) = 2 * (a * (v.1 : ℝ)) * (b * (v.2 : ℝ)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      have t2 : a * (c * (v.2 : ℝ) ^ 2) = a * c * (v.2 : ℝ) ^ 2 := (mul_assoc _ _ _).symm
      rw [t0, t1, t2, add_assoc (a ^ 2 * (v.1 : ℝ) ^ 2 + 2 * (a * (v.1 : ℝ)) * (b * (v.2 : ℝ))),
        add_sub_cancel]
    have hq_id_x : c * f v = (b * (v.1 : ℝ) + c * (v.2 : ℝ)) ^ 2 + Δ * (v.1 : ℝ) ^ 2 := by
      simp only [f, quadForm_two A hA.1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Δ, det_two_symm A hA.1]
      change c * (a * (v.1 : ℝ) ^ 2 + 2 * b * ((v.1 : ℝ) * (v.2 : ℝ)) + c * (v.2 : ℝ) ^ 2) =
        (b * (v.1 : ℝ) + c * (v.2 : ℝ)) ^ 2 + (a * c - b ^ 2) * (v.1 : ℝ) ^ 2
      rw [add_sq, mul_pow, mul_pow, mul_add, mul_add, sub_mul]
      have t0 : c * (c * (v.2 : ℝ) ^ 2) = c ^ 2 * (v.2 : ℝ) ^ 2 := by
        rw [← mul_assoc, ← sq]
      have t1 : c * (2 * b * ((v.1 : ℝ) * (v.2 : ℝ))) = 2 * (b * (v.1 : ℝ)) * (c * (v.2 : ℝ)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      have t2 : c * (a * (v.1 : ℝ) ^ 2) = a * c * (v.1 : ℝ) ^ 2 := by
        rw [← mul_assoc, mul_comm c a]
      rw [t0, t1, t2]
      have hrearr : ∀ p q r s : ℝ, p + q + r = (s + q + r) + (p - s) := fun p q r s => by
        rw [add_assoc s q r, add_comm s (q + r), add_assoc (q + r) s (p - s),
          add_sub_cancel, add_comm (q + r) p, ← add_assoc]
      exact hrearr (a * c * (v.1 : ℝ) ^ 2) (2 * (b * (v.1 : ℝ)) * (c * (v.2 : ℝ)))
        (c ^ 2 * (v.2 : ℝ) ^ 2) (b ^ 2 * (v.1 : ℝ) ^ 2)
    have hgt : (N : ℤ) < |v.1| ∨ (N : ℤ) < |v.2| := by
      rw [lt_abs, lt_abs]; omega
    rcases hgt with hx | hy
    · have hx_real : c * a / Δ < (v.1 : ℝ) ^ 2 := by
        have h1 : c * a / Δ ≤ (N : ℝ) := by
          have hle1 : (⌈c * a / Δ⌉ : ℝ) ≤ (Int.toNat ⌈c * a / Δ⌉ : ℝ) := by
            have : ⌈c * a / Δ⌉ ≤ (Int.toNat ⌈c * a / Δ⌉ : ℤ) := Int.self_le_toNat _
            exact_mod_cast this
          have hle2 : (Int.toNat ⌈c * a / Δ⌉ : ℝ) ≤ (N : ℝ) := by
            have : Int.toNat ⌈c * a / Δ⌉ ≤ N := by omega
            exact_mod_cast this
          exact (Int.le_ceil _).trans (hle1.trans hle2)
        have h2 : (N : ℝ) < |(v.1 : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast hx
        have h3 : |(v.1 : ℝ)| ≤ (v.1 : ℝ) ^ 2 := by
          have hne : v.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hx; omega
          have hge1 : (1 : ℝ) ≤ |(v.1 : ℝ)| := by
            have : (1 : ℤ) ≤ |v.1| := Int.one_le_abs hne
            exact_mod_cast this
          rw [← sq_abs]
          have := mul_le_mul_of_nonneg_right hge1 (abs_nonneg (v.1 : ℝ))
          simpa [sq] using this
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      have hmul := mul_lt_mul_of_pos_left hx_real hdet
      rw [mul_div_cancel₀ _ (ne_of_gt hdet)] at hmul
      have hcf : c * a < c * f v := by
        rw [hq_id_x]
        exact lt_of_lt_of_le hmul (le_add_of_nonneg_left (sq_nonneg _))
      exact le_of_lt (lt_of_mul_lt_mul_left hcf (le_of_lt hc))
    · have hy_real : a * a / Δ < (v.2 : ℝ) ^ 2 := by
        have h1 : a * a / Δ ≤ (N : ℝ) := by
          have hle1 : (⌈a * a / Δ⌉ : ℝ) ≤ (Int.toNat ⌈a * a / Δ⌉ : ℝ) := by
            have : ⌈a * a / Δ⌉ ≤ (Int.toNat ⌈a * a / Δ⌉ : ℤ) := Int.self_le_toNat _
            exact_mod_cast this
          have hle2 : (Int.toNat ⌈a * a / Δ⌉ : ℝ) ≤ (N : ℝ) := by
            have : Int.toNat ⌈a * a / Δ⌉ ≤ N := by omega
            exact_mod_cast this
          exact (Int.le_ceil _).trans (hle1.trans hle2)
        have h2 : (N : ℝ) < |(v.2 : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast hy
        have h3 : |(v.2 : ℝ)| ≤ (v.2 : ℝ) ^ 2 := by
          have hne : v.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; omega
          have hge1 : (1 : ℝ) ≤ |(v.2 : ℝ)| := by
            have : (1 : ℤ) ≤ |v.2| := Int.one_le_abs hne
            exact_mod_cast this
          rw [← sq_abs]
          have := mul_le_mul_of_nonneg_right hge1 (abs_nonneg (v.2 : ℝ))
          simpa [sq] using this
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      have hmul := mul_lt_mul_of_pos_left hy_real hdet
      rw [mul_div_cancel₀ _ (ne_of_gt hdet)] at hmul
      have haf : a * a < a * f v := by
        rw [hq_id_y]
        exact lt_of_lt_of_le hmul (le_add_of_nonneg_left (sq_nonneg _))
      exact le_of_lt (lt_of_mul_lt_mul_left haf (le_of_lt ha))

private lemma part3_sl2_reduction :
    ∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsPosDef A →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
        0 < congrAct A U 0 0 ∧ congrAct A U 0 0 ≤ congrAct A U 1 1 ∧
        -(congrAct A U 0 0) ≤ 2 * congrAct A U 0 1 ∧
        2 * congrAct A U 0 1 ≤ congrAct A U 0 0 := by
  intro A hA
  rcases exists_global_min_two A hA with ⟨⟨x₀, y₀⟩, hv₀_ne, hmin⟩
  have hgcd : Int.gcd x₀ y₀ = 1 := by
    by_contra hne1
    have hd_pos : 0 < Int.gcd x₀ y₀ := by
      have : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv₀_ne (Prod.ext h.1 h.2)
      rcases this with hx | hy
      · exact Int.gcd_pos_of_ne_zero_left y₀ hx
      · exact Int.gcd_pos_of_ne_zero_right x₀ hy
    have hd_gt1 : 1 < Int.gcd x₀ y₀ := by omega
    let d : ℤ := (Int.gcd x₀ y₀ : ℤ)
    have hdx : d ∣ x₀ := Int.gcd_dvd_left x₀ y₀
    have hdy : d ∣ y₀ := Int.gcd_dvd_right x₀ y₀
    rcases hdx with ⟨x', hx'⟩
    rcases hdy with ⟨y', hy'⟩
    have hv'_ne : (x', y') ≠ (0, 0) := by
      intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp at hx' hy'
      exact hv₀_ne (Prod.ext hx' hy')
    have hle := hmin (x', y') hv'_ne
    have hscale : quadForm A ![(x₀ : ℝ), (y₀ : ℝ)] =
        (d : ℝ) ^ 2 * quadForm A ![(x' : ℝ), (y' : ℝ)] := by
      have hvec : (![(x₀ : ℝ), (y₀ : ℝ)] : Fin 2 → ℝ) = (d : ℝ) • ![(x' : ℝ), (y' : ℝ)] := by
        funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simp [hx']
        | 1, _ => simp [hy']
      rw [hvec]
      unfold quadForm
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, sq]
    have hpos' : 0 < quadForm A ![(x' : ℝ), (y' : ℝ)] := by
      apply hA.2
      intro h
      have h0 : (x' : ℝ) = 0 := by simpa using congrFun h 0
      have h1 : (y' : ℝ) = 0 := by simpa using congrFun h 1
      exact hv'_ne (Prod.ext (Int.cast_eq_zero.mp h0) (Int.cast_eq_zero.mp h1))
    have hd1 : (1 : ℝ) < (d : ℝ) := by
      show (1 : ℝ) < ((Int.gcd x₀ y₀ : ℤ) : ℝ)
      exact_mod_cast hd_gt1
    have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
      have hlt' : (d : ℝ) < (d : ℝ) ^ 2 := by
        have := mul_lt_mul_of_pos_right hd1 (zero_lt_one.trans hd1)
        simpa [sq] using this
      exact hd1.trans hlt'
    have hlt : quadForm A ![(x' : ℝ), (y' : ℝ)] <
        (d : ℝ) ^ 2 * quadForm A ![(x' : ℝ), (y' : ℝ)] := by
      have := mul_lt_mul_of_pos_right hd2 hpos'
      simpa using this
    rw [← hscale] at hlt
    exact not_lt.mpr hle hlt
  let p : ℤ := -(Int.gcdB x₀ y₀)
  let q : ℤ := Int.gcdA x₀ y₀
  have hbez : x₀ * q - y₀ * p = 1 := by
    have h := Int.gcd_eq_gcd_ab x₀ y₀
    rw [hgcd] at h
    dsimp [p, q]
    rw [mul_neg, sub_neg_eq_add]
    exact h.symm
  let U₁ : Matrix (Fin 2) (Fin 2) ℤ := ![![x₀, p], ![y₀, q]]
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_fin_two]
    simpa [U₁, mul_comm] using hbez
  let B₁ := congrAct A U₁
  have hB₁_pd : IsPosDef B₁ := (part1_posDef_cone_and_gln.2.2 A U₁ hA (Or.inl hU₁_det)).1
  have hB₁_00_pos : 0 < B₁ 0 0 := (posDef_two_diag_det B₁ hB₁_pd).1
  let m : ℤ := ⌊-(B₁ 0 1) / B₁ 0 0 + (1 : ℝ) / 2⌋
  let U₂ : Matrix (Fin 2) (Fin 2) ℤ := ![![1, m], ![0, 1]]
  have hU₂_det : U₂.det = 1 := by
    rw [Matrix.det_fin_two]; simp [U₂]
  let U : Matrix (Fin 2) (Fin 2) ℤ := U₁ * U₂
  have hU_det : U.det = 1 := by
    rw [Matrix.det_mul, hU₁_det, hU₂_det, mul_one]
  let B := congrAct A U
  have hB_eq : B = congrAct B₁ U₂ := by
    unfold B B₁ congrAct U
    have hmap : (U₁ * U₂).map (Int.cast : ℤ → ℝ) =
        (U₁.map Int.cast) * (U₂.map Int.cast) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
    rw [hmap, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hB_00 : B 0 0 = B₁ 0 0 := by
    rw [hB_eq, ← quadForm_single (congrAct B₁ U₂) 0, quadForm_congrAct]
    have hvec : (U₂.map (Int.cast : ℤ → ℝ)).mulVec (Pi.single 0 1) = Pi.single 0 1 := by
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => simp [U₂, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.map]
      | 1, _ => simp [U₂, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.map]
    rw [hvec, quadForm_single]
  have hB_01 : B 0 1 = B₁ 0 1 + (m : ℝ) * B₁ 0 0 := by
    rw [hB_eq]
    unfold congrAct
    simp [U₂, Matrix.mul_apply, Matrix.map, Fin.sum_univ_two]
    rw [add_comm, mul_comm]
  have hB1_00_eq : B₁ 0 0 = quadForm A ![(x₀ : ℝ), (y₀ : ℝ)] := by
    rw [← quadForm_single B₁ 0, quadForm_congrAct]
    have hvec : (U₁.map (Int.cast : ℤ → ℝ)).mulVec (Pi.single 0 1) = ![(x₀ : ℝ), (y₀ : ℝ)] := by
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => simp [U₁, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.map]
      | 1, _ => simp [U₁, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.map]
    rw [hvec]
  have hB_00_le_11 : B 0 0 ≤ B 1 1 := by
    rw [hB_00, hB1_00_eq, ← quadForm_single B 1, quadForm_congrAct]
    let w : ℤ × ℤ := (U 0 1, U 1 1)
    have hw_ne : w ≠ (0, 0) := by
      intro hw
      rcases Prod.mk.inj hw with ⟨h0, h1⟩
      have hd : U.det = 0 := by
        rw [Matrix.det_fin_two, h0, h1]; simp
      rw [hU_det] at hd
      exact one_ne_zero hd
    have hvec : (U.map (Int.cast : ℤ → ℝ)).mulVec (Pi.single 1 1) = ![(w.1 : ℝ), (w.2 : ℝ)] := by
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
      | 1, _ => simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hvec]
    exact hmin w hw_ne
  have hm_lo : -(B₁ 0 1) / B₁ 0 0 + (1 : ℝ) / 2 - 1 < (m : ℝ) :=
    sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one (-(B₁ 0 1) / B₁ 0 0 + (1 : ℝ) / 2))
  have hm_hi : (m : ℝ) ≤ -(B₁ 0 1) / B₁ 0 0 + (1 : ℝ) / 2 := Int.floor_le _
  have h2_lo : -(B 0 0) ≤ 2 * B 0 1 := by
    rw [hB_00, hB_01]
    have h1 := mul_lt_mul_of_pos_right hm_lo hB₁_00_pos
    rw [sub_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hB₁_00_pos), one_mul] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 2)
    have hl : 2 * (-(B₁ 0 1) + (1 : ℝ) / 2 * B₁ 0 0 - B₁ 0 0) = -(2 * B₁ 0 1) - B₁ 0 0 := by
      rw [mul_sub, mul_add, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
        mul_neg, two_mul (B₁ 0 0), sub_add_eq_sub_sub, add_sub_cancel_right]
    rw [hl] at h2
    have h3 := add_lt_add_of_le_of_lt (le_refl (2 * B₁ 0 1)) h2
    have h4 : 2 * B₁ 0 1 + (-(2 * B₁ 0 1) - B₁ 0 0) = -(B₁ 0 0) := by
      rw [sub_eq_add_neg, ← add_assoc, add_neg_cancel, zero_add]
    rw [h4] at h3
    have h5 : 2 * B₁ 0 1 + 2 * ((m : ℝ) * B₁ 0 0) = 2 * (B₁ 0 1 + (m : ℝ) * B₁ 0 0) :=
      (mul_add _ _ _).symm
    rw [h5] at h3
    exact le_of_lt h3
  have h2_hi : 2 * B 0 1 ≤ B 0 0 := by
    rw [hB_00, hB_01]
    have h1 := mul_le_mul_of_nonneg_right hm_hi (le_of_lt hB₁_00_pos)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hB₁_00_pos)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have hr : 2 * (-(B₁ 0 1) + (1 : ℝ) / 2 * B₁ 0 0) = -(2 * B₁ 0 1) + B₁ 0 0 := by
      rw [mul_add, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_neg]
    rw [hr] at h2
    have h3 := add_le_add (le_refl (2 * B₁ 0 1)) h2
    have h4 : 2 * B₁ 0 1 + (-(2 * B₁ 0 1) + B₁ 0 0) = B₁ 0 0 := by
      rw [← add_assoc, add_neg_cancel, zero_add]
    rw [h4] at h3
    have h5 : 2 * B₁ 0 1 + 2 * ((m : ℝ) * B₁ 0 0) = 2 * (B₁ 0 1 + (m : ℝ) * B₁ 0 0) :=
      (mul_add _ _ _).symm
    rwa [h5] at h3
  have hB_00_pos : 0 < B 0 0 := by rw [hB_00]; exact hB₁_00_pos
  exact ⟨U, hU_det, hB_00_pos, hB_00_le_11, h2_lo, h2_hi⟩

private lemma part3_hermite_and_witness :
    (∀ B : Matrix (Fin 2) (Fin 2) ℝ, IsPosDef B →
      B 0 0 ≤ B 1 1 → -(B 0 0) ≤ 2 * B 0 1 → 2 * B 0 1 ≤ B 0 0 →
      3 * (B 0 0 * B 1 1) ≤ 4 * B.det) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsMinkowskiReduced A ∧ 3 * (A 0 0 * A 1 1) = 4 * A.det) := by
  constructor
  · intro B hB hac hlo hhi
    have ha : 0 < B 0 0 := (posDef_two_diag_det B hB).1
    have hsq1 : (2 * B 0 1) ^ 2 ≤ (B 0 0) ^ 2 := by
      have habs : |2 * B 0 1| ≤ B 0 0 := abs_le.mpr ⟨hlo, hhi⟩
      rw [← sq_abs (2 * B 0 1), ← sq_abs (B 0 0), abs_of_pos ha, sq, sq]
      exact mul_self_le_mul_self (abs_nonneg _) habs
    have hsq2 : (B 0 0) ^ 2 ≤ B 0 0 * B 1 1 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hac (le_of_lt ha)
    have h4b : 4 * (B 0 1) ^ 2 ≤ B 0 0 * B 1 1 := by
      have h4 : (2 * B 0 1) ^ 2 = 4 * (B 0 1) ^ 2 := by
        rw [mul_pow]; norm_num
      rw [← h4]
      exact hsq1.trans hsq2
    rw [det_two_symm B hB.1, mul_sub]
    have hsub := sub_le_sub_left h4b (4 * (B 0 0 * B 1 1))
    have h3 : 4 * (B 0 0 * B 1 1) - B 0 0 * B 1 1 = 3 * (B 0 0 * B 1 1) := by
      have : (4 : ℝ) = 3 + 1 := by norm_num
      rw [this, add_mul, one_mul, add_sub_cancel_right]
    rwa [h3] at hsub
  · let A2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 2], ![1 / 2, 1]]
    have hsym : A2.transpose = A2 := by
      ext i j
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, hi, j, hj with
      | 0, _, 0, _ => rfl
      | 0, _, 1, _ => rfl
      | 1, _, 0, _ => rfl
      | 1, _, 1, _ => rfl
    have hpd : IsPosDef A2 := by
      refine ⟨hsym, fun x hx => ?_⟩
      rw [quadForm_two A2 hsym x]
      simp only [A2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      have hid : (x 0) ^ 2 + 2 * (1 / 2) * (x 0 * x 1) + (x 1) ^ 2 =
          (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * (x 1) ^ 2 := by
        rw [add_sq, div_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
          mul_div_assoc', mul_assoc 2 (x 0) (x 1),
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), add_assoc ((x 0) ^ 2 + x 0 * x 1)]
        congr 1
        have : (x 1) ^ 2 / 2 ^ 2 + 3 / 4 * (x 1) ^ 2 = (1 / 4 + 3 / 4) * (x 1) ^ 2 := by
          rw [add_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_mul_eq_div]
        rw [this, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, one_mul]
      rw [hid]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx; funext i
          rcases i with ⟨i, hi⟩
          match i, hi with
          | 0, _ => exact h0
          | 1, _ => exact hx1
        rw [hx1, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
        exact sq_pos_of_ne_zero hx0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (by norm_num) (sq_pos_of_ne_zero hx1))
    have hred : IsMinkowskiReduced A2 := by
      rw [part3_m2_iff A2 hpd]
      simp [A2]
    refine ⟨A2, hred, ?_⟩
    rw [det_two_symm A2 hsym]
    simp [A2]
    norm_num

/-! ## Section 4: Part 4 — Minkowski's dimension-5 combinatorial explosion obstruction -/

private noncomputable def matA5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if i = j then (if i.1 = 4 then (9 : ℝ) / 8 else 1)
    else if i.1 = 4 ∨ j.1 = 4 then (1 : ℝ) / 2
    else 0

private lemma matA5_symm : matA5.transpose = matA5 := by
  ext i j
  simp only [Matrix.transpose_apply, matA5, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, or_comm]

private lemma quadForm_matA5 (x : Fin 5 → ℝ) :
    quadForm matA5 x =
      (x 0 + x 4 / 2) ^ 2 + (x 1 + x 4 / 2) ^ 2 +
      (x 2 + x 4 / 2) ^ 2 + (x 3 + x 4 / 2) ^ 2 + (1 : ℝ) / 8 * (x 4) ^ 2 := by
  unfold quadForm Matrix.mulVec
  simp only [dotProduct, Fin.sum_univ_five, matA5, Matrix.of_apply]
  have h0 : ∀ a : ℝ, a * (a + x 4 / 2) + x 4 * (1 / 2 * a) = a ^ 2 + a * x 4 := by
    intro a
    rw [mul_add, sq, add_assoc]
    congr 1
    have h1 : a * (x 4 / 2) = a * x 4 / 2 := (mul_div_assoc a (x 4) 2).symm
    have h2 : x 4 * (1 / 2 * a) = a * x 4 / 2 := by
      rw [one_div_mul_eq_div, ← mul_div_assoc, mul_comm (x 4) a]
    rw [h1, h2, add_halves]
  have hsq : ∀ a : ℝ, (a + x 4 / 2) ^ 2 = a ^ 2 + a * x 4 + (1 : ℝ) / 4 * (x 4) ^ 2 := by
    intro a
    rw [add_sq, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_div_assoc', mul_assoc 2 a (x 4),
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), one_div_mul_eq_div]
  rw [hsq (x 0), hsq (x 1), hsq (x 2), hsq (x 3)]
  simp only [show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide,
    show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (1 : Fin 5) ≠ 0 by decide, show (1 : Fin 5) ≠ 2 by decide,
    show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide,
    show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
    show (3 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 4 by decide,
    show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
    show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide,
    Fin.val_zero, Fin.val_one, show (2 : Fin 5).1 = 2 by rfl,
    show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
    ↓reduceIte, zero_mul, add_zero, zero_add, one_mul, or_self, or_true, true_or,
    show (0 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 4 by decide,
    show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide]
  have h1 : x 4 * (1 / 2 * x 0 + 1 / 2 * x 1 + 1 / 2 * x 2 + 1 / 2 * x 3 + 9 / 8 * x 4) =
      x 4 * (1 / 2 * x 0) + x 4 * (1 / 2 * x 1) + x 4 * (1 / 2 * x 2) +
      x 4 * (1 / 2 * x 3) + (9 : ℝ) / 8 * (x 4) ^ 2 := by
    simp only [mul_add, sq]
    congr 1
    rw [← mul_assoc, mul_comm (x 4) (9 / 8), mul_assoc]
  rw [h1]
  have hhalf : (1 : ℝ) / 2 * x 4 = x 4 / 2 := by rw [one_div_mul_eq_div]
  rw [hhalf]
  have h98 : (9 : ℝ) / 8 * (x 4) ^ 2 =
      (1 : ℝ) / 4 * (x 4) ^ 2 + (1 : ℝ) / 4 * (x 4) ^ 2 +
      (1 : ℝ) / 4 * (x 4) ^ 2 + (1 : ℝ) / 4 * (x 4) ^ 2 + (1 : ℝ) / 8 * (x 4) ^ 2 := by
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
    congr 1; norm_num
  rw [h98]
  have hcombine : ∀ a b c d e0 e1 e2 e3 f0 f1 f2 f3 g : ℝ,
      a + b + c + d + (e0 + e1 + e2 + e3 + (f0 + f1 + f2 + f3 + g)) =
      (a + e0 + f0) + (b + e1 + f1) + (c + e2 + f2) + (d + e3 + f3) + g := by
    intro a b c d e0 e1 e2 e3 f0 f1 f2 f3 g
    simp only [add_left_comm, add_comm]
  rw [hcombine, h0 (x 0), h0 (x 1), h0 (x 2), h0 (x 3)]

private lemma part4_dim5_obstruction :
    ∃ A : Matrix (Fin 5) (Fin 5) ℝ,
      IsPosDef A ∧
      (∀ (k : Fin 5) (hk : k.1 + 1 < 5), 0 ≤ A k ⟨k.1 + 1, hk⟩) ∧
      (∀ (k : Fin 5) (w : Fin 5 → ℤ),
        (∀ i : Fin 5, w i = -1 ∨ w i = 0 ∨ w i = 1) → IsTailPrimitive k w →
        A k k ≤ quadForm A (fun i => (w i : ℝ))) ∧
      ¬ IsMinkowskiReduced A := by
  refine ⟨matA5, ?_, ?_, ?_, ?_⟩
  · refine ⟨matA5_symm, fun x hx => ?_⟩
    rw [quadForm_matA5]
    by_cases hx4 : x 4 = 0
    · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx; funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => exact h.1
        | 1, _ => exact h.2.1
        | 2, _ => exact h.2.2.1
        | 3, _ => exact h.2.2.2
        | 4, _ => exact hx4
      simp only [hx4, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      rcases hnz with h | h | h | h
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
          (sq_pos_of_ne_zero h) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
          (sq_nonneg _) (sq_pos_of_ne_zero h)) (sq_nonneg _)) (sq_nonneg _)
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero h)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (sq_pos_of_ne_zero h)
    · have h4pos : 0 < (1 : ℝ) / 8 * (x 4) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero hx4)
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)) h4pos
  · intro k hk
    match k with
    | ⟨0, _⟩ => simp [matA5]
    | ⟨1, _⟩ => simp [matA5]
    | ⟨2, _⟩ => simp [matA5]
    | ⟨3, _⟩ => simp [matA5]
    | ⟨4, _⟩ => simp at hk
  · intro k w htern hprim
    rw [quadForm_matA5]
    have hdiag_le : matA5 k k ≤ (9 : ℝ) / 8 := by
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [matA5]; norm_num
      | 4, _ => simp [matA5]
    rcases htern 4 with hw4 | hw4 | hw4
    · -- w 4 = -1
      have hterm : ∀ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) →
          (1 : ℝ) / 4 ≤ ((z : ℝ) + ((-1 : ℤ) : ℝ) / 2) ^ 2 := by
        intro z hz
        rcases hz with rfl | rfl | rfl <;> norm_num
      have h0 := hterm (w 0) (htern 0)
      have h1 := hterm (w 1) (htern 1)
      have h2 := hterm (w 2) (htern 2)
      have h3 := hterm (w 3) (htern 3)
      rw [hw4]
      have hsum : (9 : ℝ) / 8 ≤
          ((w 0 : ℝ) + ((-1 : ℤ) : ℝ) / 2) ^ 2 + ((w 1 : ℝ) + ((-1 : ℤ) : ℝ) / 2) ^ 2 +
          ((w 2 : ℝ) + ((-1 : ℤ) : ℝ) / 2) ^ 2 + ((w 3 : ℝ) + ((-1 : ℤ) : ℝ) / 2) ^ 2 +
          1 / 8 * ((-1 : ℤ) : ℝ) ^ 2 := by
        have h := add_le_add (add_le_add (add_le_add h0 h1) h2) h3
        have h9 : (9 : ℝ) / 8 = 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 8 * ((-1 : ℤ) : ℝ) ^ 2 := by
          norm_num
        rw [h9]
        exact add_le_add h le_rfl
      exact hdiag_le.trans hsum
    · -- w 4 = 0: then k ≠ 4 (otherwise tail sum = 0 ≠ 1) and some w i ≠ 0 (i < 4)
      have hk_ne4 : k.1 ≠ 4 := by
        intro hk4
        rcases hprim with ⟨u, hu⟩
        have hsum0 : (∑ j : Fin 5, if k ≤ j then u j * w j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hle
          · have hj4 : j = 4 := Fin.ext (by omega)
            rw [hj4, hw4, mul_zero]
          · rfl
        rw [hsum0] at hu
        exact zero_ne_one hu
      have hdiag1 : matA5 k k = 1 := by
        simp [matA5, hk_ne4]
      have hnz : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 := by
        by_contra h
        push Not at h
        rcases hprim with ⟨u, hu⟩
        have hsum0 : (∑ j : Fin 5, if k ≤ j then u j * w j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs
          · match j with
            | ⟨0, _⟩ => change u 0 * w 0 = 0; rw [h.1, mul_zero]
            | ⟨1, _⟩ => change u 1 * w 1 = 0; rw [h.2.1, mul_zero]
            | ⟨2, _⟩ => change u 2 * w 2 = 0; rw [h.2.2.1, mul_zero]
            | ⟨3, _⟩ => change u 3 * w 3 = 0; rw [h.2.2.2, mul_zero]
            | ⟨4, _⟩ => change u 4 * w 4 = 0; rw [hw4, mul_zero]
          · rfl
        rw [hsum0] at hu
        exact zero_ne_one hu
      simp only [hdiag1, hw4, Int.cast_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero]
      have hsq1 : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := fun z hz => by
        have : (1 : ℤ) ≤ z ^ 2 := by
          have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
          rw [← sq_abs]
          simpa [sq] using mul_self_le_mul_self (by omega) h1
        exact_mod_cast this
      rcases hnz with h | h | h | h
      · exact (hsq1 _ h).trans (le_add_of_nonneg_right (sq_nonneg _) |>.trans
          (le_add_of_nonneg_right (sq_nonneg _)) |>.trans (le_add_of_nonneg_right (sq_nonneg _)))
      · exact (hsq1 _ h).trans (le_add_of_nonneg_left (sq_nonneg _) |>.trans
          (le_add_of_nonneg_right (sq_nonneg _)) |>.trans (le_add_of_nonneg_right (sq_nonneg _)))
      · exact (hsq1 _ h).trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
          |>.trans (le_add_of_nonneg_right (sq_nonneg _)))
      · exact (hsq1 _ h).trans (le_add_of_nonneg_left
          (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
    · -- w 4 = 1
      have hterm : ∀ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) →
          (1 : ℝ) / 4 ≤ ((z : ℝ) + ((1 : ℤ) : ℝ) / 2) ^ 2 := by
        intro z hz
        rcases hz with rfl | rfl | rfl <;> norm_num
      have h0 := hterm (w 0) (htern 0)
      have h1 := hterm (w 1) (htern 1)
      have h2 := hterm (w 2) (htern 2)
      have h3 := hterm (w 3) (htern 3)
      rw [hw4]
      have hsum : (9 : ℝ) / 8 ≤
          ((w 0 : ℝ) + ((1 : ℤ) : ℝ) / 2) ^ 2 + ((w 1 : ℝ) + ((1 : ℤ) : ℝ) / 2) ^ 2 +
          ((w 2 : ℝ) + ((1 : ℤ) : ℝ) / 2) ^ 2 + ((w 3 : ℝ) + ((1 : ℤ) : ℝ) / 2) ^ 2 +
          1 / 8 * ((1 : ℤ) : ℝ) ^ 2 := by
        have h := add_le_add (add_le_add (add_le_add h0 h1) h2) h3
        have h9 : (9 : ℝ) / 8 = 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 8 * ((1 : ℤ) : ℝ) ^ 2 := by
          norm_num
        rw [h9]
        exact add_le_add h le_rfl
      exact hdiag_le.trans hsum
  · intro hred
    let v : Fin 5 → ℤ := ![1, 1, 1, 1, -2]
    have hv_prim : IsTailPrimitive 0 v := by
      refine ⟨Pi.single 0 1, ?_⟩
      simp [v, Pi.single_apply]
    have hle := hred.2.1 0 v hv_prim
    rw [quadForm_matA5] at hle
    have hdiag0 : matA5 0 0 = 1 := by simp [matA5]
    rw [hdiag0] at hle
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    norm_num at hle

end OMA.P_mo_176033

theorem OMA.solution : type_of% @OMA.S_mo_176033.main :=
  ⟨OMA.P_mo_176033.part1_posDef_cone_and_gln,
   OMA.P_mo_176033.part2_minkowski_cone_and_bounds,
   ⟨OMA.P_mo_176033.part3_m2_iff,
    OMA.P_mo_176033.part3_sl2_reduction,
    OMA.P_mo_176033.part3_hermite_and_witness.1,
    OMA.P_mo_176033.part3_hermite_and_witness.2⟩,
   OMA.P_mo_176033.part4_dim5_obstruction⟩
