import OMAStatements.S_mo_499572
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-499572`: Equivariant Mapping Class Groups of the Torus

Elementary first-principles proof of all four parts:
1. Direct `2 × 2` integer matrix verification of the 6 crystallographic generators and relations.
2. Exact determinant-unit classification (`det A = ±1`) combined with Gaussian units
   `a² + b² = 1`, Eisenstein units `a² - a b + b² = 1`, and difference-of-squares units
   `a² - b² = ±1`, classifying `Z_{GL₂(ℤ)}(G)` for all 11 non-trivial arithmetic crystal classes.
3. Exact normalizer classification `N_{GL₂(ℤ)}(C₄) = D₄` (order 8) and
   `N_{GL₂(ℤ)}(C₃) = D₆` (order 12).
4. Exact integer-lattice fixed-point classification `(T²)ᴳ` on `[0, 1)²` via integer bounds on
   `(g - I₂) t ∈ ℤ²`.
-/

namespace OMA.P_mo_499572

open OMA.S_mo_499572

private lemma det_eq_pm_one {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsGL2Z A) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 ∨ A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1 := by
  rcases hA with ⟨B, hAB, _⟩
  have h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAB 0) 0
  have h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAB 0) 1
  have h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAB 1) 0
  have h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAB 1) 1
  have hmul : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) = 1 := by
    calc (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)
        = (A 0 0 * B 0 0 + A 0 1 * B 1 0) * (A 1 0 * B 0 1 + A 1 1 * B 1 1) -
            (A 0 0 * B 0 1 + A 0 1 * B 1 1) * (A 1 0 * B 0 0 + A 1 1 * B 1 0) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [h00, h11, h01, h10]
      _ = 1 := by ring
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

private lemma isGL2Z_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) : IsGL2Z A := by
  refine ⟨Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma isGL2Z_of_det_eq_neg_one {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1) : IsGL2Z A := by
  refine ⟨Matrix.of ![![-A 1 1, A 0 1], ![A 1 0, -A 0 0]], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma gaussian_units {a b : ℤ} (h : a * a + b * b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hca : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hcb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases hca with rfl | rfl | rfl <;> rcases hcb with rfl | rfl | rfl <;> omega

private lemma eisenstein_units {a b : ℤ} (h : a * a - a * b + b * b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    have h4 : 3 * a * a + (2 * b - a) * (2 * b - a) = 4 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    have h4 : (2 * a - b) * (2 * a - b) + 3 * b * b = 4 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hca : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hcb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases hca with rfl | rfl | rfl <;> rcases hcb with rfl | rfl | rfl <;> omega

private lemma diff_sq_units {a b : ℤ} (h : a * a - b * b = 1 ∨ a * a - b * b = -1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  rcases h with h1 | h2
  · have hfac : (a - b) * (a + b) = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
  · have hfac : (b - a) * (b + a) = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨p, q⟩ | ⟨p, q⟩ <;> omega

private lemma cent_rot4 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot4 = rot4 * A) ↔ A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 := by
  constructor
  · rintro ⟨hGL, hcomm⟩
    have h00 : A 0 1 = -A 1 0 := by
      have h := congrFun (congrFun hcomm 0) 0
      simp [rot4, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have h01 : A 0 0 = A 1 1 := by
      have h := congrFun (congrFun hcomm 0) 1
      simp [rot4, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hdet := det_eq_pm_one hGL
    rw [← h01, h00] at hdet
    have hsq : A 0 0 * A 0 0 + A 1 0 * A 1 0 = 1 := by
      rcases hdet with h1 | h2
      · linarith
      · exfalso; nlinarith [mul_self_nonneg (A 0 0), mul_self_nonneg (A 1 0)]
    rcases gaussian_units hsq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [← h01, h00, ha, hb]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [← h01, h00, ha, hb]
    · right; right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [rot4, ← h01, h00, ha, hb]
    · right; right; right; ext i j; fin_cases i <;> fin_cases j <;> simp [rot4, ← h01, h00, ha, hb]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), rfl⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩

private lemma anticent_rot4 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot4 = (-rot4) * A) ↔
      A = reflRect ∨ A = -reflRect ∨ A = reflRhomb ∨ A = -reflRhomb := by
  constructor
  · rintro ⟨hGL, hanti⟩
    have h00 : A 0 1 = A 1 0 := by
      have h := congrFun (congrFun hanti 0) 0
      simp [rot4, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have h01 : A 1 1 = -A 0 0 := by
      have h := congrFun (congrFun hanti 0) 1
      simp [rot4, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hdet := det_eq_pm_one hGL
    rw [h01, h00] at hdet
    have hsq : A 0 0 * A 0 0 + A 1 0 * A 1 0 = 1 := by
      rcases hdet with h1 | h2
      · exfalso; nlinarith [mul_self_nonneg (A 0 0), mul_self_nonneg (A 1 0)]
      · linarith
    rcases gaussian_units hsq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [reflRect, h01, h00, ha, hb]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [reflRect, h01, h00, ha, hb]
    · right; right; left
      ext i j; fin_cases i <;> fin_cases j <;> simp [reflRhomb, h01, h00, ha, hb]
    · right; right; right
      ext i j; fin_cases i <;> fin_cases j <;> simp [reflRhomb, h01, h00, ha, hb]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩

private lemma cent_rot3 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot3 = rot3 * A) ↔
      A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) := by
  constructor
  · rintro ⟨hGL, hcomm⟩
    have h00 : A 0 1 = -A 1 0 := by
      have h := congrFun (congrFun hcomm 0) 0
      simp [rot3, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have h01 : A 1 1 = A 0 0 - A 1 0 := by
      have h := congrFun (congrFun hcomm 0) 1
      simp [rot3, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hdet := det_eq_pm_one hGL
    rw [h01, h00] at hdet
    have hsq : A 0 0 * A 0 0 - A 0 0 * A 1 0 + A 1 0 * A 1 0 = 1 := by
      rcases hdet with h1 | h2
      · linarith
      · exfalso
        have h4 : (2 * A 0 0 - A 1 0) * (2 * A 0 0 - A 1 0) + 3 * A 1 0 * A 1 0 = -4 := by
          linarith
        nlinarith [mul_self_nonneg (2 * A 0 0 - A 1 0), mul_self_nonneg (A 1 0)]
    rcases eisenstein_units hsq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h00, ha, hb]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h00, ha, hb]
    · right; right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [rot3, h01, h00, ha, hb]
    · right; right; right; left
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot3, h01, h00, ha, hb]
    · right; right; right; right; right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot3, Matrix.mul_apply, Fin.sum_univ_two, h01, h00, ha, hb]
    · right; right; right; right; left
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot3, Matrix.mul_apply, Fin.sum_univ_two, h01, h00, ha, hb]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), rfl⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by decide⟩

private lemma anticent_rot3 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot3 = (rot3 * rot3) * A) ↔
      A = reflRhomb ∨ A = -reflRhomb ∨ A = rot3 * reflRhomb ∨ A = -(rot3 * reflRhomb) ∨
      A = rot3 * rot3 * reflRhomb ∨ A = -(rot3 * rot3 * reflRhomb) := by
  have hS : reflRhomb * reflRhomb = 1 := by decide
  constructor
  · rintro ⟨hGL, hanti⟩
    have hGL' : IsGL2Z (A * reflRhomb) := by
      rcases hGL with ⟨B, hAB, hBA⟩
      refine ⟨reflRhomb * B, ?_, ?_⟩
      · calc A * reflRhomb * (reflRhomb * B) = A * (reflRhomb * reflRhomb) * B := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hS, Matrix.mul_one, hAB]
      · calc reflRhomb * B * (A * reflRhomb) = reflRhomb * (B * A) * reflRhomb := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hBA, Matrix.mul_one, hS]
    have hcomm : (A * reflRhomb) * rot3 = rot3 * (A * reflRhomb) := by
      calc A * reflRhomb * rot3 = A * (reflRhomb * rot3) := by simp only [Matrix.mul_assoc]
        _ = A * (rot3 * rot3 * reflRhomb) := by
            rw [show reflRhomb * rot3 = rot3 * rot3 * reflRhomb by decide]
        _ = (A * rot3) * rot3 * reflRhomb := by simp only [Matrix.mul_assoc]
        _ = (rot3 * rot3 * A) * rot3 * reflRhomb := by rw [hanti]
        _ = rot3 * rot3 * (A * rot3) * reflRhomb := by simp only [Matrix.mul_assoc]
        _ = rot3 * rot3 * (rot3 * rot3 * A) * reflRhomb := by rw [hanti]
        _ = (rot3 * rot3 * rot3) * rot3 * A * reflRhomb := by simp only [Matrix.mul_assoc]
        _ = rot3 * (A * reflRhomb) := by
            rw [show rot3 * rot3 * rot3 = 1 by decide, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    have hclass := (cent_rot3 (A * reflRhomb)).mp ⟨hGL', hcomm⟩
    have hAeq : A = (A * reflRhomb) * reflRhomb := by
      rw [Matrix.mul_assoc, hS, Matrix.mul_one]
    rcases hclass with h | h | h | h | h | h
    · left; rw [hAeq, h, Matrix.one_mul]
    · right; left; rw [hAeq, h, Matrix.neg_mul, Matrix.one_mul]
    · right; right; left; rw [hAeq, h]
    · right; right; right; left; rw [hAeq, h, Matrix.neg_mul]
    · right; right; right; right; left; rw [hAeq, h]
    · right; right; right; right; right; rw [hAeq, h, Matrix.neg_mul]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by decide⟩

private lemma cent_reflRect (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * reflRect = reflRect * A) ↔
      A = 1 ∨ A = -1 ∨ A = reflRect ∨ A = -reflRect := by
  constructor
  · rintro ⟨hGL, hcomm⟩
    have h01 : A 0 1 = 0 := by
      have h := congrFun (congrFun hcomm 0) 1
      simp [reflRect, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have h10 : A 1 0 = 0 := by
      have h := congrFun (congrFun hcomm 1) 0
      simp [reflRect, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hdet := det_eq_pm_one hGL
    rw [h01, h10] at hdet
    have hmul : A 0 0 * A 1 1 = 1 ∨ A 0 0 * A 1 1 = -1 := by
      rcases hdet with h1 | h2
      · left; linarith
      · right; linarith
    rcases hmul with h1 | h2
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, ha, hd]
      · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, ha, hd]
    · have h2' : A 0 0 * (-A 1 1) = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2' with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hd' : A 1 1 = -1 := by omega
        right; right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [reflRect, h01, h10, ha, hd']
      · have hd' : A 1 1 = 1 := by omega
        right; right; right
        ext i j; fin_cases i <;> fin_cases j <;> simp [reflRect, h01, h10, ha, hd']
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), rfl⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by simp⟩

private lemma cent_reflRhomb (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * reflRhomb = reflRhomb * A) ↔
      A = 1 ∨ A = -1 ∨ A = reflRhomb ∨ A = -reflRhomb := by
  constructor
  · rintro ⟨hGL, hcomm⟩
    have h00 : A 0 1 = A 1 0 := by
      have h := congrFun (congrFun hcomm 0) 0
      simp [reflRhomb, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have h01 : A 0 0 = A 1 1 := by
      have h := congrFun (congrFun hcomm 0) 1
      simp [reflRhomb, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hdet := det_eq_pm_one hGL
    rw [← h01, h00] at hdet
    rcases diff_sq_units hdet with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [← h01, h00, ha, hb]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [← h01, h00, ha, hb]
    · right; right; left
      ext i j; fin_cases i <;> fin_cases j <;> simp [reflRhomb, ← h01, h00, ha, hb]
    · right; right; right
      ext i j; fin_cases i <;> fin_cases j <;> simp [reflRhomb, ← h01, h00, ha, hb]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), rfl⟩
    · exact ⟨isGL2Z_of_det_eq_neg_one (by decide), by simp⟩

end OMA.P_mo_499572

theorem OMA.solution : type_of% @OMA.S_mo_499572.main := by
  open OMA.S_mo_499572 OMA.P_mo_499572 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  · refine ⟨?_, cent_rot4, cent_rot3, ?_, cent_reflRect, cent_reflRhomb, ?_, ?_, ?_⟩
    · intro A _
      simp [rot2]
    · intro A
      have h63 : A * rot6 = rot6 * A ↔ A * rot3 = rot3 * A := by
        have h6 : rot6 = -(rot3 * rot3) := by decide
        have h3 : rot3 = rot6 * rot6 := by decide
        constructor
        · intro h
          rw [h3, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
        · intro h
          rw [h6, Matrix.mul_neg, Matrix.neg_mul]
          congr 1
          rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
      rw [h63]
      exact cent_rot3 A
    · intro A
      constructor
      · rintro ⟨hGL, h4, hS⟩
        rcases (cent_rot4 A).mp ⟨hGL, h4⟩ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; exact (by decide : rot4 * reflRect ≠ reflRect * rot4) hS
        · exfalso; exact (by decide : (-rot4) * reflRect ≠ reflRect * (-rot4)) hS
      · rintro (rfl | rfl)
        · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp, by simp⟩
        · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp, by simp⟩
    · intro A
      constructor
      · rintro ⟨hGL, h3, hS⟩
        rcases (cent_rot3 A).mp ⟨hGL, h3⟩ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; exact (by decide : rot3 * reflRhomb ≠ reflRhomb * rot3) hS
        · exfalso; exact (by decide : (-rot3) * reflRhomb ≠ reflRhomb * (-rot3)) hS
        · exfalso; exact (by decide : (rot3 * rot3) * reflRhomb ≠ reflRhomb * (rot3 * rot3)) hS
        · exfalso
          exact (by decide : (-(rot3 * rot3)) * reflRhomb ≠ reflRhomb * (-(rot3 * rot3))) hS
      · rintro (rfl | rfl)
        · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp, by simp⟩
        · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp, by simp⟩
    · intro A
      constructor
      · rintro ⟨hGL, h6, hS⟩
        have h3 : A * rot3 = rot3 * A := by
          have h3eq : rot3 = rot6 * rot6 := by decide
          rw [h3eq, ← Matrix.mul_assoc, h6, Matrix.mul_assoc, h6, ← Matrix.mul_assoc]
        rcases (cent_rot3 A).mp ⟨hGL, h3⟩ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; exact (by decide : rot3 * reflRhomb ≠ reflRhomb * rot3) hS
        · exfalso; exact (by decide : (-rot3) * reflRhomb ≠ reflRhomb * (-rot3)) hS
        · exfalso; exact (by decide : (rot3 * rot3) * reflRhomb ≠ reflRhomb * (rot3 * rot3)) hS
        · exfalso
          exact (by decide : (-(rot3 * rot3)) * reflRhomb ≠ reflRhomb * (-(rot3 * rot3))) hS
      · rintro (rfl | rfl)
        · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp, by simp⟩
        · exact ⟨isGL2Z_of_det_eq_one (by decide), by simp, by simp⟩
  · refine ⟨?_, ?_⟩
    · intro A
      constructor
      · rintro ⟨hGL, h4 | h4'⟩
        · rcases (cent_rot4 A).mp ⟨hGL, h4⟩ with h | h | h | h <;> simp [h]
        · rcases (anticent_rot4 A).mp ⟨hGL, h4'⟩ with h | h | h | h <;> simp [h]
      · rintro (h | h | h | h | h | h | h | h)
        · have ⟨g, c⟩ := (cent_rot4 A).mpr (Or.inl h); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot4 A).mpr (Or.inr (Or.inl h)); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot4 A).mpr (Or.inr (Or.inr (Or.inl h))); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot4 A).mpr (Or.inr (Or.inr (Or.inr h))); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (anticent_rot4 A).mpr (Or.inl h); exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot4 A).mpr (Or.inr (Or.inl h)); exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot4 A).mpr (Or.inr (Or.inr (Or.inl h))); exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot4 A).mpr (Or.inr (Or.inr (Or.inr h))); exact ⟨g, Or.inr c⟩
    · intro A
      constructor
      · rintro ⟨hGL, h3 | h3'⟩
        · rcases (cent_rot3 A).mp ⟨hGL, h3⟩ with h | h | h | h | h | h <;> simp [h]
        · rcases (anticent_rot3 A).mp ⟨hGL, h3'⟩ with h | h | h | h | h | h <;> simp [h]
      · rintro (h | h | h | h | h | h | h | h | h | h | h | h)
        · have ⟨g, c⟩ := (cent_rot3 A).mpr (Or.inl h); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot3 A).mpr (Or.inr (Or.inl h)); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot3 A).mpr (Or.inr (Or.inr (Or.inl h))); exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot3 A).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot3 A).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (cent_rot3 A).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          exact ⟨g, Or.inl c⟩
        · have ⟨g, c⟩ := (anticent_rot3 A).mpr (Or.inl h); exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot3 A).mpr (Or.inr (Or.inl h)); exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot3 A).mpr (Or.inr (Or.inr (Or.inl h))); exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot3 A).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot3 A).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          exact ⟨g, Or.inr c⟩
        · have ⟨g, c⟩ := (anticent_rot3 A).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          exact ⟨g, Or.inr c⟩
  · intro t1 t2 ht10 ht11 ht20 ht21
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        have h1l : (-2 : ℤ) < z1 := by exact_mod_cast (by linarith : (-2 : ℚ) < z1)
        have h1u : z1 ≤ 0 := by exact_mod_cast (by linarith : (z1 : ℚ) ≤ 0)
        have h2l : (-2 : ℤ) < z2 := by exact_mod_cast (by linarith : (-2 : ℚ) < z2)
        have h2u : z2 ≤ 0 := by exact_mod_cast (by linarith : (z2 : ℚ) ≤ 0)
        have hc1 : z1 = 0 ∨ z1 = -1 := by omega
        have hc2 : z2 = 0 ∨ z2 = -1 := by omega
        rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
        · left; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
        · right; right; left; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
        · right; left; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
        · right; right; right; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, 0, by norm_num, by norm_num⟩
        · exact ⟨-1, 0, by norm_num, by norm_num⟩
        · exact ⟨0, -1, by norm_num, by norm_num⟩
        · exact ⟨-1, -1, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        have h1l : (-2 : ℤ) < z1 := by exact_mod_cast (by linarith : (-2 : ℚ) < z1)
        have h1u : z1 ≤ 0 := by exact_mod_cast (by linarith : (z1 : ℚ) ≤ 0)
        have h2l : (-1 : ℤ) < z2 := by exact_mod_cast (by linarith : (-1 : ℚ) < z2)
        have h2u : z2 < 1 := by exact_mod_cast (by linarith : (z2 : ℚ) < 1)
        have hc1 : z1 = 0 ∨ z1 = -1 := by omega
        have hc2 : z2 = 0 := by omega
        subst hc2
        rcases hc1 with rfl | rfl
        · left; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
        · right; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, 0, by norm_num, by norm_num⟩
        · exact ⟨-1, 0, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        have h1l : (-2 : ℤ) < z1 := by exact_mod_cast (by linarith : (-2 : ℚ) < z1)
        have h1u : z1 ≤ 0 := by exact_mod_cast (by linarith : (z1 : ℚ) ≤ 0)
        have h2l : (-2 : ℤ) < z2 := by exact_mod_cast (by linarith : (-2 : ℚ) < z2)
        have h2u : z2 < 1 := by exact_mod_cast (by linarith : (z2 : ℚ) < 1)
        have hc1 : z1 = 0 ∨ z1 = -1 := by omega
        have hc2 : z2 = 0 ∨ z2 = -1 := by omega
        rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
        · left; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
        · exfalso; push_cast at hz1 hz2; linarith
        · right; right; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
        · right; left; push_cast at hz1 hz2; exact ⟨by linarith, by linarith⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, 0, by norm_num, by norm_num⟩
        · exact ⟨-1, -1, by norm_num, by norm_num⟩
        · exact ⟨-1, 0, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        have h1l : (-1 : ℤ) < z1 := by exact_mod_cast (by linarith : (-1 : ℚ) < z1)
        have h1u : z1 ≤ 0 := by exact_mod_cast (by linarith : (z1 : ℚ) ≤ 0)
        have h2l : (-1 : ℤ) < z2 := by exact_mod_cast (by linarith : (-1 : ℚ) < z2)
        have h2u : z2 < 1 := by exact_mod_cast (by linarith : (z2 : ℚ) < 1)
        have hc1 : z1 = 0 := by omega
        have hc2 : z2 = 0 := by omega
        subst hc1; subst hc2
        push_cast at hz1 hz2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, 0, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z2, hz2⟩
        have h2l : (-2 : ℤ) < z2 := by exact_mod_cast (by linarith : (-2 : ℚ) < z2)
        have h2u : z2 ≤ 0 := by exact_mod_cast (by linarith : (z2 : ℚ) ≤ 0)
        have hc2 : z2 = 0 ∨ z2 = -1 := by omega
        rcases hc2 with rfl | rfl
        · left; push_cast at hz2; linarith
        · right; push_cast at hz2; linarith
      · rintro (rfl | rfl)
        · exact ⟨0, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, _⟩
        have h1l : (-1 : ℤ) < z1 := by exact_mod_cast (by linarith : (-1 : ℚ) < z1)
        have h1u : z1 < 1 := by exact_mod_cast (by linarith : (z1 : ℚ) < 1)
        have hc1 : z1 = 0 := by omega
        subst hc1
        push_cast at hz1
        linarith
      · intro h
        exact ⟨0, 0, by simp [h], by simp [h]⟩
