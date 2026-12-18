import OMAStatements.S_mo_432225
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_432225

open scoped BigOperators
open Polynomial
open OMA.S_mo_432225

section Helpers

/-! ### 1. Projective Equivalence and Basic Polynomial Lemmas -/

private lemma polyProjEq_refl (P : Polynomial ℂ) : PolyProjEq P P :=
  ⟨1, one_ne_zero, by simp⟩

private lemma polyProjEq_mul {P₁ Q₁ P₂ Q₂ : Polynomial ℂ}
    (h1 : PolyProjEq P₁ Q₁) (h2 : PolyProjEq P₂ Q₂) :
    PolyProjEq (P₁ * P₂) (Q₁ * Q₂) := by
  rcases h1 with ⟨c₁, hc₁, rfl⟩
  rcases h2 with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [map_mul]; ring⟩

private lemma polyProjEq_pow {P Q : Polynomial ℂ} (h : PolyProjEq P Q) :
    ∀ k : ℕ, PolyProjEq (P ^ k) (Q ^ k)
  | 0 => by simp [polyProjEq_refl]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact polyProjEq_mul (polyProjEq_pow h k) h

private lemma polyProjEq_prod {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, PolyProjEq (f i) (g i)) :
    PolyProjEq (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyProjEq_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact polyProjEq_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma hopfFactor_coeff_zero (u v : ℂ) : (hopfFactor u v).coeff 0 = -v := by
  simp [hopfFactor]

private lemma hopfFactor_coeff_one (u v : ℂ) : (hopfFactor u v).coeff 1 = u := by
  simp [hopfFactor]

private lemma hopfFactor_ne_zero {u v : ℂ} (h : (u, v) ≠ (0, 0)) : hopfFactor u v ≠ 0 := by
  intro h0
  have h1 : u = 0 := by
    have := congrArg (fun P : Polynomial ℂ => P.coeff 1) h0
    simpa [hopfFactor_coeff_one] using this
  have h2 : v = 0 := by
    have := congrArg (fun P : Polynomial ℂ => P.coeff 0) h0
    simpa [hopfFactor_coeff_zero] using this
  exact h (Prod.ext h1 h2)

private lemma hopfFactor_natDegree_le_one (u v : ℂ) : (hopfFactor u v).natDegree ≤ 1 := by
  unfold hopfFactor
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans (natDegree_C_mul_le u X) (by simp)
  · simp

private lemma hopfFactor_pow_natDegree_le (u v : ℂ) (k : ℕ) :
    (hopfFactor u v ^ k).natDegree ≤ k := by
  calc (hopfFactor u v ^ k).natDegree
      ≤ k * (hopfFactor u v).natDegree := natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k (hopfFactor_natDegree_le_one u v)
    _ = k := mul_one k

private lemma hopfFactor_smul (c u v : ℂ) :
    hopfFactor (c * u) (c * v) = C c * hopfFactor u v := by
  simp only [hopfFactor, map_mul]
  ring

private lemma natDegree_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (natDegree_mul_le)
      (Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-! ### 2. Hopf Map: Existence, Projective Uniqueness, and Antipodal Independence -/

private lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simp [Complex.star_def, Complex.normSq_apply]
  · simp [Complex.star_def]; ring

private lemma complex_normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z :=
  Complex.normSq_pos.mpr hz

private lemma pair_normSq_pos {u v : ℂ} (h : (u, v) ≠ (0, 0)) :
    0 < Complex.normSq u + Complex.normSq v := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv => h (Prod.ext hu hv)
    have h1 := complex_normSq_pos_of_ne_zero hv
    have h2 : 0 ≤ Complex.normSq u := Complex.normSq_nonneg u
    linarith
  · have h1 := complex_normSq_pos_of_ne_zero hu
    have h2 : 0 ≤ Complex.normSq v := Complex.normSq_nonneg v
    linarith

private lemma hopfMap_normSq (u v : ℂ) :
    (hopfMap u v 0) ^ 2 + (hopfMap u v 1) ^ 2 + (hopfMap u v 2) ^ 2 =
      (Complex.normSq u + Complex.normSq v) ^ 2 := by
  simp only [hopfMap, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma vec3_normSq_pos {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    0 < (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
  have h0 : 0 ≤ (w 0) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (w 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (w 2) ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have hz0 : w 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz1 : w 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz2 : w 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  apply hw
  funext i
  fin_cases i <;> assumption

private lemma hopfMap_exists (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    ∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ hopfMap u v = w := by
  set S : ℝ := (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2
  have hSpos : 0 < S := vec3_normSq_pos hw
  set R : ℝ := Real.sqrt S
  have hRpos : 0 < R := Real.sqrt_pos.mpr hSpos
  have hRsq : R ^ 2 = S := Real.sq_sqrt hSpos.le
  by_cases hz : 0 ≤ w 2
  · have hpos : 0 < (R + w 2) / 2 := by linarith
    set a : ℝ := Real.sqrt ((R + w 2) / 2)
    have hapos : 0 < a := Real.sqrt_pos.mpr hpos
    have hasq : a ^ 2 = (R + w 2) / 2 := Real.sq_sqrt hpos.le
    set u : ℂ := (a : ℂ)
    set v : ℂ := ⟨w 0 / (2 * a), -(w 1 / (2 * a))⟩
    refine ⟨u, v, ?_, ?_⟩
    · intro h0
      have hu0 : u = 0 := congrArg Prod.fst h0
      have ha0 : a = 0 := Complex.ofReal_eq_zero.mp hu0
      linarith
    · funext i
      have h2a : (2 * a) ≠ 0 := by positivity
      fin_cases i
      · change hopfMap u v 0 = w 0
        simp only [hopfMap, u, v, Complex.star_def, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        field_simp [h2a]; ring
      · change hopfMap u v 1 = w 1
        simp only [hopfMap, u, v, Complex.star_def, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        field_simp [h2a]; ring
      · change hopfMap u v 2 = w 2
        simp only [hopfMap, u, v, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
        have hxy : (w 0) ^ 2 + (w 1) ^ 2 = (R - w 2) * (R + w 2) := by
          have : (R - w 2) * (R + w 2) = R ^ 2 - (w 2) ^ 2 := by ring
          rw [this, hRsq]; simp only [S]; ring
        have h4a : 4 * a ^ 2 = 2 * (R + w 2) := by linarith
        have hvsq : (w 0 / (2 * a)) * (w 0 / (2 * a)) + (-(w 1 / (2 * a))) * (-(w 1 / (2 * a))) =
            (R - w 2) / 2 := by
          have h1 : (w 0 / (2 * a)) * (w 0 / (2 * a)) + (-(w 1 / (2 * a))) * (-(w 1 / (2 * a))) =
              ((w 0) ^ 2 + (w 1) ^ 2) / (4 * a ^ 2) := by ring
          rw [h1, hxy, h4a]
          have hRw : R + w 2 ≠ 0 := by linarith
          field_simp [hRw]
        simp only [mul_zero, add_zero]
        rw [hvsq]
        have : a * a = a ^ 2 := by ring
        linarith
  · push Not at hz
    have hpos : 0 < (R - w 2) / 2 := by linarith
    set b : ℝ := Real.sqrt ((R - w 2) / 2)
    have hbpos : 0 < b := Real.sqrt_pos.mpr hpos
    have hbsq : b ^ 2 = (R - w 2) / 2 := Real.sq_sqrt hpos.le
    set u : ℂ := ⟨w 0 / (2 * b), w 1 / (2 * b)⟩
    set v : ℂ := (b : ℂ)
    refine ⟨u, v, ?_, ?_⟩
    · intro h0
      have hv0 : v = 0 := congrArg Prod.snd h0
      have hb0 : b = 0 := Complex.ofReal_eq_zero.mp hv0
      linarith
    · funext i
      have h2b : (2 * b) ≠ 0 := by positivity
      fin_cases i
      · change hopfMap u v 0 = w 0
        simp only [hopfMap, u, v, Complex.star_def, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        field_simp [h2b]; ring
      · change hopfMap u v 1 = w 1
        simp only [hopfMap, u, v, Complex.star_def, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        field_simp [h2b]; ring
      · change hopfMap u v 2 = w 2
        simp only [hopfMap, u, v, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
        have hxy : (w 0) ^ 2 + (w 1) ^ 2 = (R - w 2) * (R + w 2) := by
          have : (R - w 2) * (R + w 2) = R ^ 2 - (w 2) ^ 2 := by ring
          rw [this, hRsq]; simp only [S]; ring
        have h4b : 4 * b ^ 2 = 2 * (R - w 2) := by linarith
        have husq : (w 0 / (2 * b)) * (w 0 / (2 * b)) + (w 1 / (2 * b)) * (w 1 / (2 * b)) =
            (R + w 2) / 2 := by
          have h1 : (w 0 / (2 * b)) * (w 0 / (2 * b)) + (w 1 / (2 * b)) * (w 1 / (2 * b)) =
              ((w 0) ^ 2 + (w 1) ^ 2) / (4 * b ^ 2) := by ring
          rw [h1, hxy, h4b]
          have hRw : R - w 2 ≠ 0 := by linarith
          field_simp [hRw]
        simp only [mul_zero, add_zero]
        rw [husq]
        have : b * b = b ^ 2 := by ring
        linarith

private lemma hopfMap_unique_scalar {u₁ v₁ u₂ v₂ : ℂ}
    (h1 : (u₁, v₁) ≠ (0, 0)) (h2 : (u₂, v₂) ≠ (0, 0))
    (heq : hopfMap u₁ v₁ = hopfMap u₂ v₂) :
    ∃ c : ℂ, c ≠ 0 ∧ u₂ = c * u₁ ∧ v₂ = c * v₁ := by
  have hsq : (Complex.normSq u₁ + Complex.normSq v₁) ^ 2 =
      (Complex.normSq u₂ + Complex.normSq v₂) ^ 2 := by
    rw [← hopfMap_normSq, ← hopfMap_normSq, heq]
  have hpos1 : 0 ≤ Complex.normSq u₁ + Complex.normSq v₁ := (pair_normSq_pos h1).le
  have hpos2 : 0 ≤ Complex.normSq u₂ + Complex.normSq v₂ := (pair_normSq_pos h2).le
  have hsum : Complex.normSq u₁ + Complex.normSq v₁ = Complex.normSq u₂ + Complex.normSq v₂ := by
    nlinarith
  have hdiff : Complex.normSq u₁ - Complex.normSq v₁ = Complex.normSq u₂ - Complex.normSq v₂ := by
    simpa [hopfMap] using congrFun heq 2
  have hnu : Complex.normSq u₁ = Complex.normSq u₂ := by linarith
  have hprod : u₁ * star v₁ = u₂ * star v₂ := by
    apply Complex.ext
    · have h0 := congrFun heq 0
      simp only [hopfMap] at h0
      linarith
    · have h0 := congrFun heq 1
      simp only [hopfMap] at h0
      linarith
  by_cases hu1 : u₁ = 0
  · have hu2 : u₂ = 0 := by
      have : Complex.normSq u₂ = 0 := by rw [← hnu, hu1, map_zero]
      exact Complex.normSq_eq_zero.mp this
    have hv1 : v₁ ≠ 0 := fun hv => h1 (Prod.ext hu1 hv)
    have hv2 : v₂ ≠ 0 := fun hv => h2 (Prod.ext hu2 hv)
    refine ⟨v₂ / v₁, div_ne_zero hv2 hv1, ?_, ?_⟩
    · simp [hu1, hu2]
    · field_simp [hv1]
  · have hu2 : u₂ ≠ 0 := by
      intro h0
      have : Complex.normSq u₁ = 0 := by rw [hnu, h0, map_zero]
      exact hu1 (Complex.normSq_eq_zero.mp this)
    set c : ℂ := u₂ / u₁
    have hc : c ≠ 0 := div_ne_zero hu2 hu1
    have hcu : u₂ = c * u₁ := by simp only [c]; field_simp [hu1]
    have hcns : Complex.normSq c = 1 := by
      simp only [c, map_div₀, ← hnu]
      exact div_self (complex_normSq_pos_of_ne_zero hu1).ne'
    have hcc : star c * c = 1 := by
      rw [mul_comm, complex_mul_star, hcns, Complex.ofReal_one]
    have hsv : star v₂ = star c * star v₁ := by
      have h3 : u₁ * (c * star v₂) = u₁ * star v₁ := by
        calc u₁ * (c * star v₂) = (c * u₁) * star v₂ := by ring
          _ = u₂ * star v₂ := by rw [← hcu]
          _ = u₁ * star v₁ := hprod.symm
      have h4 : c * star v₂ = star v₁ := mul_left_cancel₀ hu1 h3
      calc star v₂ = 1 * star v₂ := (one_mul _).symm
        _ = (star c * c) * star v₂ := by rw [hcc]
        _ = star c * (c * star v₂) := by ring
        _ = star c * star v₁ := by rw [h4]
    have hcv : v₂ = c * v₁ := by
      have := congrArg star hsv
      simpa [star_mul, mul_comm] using this
    exact ⟨c, hc, hcu, hcv⟩

private lemma hopfMap_unique {u₁ v₁ u₂ v₂ : ℂ}
    (h1 : (u₁, v₁) ≠ (0, 0)) (h2 : (u₂, v₂) ≠ (0, 0))
    (heq : hopfMap u₁ v₁ = hopfMap u₂ v₂) :
    PolyProjEq (hopfFactor u₁ v₁) (hopfFactor u₂ v₂) := by
  rcases hopfMap_unique_scalar h1 h2 heq with ⟨c, hc, rfl, rfl⟩
  exact ⟨c, hc, hopfFactor_smul c u₁ v₁⟩

private lemma hopfMap_antipodal (u v : ℂ) :
    hopfMap (-star v) (star u) = -hopfMap u v := by
  funext i
  fin_cases i
  · simp only [hopfMap, Pi.neg_apply, Complex.star_def, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [hopfMap, Pi.neg_apply, Complex.star_def, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [hopfMap, Pi.neg_apply, Complex.star_def, Complex.normSq_apply,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma hopfFactor_antipodal_linIndep {u v : ℂ} (h : (u, v) ≠ (0, 0))
    {c₁ c₂ : ℂ}
    (hlin : C c₁ * hopfFactor u v + C c₂ * hopfFactor (-star v) (star u) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have heq1 : c₁ * u + c₂ * (-star v) = 0 := by
    have := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlin
    simpa [hopfFactor_coeff_one] using this
  have heq0 : c₁ * (-v) + c₂ * (-star u) = 0 := by
    have := congrArg (fun P : Polynomial ℂ => P.coeff 0) hlin
    simpa [hopfFactor_coeff_zero] using this
  have hdet : u * star u + v * star v = ((Complex.normSq u + Complex.normSq v : ℝ) : ℂ) := by
    rw [complex_mul_star, complex_mul_star, Complex.ofReal_add]
  have hdet_ne : u * star u + v * star v ≠ 0 := by
    rw [hdet]
    exact Complex.ofReal_ne_zero.mpr (pair_normSq_pos h).ne'
  have hc1 : c₁ * (u * star u + v * star v) = 0 := by
    calc c₁ * (u * star u + v * star v)
        = (c₁ * u + c₂ * (-star v)) * star u - (c₁ * (-v) + c₂ * (-star u)) * star v := by ring
      _ = 0 * star u - 0 * star v := by rw [heq1, heq0]
      _ = 0 := by ring
  have hc2 : c₂ * (u * star u + v * star v) = 0 := by
    calc c₂ * (u * star u + v * star v)
        = -(c₁ * u + c₂ * (-star v)) * v - (c₁ * (-v) + c₂ * (-star u)) * u := by ring
      _ = -0 * v - 0 * u := by rw [heq1, heq0]
      _ = 0 := by ring
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hdet_ne,
    (mul_eq_zero.mp hc2).resolve_right hdet_ne⟩

/-! ### 3. SU(2)-Equivariance on `ℂ²`, `ℝ³`, and `Polynomial ℂ` -/

private def su2ActC2 (g : SU2) (p : ℂ × ℂ) : ℂ × ℂ :=
  (g.a * p.1 + g.b * p.2, -(star g.b) * p.1 + star g.a * p.2)

private lemma su2ActC2_normSq (g : SU2) (p : ℂ × ℂ) :
    Complex.normSq (su2ActC2 g p).1 + Complex.normSq (su2ActC2 g p).2 =
      Complex.normSq p.1 + Complex.normSq p.2 := by
  have hdet := g.det_one
  simp only [su2ActC2, Complex.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im] at hdet ⊢
  nlinarith

private lemma su2ActC2_ne_zero (g : SU2) {p : ℂ × ℂ} (hp : p ≠ (0, 0)) :
    su2ActC2 g p ≠ (0, 0) := by
  intro h0
  have hpos := pair_normSq_pos hp
  rw [← su2ActC2_normSq g p, h0] at hpos
  simp at hpos

private lemma hopfMap_su2ActC2 (g : SU2) (u v : ℂ) :
    hopfMap (su2ActC2 g (u, v)).1 (su2ActC2 g (u, v)).2 = su2Ad g (hopfMap u v) := by
  funext i
  fin_cases i
  · simp [hopfMap, su2ActC2, su2Ad, Complex.star_def, Complex.normSq_apply, sq]
    ring
  · simp [hopfMap, su2ActC2, su2Ad, Complex.star_def, Complex.normSq_apply, sq]
    ring
  · simp only [hopfMap, su2ActC2, su2Ad, Complex.star_def,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.normSq_apply]
    ring

private lemma su2Ad_zero (g : SU2) : su2Ad g 0 = 0 := by
  funext i
  fin_cases i <;> simp [su2Ad]

private lemma su2Ad_add (g : SU2) (w₁ w₂ : Fin 3 → ℝ) :
    su2Ad g (w₁ + w₂) = su2Ad g w₁ + su2Ad g w₂ := by
  funext i
  fin_cases i <;>
    (simp only [su2Ad, Pi.add_apply, Complex.star_def, Complex.ofReal_add,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring)

private lemma su2Ad_smul (g : SU2) (c : ℝ) (w : Fin 3 → ℝ) :
    su2Ad g (fun j => c * w j) = fun j => c * su2Ad g w j := by
  funext i
  fin_cases i <;>
    (simp only [su2Ad, Complex.star_def, Complex.ofReal_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring)

private lemma su2Ad_sum {ι : Type*} (g : SU2) (s : Finset ι) (f : ι → Fin 3 → ℝ) :
    su2Ad g (fun j => ∑ i ∈ s, f i j) = fun j => ∑ i ∈ s, su2Ad g (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact su2Ad_zero g
  | insert a s ha ih =>
    have h1 : (fun j => ∑ i ∈ insert a s, f i j) = f a + (fun j => ∑ i ∈ s, f i j) := by
      funext j; simp [Finset.sum_insert ha]
    rw [h1, su2Ad_add, ih]
    funext j; simp [Finset.sum_insert ha]

private lemma su2Ad_ne_zero (g : SU2) {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    su2Ad g w ≠ 0 := by
  rcases hopfMap_exists w hw with ⟨u, v, huv, rfl⟩
  rw [← hopfMap_su2ActC2 g u v]
  intro h0
  have hsq := hopfMap_normSq (su2ActC2 g (u, v)).1 (su2ActC2 g (u, v)).2
  rw [h0] at hsq
  have hpos : 0 < Complex.normSq (su2ActC2 g (u, v)).1 + Complex.normSq (su2ActC2 g (u, v)).2 :=
    pair_normSq_pos (su2ActC2_ne_zero g huv)
  simp only [Pi.zero_apply] at hsq
  nlinarith

private lemma evalRoot_su2ActTriple {r : ℕ} (g : SU2) (α : Fin r → ℝ) (x : CartanTriple r) :
    evalRoot α (su2ActTriple g x) = su2Ad g (evalRoot α x) := by
  have h1 : evalRoot α x = fun j => ∑ i : Fin r, α i * x j i := rfl
  rw [h1, su2Ad_sum]
  funext j
  simp only [evalRoot, dot, su2ActTriple]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2 := congrFun (su2Ad_smul g (α i) (fun k => x k i)) j
  exact h2.symm

private lemma su2PolyAct_hopfFactor (g : SU2) (u v : ℂ) :
    su2PolyAct g 1 (hopfFactor u v) =
      hopfFactor (su2ActC2 g (u, v)).1 (su2ActC2 g (u, v)).2 := by
  unfold su2PolyAct
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hopfFactor_coeff_zero, hopfFactor_coeff_one]
  simp only [pow_zero, pow_one, mul_one,
    Nat.sub_zero, Nat.sub_self, hopfFactor, su2ActC2, map_neg, map_add, map_mul]
  ring

private lemma su2PolyAct_one (g : SU2) : su2PolyAct g 0 1 = 1 := by
  simp [su2PolyAct]

private lemma su2PolyAct_mul (g : SU2) {d₁ d₂ : ℕ} {P Q : Polynomial ℂ}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    su2PolyAct g (d₁ + d₂) (P * Q) = su2PolyAct g d₁ P * su2PolyAct g d₂ Q := by
  set A : Polynomial ℂ := C g.a * X + C (star g.b)
  set B : Polynomial ℂ := C (-g.b) * X + C (star g.a)
  set F : ℕ × ℕ → Polynomial ℂ := fun p =>
    C (P.coeff p.1) * C (Q.coeff p.2) * (A ^ p.1 * B ^ (d₁ - p.1)) *
      (A ^ p.2 * B ^ (d₂ - p.2))
  have hLHS : su2PolyAct g (d₁ + d₂) (P * Q) =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1), ∑ p ∈ Finset.antidiagonal k, F p := by
    unfold su2PolyAct
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 ≤ d₁
    · by_cases hp2 : p.2 ≤ d₂
      · simp only [F, map_mul]
        have hA : A ^ k = A ^ p.1 * A ^ p.2 := by rw [← hpk, pow_add]
        have hB : B ^ (d₁ + d₂ - k) = B ^ (d₁ - p.1) * B ^ (d₂ - p.2) := by
          rw [← pow_add]
          congr 1; omega
        rw [hA, hB]; ring
      · have h0 : Q.coeff p.2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [F, h0]
    · have h0 : P.coeff p.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [F, h0]
  have hRHS : su2PolyAct g d₁ P * su2PolyAct g d₂ Q =
      ∑ p ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1), F p := by
    unfold su2PolyAct
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [F]
    ring
  have hfib : ∑ k ∈ Finset.range (d₁ + d₂ + 1),
      ∑ p ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p => p.1 + p.2 = k),
        F p =
      ∑ p ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1), F p := by
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) F
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [hLHS, hRHS, ← hfib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  symm
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_antidiagonal.mpr hp.2
  · intro p hp hnot
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hpk, and_true,
      not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · have h0 : P.coeff p.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [F, h0]
    · have h0 : Q.coeff p.2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [F, h0]

private lemma su2PolyAct_pow (g : SU2) {d : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ d) :
    ∀ k : ℕ, su2PolyAct g (k * d) (P ^ k) = (su2PolyAct g d P) ^ k
  | 0 => by simp [su2PolyAct_one]
  | k + 1 => by
    rw [Nat.add_mul, one_mul, pow_succ, pow_succ]
    have hPk : (P ^ k).natDegree ≤ k * d :=
      le_trans natDegree_pow_le (Nat.mul_le_mul_left k hP)
    rw [su2PolyAct_mul g hPk hP, su2PolyAct_pow g hP k]

private lemma su2PolyAct_prod {ι : Type*} (g : SU2) (s : Finset ι) (f : ι → Polynomial ℂ)
    (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    su2PolyAct g (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, su2PolyAct g (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [su2PolyAct_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : (f a).natDegree ≤ d a := h a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      natDegree_prod_le_sum s f d (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [su2PolyAct_mul g hfa hfs, ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-! ### 4. Root Systems, Weyl Group Invariance, and Malkoun's Polynomials -/

private lemma dot_comm {r : ℕ} (u v : Fin r → ℝ) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl (fun i _ => mul_comm (u i) (v i))

private lemma dot_sub_right {r : ℕ} (u v w : Fin r → ℝ) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => mul_sub (u i) (v i) (w i))

private lemma dot_smul_right {r : ℕ} (c : ℝ) (u v : Fin r → ℝ) :
    dot u (fun i => c * v i) = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma dot_self_pos {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) : 0 < dot α α := by
  have hnonneg : ∀ i : Fin r, 0 ≤ α i * α i := fun i => mul_self_nonneg (α i)
  have hex : ∃ i : Fin r, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : 0 < α i₀ * α i₀ := mul_self_pos.mpr hi₀
  have hle : α i₀ * α i₀ ≤ ∑ i : Fin r, α i * α i :=
    Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hpos hle

private lemma dot_rootRefl_self_left {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) (v : Fin r → ℝ) :
    dot α (rootRefl α v) = -dot α v := by
  have hpos : dot α α ≠ 0 := (dot_self_pos hα).ne'
  unfold rootRefl
  rw [dot_sub_right, dot_smul_right]
  field_simp [hpos]
  ring

private lemma rootRefl_invol {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) (v : Fin r → ℝ) :
    rootRefl α (rootRefl α v) = v := by
  funext i
  simp only [rootRefl, dot_rootRefl_self_left hα v]
  ring

private lemma dot_rootRefl_both {r : ℕ} {α : Fin r → ℝ} (hα : α ≠ 0) (u v : Fin r → ℝ) :
    dot (rootRefl α u) (rootRefl α v) = dot u v := by
  have hpos : dot α α ≠ 0 := (dot_self_pos hα).ne'
  have h1 : dot (rootRefl α u) (rootRefl α v) =
      dot (rootRefl α u) v - (2 * dot α v / dot α α) * dot (rootRefl α u) α := by
    change dot (rootRefl α u) (fun i => v i - (2 * dot α v / dot α α) * α i) = _
    rw [dot_sub_right, dot_smul_right]
  have h2 : dot (rootRefl α u) v = dot u v - (2 * dot α u / dot α α) * dot α v := by
    rw [dot_comm (rootRefl α u) v]
    unfold rootRefl
    rw [dot_sub_right, dot_smul_right, dot_comm v u, dot_comm v α]
  have h3 : dot (rootRefl α u) α = -dot α u := by
    rw [dot_comm, dot_rootRefl_self_left hα u]
  rw [h1, h2, h3]
  field_simp [hpos]
  ring

private lemma weylAct_append {r : ℕ} {R : RootSys r} (w₁ w₂ : WeylWord R) (v : Fin r → ℝ) :
    weylAct (w₁ ++ w₂) v = weylAct w₁ (weylAct w₂ v) := by
  induction w₁ with
  | nil => rfl
  | cons α ws ih =>
    simp only [List.cons_append, weylAct, ih]

private lemma weylAct_mem_roots {r : ℕ} {R : RootSys r} (w : WeylWord R)
    {β : Fin r → ℝ} (hβ : β ∈ R.roots) : weylAct w β ∈ R.roots := by
  induction w with
  | nil => exact hβ
  | cons α ws ih => exact R.refl_mem α.1 α.2 _ ih

private lemma dot_weylAct {r : ℕ} {R : RootSys r} (w : WeylWord R) (u v : Fin r → ℝ) :
    dot (weylAct w u) (weylAct w v) = dot u v := by
  induction w with
  | nil => rfl
  | cons α ws ih =>
    simp only [weylAct]
    rw [dot_rootRefl_both (R.nonzero α.1 α.2), ih]

private lemma weylAct_inv_left {r : ℕ} {R : RootSys r} (w : WeylWord R) (v : Fin r → ℝ) :
    weylAct (weylInv w) (weylAct w v) = v := by
  induction w with
  | nil => rfl
  | cons α ws ih =>
    simp only [weylInv, List.reverse_cons, weylAct_append, weylAct]
    rw [rootRefl_invol (R.nonzero α.1 α.2)]
    exact ih

private lemma weylAct_inv_right {r : ℕ} {R : RootSys r} (w : WeylWord R) (v : Fin r → ℝ) :
    weylAct w (weylAct (weylInv w) v) = v := by
  have h := weylAct_inv_left (weylInv w) v
  simpa [weylInv] using h

private lemma posWeightExp_weylAct {r : ℕ} {R : RootSys r} (w : WeylWord R)
    (α lam : Fin r → ℝ) :
    posWeightExp (weylAct w α) (weylAct w lam) = posWeightExp α lam := by
  simp only [posWeightExp, dot_weylAct]

private lemma malkounDeg_weylAct {r : ℕ} {R : RootSys r} (w : WeylWord R) (lam : Fin r → ℝ) :
    malkounDeg R (weylAct w lam) = malkounDeg R lam := by
  unfold malkounDeg
  refine Finset.sum_bij (fun α _ => weylAct (weylInv w) α) ?_ ?_ ?_ ?_
  · intro α hα
    exact weylAct_mem_roots (weylInv w) hα
  · intro α₁ _ α₂ _ h
    have := congrArg (weylAct w) h
    simpa [weylAct_inv_right] using this
  · intro β hβ
    refine ⟨weylAct w β, weylAct_mem_roots w hβ, weylAct_inv_left w β⟩
  · intro α _
    rw [← posWeightExp_weylAct (weylInv w) α (weylAct w lam), weylAct_inv_left]

private lemma evalRoot_weylActTriple {r : ℕ} {R : RootSys r} (w : WeylWord R)
    (α : Fin r → ℝ) (x : CartanTriple r) :
    evalRoot α (weylActTriple w x) = evalRoot (weylAct (weylInv w) α) x := by
  funext j
  simp only [evalRoot, weylActTriple]
  rw [← dot_weylAct (weylInv w) α (weylAct w (x j)), weylAct_inv_left]

private lemma isRegular_weylActTriple {r : ℕ} {R : RootSys r} (w : WeylWord R)
    {x : CartanTriple r} (hx : IsRegular R x) :
    IsRegular R (weylActTriple w x) := by
  intro α hα
  rw [evalRoot_weylActTriple]
  exact hx (weylAct (weylInv w) α) (weylAct_mem_roots (weylInv w) hα)

private lemma isRegular_su2ActTriple {r : ℕ} {R : RootSys r} (g : SU2)
    {x : CartanTriple r} (hx : IsRegular R x) :
    IsRegular R (su2ActTriple g x) := by
  intro α hα
  rw [evalRoot_su2ActTriple]
  exact su2Ad_ne_zero g (hx α hα)

private lemma hopfLiftTable_exists {r : ℕ} (R : RootSys r) {x : CartanTriple r}
    (hx : IsRegular R x) : ∃ L, IsHopfLiftTable R x L := by
  classical
  have h : ∀ α : Fin r → ℝ,
      ∃ p : ℂ × ℂ, α ∈ R.roots → p ≠ (0, 0) ∧ hopfMap p.1 p.2 = evalRoot α x := by
    intro α
    by_cases hα : α ∈ R.roots
    · rcases hopfMap_exists (evalRoot α x) (hx α hα) with ⟨u, v, huv, hmap⟩
      exact ⟨(u, v), fun _ => ⟨huv, hmap⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hα⟩
  choose L hL using h
  exact ⟨L, fun α hα => hL α hα⟩

private lemma malkounPoly_proj_indep {r : ℕ} (R : RootSys r) {x : CartanTriple r}
    {L₁ L₂ : (Fin r → ℝ) → ℂ × ℂ}
    (hL₁ : IsHopfLiftTable R x L₁) (hL₂ : IsHopfLiftTable R x L₂) (lam' : Fin r → ℝ) :
    PolyProjEq (malkounPoly R L₁ lam') (malkounPoly R L₂ lam') := by
  unfold malkounPoly
  refine polyProjEq_prod R.roots _ _ (fun α hα => ?_)
  rcases hL₁ α hα with ⟨hne1, hmap1⟩
  rcases hL₂ α hα with ⟨hne2, hmap2⟩
  exact polyProjEq_pow (hopfMap_unique hne1 hne2 (hmap1.trans hmap2.symm)) _

private lemma malkounPoly_ne_zero {r : ℕ} (R : RootSys r) {x : CartanTriple r}
    {L : (Fin r → ℝ) → ℂ × ℂ} (hL : IsHopfLiftTable R x L) (lam' : Fin r → ℝ) :
    malkounPoly R L lam' ≠ 0 := by
  unfold malkounPoly
  rw [Finset.prod_ne_zero_iff]
  intro α hα
  exact pow_ne_zero _ (hopfFactor_ne_zero (hL α hα).1)

private lemma malkounPoly_natDegree_le {r : ℕ} (R : RootSys r)
    (L : (Fin r → ℝ) → ℂ × ℂ) (lam' : Fin r → ℝ) :
    (malkounPoly R L lam').natDegree ≤ malkounDeg R lam' := by
  unfold malkounPoly malkounDeg
  exact natDegree_prod_le_sum R.roots _ _ (fun α _ => hopfFactor_pow_natDegree_le _ _ _)

private lemma malkounPoly_weyl_equiv {r : ℕ} (R : RootSys r) {x : CartanTriple r}
    (w : WeylWord R) {L L' : (Fin r → ℝ) → ℂ × ℂ}
    (hL : IsHopfLiftTable R x L) (hL' : IsHopfLiftTable R (weylActTriple w x) L')
    (lam' : Fin r → ℝ) :
    PolyProjEq (malkounPoly R L (weylAct (weylInv w) lam')) (malkounPoly R L' lam') := by
  have hreindex : malkounPoly R L (weylAct (weylInv w) lam') =
      ∏ α ∈ R.roots,
        (hopfFactor (L (weylAct (weylInv w) α)).1 (L (weylAct (weylInv w) α)).2) ^
          posWeightExp α lam' := by
    unfold malkounPoly
    symm
    refine Finset.prod_bij (fun α _ => weylAct (weylInv w) α) ?_ ?_ ?_ ?_
    · intro α hα
      exact weylAct_mem_roots (weylInv w) hα
    · intro α₁ _ α₂ _ h
      have := congrArg (weylAct w) h
      simpa [weylAct_inv_right] using this
    · intro β hβ
      exact ⟨weylAct w β, weylAct_mem_roots w hβ, weylAct_inv_left w β⟩
    · intro α _
      rw [posWeightExp_weylAct (weylInv w) α lam']
  rw [hreindex]
  unfold malkounPoly
  refine polyProjEq_prod R.roots _ _ (fun α hα => ?_)
  have hβ : weylAct (weylInv w) α ∈ R.roots := weylAct_mem_roots (weylInv w) hα
  rcases hL _ hβ with ⟨hne1, hmap1⟩
  rcases hL' α hα with ⟨hne2, hmap2⟩
  have heq : hopfMap (L (weylAct (weylInv w) α)).1 (L (weylAct (weylInv w) α)).2 =
      hopfMap (L' α).1 (L' α).2 := by
    rw [hmap1, hmap2, evalRoot_weylActTriple]
  exact polyProjEq_pow (hopfMap_unique hne1 hne2 heq) _

private lemma malkounPoly_su2_equiv {r : ℕ} (R : RootSys r) {x : CartanTriple r}
    (g : SU2) {L L' : (Fin r → ℝ) → ℂ × ℂ}
    (hL : IsHopfLiftTable R x L) (hL' : IsHopfLiftTable R (su2ActTriple g x) L')
    (lam' : Fin r → ℝ) :
    PolyProjEq (su2PolyAct g (malkounDeg R lam') (malkounPoly R L lam'))
      (malkounPoly R L' lam') := by
  have hact : su2PolyAct g (malkounDeg R lam') (malkounPoly R L lam') =
      ∏ α ∈ R.roots,
        (hopfFactor (su2ActC2 g (L α)).1 (su2ActC2 g (L α)).2) ^ posWeightExp α lam' := by
    unfold malkounDeg malkounPoly
    rw [su2PolyAct_prod g R.roots _ _ (fun α _ => hopfFactor_pow_natDegree_le _ _ _)]
    refine Finset.prod_congr rfl (fun α _ => ?_)
    have hpow := su2PolyAct_pow g (hopfFactor_natDegree_le_one (L α).1 (L α).2) (posWeightExp α lam')
    rw [mul_one] at hpow
    rw [hpow, su2PolyAct_hopfFactor]
  rw [hact]
  unfold malkounPoly
  refine polyProjEq_prod R.roots _ _ (fun α hα => ?_)
  rcases hL α hα with ⟨hne1, hmap1⟩
  rcases hL' α hα with ⟨hne2, hmap2⟩
  have hne1' : su2ActC2 g (L α) ≠ (0, 0) := su2ActC2_ne_zero g hne1
  have heq : hopfMap (su2ActC2 g (L α)).1 (su2ActC2 g (L α)).2 =
      hopfMap (L' α).1 (L' α).2 := by
    rw [hopfMap_su2ActC2, hmap1, hmap2, evalRoot_su2ActTriple]
  exact polyProjEq_pow (hopfMap_unique hne1' hne2 heq) _

/-! ### 5. Concrete `A_{n-1}` (`SU(n)`) Specialization and Atiyah–Sutcliffe Recovery -/

private def swapIdx {n : ℕ} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

private lemma swapIdx_invol {n : ℕ} (i j k : Fin n) :
    swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases hki : k = i
  · subst hki
    by_cases hij : j = k <;> simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

private lemma swapIdx_ne {n : ℕ} {i j a b : Fin n} (hab : a ≠ b) :
    swapIdx i j a ≠ swapIdx i j b := by
  intro h
  have := congrArg (swapIdx i j) h
  rw [swapIdx_invol, swapIdx_invol] at this
  exact hab this

private lemma dot_stdBasis_left (n : ℕ) (i : Fin n) (v : Fin n → ℝ) :
    dot (stdBasis n i) v = v i := by
  unfold dot stdBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma dot_rootA_left (n : ℕ) (i j : Fin n) (v : Fin n → ℝ) :
    dot (rootA n i j) v = v i - v j := by
  have h1 : dot (rootA n i j) v = dot (stdBasis n i) v - dot (stdBasis n j) v := by
    unfold dot rootA
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => sub_mul _ _ _)
  rw [h1, dot_stdBasis_left, dot_stdBasis_left]

private lemma dot_rootA_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dot (rootA n i j) (rootA n i j) = 2 := by
  rw [dot_rootA_left]
  simp [rootA, stdBasis, hij, hij.symm]
  norm_num

private lemma rootA_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rootA n i j ≠ 0 := by
  intro h0
  have h := congrFun h0 i
  simp [rootA, stdBasis, hij] at h

private lemma rootA_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h1 : i₁ ≠ j₁) (heq : rootA n i₁ j₁ = rootA n i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := congrFun heq i₁
  have hj := congrFun heq j₁
  simp only [rootA, stdBasis, if_true, if_neg h1, if_neg h1.symm, sub_zero, zero_sub] at hi hj
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rw [if_neg hne] at hi
    split_ifs at hi <;> norm_num at hi
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rw [if_neg hne] at hj
    split_ifs at hj <;> norm_num at hj
  exact ⟨hi_eq, hj_eq⟩

private lemma rootRefl_rootA {n : ℕ} {i j : Fin n} (hij : i ≠ j) (v : Fin n → ℝ) :
    rootRefl (rootA n i j) v = fun k => v (swapIdx i j k) := by
  funext k
  unfold rootRefl
  rw [dot_rootA_left, dot_rootA_self hij]
  simp only [rootA, stdBasis, swapIdx]
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj]

private lemma rootRefl_rootA_stdBasis {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : Fin n) :
    rootRefl (rootA n i j) (stdBasis n a) = stdBasis n (swapIdx i j a) := by
  rw [rootRefl_rootA hij]
  funext k
  simp only [stdBasis]
  have hiff : swapIdx i j k = a ↔ k = swapIdx i j a := by
    constructor
    · intro h; rw [← h, swapIdx_invol]
    · intro h; rw [h, swapIdx_invol]
  simp [hiff]

private lemma rootRefl_rootA_rootA {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) :
    rootRefl (rootA n i j) (rootA n a b) = rootA n (swapIdx i j a) (swapIdx i j b) := by
  funext k
  have h1 := congrFun (rootRefl_rootA_stdBasis hij a) k
  have h2 := congrFun (rootRefl_rootA_stdBasis hij b) k
  rw [rootRefl_rootA hij] at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  simp only [rootA]
  rw [h1, h2]

private lemma mem_rootsA_iff {n : ℕ} {α : Fin n → ℝ} :
    α ∈ rootsA n ↔ ∃ i j : Fin n, i ≠ j ∧ α = rootA n i j := by
  classical
  unfold rootsA
  simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩

private noncomputable def rootSysA (n : ℕ) : RootSys n where
  roots := rootsA n
  nonzero := by
    intro α hα
    rcases mem_rootsA_iff.mp hα with ⟨i, j, hij, rfl⟩
    exact rootA_ne_zero hij
  refl_mem := by
    intro α hα β hβ
    rcases mem_rootsA_iff.mp hα with ⟨i, j, hij, rfl⟩
    rcases mem_rootsA_iff.mp hβ with ⟨a, b, hab, rfl⟩
    rw [rootRefl_rootA_rootA hij]
    exact mem_rootsA_iff.mpr ⟨swapIdx i j a, swapIdx i j b, swapIdx_ne hab, rfl⟩
  pair_int := by
    intro α hα β hβ
    rcases mem_rootsA_iff.mp hα with ⟨i, j, hij, rfl⟩
    rcases mem_rootsA_iff.mp hβ with ⟨a, b, _, rfl⟩
    rw [dot_rootA_left, dot_rootA_self hij]
    have hsimp : 2 * (rootA n a b i - rootA n a b j) / 2 =
        rootA n a b i - rootA n a b j := by ring
    rw [hsimp]
    refine ⟨((if i = a then 1 else 0) - (if i = b then 1 else 0)) -
      ((if j = a then 1 else 0) - (if j = b then 1 else 0)), ?_⟩
    simp [rootA, stdBasis]

private lemma isIntegralWeight_rootSysA_stdBasis (n : ℕ) (k : Fin n) :
    IsIntegralWeight (rootSysA n) (stdBasis n k) := by
  intro α hα
  rcases mem_rootsA_iff.mp hα with ⟨i, j, hij, rfl⟩
  rw [dot_rootA_left, dot_rootA_self hij]
  have hsimp : 2 * (stdBasis n k i - stdBasis n k j) / 2 =
      stdBasis n k i - stdBasis n k j := by ring
  rw [hsimp]
  refine ⟨(if i = k then 1 else 0) - (if j = k then 1 else 0), ?_⟩
  simp [stdBasis]

private lemma posWeightExp_rootA_stdBasis {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    posWeightExp (rootA n i j) (stdBasis n k) = if i = k then 1 else 0 := by
  unfold posWeightExp
  rw [dot_rootA_left, dot_rootA_self hij]
  have hsimp : 2 * (stdBasis n k i - stdBasis n k j) / 2 =
      stdBasis n k i - stdBasis n k j := by ring
  rw [hsimp]
  simp only [stdBasis]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl, if_neg hij.symm, if_pos rfl]
    norm_num
  · rw [if_neg hik, if_neg hik]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      norm_num
    · rw [if_neg hjk]
      norm_num

private lemma malkounDeg_rootSysA_stdBasis (n : ℕ) (k : Fin n) :
    malkounDeg (rootSysA n) (stdBasis n k) = n - 1 := by
  classical
  set S : Finset (Fin n → ℝ) :=
    ((Finset.univ : Finset (Fin n)).erase k).image (fun j => rootA n k j)
  have hsub : S ⊆ (rootSysA n).roots := by
    intro α hα
    simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
    rcases hα with ⟨j, hjk, rfl⟩
    exact mem_rootsA_iff.mpr ⟨k, j, hjk.symm, rfl⟩
  unfold malkounDeg
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · have h1 : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase k,
          posWeightExp (rootA n k j) (stdBasis n k) =
          ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase k, 1 := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [posWeightExp_rootA_stdBasis hjk k]
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    · intro j₁ hj₁ j₂ hj₂ heq
      have hk1 : k ≠ j₁ := (Finset.mem_erase.mp hj₁).1.symm
      exact (rootA_inj hk1 heq).2
  · intro α hα hnot
    rcases mem_rootsA_iff.mp hα with ⟨i, j, hij, rfl⟩
    rw [posWeightExp_rootA_stdBasis hij k]
    split_ifs with hik
    · subst hik
      exfalso
      apply hnot
      simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨j, hij.symm, rfl⟩
    · rfl

private lemma malkounPoly_rootSysA_stdBasis (n : ℕ) (L : (Fin n → ℝ) → ℂ × ℂ) (k : Fin n) :
    malkounPoly (rootSysA n) L (stdBasis n k) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
        hopfFactor (L (rootA n k j)).1 (L (rootA n k j)).2 := by
  classical
  set S : Finset (Fin n → ℝ) :=
    ((Finset.univ : Finset (Fin n)).erase k).image (fun j => rootA n k j)
  have hsub : S ⊆ (rootSysA n).roots := by
    intro α hα
    simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
    rcases hα with ⟨j, hjk, rfl⟩
    exact mem_rootsA_iff.mpr ⟨k, j, hjk.symm, rfl⟩
  unfold malkounPoly
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image]
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [posWeightExp_rootA_stdBasis hjk k]
    · intro j₁ hj₁ j₂ hj₂ heq
      have hk1 : k ≠ j₁ := (Finset.mem_erase.mp hj₁).1.symm
      exact (rootA_inj hk1 heq).2
  · intro α hα hnot
    rcases mem_rootsA_iff.mp hα with ⟨i, j, hij, rfl⟩
    rw [posWeightExp_rootA_stdBasis hij k]
    split_ifs with hik
    · subst hik
      exfalso
      apply hnot
      simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨j, hij.symm, rfl⟩
    · simp

private lemma weyl_transitive_rootSysA {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    ∃ w : WeylWord (rootSysA n),
      weylAct w (stdBasis n ⟨0, by omega⟩) = stdBasis n k := by
  set z : Fin n := ⟨0, by omega⟩
  by_cases hkz : k = z
  · exact ⟨[], by simp [weylAct, hkz]⟩
  · have hmem : rootA n z k ∈ (rootSysA n).roots :=
      mem_rootsA_iff.mpr ⟨z, k, Ne.symm hkz, rfl⟩
    refine ⟨[⟨rootA n z k, hmem⟩], ?_⟩
    simp only [weylAct]
    rw [rootRefl_rootA_stdBasis (Ne.symm hkz) z]
    simp [swapIdx]

private lemma a1_linIndep (x : CartanTriple 2) (L : (Fin 2 → ℝ) → ℂ × ℂ)
    (hL : IsHopfLiftTable (rootSysA 2) x L)
    {c₁ c₂ : ℂ}
    (hlin : C c₁ * malkounPoly (rootSysA 2) L (stdBasis 2 ⟨0, by omega⟩) +
      C c₂ * malkounPoly (rootSysA 2) L (stdBasis 2 ⟨1, by omega⟩) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase ⟨0, by omega⟩ = {⟨1, by omega⟩} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase ⟨1, by omega⟩ = {⟨0, by omega⟩} := by decide
  rw [malkounPoly_rootSysA_stdBasis, malkounPoly_rootSysA_stdBasis, he0, he1,
    Finset.prod_singleton, Finset.prod_singleton] at hlin
  set α : Fin 2 → ℝ := rootA 2 ⟨0, by omega⟩ ⟨1, by omega⟩
  set β : Fin 2 → ℝ := rootA 2 ⟨1, by omega⟩ ⟨0, by omega⟩
  have hαmem : α ∈ (rootSysA 2).roots :=
    mem_rootsA_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, rfl⟩
  have hβmem : β ∈ (rootSysA 2).roots :=
    mem_rootsA_iff.mpr ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by decide, rfl⟩
  rcases hL α hαmem with ⟨hneα, hmapα⟩
  rcases hL β hβmem with ⟨hneβ, hmapβ⟩
  have hanti_eval : evalRoot β x = -evalRoot α x := by
    funext j
    simp only [evalRoot, Pi.neg_apply, α, β, dot_rootA_left]
    ring
  have hanti_ne : (-star (L α).2, star (L α).1) ≠ (0, 0) := by
    intro h0
    have h1 : (L α).2 = 0 := by
      have := congrArg Prod.fst h0
      simpa using congrArg (fun z : ℂ => star (-z)) this
    have h2 : (L α).1 = 0 := by
      have := congrArg Prod.snd h0
      simpa using congrArg star this
    exact hneα (Prod.ext h2 h1)
  have hanti_map : hopfMap (-star (L α).2) (star (L α).1) = hopfMap (L β).1 (L β).2 := by
    rw [hopfMap_antipodal, hmapα, hmapβ, hanti_eval]
  rcases hopfMap_unique hanti_ne hneβ hanti_map with ⟨c, hc, hfac⟩
  rw [hfac] at hlin
  have hlin' : C c₁ * hopfFactor (L α).1 (L α).2 +
      C (c₂ * c) * hopfFactor (-star (L α).2) (star (L α).1) = 0 := by
    rw [map_mul, mul_assoc]
    exact hlin
  rcases hopfFactor_antipodal_linIndep hneα hlin' with ⟨hc1, hc2c⟩
  exact ⟨hc1, (mul_eq_zero.mp hc2c).resolve_right hc⟩

end Helpers

end OMA.P_mo_432225

open Polynomial OMA.S_mo_432225 OMA.P_mo_432225 in
theorem OMA.solution : type_of% @OMA.S_mo_432225.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Hopf lift existence, projective uniqueness, and antipodal linear independence
    intro w hw
    refine ⟨hopfMap_exists w hw, ?_, ?_⟩
    · intro u₁ v₁ u₂ v₂ h1 h2 hm1 hm2
      exact hopfMap_unique h1 h2 (hm1.trans hm2.symm)
    · intro u v huv hmap
      refine ⟨by rw [hopfMap_antipodal, hmap], ?_⟩
      intro c₁ c₂ hlin
      exact hopfFactor_antipodal_linIndep huv hlin
  · -- Part (2): Well-definedness, constant orbit degree, Weyl- and SU(2)-equivariance
    intro r R lam _hlam x hx
    refine ⟨hopfLiftTable_exists R hx, ?_, ?_, ?_, ?_⟩
    · intro L₁ L₂ hL₁ hL₂ w
      exact malkounPoly_proj_indep R hL₁ hL₂ (weylAct w lam)
    · intro L hL w
      refine ⟨malkounDeg_weylAct w lam, malkounPoly_ne_zero R hL (weylAct w lam), ?_⟩
      rw [← malkounDeg_weylAct w lam]
      exact malkounPoly_natDegree_le R L (weylAct w lam)
    · intro w
      refine ⟨isRegular_weylActTriple w hx, ?_⟩
      intro L L' hL hL' u
      rw [weylAct_append]
      exact malkounPoly_weyl_equiv R w hL hL' (weylAct u lam)
    · intro g
      refine ⟨isRegular_su2ActTriple g hx, ?_⟩
      intro L L' hL hL' u
      rw [← malkounDeg_weylAct u lam]
      exact malkounPoly_su2_equiv R g hL hL' (weylAct u lam)
  · -- Part (3): Concrete specialization to `A_{n-1}` (`SU(n)`)
    intro n hn
    refine ⟨rootSysA n, rfl, isIntegralWeight_rootSysA_stdBasis n ⟨0, by omega⟩,
      weyl_transitive_rootSysA hn, malkounDeg_rootSysA_stdBasis n, ?_, ?_⟩
    · intro x L _hx _hL k
      exact malkounPoly_rootSysA_stdBasis n L k
    · intro hn2
      subst hn2
      intro x L _hx hL c₁ c₂ hlin
      exact a1_linIndep x L hL hlin

