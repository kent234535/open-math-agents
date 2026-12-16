import OMAStatements.S_mo_484290
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral

namespace OMA.P_mo_484290

open Matrix MeasureTheory Real

/-! ### Section 1: Positive-definite matrix algebra and Gaussian-to-Isserlis reduction -/

private lemma posDef_one_add_smul {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t • C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    have hsym : C j i = C i j := by simpa using hC.isHermitian.apply i j
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, hsym]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : 0 < star x ⬝ᵥ x := by
      simp only [dotProduct, star_trivial]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; push_neg at h; exact hx (funext h)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
    have h2 : 0 ≤ t * (star x ⬝ᵥ C *ᵥ x) := mul_nonneg ht (le_of_lt (hC.dotProduct_mulVec_pos hx))
    linarith

private lemma transformedCov_inv {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (OMA.S_mo_484290.transformedCov C t)⁻¹ = C⁻¹ + t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) := by
  have hA : (1 + t • C).PosDef := posDef_one_add_smul hC ht
  have hCu : IsUnit C := hC.isUnit
  have hAu : IsUnit (1 + t • C) := hA.isUnit
  have hAiu : IsUnit (1 + t • C)⁻¹ := (Matrix.isUnit_nonsing_inv_iff).2 hAu
  have hprod : (C * (1 + t • C)⁻¹) * (C⁻¹ + t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) = 1 := by
    have hcomm : (1 + t • C) * C⁻¹ = C⁻¹ + t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) := by
      rw [add_mul, one_mul, smul_mul_assoc, Matrix.mul_nonsing_inv C (Matrix.isUnit_iff_isUnit_det C |>.1 hCu)]
    rw [← hcomm, mul_assoc, ← mul_assoc (1 + t • C)⁻¹,
      Matrix.nonsing_inv_mul (1 + t • C) (Matrix.isUnit_iff_isUnit_det _ |>.1 hAu),
      one_mul, Matrix.mul_nonsing_inv C (Matrix.isUnit_iff_isUnit_det C |>.1 hCu)]
  exact Matrix.inv_eq_right_inv hprod

private lemma transformedCov_posDef {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (OMA.S_mo_484290.transformedCov C t).PosDef := by
  have hinv_pd : (OMA.S_mo_484290.transformedCov C t)⁻¹.PosDef := by
    rw [transformedCov_inv hC ht, Matrix.posDef_iff_dotProduct_mulVec]
    have hCi : C⁻¹.PosDef := hC.inv
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      have hsym : C⁻¹ j i = C⁻¹ i j := by simpa using hCi.isHermitian.apply i j
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, hsym]
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 : 0 < star x ⬝ᵥ C⁻¹ *ᵥ x := hCi.dotProduct_mulVec_pos hx
      have h2 : 0 ≤ t * (star x ⬝ᵥ x) := mul_nonneg ht (by
        simp only [dotProduct, star_trivial]
        exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j))
      linarith
  exact Matrix.posDef_inv_iff.1 hinv_pd

private lemma transformedCov_det {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (OMA.S_mo_484290.transformedCov C t).det = C.det * (1 + t • C).det⁻¹ := by
  unfold OMA.S_mo_484290.transformedCov
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

private lemma part1_reduction {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ)
    (hC : C.PosDef) (ht : 0 ≤ t) :
    (1 + t • C).PosDef ∧
    (OMA.S_mo_484290.transformedCov C t).PosDef ∧
    OMA.S_mo_484290.hermiteMoment C t =
      (Real.sqrt (1 + t • C).det)⁻¹ *
        OMA.S_mo_484290.isserlisMoment (OMA.S_mo_484290.transformedCov C t) := by
  have hA : (1 + t • C).PosDef := posDef_one_add_smul hC ht
  have hCt : (OMA.S_mo_484290.transformedCov C t).PosDef := transformedCov_posDef hC ht
  refine ⟨hA, hCt, ?_⟩
  unfold OMA.S_mo_484290.hermiteMoment OMA.S_mo_484290.isserlisMoment OMA.S_mo_484290.gaussExpect
  have hint :
      (∫ x : Fin (2 * n) → ℝ,
        (∏ i : Fin (2 * n), x i * Real.exp (-(t / 2) * x i ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * dotProduct x (C⁻¹ *ᵥ x))) =
      ∫ x : Fin (2 * n) → ℝ,
        (∏ i : Fin (2 * n), x i) *
          Real.exp (-(1 / 2 : ℝ) * dotProduct x ((OMA.S_mo_484290.transformedCov C t)⁻¹ *ᵥ x)) := by
    congr 1
    ext x
    rw [Finset.prod_mul_distrib, mul_assoc, ← Real.exp_sum, ← Real.exp_add]
    congr 2
    rw [transformedCov_inv hC ht, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hsq : dotProduct x x = ∑ i : Fin (2 * n), x i ^ 2 := by
      simp [dotProduct, sq]
    rw [hsq, ← Finset.mul_sum]
    ring
  rw [hint, transformedCov_det hC ht]
  have hCdet : 0 < C.det := hC.det_pos
  have hAdet : 0 < (1 + t • C).det := hA.det_pos
  rw [Real.sqrt_mul (le_of_lt hCdet), Real.sqrt_inv]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hCdet), ne_of_gt (Real.sqrt_pos.2 hAdet)]

/-! ### Section 2: Sign-matrix conjugation and Isserlis block-decorrelation -/

private def signDiag {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.diagonal (fun i => if i ∈ S then (-1 : ℝ) else 1)

private lemma signDiag_mul_self {n : ℕ} (S : Finset (Fin (2 * n))) :
    signDiag S * signDiag S = 1 := by
  ext i j
  simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> norm_num

private lemma isBlockUncorrelated_iff_signConj {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (S : Finset (Fin (2 * n))) :
    OMA.S_mo_484290.IsBlockUncorrelated A S ↔ signDiag S * A * signDiag S = A := by
  constructor
  · intro h
    ext i j
    simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, neg_one_mul, mul_one]
      have h0 : A i j = 0 := (h i hi j hj).1
      rw [h0, neg_zero]
    · simp only [hi, hj, ↓reduceIte, one_mul, mul_neg_one]
      have h0 : A i j = 0 := (h j hj i hi).2
      rw [h0, neg_zero]
    · simp [hi, hj]
  · intro h i hi j hj
    have hij := congr_fun (congr_fun h i) j
    have hji := congr_fun (congr_fun h j) i
    simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, ↓reduceIte,
      neg_one_mul, mul_one, one_mul, mul_neg_one] at hij hji
    constructor <;> linarith

private lemma signConj_inv {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hAu : IsUnit A) (S : Finset (Fin (2 * n)))
    (hconj : signDiag S * A * signDiag S = A) :
    signDiag S * A⁻¹ * signDiag S = A⁻¹ := by
  have hD2 : signDiag S * signDiag S = 1 := signDiag_mul_self S
  have hprod : A * (signDiag S * A⁻¹ * signDiag S) = 1 := by
    calc A * (signDiag S * A⁻¹ * signDiag S)
        = (signDiag S * A * signDiag S) * (signDiag S * A⁻¹ * signDiag S) := by rw [hconj]
      _ = signDiag S * A * (signDiag S * signDiag S) * A⁻¹ * signDiag S := by
            simp only [Matrix.mul_assoc]
      _ = signDiag S * (A * A⁻¹) * signDiag S := by
            rw [hD2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = signDiag S * 1 * signDiag S := by
            rw [Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.1 hAu)]
      _ = 1 := by rw [Matrix.mul_one, hD2]
  exact (Matrix.inv_eq_right_inv hprod).symm

private lemma transformedCov_blockUncorrelated {n : ℕ}
    {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t)
    {S : Finset (Fin (2 * n))} (hS : OMA.S_mo_484290.IsBlockUncorrelated C S) :
    OMA.S_mo_484290.IsBlockUncorrelated (OMA.S_mo_484290.transformedCov C t) S := by
  rw [isBlockUncorrelated_iff_signConj] at hS ⊢
  have hA : (1 + t • C).PosDef := posDef_one_add_smul hC ht
  have hAconj : signDiag S * (1 + t • C) * signDiag S = 1 + t • C := by
    rw [mul_add, add_mul, Matrix.mul_one, signDiag_mul_self,
      Matrix.mul_smul, Matrix.smul_mul, hS]
  have hAinv : signDiag S * (1 + t • C)⁻¹ * signDiag S = (1 + t • C)⁻¹ :=
    signConj_inv hA.isUnit S hAconj
  unfold OMA.S_mo_484290.transformedCov
  calc signDiag S * (C * (1 + t • C)⁻¹) * signDiag S
      = (signDiag S * C * signDiag S) * (signDiag S * (1 + t • C)⁻¹ * signDiag S) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (signDiag S) (signDiag S), signDiag_mul_self, Matrix.one_mul]
    _ = C * (1 + t • C)⁻¹ := by rw [hS, hAinv]

private def flipCoord {n : ℕ} (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) : ℝ ≃ᵐ ℝ :=
  if i ∈ S then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

private lemma measurePreserving_flipCoord {n : ℕ} (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    MeasurePreserving (flipCoord S i) volume volume := by
  unfold flipCoord
  split_ifs
  · exact Measure.measurePreserving_neg volume
  · exact MeasurePreserving.id volume

private lemma flipCoord_apply {n : ℕ} (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) (r : ℝ) :
    flipCoord S i r = (if i ∈ S then (-1 : ℝ) else 1) * r := by
  unfold flipCoord
  split_ifs <;> simp

private lemma hermiteMoment_eq_zero_of_odd_block {n : ℕ}
    {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hC : C.PosDef) {t : ℝ}
    {S : Finset (Fin (2 * n))} (hS : OMA.S_mo_484290.IsBlockUncorrelated C S)
    (hodd : Odd S.card) :
    OMA.S_mo_484290.hermiteMoment C t = 0 := by
  unfold OMA.S_mo_484290.hermiteMoment OMA.S_mo_484290.gaussExpect
  have hCconj : signDiag S * C * signDiag S = C := (isBlockUncorrelated_iff_signConj C S).1 hS
  have hCinv : signDiag S * C⁻¹ * signDiag S = C⁻¹ := signConj_inv hC.isUnit S hCconj
  let e : (Fin (2 * n) → ℝ) ≃ᵐ (Fin (2 * n) → ℝ) := MeasurableEquiv.piCongrRight (flipCoord S)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun i => measurePreserving_flipCoord S i)
  let g : (Fin (2 * n) → ℝ) → ℝ := fun x =>
    (∏ i : Fin (2 * n), x i * Real.exp (-(t / 2) * x i ^ 2)) *
      Real.exp (-(1 / 2 : ℝ) * dotProduct x (C⁻¹ *ᵥ x))
  have hge : ∀ x, g (e x) = -g x := by
    intro x
    have hex : e x = signDiag S *ᵥ x := by
      ext i
      change flipCoord S i (x i) = (signDiag S *ᵥ x) i
      rw [flipCoord_apply, signDiag, Matrix.mulVec_diagonal]
    have hquad : dotProduct (e x) (C⁻¹ *ᵥ e x) = dotProduct x (C⁻¹ *ᵥ x) := by
      rw [hex, Matrix.mulVec_mulVec]
      have hD_symm : (signDiag S)ᵀ = signDiag S := Matrix.diagonal_transpose _
      calc (signDiag S *ᵥ x) ⬝ᵥ ((C⁻¹ * signDiag S) *ᵥ x)
          = (x ᵥ* (signDiag S)ᵀ) ⬝ᵥ ((C⁻¹ * signDiag S) *ᵥ x) := by rw [Matrix.vecMul_transpose]
        _ = (x ᵥ* signDiag S) ⬝ᵥ ((C⁻¹ * signDiag S) *ᵥ x) := by rw [hD_symm]
        _ = ((x ᵥ* signDiag S) ᵥ* (C⁻¹ * signDiag S)) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
        _ = (x ᵥ* (signDiag S * (C⁻¹ * signDiag S))) ⬝ᵥ x := by rw [Matrix.vecMul_vecMul]
        _ = (x ᵥ* (signDiag S * C⁻¹ * signDiag S)) ⬝ᵥ x := by rw [Matrix.mul_assoc]
        _ = (x ᵥ* C⁻¹) ⬝ᵥ x := by rw [hCinv]
        _ = x ⬝ᵥ (C⁻¹ *ᵥ x) := by rw [← Matrix.dotProduct_mulVec]
    have hprod :
        (∏ i : Fin (2 * n), (e x i) * Real.exp (-(t / 2) * (e x i) ^ 2)) =
        -(∏ i : Fin (2 * n), x i * Real.exp (-(t / 2) * x i ^ 2)) := by
      have hterm : ∀ i : Fin (2 * n),
          (e x i) * Real.exp (-(t / 2) * (e x i) ^ 2) =
          (if i ∈ S then (-1 : ℝ) else 1) * (x i * Real.exp (-(t / 2) * x i ^ 2)) := by
        intro i
        have hi : e x i = (if i ∈ S then (-1 : ℝ) else 1) * x i := by
          change flipCoord S i (x i) = _
          exact flipCoord_apply S i (x i)
        rw [hi]
        split_ifs
        · ring_nf
        · ring_nf
      simp_rw [hterm, Finset.prod_mul_distrib]
      have hsign : (∏ i : Fin (2 * n), (if i ∈ S then (-1 : ℝ) else (1 : ℝ))) = (-1 : ℝ) ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        have hfilt : Finset.univ.filter (fun i : Fin (2 * n) => i ∈ S) = S := by
          ext i; simp
        rw [hfilt]
      rw [hsign, hodd.neg_one_pow, neg_one_mul]
    show (∏ i : Fin (2 * n), (e x i) * Real.exp (-(t / 2) * (e x i) ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (e x) (C⁻¹ *ᵥ e x)) =
      -((∏ i : Fin (2 * n), x i * Real.exp (-(t / 2) * x i ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct x (C⁻¹ *ᵥ x)))
    rw [hquad, hprod, neg_mul]
  have hint_eq : (∫ x, g (e x)) = ∫ x, g x := hmp.integral_comp e.measurableEmbedding g
  have hint_neg : (∫ x, g (e x)) = -(∫ x, g x) := by
    simp_rw [hge]
    exact MeasureTheory.integral_neg g
  have hint_zero : (∫ x, g x) = 0 := by linarith
  change ((2 * Real.pi) ^ n * Real.sqrt C.det)⁻¹ * (∫ x, g x) = 0
  rw [hint_zero, mul_zero]

private lemma exists_zero_entry_of_perfectMatching {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} {S : Finset (Fin (2 * n))}
    (hS : OMA.S_mo_484290.IsBlockUncorrelated A S) (hodd : Odd S.card)
    {σ : Equiv.Perm (Fin (2 * n))} (hσ : OMA.S_mo_484290.IsPerfectMatching σ) :
    ∃ i, A i (σ i) = 0 := by
  by_contra hall
  push_neg at hall
  have hmaps : ∀ i ∈ S, σ i ∈ S := by
    intro i hi
    by_contra hni
    exact hall i (hS i hi (σ i) hni).1
  have heven : Even S.card := by
    have hbij : ∀ i ∈ S, σ i ∈ S ∧ σ (σ i) = i ∧ σ i ≠ i :=
      fun i hi => ⟨hmaps i hi, hσ.1 i, hσ.2 i⟩
    -- Partition S into unordered pairs via linear order on Fin (2*n)
    let Slt := S.filter (fun i => i < σ i)
    let Sgt := S.filter (fun i => σ i < i)
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have h1' := (Finset.mem_filter.1 h1).2
      have h2' := (Finset.mem_filter.1 h2).2
      exact lt_asymm h1' h2'
    have hunion : Slt ∪ Sgt = S := by
      ext i
      simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases lt_or_gt_of_ne (hσ.2 i).symm with hlt | hgt
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr ⟨hi, hgt⟩
    have hcard_eq : Slt.card = Sgt.card := by
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        simp only [Slt, Sgt, Finset.mem_filter] at hi ⊢
        refine ⟨hmaps i hi.1, ?_⟩
        rw [hσ.1 i]
        exact hi.2
      · intro a _ b _ hab
        exact σ.injective hab
      · intro j hj
        simp only [Slt, Sgt, Finset.mem_filter] at hj ⊢
        refine ⟨σ j, ⟨hmaps j hj.1, ?_⟩, hσ.1 j⟩
        rw [hσ.1 j]
        exact hj.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    exact ⟨Sgt.card, rfl⟩
  exact (Nat.not_even_iff_odd.2 hodd) heven

private lemma part2_decorrelation {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ)
    (S : Finset (Fin (2 * n))) (hC : C.PosDef) (ht : 0 ≤ t)
    (hS : OMA.S_mo_484290.IsBlockUncorrelated C S) (hodd : Odd S.card) :
    OMA.S_mo_484290.IsBlockUncorrelated (OMA.S_mo_484290.transformedCov C t) S ∧
    OMA.S_mo_484290.hermiteMoment C t = 0 ∧
    OMA.S_mo_484290.isserlisMoment C = 0 ∧
    ∀ (σ : Equiv.Perm (Fin (2 * n))), OMA.S_mo_484290.IsPerfectMatching σ →
      ∃ i, OMA.S_mo_484290.transformedCov C t i (σ i) = 0 := by
  have hCtS := transformedCov_blockUncorrelated hC ht hS
  have hEt := hermiteMoment_eq_zero_of_odd_block (t := t) hC hS hodd
  have he0 : OMA.S_mo_484290.isserlisMoment C = 0 := by
    have h0 := hermiteMoment_eq_zero_of_odd_block (t := 0) hC hS hodd
    unfold OMA.S_mo_484290.hermiteMoment at h0
    unfold OMA.S_mo_484290.isserlisMoment
    simpa using h0
  exact ⟨hCtS, hEt, he0, fun _ hσ => exists_zero_entry_of_perfectMatching hCtS hodd hσ⟩

/-! ### Section 3: Small-covariance scaling law -/

private lemma isserlisMoment_smul {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hA : A.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    OMA.S_mo_484290.isserlisMoment (lam • A) = lam ^ n * OMA.S_mo_484290.isserlisMoment A := by
  unfold OMA.S_mo_484290.isserlisMoment OMA.S_mo_484290.gaussExpect
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hinv_smul : (lam • A)⁻¹ = lam⁻¹ • A⁻¹ := by
    have hAu := Matrix.isUnit_iff_isUnit_det A |>.1 hA.isUnit
    have hprod : (lam • A) * (lam⁻¹ • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul,
        Matrix.mul_nonsing_inv A hAu]
    exact Matrix.inv_eq_right_inv hprod
  have hdet_smul : (lam • A).det = lam ^ (2 * n) * A.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt_det : Real.sqrt (lam • A).det = lam ^ n * Real.sqrt A.det := by
    rw [hdet_smul, Real.sqrt_mul (pow_nonneg (le_of_lt hlam) _)]
    congr 1
    rw [pow_mul', Real.sqrt_sq (pow_nonneg (le_of_lt hlam) n)]
  let f : (Fin (2 * n) → ℝ) → ℝ := fun x =>
    (∏ i : Fin (2 * n), x i) * Real.exp (-(1 / 2 : ℝ) * dotProduct x ((lam • A)⁻¹ *ᵥ x))
  have hchg := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin (2 * n) → ℝ)))
    f (Real.sqrt lam) (hR := le_of_lt hsqrt_pos)
  have hrank : Module.finrank ℝ (Fin (2 * n) → ℝ) = 2 * n := by
    simp [Module.finrank_pi]
  rw [hrank] at hchg
  have hRpow : (Real.sqrt lam) ^ (2 * n) = lam ^ n := by
    rw [pow_mul, Real.sq_sqrt (le_of_lt hlam)]
  rw [hRpow, smul_eq_mul] at hchg
  have hcomp : ∀ y : Fin (2 * n) → ℝ,
      f (Real.sqrt lam • y) =
      lam ^ n * ((∏ i : Fin (2 * n), y i) * Real.exp (-(1 / 2 : ℝ) * dotProduct y (A⁻¹ *ᵥ y))) := by
    intro y
    simp only [f, hinv_smul]
    have hprod_y : (∏ i : Fin (2 * n), (Real.sqrt lam • y) i) = lam ^ n * ∏ i : Fin (2 * n), y i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hRpow]
    have hquad_y : dotProduct (Real.sqrt lam • y) ((lam⁻¹ • A⁻¹) *ᵥ (Real.sqrt lam • y)) =
        dotProduct y (A⁻¹ *ᵥ y) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]
      calc lam⁻¹ * Real.sqrt lam * (Real.sqrt lam * dotProduct y (A⁻¹ *ᵥ y))
          = lam⁻¹ * (Real.sqrt lam * Real.sqrt lam) * dotProduct y (A⁻¹ *ᵥ y) := by ring
        _ = lam⁻¹ * lam * dotProduct y (A⁻¹ *ᵥ y) := by rw [Real.mul_self_sqrt (le_of_lt hlam)]
        _ = dotProduct y (A⁻¹ *ᵥ y) := by rw [inv_mul_cancel₀ hlam_ne, one_mul]
    rw [hprod_y, hquad_y, mul_assoc]
  have hint_f :
      (∫ x, f x) =
      lam ^ (2 * n) * ∫ y : Fin (2 * n) → ℝ,
        (∏ i : Fin (2 * n), y i) * Real.exp (-(1 / 2 : ℝ) * dotProduct y (A⁻¹ *ᵥ y)) := by
    have h1 : (∫ y, f (Real.sqrt lam • y)) =
        lam ^ n * ∫ y : Fin (2 * n) → ℝ,
          (∏ i : Fin (2 * n), y i) * Real.exp (-(1 / 2 : ℝ) * dotProduct y (A⁻¹ *ᵥ y)) := by
      simp_rw [hcomp]
      exact MeasureTheory.integral_const_mul _ _
    rw [h1] at hchg
    have hln : lam ^ n ≠ 0 := pow_ne_zero n hlam_ne
    have h2 : (∫ x, f x) = lam ^ n * (lam ^ n * ∫ y : Fin (2 * n) → ℝ,
        (∏ i : Fin (2 * n), y i) * Real.exp (-(1 / 2 : ℝ) * dotProduct y (A⁻¹ *ᵥ y))) := by
      calc ∫ x, f x = lam ^ n * ((lam ^ n)⁻¹ * ∫ x, f x) := by
              rw [← mul_assoc, mul_inv_cancel₀ hln, one_mul]
        _ = lam ^ n * (lam ^ n * ∫ y, _) := by rw [← hchg]
    rw [h2, ← mul_assoc, ← pow_add, ← two_mul]
  change ((2 * Real.pi) ^ n * Real.sqrt (lam • A).det)⁻¹ * (∫ x, f x) = _
  rw [hint_f, hsqrt_det]
  have hln : lam ^ n ≠ 0 := pow_ne_zero n hlam_ne
  have hpi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have hAd : Real.sqrt A.det ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA.det_pos)
  rw [show lam ^ (2 * n) = lam ^ n * lam ^ n by rw [two_mul, pow_add]]
  field_simp [hln, hpi, hAd]

private lemma part3_scaling {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ)
    (hC : C.PosDef) (hlam : 0 < lam) :
    OMA.S_mo_484290.hermiteMoment (lam • C) 1 =
      lam ^ n * (Real.sqrt (1 + lam • C).det)⁻¹ *
        OMA.S_mo_484290.isserlisMoment (C * (1 + lam • C)⁻¹) := by
  have hlamC : (lam • C).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
      have hsym : C j i = C i j := by simpa using hC.isHermitian.apply i j
      rw [hsym]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hlam (hC.dotProduct_mulVec_pos hx)
  have hred := (part1_reduction (lam • C) 1 hlamC zero_le_one).2.2
  simp only [one_smul] at hred
  rw [hred]
  have hA : (C * (1 + lam • C)⁻¹).PosDef := by
    have h1 := (part1_reduction C lam hC (le_of_lt hlam)).2.1
    exact h1
  have hcov : OMA.S_mo_484290.transformedCov (lam • C) 1 = lam • (C * (1 + lam • C)⁻¹) := by
    unfold OMA.S_mo_484290.transformedCov
    rw [one_smul, Matrix.smul_mul]
  rw [hcov, isserlisMoment_smul hA hlam]
  ring

/-! ### Section 4: 1D Gaussian polynomial moments -/

private lemma integrable_pow_mul_exp_neg_mul_sq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => u ^ k * Real.exp (-a * u ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simpa [neg_mul] using h

private lemma integral_odd_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u * Real.exp (-a * u ^ 2)) = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (fun u : ℝ => u * Real.exp (-a * u ^ 2)) volume
  have hneg : (∫ u : ℝ, (-u) * Real.exp (-a * (-u) ^ 2)) = -(∫ u : ℝ, u * Real.exp (-a * u ^ 2)) := by
    have hpt : (fun u : ℝ => (-u) * Real.exp (-a * (-u) ^ 2)) =
        fun u => -(u * Real.exp (-a * u ^ 2)) := by
      ext u; ring_nf
    rw [hpt, MeasureTheory.integral_neg]
  linarith

private lemma integral_cube_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 3 * Real.exp (-a * u ^ 2)) = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (fun u : ℝ => u ^ 3 * Real.exp (-a * u ^ 2)) volume
  have hneg : (∫ u : ℝ, (-u) ^ 3 * Real.exp (-a * (-u) ^ 2)) =
      -(∫ u : ℝ, u ^ 3 * Real.exp (-a * u ^ 2)) := by
    have hpt : (fun u : ℝ => (-u) ^ 3 * Real.exp (-a * (-u) ^ 2)) =
        fun u => -(u ^ 3 * Real.exp (-a * u ^ 2)) := by
      ext u; ring_nf
    rw [hpt, MeasureTheory.integral_neg]
  linarith

private lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 2 * Real.exp (-a * u ^ 2)) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  let F : ℝ → ℝ := fun u => -(1 / (2 * a)) * u * Real.exp (-a * u ^ 2)
  let F' : ℝ → ℝ := fun u => u ^ 2 * Real.exp (-a * u ^ 2) - (1 / (2 * a)) * Real.exp (-a * u ^ 2)
  have hderiv : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have h1 : HasDerivAt (fun x => -(1 / (2 * a)) * x) (-(1 / (2 * a))) u := by
      simpa using (hasDerivAt_id u).const_mul (-(1 / (2 * a)))
    have h2 : HasDerivAt (fun x => Real.exp (-a * x ^ 2))
        (Real.exp (-a * u ^ 2) * (-a * (2 * u))) u := by
      have hsq : HasDerivAt (fun x => -a * x ^ 2) (-a * (2 * u)) u := by
        simpa [pow_one] using ((hasDerivAt_pow 2 u).const_mul (-a))
      exact hsq.exp
    refine (h1.mul h2).congr_deriv ?_
    change -(1 / (2 * a)) * Real.exp (-a * u ^ 2) +
        -(1 / (2 * a)) * u * (Real.exp (-a * u ^ 2) * (-a * (2 * u))) =
      u ^ 2 * Real.exp (-a * u ^ 2) - (1 / (2 * a)) * Real.exp (-a * u ^ 2)
    field_simp [ne_of_gt ha]
    ring
  have hF : Integrable F := by
    have hEq : F = fun u => -(1 / (2 * a)) * (u ^ 1 * Real.exp (-a * u ^ 2)) := by
      ext u; change -(1 / (2 * a)) * u * Real.exp (-a * u ^ 2) = _; ring
    rw [hEq]
    exact (integrable_pow_mul_exp_neg_mul_sq 1 ha).const_mul (-(1 / (2 * a)))
  have hF' : Integrable F' :=
    (integrable_pow_mul_exp_neg_mul_sq 2 ha).sub
      ((integrable_exp_neg_mul_sq ha).const_mul (1 / (2 * a)))
  have hzero : (∫ u, F' u) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF' hF
  have hsub : (∫ u, F' u) =
      (∫ u, u ^ 2 * Real.exp (-a * u ^ 2)) - (1 / (2 * a)) * (∫ u, Real.exp (-a * u ^ 2)) := by
    simp only [F']
    rw [integral_sub (integrable_pow_mul_exp_neg_mul_sq 2 ha)
      ((integrable_exp_neg_mul_sq ha).const_mul (1 / (2 * a))), integral_const_mul]
  rw [integral_gaussian a] at hsub
  linarith

private lemma integral_pow4_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 4 * Real.exp (-a * u ^ 2)) = (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) := by
  let F : ℝ → ℝ := fun u => -(1 / (2 * a)) * u ^ 3 * Real.exp (-a * u ^ 2)
  let F' : ℝ → ℝ := fun u =>
    u ^ 4 * Real.exp (-a * u ^ 2) - (3 / (2 * a)) * (u ^ 2 * Real.exp (-a * u ^ 2))
  have hderiv : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have h1 : HasDerivAt (fun x => -(1 / (2 * a)) * x ^ 3) (-(1 / (2 * a)) * (3 * u ^ 2)) u := by
      simpa using (hasDerivAt_pow 3 u).const_mul (-(1 / (2 * a)))
    have h2 : HasDerivAt (fun x => Real.exp (-a * x ^ 2))
        (Real.exp (-a * u ^ 2) * (-a * (2 * u))) u := by
      have hsq : HasDerivAt (fun x => -a * x ^ 2) (-a * (2 * u)) u := by
        simpa [pow_one] using ((hasDerivAt_pow 2 u).const_mul (-a))
      exact hsq.exp
    refine (h1.mul h2).congr_deriv ?_
    change -(1 / (2 * a)) * (3 * u ^ 2) * Real.exp (-a * u ^ 2) +
        -(1 / (2 * a)) * u ^ 3 * (Real.exp (-a * u ^ 2) * (-a * (2 * u))) =
      u ^ 4 * Real.exp (-a * u ^ 2) - (3 / (2 * a)) * (u ^ 2 * Real.exp (-a * u ^ 2))
    field_simp [ne_of_gt ha]
    ring
  have hF : Integrable F := by
    have hEq : F = fun u => -(1 / (2 * a)) * (u ^ 3 * Real.exp (-a * u ^ 2)) := by
      ext u; change -(1 / (2 * a)) * u ^ 3 * Real.exp (-a * u ^ 2) = _; ring
    rw [hEq]
    exact (integrable_pow_mul_exp_neg_mul_sq 3 ha).const_mul (-(1 / (2 * a)))
  have hF' : Integrable F' :=
    (integrable_pow_mul_exp_neg_mul_sq 4 ha).sub
      ((integrable_pow_mul_exp_neg_mul_sq 2 ha).const_mul (3 / (2 * a)))
  have hzero : (∫ u, F' u) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF' hF
  have hsub : (∫ u, F' u) =
      (∫ u, u ^ 4 * Real.exp (-a * u ^ 2)) - (3 / (2 * a)) * (∫ u, u ^ 2 * Real.exp (-a * u ^ 2)) := by
    simp only [F']
    rw [integral_sub (integrable_pow_mul_exp_neg_mul_sq 4 ha)
      ((integrable_pow_mul_exp_neg_mul_sq 2 ha).const_mul (3 / (2 * a))), integral_const_mul]
  rw [integral_sq_mul_exp_neg_mul_sq ha] at hsub
  have hcalc : (3 / (2 * a)) * ((1 / (2 * a)) * Real.sqrt (Real.pi / a)) =
      (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) := by
    field_simp [ne_of_gt ha]; ring
  linarith

private lemma integral_shift_1 {a : ℝ} (ha : 0 < a) (m : ℝ) :
    (∫ x : ℝ, x * Real.exp (-a * (x - m) ^ 2)) = m * Real.sqrt (Real.pi / a) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => x * Real.exp (-a * (x - m) ^ 2)) m
  rw [← hshift]
  have hpt : (fun u : ℝ => (u + m) * Real.exp (-a * (u + m - m) ^ 2)) =
      fun u => u * Real.exp (-a * u ^ 2) + m * Real.exp (-a * u ^ 2) := by
    ext u; ring_nf
  have hi1 : Integrable (fun u : ℝ => u * Real.exp (-a * u ^ 2)) := by
    simpa [pow_one] using integrable_pow_mul_exp_neg_mul_sq 1 ha
  rw [hpt, integral_add hi1
    ((integrable_exp_neg_mul_sq ha).const_mul m),
    integral_odd_mul_exp_neg_mul_sq ha, integral_const_mul, integral_gaussian a, zero_add]

private lemma integral_shift_2 {a : ℝ} (ha : 0 < a) (m : ℝ) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-a * (x - m) ^ 2)) =
      (m ^ 2 + 1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => x ^ 2 * Real.exp (-a * (x - m) ^ 2)) m
  rw [← hshift]
  have hpt : (fun u : ℝ => (u + m) ^ 2 * Real.exp (-a * (u + m - m) ^ 2)) =
      fun u => (u ^ 2 * Real.exp (-a * u ^ 2) + (2 * m) * (u * Real.exp (-a * u ^ 2))) +
        m ^ 2 * Real.exp (-a * u ^ 2) := by
    ext u; ring_nf
  have hi1 : Integrable (fun u : ℝ => (2 * m) * (u * Real.exp (-a * u ^ 2))) := by
    simpa [pow_one] using (integrable_pow_mul_exp_neg_mul_sq 1 ha).const_mul (2 * m)
  have hi21 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2) + (2 * m) * (u * Real.exp (-a * u ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq 2 ha).add hi1
  rw [hpt,
    integral_add hi21 ((integrable_exp_neg_mul_sq ha).const_mul (m ^ 2)),
    integral_add (integrable_pow_mul_exp_neg_mul_sq 2 ha) hi1,
    integral_const_mul, integral_const_mul,
    integral_sq_mul_exp_neg_mul_sq ha, integral_odd_mul_exp_neg_mul_sq ha, integral_gaussian a]
  ring

private lemma integral_shift_3 {a : ℝ} (ha : 0 < a) (m : ℝ) :
    (∫ x : ℝ, x ^ 3 * Real.exp (-a * (x - m) ^ 2)) =
      (m ^ 3 + 3 * m / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => x ^ 3 * Real.exp (-a * (x - m) ^ 2)) m
  rw [← hshift]
  have hpt : (fun u : ℝ => (u + m) ^ 3 * Real.exp (-a * (u + m - m) ^ 2)) =
      fun u => ((u ^ 3 * Real.exp (-a * u ^ 2) + (3 * m) * (u ^ 2 * Real.exp (-a * u ^ 2))) +
        (3 * m ^ 2) * (u * Real.exp (-a * u ^ 2))) +
        m ^ 3 * Real.exp (-a * u ^ 2) := by
    ext u; ring_nf
  have hi3 := integrable_pow_mul_exp_neg_mul_sq 3 ha
  have hi2 := (integrable_pow_mul_exp_neg_mul_sq 2 ha).const_mul (3 * m)
  have hi1 : Integrable (fun u : ℝ => (3 * m ^ 2) * (u * Real.exp (-a * u ^ 2))) := by
    simpa [pow_one] using (integrable_pow_mul_exp_neg_mul_sq 1 ha).const_mul (3 * m ^ 2)
  have hi0 := (integrable_exp_neg_mul_sq ha).const_mul (m ^ 3)
  have hi32 : Integrable (fun u : ℝ => u ^ 3 * Real.exp (-a * u ^ 2) + (3 * m) * (u ^ 2 * Real.exp (-a * u ^ 2))) :=
    hi3.add hi2
  have hi321 : Integrable (fun u : ℝ => (u ^ 3 * Real.exp (-a * u ^ 2) + (3 * m) * (u ^ 2 * Real.exp (-a * u ^ 2))) +
      (3 * m ^ 2) * (u * Real.exp (-a * u ^ 2))) :=
    hi32.add hi1
  rw [hpt, integral_add hi321 hi0,
    integral_add hi32 hi1, integral_add hi3 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cube_mul_exp_neg_mul_sq ha, integral_sq_mul_exp_neg_mul_sq ha,
    integral_odd_mul_exp_neg_mul_sq ha, integral_gaussian a]
  ring

private lemma integrable_shift_poly (k : ℕ) {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-a * (x - m) ^ 2)) := by
  rw [← (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) m).integrable_comp_emb (MeasurableEquiv.addRight m).measurableEmbedding]
  change Integrable (fun u : ℝ => (u + m) ^ k * Real.exp (-a * (u + m - m) ^ 2))
  have hpt : (fun u : ℝ => (u + m) ^ k * Real.exp (-a * (u + m - m) ^ 2)) =
      fun u => ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * m ^ (k - j)) * (u ^ j * Real.exp (-a * u ^ 2)) := by
    ext u
    rw [add_sub_cancel_right, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hpt]
  exact MeasureTheory.integrable_finset_sum _ fun j _ =>
    (integrable_pow_mul_exp_neg_mul_sq j ha).const_mul _

/-! ### Section 5: Explicit 4x4 counterexample to |E_n| <= |e_n| and monotonicity of f(t) -/

private def counterC : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  !![4, 1, 1, 1;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 0, 0, 1]

private def counterCInv : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  !![ 1, -1, -1, -1;
     -1,  2,  1,  1;
     -1,  1,  2,  1;
     -1,  1,  1,  2]

private lemma counterC_nonneg (i j : Fin (2 * 2)) : 0 ≤ counterC i j := by
  fin_cases i <;> fin_cases j <;> simp [counterC]

private lemma counterC_mul_inv : counterC * counterCInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [counterC, counterCInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma counterC_inv_eq : counterC⁻¹ = counterCInv :=
  Matrix.inv_eq_right_inv counterC_mul_inv

private lemma counterC_quad (x : Fin (2 * 2) → ℝ) :
    dotProduct x (counterC⁻¹ *ᵥ x) =
      (x 0 - x 1 - x 2 - x 3) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [counterC_inv_eq]
  change (∑ i : Fin 4, x i * ∑ j : Fin 4, counterCInv i j * x j) = _
  simp [Fin.sum_univ_four, counterCInv]
  ring

private lemma counterC_posDef : counterC.PosDef := by
  have hHerm : counterC.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [counterC]
  have hInvPosDef : counterCInv.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [counterCInv]
    · intro x hx
      have hq : star x ⬝ᵥ counterCInv *ᵥ x =
          (x 0 - x 1 - x 2 - x 3) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
        rw [← counterC_inv_eq]
        simpa using counterC_quad x
      rw [hq]
      by_contra hle
      push_neg at hle
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 - x 2 - x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 - x 2 - x 3), sq_nonneg (x 1), sq_nonneg (x 3)]
      have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 - x 2 - x 3), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 - x 2 - x 3), h1, h2, h3]
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rw [← counterC_inv_eq] at hInvPosDef
  exact Matrix.posDef_inv_iff.1 hInvPosDef

private lemma counterC_det : counterC.det = 1 := by
  let L : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
    !![1, 1, 1, 1;
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1]
  have hfact : counterC = L * Lᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [counterC, L, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hUT : L.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_upperTriangular hUT]
    change (∏ i : Fin 4, L i i) = 1
    simp [Fin.prod_univ_four, L]
  rw [hfact, Matrix.det_mul, Matrix.det_transpose, hdetL, mul_one]

private lemma quad_lower_bound (t x0 x1 x2 x3 : ℝ) (ht : 0 ≤ t) :
    (1 / 16 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
      (1 / 2 : ℝ) * ((x0 - x1 - x2 - x3) ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 +
        t * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) := by
  have ht_term : 0 ≤ t * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by positivity
  have h1 : 0 ≤ (7 / 8 : ℝ) * (x0 - (8 / 7 : ℝ) * (x1 + x2 + x3)) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 7 : ℝ) * ((x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x1) ^ 2) := by positivity
  have h3 : 0 ≤ (17 / 56 : ℝ) * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by positivity
  nlinarith

private noncomputable def fin4Equiv : (Fin 4 → ℝ) ≃ᵐ (ℝ × (ℝ × (ℝ × ℝ))) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans <|
    (MeasurableEquiv.refl ℝ).prodCongr <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
        (MeasurableEquiv.refl ℝ).prodCongr <|
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans <|
            (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_fin4Equiv :
    MeasurePreserving fin4Equiv volume volume := by
  unfold fin4Equiv
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  exact MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ

private lemma fin4Equiv_apply (x : Fin 4 → ℝ) :
    fin4Equiv x = (x 0, (x 1, (x 2, x 3))) := by
  rfl

private noncomputable def counterF4 (t : ℝ) (p : ℝ × (ℝ × (ℝ × ℝ))) : ℝ :=
  let x0 := p.1
  let x1 := p.2.1
  let x2 := p.2.2.1
  let x3 := p.2.2.2
  (x0 * x1 * x2 * x3) *
    Real.exp (-(1 / 2 : ℝ) * ((x0 - x1 - x2 - x3) ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 +
      t * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)))

private noncomputable def counterF3 (t : ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  let x1 := q.1; let x2 := q.2.1; let x3 := q.2.2
  ((x1 + x2 + x3) / (1 + t) * x1 * x2 * x3) *
    Real.exp (-(1 / (2 * (1 + t))) *
      ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
       (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3)))

private noncomputable def counterF2 (t : ℝ) (r : ℝ × ℝ) : ℝ :=
  let x2 := r.1; let x3 := r.2
  (-(x2 * x3) * (t * (1 + t) * (x2 + x3) ^ 2 - (1 + 3 * t + t ^ 2)) /
    (1 + 3 * t + t ^ 2) ^ 2) *
    Real.exp (-((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
      ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3))

private noncomputable def counterF1 (t : ℝ) (x3 : ℝ) : ℝ :=
  let a3 : ℝ := (1 + t) * (1 + 5 * t + t ^ 2) / (2 * (1 + 4 * t + t ^ 2))
  (t ^ 2 * (1 + t) / (1 + 4 * t + t ^ 2) ^ 3) * (x3 ^ 4 * Real.exp (-a3 * x3 ^ 2)) -
  (3 * t / (1 + 4 * t + t ^ 2) ^ 2) * (x3 ^ 2 * Real.exp (-a3 * x3 ^ 2))

private lemma integrable_shift_poly1 {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Integrable (fun x : ℝ => x * Real.exp (-a * (x - m) ^ 2)) := by
  simpa [pow_one] using integrable_shift_poly 1 ha m

private lemma counterF4_integrable (t : ℝ) (ht : 0 ≤ t) : Integrable (counterF4 t) := by
  have h1d : Integrable (fun u : ℝ => |u| * Real.exp (-(1 / 16 : ℝ) * u ^ 2)) := by
    have h := (integrable_pow_mul_exp_neg_mul_sq 1 (a := (1 / 16 : ℝ)) (by norm_num)).norm
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdom : Integrable (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      (|p.1| * Real.exp (-(1 / 16 : ℝ) * p.1 ^ 2)) *
      ((|p.2.1| * Real.exp (-(1 / 16 : ℝ) * p.2.1 ^ 2)) *
       ((|p.2.2.1| * Real.exp (-(1 / 16 : ℝ) * p.2.2.1 ^ 2)) *
        (|p.2.2.2| * Real.exp (-(1 / 16 : ℝ) * p.2.2.2 ^ 2))))) :=
    h1d.mul_prod (h1d.mul_prod (h1d.mul_prod h1d))
  refine hdom.mono' (by unfold counterF4; fun_prop) (Filter.Eventually.of_forall fun p => ?_)
  rcases p with ⟨x0, x1, x2, x3⟩
  simp only [counterF4, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hq := quad_lower_bound t x0 x1 x2 x3 ht
  have hexp_le :
      Real.exp (-(1 / 2 : ℝ) * ((x0 - x1 - x2 - x3) ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 +
        t * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2))) ≤
      Real.exp (-(1 / 16 : ℝ) * x0 ^ 2) * Real.exp (-(1 / 16 : ℝ) * x1 ^ 2) *
      Real.exp (-(1 / 16 : ℝ) * x2 ^ 2) * Real.exp (-(1 / 16 : ℝ) * x3 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hprod_nn : 0 ≤ |x0| * |x1| * |x2| * |x3| := by positivity
  calc |x0| * |x1| * |x2| * |x3| *
          Real.exp (-(1 / 2 : ℝ) * ((x0 - x1 - x2 - x3) ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 +
            t * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)))
      ≤ |x0| * |x1| * |x2| * |x3| *
          (Real.exp (-(1 / 16 : ℝ) * x0 ^ 2) * Real.exp (-(1 / 16 : ℝ) * x1 ^ 2) *
           Real.exp (-(1 / 16 : ℝ) * x2 ^ 2) * Real.exp (-(1 / 16 : ℝ) * x3 ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le hprod_nn
    _ = _ := by ring

private lemma counterC_step0 (t : ℝ) (ht : 0 ≤ t) :
    (∫ p : ℝ × (ℝ × (ℝ × ℝ)), counterF4 t p) =
      Real.sqrt (Real.pi / ((1 + t) / 2)) * ∫ q : ℝ × (ℝ × ℝ), counterF3 t q := by
  have hD0 : 0 < 1 + t := by linarith
  have ha0 : 0 < (1 + t) / 2 := by positivity
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm (counterF4 t) (counterF4_integrable t ht),
    ← MeasureTheory.integral_const_mul]
  congr 1; ext ⟨x1, x2, x3⟩
  let m0 := (x1 + x2 + x3) / (1 + t)
  let R1 := (1 / (2 * (1 + t))) *
    ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
     (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3))
  have hsplit : ∀ x0 : ℝ, counterF4 t (x0, x1, x2, x3) =
      (x1 * x2 * x3 * Real.exp (-R1)) * (x0 * Real.exp (-((1 + t) / 2) * (x0 - m0) ^ 2)) := by
    intro x0
    simp only [counterF4]
    have hexp :
        -(1 / 2 : ℝ) * ((x0 - x1 - x2 - x3) ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 +
          t * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) =
        -R1 + (-((1 + t) / 2) * (x0 - m0) ^ 2) := by
      simp only [R1, m0]
      field_simp [ne_of_gt hD0]
      ring
    rw [hexp, Real.exp_add]
    ring
  simp_rw [hsplit]
  rw [MeasureTheory.integral_const_mul, integral_shift_1 ha0 m0]
  simp only [counterF3, m0, R1]
  ring

private lemma counterF3_integrable (t : ℝ) (ht : 0 ≤ t) : Integrable (counterF3 t) := by
  have hD0 : 0 < 1 + t := by linarith
  have h1d2 : Integrable (fun u : ℝ => (|u| ^ 2 + |u|) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by
    have ha_q : (0 : ℝ) < 1 / 4 := by norm_num
    have hsq := (integrable_pow_mul_exp_neg_mul_sq 2 ha_q).norm
    have hlin := (integrable_pow_mul_exp_neg_mul_sq 1 ha_q).norm
    refine (hsq.add hlin).congr (Filter.Eventually.of_forall fun u => ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), add_mul]
  have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (1 / (1 + t)) *
      (((|q.1| ^ 2 + |q.1|) * Real.exp (-(1 / 4 : ℝ) * q.1 ^ 2)) *
       (((|q.2.1| ^ 2 + |q.2.1|) * Real.exp (-(1 / 4 : ℝ) * q.2.1 ^ 2)) *
        ((|q.2.2| ^ 2 + |q.2.2|) * Real.exp (-(1 / 4 : ℝ) * q.2.2 ^ 2))))) :=
    (h1d2.mul_prod (h1d2.mul_prod h1d2)).const_mul (1 / (1 + t))
  refine hdom.mono' (by unfold counterF3; fun_prop) (Filter.Eventually.of_forall fun ⟨x1, x2, x3⟩ => ?_)
  simp only [counterF3, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hD0, abs_of_pos (Real.exp_pos _)]
  have hpoly : |x1 + x2 + x3| * |x1| * |x2| * |x3| ≤
      (|x1| ^ 2 + |x1|) * ((|x2| ^ 2 + |x2|) * (|x3| ^ 2 + |x3|)) := by
    have htri : |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| := by
      calc |x1 + x2 + x3| ≤ |x1 + x2| + |x3| := abs_add_le _ _
        _ ≤ |x1| + |x2| + |x3| := by linarith [abs_add_le x1 x2]
    have hx1 : 0 ≤ |x1| := abs_nonneg x1
    have hx2 : 0 ≤ |x2| := abs_nonneg x2
    have hx3 : 0 ≤ |x3| := abs_nonneg x3
    nlinarith [mul_nonneg hx1 (mul_nonneg hx2 hx3),
      mul_nonneg (sq_nonneg |x1|) (mul_nonneg (sq_nonneg |x2|) hx3),
      mul_nonneg (sq_nonneg |x1|) (mul_nonneg hx2 (sq_nonneg |x3|)),
      mul_nonneg hx1 (mul_nonneg (sq_nonneg |x2|) (sq_nonneg |x3|)),
      mul_nonneg (sq_nonneg |x1|) (mul_nonneg (sq_nonneg |x2|) (sq_nonneg |x3|))]
  have hexp_le :
      Real.exp (-(1 / (2 * (1 + t))) *
        ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
         (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3))) ≤
      Real.exp (-(1 / 4 : ℝ) * x1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * x2 ^ 2) *
        Real.exp (-(1 / 4 : ℝ) * x3 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hsum_sq : 0 ≤ t * (x1 + x2 + x3) ^ 2 := by positivity
    have hquad_pos : (1 + t) * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
        (1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
        (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3) := by
      nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hdiv : (1 / 2 : ℝ) * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
        (1 / (2 * (1 + t))) *
          ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
           (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3)) := by
      have hpos : (0 : ℝ) < 2 * (1 + t) := by positivity
      rw [show (1 / (2 * (1 + t))) *
          ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
           (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3)) =
          ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
           (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3)) / (2 * (1 + t)) by ring]
      rw [le_div_iff₀ hpos]
      linarith
    nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
  calc |x1 + x2 + x3| / (1 + t) * |x1| * |x2| * |x3| *
          Real.exp (-(1 / (2 * (1 + t))) *
            ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
             (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3)))
      = (1 / (1 + t)) * (|x1 + x2 + x3| * |x1| * |x2| * |x3|) *
          Real.exp (-(1 / (2 * (1 + t))) *
            ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
             (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3))) := by ring
    _ ≤ (1 / (1 + t)) * ((|x1| ^ 2 + |x1|) * ((|x2| ^ 2 + |x2|) * (|x3| ^ 2 + |x3|))) *
          (Real.exp (-(1 / 4 : ℝ) * x1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * x2 ^ 2) *
           Real.exp (-(1 / 4 : ℝ) * x3 ^ 2)) := by
        gcongr
    _ = _ := by ring

private lemma counterC_step1 (t : ℝ) (ht : 0 ≤ t) :
    (∫ q : ℝ × (ℝ × ℝ), counterF3 t q) =
      Real.sqrt (Real.pi / ((1 + 3 * t + t ^ 2) / (2 * (1 + t)))) * ∫ r : ℝ × ℝ, counterF2 t r := by
  have hD0 : 0 < 1 + t := by linarith
  have hD1 : 0 < 1 + 3 * t + t ^ 2 := by nlinarith
  set a1 : ℝ := (1 + 3 * t + t ^ 2) / (2 * (1 + t))
  have ha1 : 0 < a1 := by positivity
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm (counterF3 t) (counterF3_integrable t ht),
    ← MeasureTheory.integral_const_mul]
  congr 1; ext ⟨x2, x3⟩
  let m1 := -(t * (x2 + x3)) / (1 + 3 * t + t ^ 2)
  let R2 := ((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
    ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3)
  have hsplit : ∀ x1 : ℝ, counterF3 t (x1, x2, x3) =
      (x2 * x3 / (1 + t) * Real.exp (-R2)) * (x1 ^ 2 * Real.exp (-a1 * (x1 - m1) ^ 2)) +
      ((x2 + x3) * x2 * x3 / (1 + t) * Real.exp (-R2)) * (x1 * Real.exp (-a1 * (x1 - m1) ^ 2)) := by
    intro x1
    simp only [counterF3]
    have hexp :
        -(1 / (2 * (1 + t))) *
          ((1 + 3 * t + t ^ 2) * x1 ^ 2 + (1 + 3 * t + t ^ 2) * x2 ^ 2 +
           (1 + 3 * t + t ^ 2) * x3 ^ 2 + 2 * t * (x1 * x2 + x1 * x3 + x2 * x3)) =
        -R2 + (-a1 * (x1 - m1) ^ 2) := by
      simp only [R2, a1, m1]
      field_simp [ne_of_gt hD0, ne_of_gt hD1]
      ring
    rw [hexp, Real.exp_add]
    ring
  simp_rw [hsplit]
  rw [integral_add
      ((integrable_shift_poly 2 ha1 m1).const_mul _)
      ((integrable_shift_poly1 ha1 m1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_shift_2 ha1 m1, integral_shift_1 ha1 m1]
  simp only [counterF2, R2, a1, m1]
  field_simp [ne_of_gt hD0, ne_of_gt hD1]
  ring

private lemma counterF2_integrable (t : ℝ) (ht : 0 ≤ t) : Integrable (counterF2 t) := by
  have hD0 : 0 < 1 + t := by linarith
  have hD1 : 0 < 1 + 3 * t + t ^ 2 := by nlinarith
  have h1d3 : Integrable (fun u : ℝ => (|u| ^ 3 + |u| ^ 2 + |u| + 1) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by
    have ha_q : (0 : ℝ) < 1 / 4 := by norm_num
    have h3 := (integrable_pow_mul_exp_neg_mul_sq 3 ha_q).norm
    have h2 := (integrable_pow_mul_exp_neg_mul_sq 2 ha_q).norm
    have h1 := (integrable_pow_mul_exp_neg_mul_sq 1 ha_q).norm
    have h0 := (integrable_exp_neg_mul_sq ha_q).norm
    refine (((h3.add h2).add h1).add h0).congr (Filter.Eventually.of_forall fun u => ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), add_mul]
  let C2 : ℝ := (2 * t * (1 + t) + (1 + 3 * t + t ^ 2)) / (1 + 3 * t + t ^ 2) ^ 2
  have hdom : Integrable (fun r : ℝ × ℝ =>
      C2 * (((|r.1| ^ 3 + |r.1| ^ 2 + |r.1| + 1) * Real.exp (-(1 / 4 : ℝ) * r.1 ^ 2)) *
            ((|r.2| ^ 3 + |r.2| ^ 2 + |r.2| + 1) * Real.exp (-(1 / 4 : ℝ) * r.2 ^ 2)))) :=
    (h1d3.mul_prod h1d3).const_mul C2
  refine hdom.mono' (by unfold counterF2; fun_prop) (Filter.Eventually.of_forall fun ⟨x2, x3⟩ => ?_)
  simp only [counterF2, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hD1),
    abs_of_pos (Real.exp_pos _)]
  have hpoly :
      |x2| * |x3| * |t * (1 + t) * (x2 + x3) ^ 2 - (1 + 3 * t + t ^ 2)| ≤
      (2 * t * (1 + t) + (1 + 3 * t + t ^ 2)) *
        ((|x2| ^ 3 + |x2| ^ 2 + |x2| + 1) * (|x3| ^ 3 + |x3| ^ 2 + |x3| + 1)) := by
    have htri : |t * (1 + t) * (x2 + x3) ^ 2 - (1 + 3 * t + t ^ 2)| ≤
        t * (1 + t) * (2 * (x2 ^ 2 + x3 ^ 2)) + (1 + 3 * t + t ^ 2) := by
      have h1 : |t * (1 + t) * (x2 + x3) ^ 2 - (1 + 3 * t + t ^ 2)| ≤
          |t * (1 + t) * (x2 + x3) ^ 2| + |1 + 3 * t + t ^ 2| := abs_sub _ _
      have h2 : |t * (1 + t) * (x2 + x3) ^ 2| = t * (1 + t) * (x2 + x3) ^ 2 :=
        abs_of_nonneg (by positivity)
      have h3 : |1 + 3 * t + t ^ 2| = 1 + 3 * t + t ^ 2 := abs_of_pos hD1
      have h4 : (x2 + x3) ^ 2 ≤ 2 * (x2 ^ 2 + x3 ^ 2) := by nlinarith [sq_nonneg (x2 - x3)]
      nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ t * (1 + t) by positivity)]
    have hprod_ge :
        |x2| * |x3| * (x2 ^ 2 + x3 ^ 2) ≤
        (|x2| ^ 3 + |x2| ^ 2 + |x2| + 1) * (|x3| ^ 3 + |x3| ^ 2 + |x3| + 1) := by
      have hx2 : 0 ≤ |x2| := abs_nonneg x2
      have hx3 : 0 ≤ |x3| := abs_nonneg x3
      have hsq2 : x2 ^ 2 = |x2| ^ 2 := (sq_abs x2).symm
      have hsq3 : x3 ^ 2 = |x3| ^ 2 := (sq_abs x3).symm
      rw [hsq2, hsq3]
      nlinarith [sq_nonneg |x2|, sq_nonneg |x3|, mul_nonneg hx2 hx3,
        mul_nonneg (pow_nonneg hx2 3) (pow_nonneg hx3 3),
        mul_nonneg (pow_nonneg hx2 3) (sq_nonneg |x3|),
        mul_nonneg (sq_nonneg |x2|) (pow_nonneg hx3 3),
        mul_nonneg (sq_nonneg |x2|) (sq_nonneg |x3|)]
    have hprod_ge1 :
        |x2| * |x3| ≤ (|x2| ^ 3 + |x2| ^ 2 + |x2| + 1) * (|x3| ^ 3 + |x3| ^ 2 + |x3| + 1) := by
      have hx2 : 0 ≤ |x2| := abs_nonneg x2
      have hx3 : 0 ≤ |x3| := abs_nonneg x3
      nlinarith [sq_nonneg |x2|, sq_nonneg |x3|, pow_nonneg hx2 3, pow_nonneg hx3 3]
    have hcoeff : 0 ≤ t * (1 + t) := by positivity
    have hxy : 0 ≤ |x2| * |x3| := by positivity
    calc |x2| * |x3| * |t * (1 + t) * (x2 + x3) ^ 2 - (1 + 3 * t + t ^ 2)|
        ≤ |x2| * |x3| * (t * (1 + t) * (2 * (x2 ^ 2 + x3 ^ 2)) + (1 + 3 * t + t ^ 2)) :=
          mul_le_mul_of_nonneg_left htri hxy
      _ = (2 * t * (1 + t)) * (|x2| * |x3| * (x2 ^ 2 + x3 ^ 2)) +
            (1 + 3 * t + t ^ 2) * (|x2| * |x3|) := by ring
      _ ≤ _ := by nlinarith
  have hexp_le :
      Real.exp (-((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
        ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3)) ≤
      Real.exp (-(1 / 4 : ℝ) * x2 ^ 2) * Real.exp (-(1 / 4 : ℝ) * x3 ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hquad : (1 + 3 * t + t ^ 2) * (x2 ^ 2 + x3 ^ 2) ≤
        (1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3 := by
      nlinarith [sq_nonneg (x2 + x3)]
    have hmul : (1 + t) * (1 + 3 * t + t ^ 2) * (x2 ^ 2 + x3 ^ 2) ≤
        (1 + t) * ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3) := by
      nlinarith
    have hdiv : (1 / 2 : ℝ) * (x2 ^ 2 + x3 ^ 2) ≤
        ((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
          ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3) := by
      have hpos : (0 : ℝ) < 2 * (1 + 3 * t + t ^ 2) := by positivity
      rw [show ((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
          ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3) =
          ((1 + t) * ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3)) /
            (2 * (1 + 3 * t + t ^ 2)) by ring]
      rw [le_div_iff₀ hpos]
      have hge1 : (1 + 3 * t + t ^ 2) * (x2 ^ 2 + x3 ^ 2) ≤
          (1 + t) * (1 + 3 * t + t ^ 2) * (x2 ^ 2 + x3 ^ 2) := by
        nlinarith [mul_nonneg ht (mul_nonneg (le_of_lt hD1) (add_nonneg (sq_nonneg x2) (sq_nonneg x3)))]
      linarith
    nlinarith [sq_nonneg x2, sq_nonneg x3]
  calc |x2| * |x3| * |t * (1 + t) * (x2 + x3) ^ 2 - (1 + 3 * t + t ^ 2)| / (1 + 3 * t + t ^ 2) ^ 2 *
          Real.exp (-((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
            ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3))
      ≤ ((2 * t * (1 + t) + (1 + 3 * t + t ^ 2)) *
          ((|x2| ^ 3 + |x2| ^ 2 + |x2| + 1) * (|x3| ^ 3 + |x3| ^ 2 + |x3| + 1)) /
            (1 + 3 * t + t ^ 2) ^ 2) *
          (Real.exp (-(1 / 4 : ℝ) * x2 ^ 2) * Real.exp (-(1 / 4 : ℝ) * x3 ^ 2)) := by
        gcongr
    _ = _ := by simp only [C2]; ring

private lemma counterC_step2 (t : ℝ) (ht : 0 ≤ t) :
    (∫ r : ℝ × ℝ, counterF2 t r) =
      Real.sqrt (Real.pi / ((1 + t) * (1 + 4 * t + t ^ 2) / (2 * (1 + 3 * t + t ^ 2)))) *
        ∫ x3 : ℝ, counterF1 t x3 := by
  have hD0 : 0 < 1 + t := by linarith
  have hD1 : 0 < 1 + 3 * t + t ^ 2 := by nlinarith
  have hD2 : 0 < 1 + 4 * t + t ^ 2 := by nlinarith
  set a2 : ℝ := (1 + t) * (1 + 4 * t + t ^ 2) / (2 * (1 + 3 * t + t ^ 2))
  set a3 : ℝ := (1 + t) * (1 + 5 * t + t ^ 2) / (2 * (1 + 4 * t + t ^ 2))
  have ha2 : 0 < a2 := by positivity
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm (counterF2 t) (counterF2_integrable t ht),
    ← MeasureTheory.integral_const_mul]
  congr 1; ext x3
  let m2 := -(t * x3) / (1 + 4 * t + t ^ 2)
  have hsplit : ∀ x2 : ℝ, counterF2 t (x2, x3) =
      ((-t * (1 + t) * x3 / (1 + 3 * t + t ^ 2) ^ 2 * Real.exp (-a3 * x3 ^ 2)) *
        (x2 ^ 3 * Real.exp (-a2 * (x2 - m2) ^ 2)) +
      (-2 * t * (1 + t) * x3 ^ 2 / (1 + 3 * t + t ^ 2) ^ 2 * Real.exp (-a3 * x3 ^ 2)) *
        (x2 ^ 2 * Real.exp (-a2 * (x2 - m2) ^ 2))) +
      ((-x3 * (t * (1 + t) * x3 ^ 2 - (1 + 3 * t + t ^ 2)) / (1 + 3 * t + t ^ 2) ^ 2 *
          Real.exp (-a3 * x3 ^ 2)) *
        (x2 * Real.exp (-a2 * (x2 - m2) ^ 2))) := by
    intro x2
    simp only [counterF2]
    have hexp :
        -((1 + t) / (2 * (1 + 3 * t + t ^ 2))) *
          ((1 + 4 * t + t ^ 2) * x2 ^ 2 + (1 + 4 * t + t ^ 2) * x3 ^ 2 + 2 * t * x2 * x3) =
        (-a3 * x3 ^ 2) + (-a2 * (x2 - m2) ^ 2) := by
      simp only [a2, a3, m2]
      field_simp [ne_of_gt hD1, ne_of_gt hD2]
      ring
    rw [hexp, Real.exp_add]
    ring
  simp_rw [hsplit]
  have hi32 : Integrable (fun x2 : ℝ =>
      (-t * (1 + t) * x3 / (1 + 3 * t + t ^ 2) ^ 2 * Real.exp (-a3 * x3 ^ 2)) *
        (x2 ^ 3 * Real.exp (-a2 * (x2 - m2) ^ 2)) +
      (-2 * t * (1 + t) * x3 ^ 2 / (1 + 3 * t + t ^ 2) ^ 2 * Real.exp (-a3 * x3 ^ 2)) *
        (x2 ^ 2 * Real.exp (-a2 * (x2 - m2) ^ 2))) :=
    ((integrable_shift_poly 3 ha2 m2).const_mul _).add
      ((integrable_shift_poly 2 ha2 m2).const_mul _)
  rw [integral_add hi32 ((integrable_shift_poly1 ha2 m2).const_mul _),
    integral_add
      ((integrable_shift_poly 3 ha2 m2).const_mul _)
      ((integrable_shift_poly 2 ha2 m2).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_shift_3 ha2 m2, integral_shift_2 ha2 m2, integral_shift_1 ha2 m2]
  simp only [counterF1, a2, a3, m2]
  field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]
  ring

private lemma counterC_step3 (t : ℝ) (ht : 0 ≤ t) :
    (∫ x3 : ℝ, counterF1 t x3) =
      (-(3 * t) / ((1 + t) * (1 + 5 * t + t ^ 2) ^ 2)) *
        Real.sqrt (Real.pi / ((1 + t) * (1 + 5 * t + t ^ 2) / (2 * (1 + 4 * t + t ^ 2)))) := by
  have hD0 : 0 < 1 + t := by linarith
  have hD2 : 0 < 1 + 4 * t + t ^ 2 := by nlinarith
  have hD3 : 0 < 1 + 5 * t + t ^ 2 := by nlinarith
  set a3 : ℝ := (1 + t) * (1 + 5 * t + t ^ 2) / (2 * (1 + 4 * t + t ^ 2))
  have ha3 : 0 < a3 := by positivity
  simp only [counterF1]
  rw [integral_sub
      ((integrable_pow_mul_exp_neg_mul_sq 4 ha3).const_mul _)
      ((integrable_pow_mul_exp_neg_mul_sq 2 ha3).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_pow4_mul_exp_neg_mul_sq ha3, integral_sq_mul_exp_neg_mul_sq ha3]
  simp only [a3]
  field_simp [ne_of_gt hD0, ne_of_gt hD2, ne_of_gt hD3]
  ring

private lemma counterC_hermiteMoment (t : ℝ) (ht : 0 ≤ t) :
    OMA.S_mo_484290.hermiteMoment counterC t =
      -(3 * t) / ((1 + t) ^ 2 * (1 + 5 * t + t ^ 2) ^ 2 * Real.sqrt (1 + 5 * t + t ^ 2)) := by
  unfold OMA.S_mo_484290.hermiteMoment OMA.S_mo_484290.gaussExpect
  rw [counterC_det, Real.sqrt_one, mul_one]
  have hmatch : ∀ x : Fin 4 → ℝ,
      (∏ i : Fin 4, x i * Real.exp (-(t / 2) * x i ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct x (counterC⁻¹ *ᵥ x)) =
      counterF4 t (fin4Equiv x) := by
    intro x
    rw [fin4Equiv_apply, counterC_quad]
    simp only [counterF4, Fin.prod_univ_four]
    have hexp :
        Real.exp (-(t / 2) * x 0 ^ 2) * Real.exp (-(t / 2) * x 1 ^ 2) *
        Real.exp (-(t / 2) * x 2 ^ 2) * Real.exp (-(t / 2) * x 3 ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * ((x 0 - x 1 - x 2 - x 3) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) =
        Real.exp (-(1 / 2 : ℝ) * ((x 0 - x 1 - x 2 - x 3) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
          t * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (x 0 * Real.exp (-(t / 2) * x 0 ^ 2) * (x 1 * Real.exp (-(t / 2) * x 1 ^ 2)) *
            (x 2 * Real.exp (-(t / 2) * x 2 ^ 2)) * (x 3 * Real.exp (-(t / 2) * x 3 ^ 2))) *
            Real.exp (-(1 / 2 : ℝ) * ((x 0 - x 1 - x 2 - x 3) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))
        = (x 0 * x 1 * x 2 * x 3) *
            (Real.exp (-(t / 2) * x 0 ^ 2) * Real.exp (-(t / 2) * x 1 ^ 2) *
             Real.exp (-(t / 2) * x 2 ^ 2) * Real.exp (-(t / 2) * x 3 ^ 2) *
             Real.exp (-(1 / 2 : ℝ) * ((x 0 - x 1 - x 2 - x 3) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by ring
      _ = _ := by rw [hexp]
  have hchange : (∫ x : Fin 4 → ℝ, counterF4 t (fin4Equiv x)) = ∫ p : ℝ × (ℝ × (ℝ × ℝ)), counterF4 t p :=
    measurePreserving_fin4Equiv.integral_comp fin4Equiv.measurableEmbedding (counterF4 t)
  simp_rw [hmatch]
  rw [hchange, counterC_step0 t ht, counterC_step1 t ht, counterC_step2 t ht, counterC_step3 t ht]
  have hD0 : 0 < 1 + t := by linarith
  have hD1 : 0 < 1 + 3 * t + t ^ 2 := by nlinarith
  have hD2 : 0 < 1 + 4 * t + t ^ 2 := by nlinarith
  have hD3 : 0 < 1 + 5 * t + t ^ 2 := by nlinarith
  set a0 : ℝ := (1 + t) / 2
  set a1 : ℝ := (1 + 3 * t + t ^ 2) / (2 * (1 + t))
  set a2 : ℝ := (1 + t) * (1 + 4 * t + t ^ 2) / (2 * (1 + 3 * t + t ^ 2))
  set a3 : ℝ := (1 + t) * (1 + 5 * t + t ^ 2) / (2 * (1 + 4 * t + t ^ 2))
  have ha0 : 0 < a0 := by positivity
  have ha1 : 0 < a1 := by positivity
  have ha2 : 0 < a2 := by positivity
  have ha3 : 0 < a3 := by positivity
  have hsqrt_prod :
      Real.sqrt (Real.pi / a0) * (Real.sqrt (Real.pi / a1) *
        (Real.sqrt (Real.pi / a2) * Real.sqrt (Real.pi / a3))) =
      4 * Real.pi ^ 2 / ((1 + t) * Real.sqrt (1 + 5 * t + t ^ 2)) := by
    have hprod_a : a0 * a1 * a2 * a3 = (1 + t) ^ 2 * (1 + 5 * t + t ^ 2) / 16 := by
      simp only [a0, a1, a2, a3]
      field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]
      ring
    have hnn0 : 0 ≤ Real.pi / a0 := by positivity
    have hnn1 : 0 ≤ Real.pi / a1 := by positivity
    have hnn2 : 0 ≤ Real.pi / a2 := by positivity
    have hnn3 : 0 ≤ Real.pi / a3 := by positivity
    rw [← Real.sqrt_mul hnn2, ← Real.sqrt_mul hnn1, ← Real.sqrt_mul hnn0]
    have hinside :
        Real.pi / a0 * (Real.pi / a1 * (Real.pi / a2 * (Real.pi / a3))) =
        (4 * Real.pi ^ 2 / (1 + t)) ^ 2 / (1 + 5 * t + t ^ 2) := by
      calc Real.pi / a0 * (Real.pi / a1 * (Real.pi / a2 * (Real.pi / a3)))
          = Real.pi ^ 4 / (a0 * a1 * a2 * a3) := by
              field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3]
        _ = Real.pi ^ 4 / ((1 + t) ^ 2 * (1 + 5 * t + t ^ 2) / 16) := by rw [hprod_a]
        _ = (4 * Real.pi ^ 2 / (1 + t)) ^ 2 / (1 + 5 * t + t ^ 2) := by
              field_simp [ne_of_gt hD0, ne_of_gt hD3]; ring
    rw [hinside, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.pi ^ 2 / (1 + t)), div_div]
  have hrearr :
      ((2 * Real.pi) ^ 2)⁻¹ *
        (Real.sqrt (Real.pi / a0) *
          (Real.sqrt (Real.pi / a1) *
            (Real.sqrt (Real.pi / a2) *
              (-(3 * t) / ((1 + t) * (1 + 5 * t + t ^ 2) ^ 2) * Real.sqrt (Real.pi / a3))))) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (-(3 * t) / ((1 + t) * (1 + 5 * t + t ^ 2) ^ 2)) *
        (Real.sqrt (Real.pi / a0) *
          (Real.sqrt (Real.pi / a1) *
            (Real.sqrt (Real.pi / a2) * Real.sqrt (Real.pi / a3)))) := by ring
  rw [hrearr, hsqrt_prod]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsqD3 : Real.sqrt (1 + 5 * t + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD3)
  field_simp [hpi, ne_of_gt hD0, ne_of_gt hD3, hsqD3]
  ring

private lemma part4_counterexample :
    ∃ C : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      C.PosDef ∧
      (∀ i j, 0 ≤ C i j) ∧
      OMA.S_mo_484290.isserlisMoment C = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        OMA.S_mo_484290.hermiteMoment C t =
          -(3 * t) / ((1 + t) ^ 2 * (1 + 5 * t + t ^ 2) ^ 2 * Real.sqrt (1 + 5 * t + t ^ 2))) ∧
      |OMA.S_mo_484290.hermiteMoment C 1| > |OMA.S_mo_484290.isserlisMoment C| ∧
      (∀ t : ℝ, 0 < t →
        (OMA.S_mo_484290.hermiteMoment C t) ^ 2 > (OMA.S_mo_484290.hermiteMoment C 0) ^ 2) := by
  refine ⟨counterC, counterC_posDef, counterC_nonneg, ?_, counterC_hermiteMoment, ?_, ?_⟩
  · have h0 := counterC_hermiteMoment 0 le_rfl
    unfold OMA.S_mo_484290.hermiteMoment at h0
    unfold OMA.S_mo_484290.isserlisMoment
    simpa using h0
  · have h0 : OMA.S_mo_484290.isserlisMoment counterC = 0 := by
      have := counterC_hermiteMoment 0 le_rfl
      unfold OMA.S_mo_484290.hermiteMoment at this
      unfold OMA.S_mo_484290.isserlisMoment
      simpa using this
    have h1 := counterC_hermiteMoment 1 zero_le_one
    rw [h0, h1, abs_zero]
    apply abs_pos.2
    have hden : (1 + (1 : ℝ)) ^ 2 * (1 + 5 * 1 + 1 ^ 2) ^ 2 * Real.sqrt (1 + 5 * 1 + 1 ^ 2) ≠ 0 := by
      positivity
    exact div_ne_zero (by norm_num) hden
  · intro t ht
    have h0 := counterC_hermiteMoment 0 le_rfl
    have ht_eq := counterC_hermiteMoment t (le_of_lt ht)
    rw [h0, ht_eq]
    simp only [mul_zero, neg_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    apply sq_pos_of_ne_zero
    have hD0 : (0 : ℝ) < 1 + t := by linarith
    have hD3 : (0 : ℝ) < 1 + 5 * t + t ^ 2 := by nlinarith
    have hden : (1 + t) ^ 2 * (1 + 5 * t + t ^ 2) ^ 2 * Real.sqrt (1 + 5 * t + t ^ 2) ≠ 0 := by
      positivity
    exact div_ne_zero (by linarith) hden

end OMA.P_mo_484290

theorem OMA.solution : type_of% @OMA.S_mo_484290.main :=
  ⟨fun _ C t hC ht => OMA.P_mo_484290.part1_reduction C t hC ht,
   fun _ C t S hC ht hS hodd => OMA.P_mo_484290.part2_decorrelation C t S hC ht hS hodd,
   fun _ C lam hC hlam => OMA.P_mo_484290.part3_scaling C lam hC hlam,
   OMA.P_mo_484290.part4_counterexample⟩
