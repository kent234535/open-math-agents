import OMAStatements.S_mo_211961

namespace OMA.S_mo_211961.Proof

open Matrix

private lemma det_realify_unitary (n : ℕ) (M : U n) :
    (realify n M.1).det = 1 := by
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks 1 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))
  let Pinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((-Complex.I / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((Complex.I / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
  have hPinvP : Pinv * P = 1 := by
    simp only [Pinv, P, fromBlocks_multiply, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← add_smul]
    have h1 : (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = 1 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * hI
    have h2 : (1 / 2 : ℂ) + -Complex.I * (-Complex.I / 2) = 0 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (1 / 2 : ℂ) * hI
    have h3 : (1 / 2 : ℂ) + Complex.I * (Complex.I / 2) = 0 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (1 / 2 : ℂ) * hI
    have h4 : (1 / 2 : ℂ) + -Complex.I * (Complex.I / 2) = 1 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * hI
    rw [h1, h2, h3, h4, one_smul, zero_smul]
    exact fromBlocks_one
  have hconj : Pinv * (realify n M.1).map Complex.ofReal * P =
      fromBlocks (M.1.map star) 0 0 M.1 := by
    let A : Matrix (Fin n) (Fin n) ℂ := M.1.map (fun z => (z.re : ℂ))
    let B : Matrix (Fin n) (Fin n) ℂ := M.1.map (fun z => (z.im : ℂ))
    have hmap : (realify n M.1).map Complex.ofReal = fromBlocks A (-B) B A := by
      ext (i | i) (j | j) <;> simp [realify, A, B]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [hmap]
    simp only [Pinv, P, fromBlocks_multiply, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_neg, smul_smul]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, A, B]
      have hstar : star (M.1 i j) = (M.1 i j).re - (M.1 i j).im * Complex.I := by
        apply Complex.ext <;> simp
      rw [hstar]
      linear_combination (-(1 / 2 : ℂ) * ((M.1 i j).re : ℂ)) * hI
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.map_apply, smul_eq_mul, A, B]
      linear_combination ((1 / 2 : ℂ) * ((M.1 i j).re : ℂ)) * hI
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.map_apply, smul_eq_mul, A, B]
      linear_combination ((1 / 2 : ℂ) * ((M.1 i j).re : ℂ)) * hI
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, A, B]
      have hreim : M.1 i j = (M.1 i j).re + (M.1 i j).im * Complex.I :=
        (Complex.re_add_im (M.1 i j)).symm
      conv_rhs => rw [hreim]
      linear_combination (-(1 / 2 : ℂ) * ((M.1 i j).re : ℂ)) * hI
  have hdetC : ((realify n M.1).map Complex.ofReal).det = 1 := by
    have h1 := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at h1
    have hdetP : Pinv.det * P.det = 1 := by
      rw [← Matrix.det_mul, hPinvP, Matrix.det_one]
    have h2 : ((realify n M.1).map Complex.ofReal).det = (M.1.map star).det * M.1.det := by
      calc ((realify n M.1).map Complex.ofReal).det
          = (Pinv.det * P.det) * ((realify n M.1).map Complex.ofReal).det := by
            rw [hdetP, one_mul]
        _ = Pinv.det * ((realify n M.1).map Complex.ofReal).det * P.det := by ring
        _ = (M.1.map star).det * M.1.det := h1
    have hct : (M.1.map star).det = M.1.conjTranspose.det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [h2, hct, ← Matrix.det_mul]
    have hU : M.1.conjTranspose * M.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp M.2)
    rw [hU, Matrix.det_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← hdetC]
  exact Complex.ofRealHom.map_det (realify n M.1)

private lemma det_stabMatrix (n : ℕ)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (stabMatrix n A).det = A.det := by
  let e : (Fin n ⊕ Fin n) ⊕ Bool ≃ Fin (n + 1) ⊕ Fin (n + 1) :=
    { toFun := fun x =>
        match x with
        | Sum.inl (Sum.inl i) => Sum.inl i.castSucc
        | Sum.inl (Sum.inr i) => Sum.inr i.castSucc
        | Sum.inr false => Sum.inl (Fin.last n)
        | Sum.inr true => Sum.inr (Fin.last n)
      invFun := fun y =>
        match y with
        | Sum.inl i => Fin.lastCases (Sum.inr false) (fun i' => Sum.inl (Sum.inl i')) i
        | Sum.inr i => Fin.lastCases (Sum.inr true) (fun i' => Sum.inl (Sum.inr i')) i
      left_inv := by
        rintro ((i | i) | (⟨⟩ | ⟨⟩)) <;> simp [Fin.lastCases_castSucc, Fin.lastCases_last]
      right_inv := by
        rintro (i | i) <;> refine Fin.lastCases ?_ ?_ i <;>
          simp [Fin.lastCases_castSucc, Fin.lastCases_last] }
  have hsub : (stabMatrix n A).submatrix e e = fromBlocks A 0 0 1 := by
    ext ((i | i) | (⟨⟩ | ⟨⟩)) ((j | j) | (⟨⟩ | ⟨⟩)) <;>
      simp [e, stabMatrix, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [← Matrix.det_submatrix_equiv_self e (stabMatrix n A), hsub,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private lemma det_orthogonal_eq_one_or_neg_one {n : ℕ} (A : O n) :
    A.1.det = 1 ∨ A.1.det = -1 := by
  have h : A.1.det * A.1.det = 1 := by
    calc A.1.det * A.1.det = A.1.det * A.1ᵀ.det := by rw [Matrix.det_transpose]
      _ = (A.1 * A.1ᵀ).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det := by
        have hA : A.1 * A.1ᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp A.2
        rw [hA]
      _ = 1 := Matrix.det_one
  exact mul_self_eq_one_iff.mp h

private noncomputable def reflO (n : ℕ) (hn : 1 ≤ n) : O n :=
  ⟨Matrix.diagonal (fun i : Fin n ⊕ Fin n => if i = Sum.inl ⟨0, hn⟩ then (-1 : ℝ) else 1), by
    rw [Matrix.mem_orthogonalGroup_iff]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = Sum.inl ⟨0, hn⟩ <;> simp [h0]
    · simp [hij]⟩

private lemma det_reflO (n : ℕ) (hn : 1 ≤ n) : (reflO n hn).1.det = -1 := by
  simp [reflO, Matrix.det_diagonal]

private lemma connectedComponents_ne_of_continuous_pm_one
    {Y : Type*} [TopologicalSpace Y] (f : Y → ℝ) (hf : Continuous f)
    (hpm : ∀ y, f y = 1 ∨ f y = -1) {a b : Y} (ha : f a = 1) (hb : f b = -1) :
    ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
  intro heq
  have hmem : b ∈ connectedComponent a := by
    have hcc : connectedComponent a = connectedComponent b := Quotient.exact heq
    rw [hcc]
    exact mem_connectedComponent
  have hconn : IsPreconnected (f '' connectedComponent a) :=
    isPreconnected_connectedComponent.image f hf.continuousOn
  have h1 : (1 : ℝ) ∈ f '' connectedComponent a := ⟨a, mem_connectedComponent, ha⟩
  have hm1 : (-1 : ℝ) ∈ f '' connectedComponent a := ⟨b, hmem, hb⟩
  have h0 : (0 : ℝ) ∈ f '' connectedComponent a :=
    hconn.Icc_subset hm1 h1 ⟨by norm_num, by norm_num⟩
  rcases h0 with ⟨y, _, hy⟩
  rcases hpm y with h | h <;> linarith

private lemma not_homotopic_const_of_continuous_pm_one
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : C(X, Y)) (f : Y → ℝ) (hf : Continuous f)
    (hpm : ∀ y, f y = 1 ∨ f y = -1) {x₁ x₂ : X}
    (h1 : f (q x₁) = 1) (h2 : f (q x₂) = -1) (y₀ : Y) :
    ¬ ContinuousMap.Homotopic q (ContinuousMap.const X y₀) := by
  rintro ⟨H⟩
  have hconst : ∀ x : X, f (q x) = f y₀ := by
    intro x
    let γ : unitInterval → ℝ := fun t => f (H (t, x))
    have hγ : Continuous γ :=
      hf.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have hconn : IsPreconnected (Set.range γ) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image γ hγ.continuousOn
    have h0 : f (q x) ∈ Set.range γ := ⟨0, by simp [γ]⟩
    have h1' : f y₀ ∈ Set.range γ := ⟨1, by simp [γ]⟩
    rcases hpm (q x) with hqx | hqx <;> rcases hpm y₀ with hy | hy
    · rw [hqx, hy]
    · rw [hqx] at h0; rw [hy] at h1'
      have hzero : (0 : ℝ) ∈ Set.range γ :=
        hconn.Icc_subset h1' h0 ⟨by norm_num, by norm_num⟩
      rcases hzero with ⟨t, ht⟩
      rcases hpm (H (t, x)) with h | h <;> linarith
    · rw [hqx] at h0; rw [hy] at h1'
      have hzero : (0 : ℝ) ∈ Set.range γ :=
        hconn.Icc_subset h0 h1' ⟨by norm_num, by norm_num⟩
      rcases hzero with ⟨t, ht⟩
      rcases hpm (H (t, x)) with h | h <;> linarith
    · rw [hqx, hy]
  have e1 := hconst x₁
  have e2 := hconst x₂
  linarith

private noncomputable def detOU (n : ℕ) : OU n → ℝ :=
  Quot.lift (fun A : O n => A.1.det) (by
    intro A B h
    rcases h with ⟨M, hM⟩
    rw [← hM, Matrix.det_mul, det_realify_unitary n M, mul_one])

private lemma continuous_detOU (n : ℕ) : Continuous (detOU n) :=
  continuous_coinduced_dom.mpr continuous_subtype_val.matrix_det

private lemma detOU_pm_one (n : ℕ) (y : OU n) : detOU n y = 1 ∨ detOU n y = -1 :=
  Quot.induction_on y fun A => det_orthogonal_eq_one_or_neg_one A

private noncomputable def detBottOU : BottOU → ℝ :=
  Quot.lift (fun x : (Σ n : ℕ, O n) => x.2.1.det) (by
    intro x y h
    cases h with
    | step A B hAB =>
        dsimp only
        rw [← hAB, det_stabMatrix]
    | rightU A B M hM =>
        dsimp only
        rw [← hM, Matrix.det_mul, det_realify_unitary _ M, mul_one])

private lemma continuous_detBottOU : Continuous detBottOU :=
  continuous_coinduced_dom.mpr (continuous_sigma fun _ => continuous_subtype_val.matrix_det)

private lemma detBottOU_pm_one (y : BottOU) : detBottOU y = 1 ∨ detBottOU y = -1 :=
  Quot.induction_on y fun x => det_orthogonal_eq_one_or_neg_one x.2

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    (∃ A B : O n,
      ConnectedComponents.mk (quotMap n A) ≠ ConnectedComponents.mk (quotMap n B)) ∧
    (∀ y : OU n, ¬ ContinuousMap.Homotopic (quotMap n) (ContinuousMap.const (O n) y)) := by
  have h1 : detOU n (quotMap n 1) = 1 := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det = 1
    exact Matrix.det_one
  have h2 : detOU n (quotMap n (reflO n hn)) = -1 := by
    change (reflO n hn).1.det = -1
    exact det_reflO n hn
  refine ⟨⟨1, reflO n hn, connectedComponents_ne_of_continuous_pm_one (detOU n)
    (continuous_detOU n) (detOU_pm_one n) h1 h2⟩, fun y => ?_⟩
  exact not_homotopic_const_of_continuous_pm_one (quotMap n) (detOU n)
    (continuous_detOU n) (detOU_pm_one n) h1 h2 y

private lemma part2 :
    (∃ x y : BottO,
      ConnectedComponents.mk (bottQuotMap x) ≠ ConnectedComponents.mk (bottQuotMap y)) ∧
    (∀ y : BottOU, ¬ ContinuousMap.Homotopic bottQuotMap (ContinuousMap.const BottO y)) := by
  let x₁ : BottO := Quot.mk stabRel ⟨1, (1 : O 1)⟩
  let x₂ : BottO := Quot.mk stabRel ⟨1, reflO 1 le_rfl⟩
  have h1 : detBottOU (bottQuotMap x₁) = 1 := by
    change (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).det = 1
    exact Matrix.det_one
  have h2 : detBottOU (bottQuotMap x₂) = -1 := by
    change (reflO 1 le_rfl).1.det = -1
    exact det_reflO 1 le_rfl
  refine ⟨⟨x₁, x₂, connectedComponents_ne_of_continuous_pm_one detBottOU
    continuous_detBottOU detBottOU_pm_one h1 h2⟩, fun y => ?_⟩
  exact not_homotopic_const_of_continuous_pm_one bottQuotMap detBottOU
    continuous_detBottOU detBottOU_pm_one h1 h2 y

private lemma quat_mul_star_eq_one_iff (q : Quaternion ℝ) :
    q * star q = 1 ↔ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  constructor
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one] at hre
    linarith
  · intro h
    ext
    · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one]
      linarith
    · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imI_one]
      ring
    · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imJ_one]
      ring
    · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imK_one]
      ring

private lemma star_mul_self_of_sp1 (q : Sp1) : star q.1 * q.1 = 1 := by
  have h := (quat_mul_star_eq_one_iff q.1).mp q.2
  ext
  · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one]
    linarith
  · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imI_one]
    ring
  · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imJ_one]
    ring
  · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imK_one]
    ring

private lemma hopfVal_components (q : Quaternion ℝ) :
    (hopfVal q).re = 0 ∧
    (hopfVal q).imI = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 ∧
    (hopfVal q).imJ = 2 * (q.imI * q.imJ + q.re * q.imK) ∧
    (hopfVal q).imK = 2 * (q.imI * q.imK - q.re * q.imJ) := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  have hqi : hopfVal q = q * qi * star q := rfl
  rw [hqi]
  have hre : (q * qi).re = -q.imI := by rw [Quaternion.re_mul]; dsimp only [qi]; ring
  have himI : (q * qi).imI = q.re := by rw [Quaternion.imI_mul]; dsimp only [qi]; ring
  have himJ : (q * qi).imJ = q.imK := by rw [Quaternion.imJ_mul]; dsimp only [qi]; ring
  have himK : (q * qi).imK = -q.imJ := by rw [Quaternion.imK_mul]; dsimp only [qi]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, hre, himI, himJ, himK]
    ring
  · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, hre, himI, himJ, himK]
    ring
  · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, hre, himI, himJ, himK]
    ring
  · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, hre, himI, himJ, himK]
    ring

private lemma hopfVal_mem_pureUnitQuat (q : Sp1) :
    (hopfVal q.1).re = 0 ∧ hopfVal q.1 * star (hopfVal q.1) = 1 := by
  have hc := hopfVal_components q.1
  have hq := (quat_mul_star_eq_one_iff q.1).mp q.2
  refine ⟨hc.1, (quat_mul_star_eq_one_iff (hopfVal q.1)).mpr ?_⟩
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  nlinarith [sq_nonneg (q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 - 1)]

private noncomputable def hopfMap (q : Sp1) : PureUnitQuat :=
  ⟨hopfVal q.1, hopfVal_mem_pureUnitQuat q⟩

private lemma hopfVal_mul_u1 (q : Quaternion ℝ) (u : U1) :
    hopfVal (q * u.1) = hopfVal q := by
  have hu := (quat_mul_star_eq_one_iff u.1).mp u.2.1
  have huJ : u.1.imJ = 0 := u.2.2.1
  have huK : u.1.imK = 0 := u.2.2.2
  have hc := hopfVal_components u.1
  let iQ : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  have hmid : u.1 * iQ * star u.1 = iQ := by
    change hopfVal u.1 = iQ
    ext
    · exact hc.1
    · rw [hc.2.1, huJ, huK]; nlinarith
    · rw [hc.2.2.1, huJ, huK]; ring
    · rw [hc.2.2.2, huJ, huK]; ring
  change (q * u.1) * iQ * star (q * u.1) = q * iQ * star q
  rw [star_mul]
  calc (q * u.1) * iQ * (star u.1 * star q)
      = q * (u.1 * iQ * star u.1) * star q := by simp only [mul_assoc]
    _ = q * iQ * star q := by rw [hmid]

private noncomputable def hopfQuot : Sp1ModU1 → PureUnitQuat :=
  Quot.lift hopfMap (by
    intro p q h
    rcases h with ⟨u, hu⟩
    apply Subtype.ext
    change hopfVal p.1 = hopfVal q.1
    rw [← hu, hopfVal_mul_u1])

private lemma continuous_hopfQuot : Continuous hopfQuot := by
  refine continuous_coinduced_dom.mpr (Continuous.subtype_mk ?_ _)
  have hq : Continuous (fun q : Sp1 => q.1) := continuous_subtype_val
  exact (hq.mul continuous_const).mul (continuous_star.comp hq)

private lemma hopfQuot_injective : Function.Injective hopfQuot := by
  intro x y hxy
  refine Quot.induction_on₂ x y (fun p q h => ?_) hxy
  have hv : hopfVal p.1 = hopfVal q.1 := congrArg Subtype.val h
  let uval : Quaternion ℝ := star p.1 * q.1
  have hu1 : uval * star uval = 1 := by
    simp only [uval, star_mul, star_star]
    calc star p.1 * q.1 * (star q.1 * p.1)
        = star p.1 * (q.1 * star q.1) * p.1 := by simp only [mul_assoc]
      _ = star p.1 * p.1 := by rw [q.2, mul_one]
      _ = 1 := star_mul_self_of_sp1 p
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  have hcomm : uval * qi = qi * uval := by
    have hstep : star p.1 * hopfVal p.1 * p.1 = star p.1 * hopfVal q.1 * p.1 := by
      rw [hv]
    have hlhs : star p.1 * hopfVal p.1 * p.1 = qi := by
      simp only [hopfVal]
      calc star p.1 * (p.1 * qi * star p.1) * p.1
          = (star p.1 * p.1) * qi * (star p.1 * p.1) := by simp only [mul_assoc]
        _ = qi := by rw [star_mul_self_of_sp1 p, one_mul, mul_one]
    have hrhs : star p.1 * hopfVal q.1 * p.1 = uval * qi * star uval := by
      simp only [hopfVal, uval, star_mul, star_star]
      calc star p.1 * (q.1 * qi * star q.1) * p.1
          = star p.1 * (q.1 * qi) * star q.1 * p.1 := by rw [← mul_assoc (star p.1)]
        _ = star p.1 * q.1 * qi * star q.1 * p.1 := by rw [← mul_assoc (star p.1)]
        _ = star p.1 * q.1 * qi * (star q.1 * p.1) := by rw [mul_assoc]
    rw [hlhs, hrhs] at hstep
    calc uval * qi
        = uval * qi * (star uval * uval) := by
          have hs : star uval * uval = 1 := star_mul_self_of_sp1 ⟨uval, hu1⟩
          rw [hs, mul_one]
      _ = (uval * qi * star uval) * uval := by simp only [mul_assoc]
      _ = qi * uval := by rw [← hstep]
  have h1j : (uval * qi).imJ = uval.imK := by
    rw [Quaternion.imJ_mul]; dsimp only [qi]; ring
  have h2j : (qi * uval).imJ = -uval.imK := by
    rw [Quaternion.imJ_mul]; dsimp only [qi]; ring
  have h1k : (uval * qi).imK = -uval.imJ := by
    rw [Quaternion.imK_mul]; dsimp only [qi]; ring
  have h2k : (qi * uval).imK = uval.imJ := by
    rw [Quaternion.imK_mul]; dsimp only [qi]; ring
  have hk : uval.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hcomm
    rw [h1j, h2j] at h
    linarith
  have hj : uval.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imK hcomm
    rw [h1k, h2k] at h
    linarith
  have hpu : p.1 * uval = q.1 := by
    simp only [uval, ← mul_assoc, p.2, one_mul]
  exact Quot.sound ⟨⟨uval, hu1, hj, hk⟩, hpu⟩

private lemma hopfQuot_surjective : Function.Surjective hopfQuot := by
  intro v
  rcases v with ⟨⟨vre, x, y, z⟩, hv0, hv1⟩
  dsimp only at hv0
  subst hv0
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h := (quat_mul_star_eq_one_iff ⟨0, x, y, z⟩).mp hv1
    dsimp only at h
    linarith
  by_cases hx : x = -1
  · have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let q : Sp1 := ⟨qj, by
      rw [quat_mul_star_eq_one_iff]
      norm_num [qj]⟩
    refine ⟨sp1QuotMap q, ?_⟩
    apply Subtype.ext
    change hopfVal q.1 = ⟨0, x, y, z⟩
    have hc := hopfVal_components q.1
    rw [hx, hy, hz]
    ext
    · exact hc.1
    · rw [hc.2.1]; norm_num [q]
    · rw [hc.2.2.1]; norm_num [q]
    · rw [hc.2.2.2]; norm_num [q]
  · have h1x_pos : 0 < 1 + x := by
      have hge : -1 ≤ x := by nlinarith
      rcases lt_or_eq_of_le hge with hlt | heq
      · linarith
      · exact absurd heq.symm hx
    let r : ℝ := Real.sqrt ((1 + x) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (1 + x) / 2 := Real.sq_sqrt (by linarith)
    let qval : Quaternion ℝ := ⟨r, 0, -z / (2 * r), y / (2 * r)⟩
    have hq_unit : qval * star qval = 1 := by
      rw [quat_mul_star_eq_one_iff]
      dsimp only [qval]
      field_simp [hr_ne]
      nlinarith [hr_sq, hxyz]
    refine ⟨sp1QuotMap ⟨qval, hq_unit⟩, ?_⟩
    apply Subtype.ext
    change hopfVal qval = ⟨0, x, y, z⟩
    have hc := hopfVal_components qval
    ext
    · exact hc.1
    · rw [hc.2.1]
      dsimp only [qval]
      field_simp [hr_ne]
      nlinarith [hr_sq, hxyz]
    · rw [hc.2.2.1]
      dsimp only [qval]
      field_simp [hr_ne]
      ring
    · rw [hc.2.2.2]
      dsimp only [qval]
      field_simp [hr_ne]
      ring

private lemma compactSpace_sp1 : CompactSpace Sp1 := by
  have hclosed : IsClosed {q : Quaternion ℝ | q * star q = 1} :=
    isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hsub : {q : Quaternion ℝ | q * star q = 1} ⊆ Metric.closedBall (0 : Quaternion ℝ) 1 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : ‖q‖ * ‖q‖ = 1 := by
      calc ‖q‖ * ‖q‖ = ‖q‖ * ‖star q‖ := by rw [norm_star]
        _ = ‖q * star q‖ := (norm_mul q (star q)).symm
        _ = ‖(1 : Quaternion ℝ)‖ := by rw [hq]
        _ = 1 := norm_one
    have hle : ‖q‖ ≤ 1 := by nlinarith [norm_nonneg q]
    exact hle
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Quaternion ℝ) 1).of_isClosed_subset hclosed hsub)

private lemma compactSpace_sp1ModU1 : CompactSpace Sp1ModU1 := by
  have : CompactSpace Sp1 := compactSpace_sp1
  have himg : IsCompact (sp1QuotMap '' (Set.univ : Set Sp1)) :=
    isCompact_univ.image sp1QuotMap.continuous
  have hsurj : sp1QuotMap '' (Set.univ : Set Sp1) = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact Quot.exists_rep x
  rw [hsurj] at himg
  exact ⟨himg⟩

private lemma part3 :
    ∃ e : Sp1ModU1 ≃ₜ PureUnitQuat, ∀ q : Sp1, (e (sp1QuotMap q)).1 = hopfVal q.1 := by
  have : CompactSpace Sp1ModU1 := compactSpace_sp1ModU1
  have : T2Space PureUnitQuat := instT2SpaceSubtype
  let eqv : Sp1ModU1 ≃ PureUnitQuat :=
    Equiv.ofBijective hopfQuot ⟨hopfQuot_injective, hopfQuot_surjective⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := eqv) continuous_hopfQuot, fun q => ?_⟩
  rfl

end OMA.S_mo_211961.Proof

theorem OMA.solution : type_of% @OMA.S_mo_211961.main :=
  ⟨OMA.S_mo_211961.Proof.part1, OMA.S_mo_211961.Proof.part2, OMA.S_mo_211961.Proof.part3⟩
