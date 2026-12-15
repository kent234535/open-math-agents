import OMAStatements.S_mo_382757

open OMA.S_mo_382757

namespace OMA.P_mo_382757

private lemma hermitianForm_conj_symm {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ}
    (hPherm : P.conjTranspose = P) (u v : Fin g → ℂ) :
    hermitianForm P u v = star (hermitianForm P v u) := by
  unfold hermitianForm
  rw [star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hPij : star (P i j) = P j i := by
    have h := congrFun (congrFun hPherm j) i
    simpa [Matrix.conjTranspose_apply] using h
  rw [star_mul, star_mul, star_star, hPij]
  ring

private lemma hermitianForm_self_im {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ}
    (hPherm : P.conjTranspose = P) (v : Fin g → ℂ) :
    (hermitianForm P v v).im = 0 := by
  have h := hermitianForm_conj_symm hPherm v v
  have him : (hermitianForm P v v).im = -(hermitianForm P v v).im := by
    simpa [Complex.star_def] using congrArg Complex.im h
  linarith

private lemma hermitianForm_self_re_nonneg {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ}
    (hP : IsPosDefHermitian P) (v : Fin g → ℂ) :
    0 ≤ (hermitianForm P v v).re := by
  by_cases hv : v = 0
  · subst hv
    simp [hermitianForm]
  · exact le_of_lt (hP.2 v hv)

private lemma hermitianForm_sub_left {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ)
    (u₁ u₂ v : Fin g → ℂ) :
    hermitianForm P (u₁ - u₂) v = hermitianForm P u₁ v - hermitianForm P u₂ v := by
  unfold hermitianForm
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma hermitianForm_smul_left {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ)
    (c : ℂ) (u v : Fin g → ℂ) :
    hermitianForm P (c • u) v = c * hermitianForm P u v := by
  unfold hermitianForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma hermitianForm_sum_left {g : ℕ} {ι : Type*} (s : Finset ι)
    (P : Matrix (Fin g) (Fin g) ℂ) (f : ι → Fin g → ℂ) (v : Fin g → ℂ) :
    hermitianForm P (∑ k ∈ s, f k) v = ∑ k ∈ s, hermitianForm P (f k) v := by
  unfold hermitianForm
  have h1 : ∀ i j, star (v i) * P i j * (∑ k ∈ s, f k) j =
      ∑ k ∈ s, star (v i) * P i j * f k j := by
    intro i j
    rw [Finset.sum_apply, Finset.mul_sum]
  simp_rw [h1]
  calc
    ∑ i, ∑ j, ∑ k ∈ s, star (v i) * P i j * f k j
        = ∑ i, ∑ k ∈ s, ∑ j, star (v i) * P i j * f k j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ i, ∑ j, star (v i) * P i j * f k j := Finset.sum_comm

private lemma pinv_conjTranspose {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hPherm : P.conjTranspose = P) (hPinvL : Pinv * P = 1) :
    Pinv.conjTranspose = Pinv := by
  have h1 : P.conjTranspose * Pinv.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hPinvL, Matrix.conjTranspose_one]
  rw [hPherm] at h1
  calc
    Pinv.conjTranspose = (Pinv * P) * Pinv.conjTranspose := by rw [hPinvL, Matrix.one_mul]
    _ = Pinv * (P * Pinv.conjTranspose) := by rw [Matrix.mul_assoc]
    _ = Pinv := by rw [h1, Matrix.mul_one]

private lemma rosati_involution_and_mul {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hPherm : P.conjTranspose = P) (hPinvL : Pinv * P = 1) (hPinvR : P * Pinv = 1)
    (A B : Matrix (Fin g) (Fin g) ℂ) :
    rosati P Pinv (rosati P Pinv A) = A ∧
    rosati P Pinv (A * B) = rosati P Pinv B * rosati P Pinv A := by
  have hPinvH := pinv_conjTranspose hPherm hPinvL
  constructor
  · unfold rosati
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPherm, hPinvH,
      Matrix.conjTranspose_conjTranspose]
    calc
      Pinv * (P * (A * Pinv)) * P = (Pinv * P) * A * (Pinv * P) := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [hPinvL, Matrix.one_mul, Matrix.mul_one]
  · unfold rosati
    rw [Matrix.conjTranspose_mul]
    calc
      Pinv * (B.conjTranspose * A.conjTranspose) * P
          = Pinv * B.conjTranspose * (P * Pinv) * A.conjTranspose * P := by
        rw [hPinvR, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Pinv * B.conjTranspose * P * (Pinv * A.conjTranspose * P) := by
        simp only [Matrix.mul_assoc]

private lemma rosati_adjoint {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hPherm : P.conjTranspose = P) (hPinvL : Pinv * P = 1)
    (A : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    hermitianForm P (A.mulVec u) v = hermitianForm P u ((rosati P Pinv A).mulVec v) := by
  have hPinvH := pinv_conjTranspose hPherm hPinvL
  have hPA : (rosati P Pinv A).conjTranspose * P = P * A := by
    unfold rosati
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPherm, hPinvH,
      Matrix.conjTranspose_conjTranspose]
    calc
      P * (A * Pinv) * P = P * A * (Pinv * P) := by simp only [Matrix.mul_assoc]
      _ = P * A := by rw [hPinvL, Matrix.mul_one]
  have hL : hermitianForm P (A.mulVec u) v = ∑ i, ∑ k, star (v i) * (P * A) i k * u k := by
    unfold hermitianForm
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hR : hermitianForm P u ((rosati P Pinv A).mulVec v) =
      ∑ k, ∑ j, star (v k) * ((rosati P Pinv A).conjTranspose * P) k j * u j := by
    unfold hermitianForm
    have step1 : ∀ i j, star ((rosati P Pinv A).mulVec v i) * P i j * u j =
        ∑ k, star (v k) * (rosati P Pinv A).conjTranspose k i * P i j * u j := by
      intro i j
      rw [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, Matrix.conjTranspose_apply]
    simp_rw [step1]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ i, ∑ k, star (v k) * (rosati P Pinv A).conjTranspose k i * P i j * u j
          = ∑ j, ∑ k, ∑ i, star (v k) * (rosati P Pinv A).conjTranspose k i * P i j * u j := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, star (v k) * (rosati P Pinv A).conjTranspose k i * P i j * u j :=
        Finset.sum_comm
      _ = ∑ k, ∑ j, star (v k) * ((rosati P Pinv A).conjTranspose * P) k j * u j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [hL, hR, hPA]

private lemma rosati_symm_iff_herm {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hPherm : P.conjTranspose = P) (hPinvL : Pinv * P = 1) (hPinvR : P * Pinv = 1)
    (A : Matrix (Fin g) (Fin g) ℂ) :
    IsRosatiSymmetric P Pinv A ↔ (P * A).conjTranspose = P * A := by
  unfold IsRosatiSymmetric rosati
  rw [Matrix.conjTranspose_mul, hPherm]
  constructor
  · intro h
    calc
      A.conjTranspose * P = (P * Pinv) * (A.conjTranspose * P) := by rw [hPinvR, Matrix.one_mul]
      _ = P * (Pinv * A.conjTranspose * P) := by simp only [Matrix.mul_assoc]
      _ = P * A := by rw [h]
  · intro h
    calc
      Pinv * A.conjTranspose * P = Pinv * (A.conjTranspose * P) := by rw [Matrix.mul_assoc]
      _ = Pinv * (P * A) := by rw [h]
      _ = (Pinv * P) * A := by rw [Matrix.mul_assoc]
      _ = A := by rw [hPinvL, Matrix.one_mul]

private lemma intersectionPoly_eq_neg_charpoly {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) :
    intersectionPoly A = (-A).charpoly := by
  unfold intersectionPoly Matrix.charpoly Matrix.charmatrix
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, hij]

private lemma intersectionForm_eq_trace {g : ℕ} (hg : 0 < g) (A : Matrix (Fin g) (Fin g) ℂ) :
    intersectionForm A = A.trace := by
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  unfold intersectionForm
  rw [intersectionPoly_eq_neg_charpoly]
  have h := Matrix.trace_eq_neg_charpoly_coeff (-A)
  rw [Fintype.card_fin, Matrix.trace_neg] at h
  have h2 := congrArg Neg.neg h
  simpa using h2.symm

private lemma rosati_trace {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hPinvR : P * Pinv = 1) (A : Matrix (Fin g) (Fin g) ℂ) :
    (rosati P Pinv A).trace = star A.trace := by
  unfold rosati
  rw [Matrix.trace_mul_comm (Pinv * A.conjTranspose) P, ← Matrix.mul_assoc, hPinvR,
    Matrix.one_mul, Matrix.trace_conjTranspose]

private lemma rosati_symm_trace_im {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hPinvR : P * Pinv = 1) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : IsRosatiSymmetric P Pinv A) :
    A.trace.im = 0 := by
  have h1 : A.trace = star A.trace := by
    rw [← rosati_trace hPinvR A, hA]
  have him : A.trace.im = -A.trace.im := by
    simpa [Complex.star_def] using congrArg Complex.im h1
  linarith

private def stdRealEquiv (g : ℕ) : (Fin g → ℂ) ≃ₗ[ℝ] (Fin g ⊕ Fin g → ℝ) where
  toFun v := Sum.elim (fun k => (v k).re) (fun k => (v k).im)
  map_add' u v := by
    ext x
    cases x <;> simp
  map_smul' r v := by
    ext x
    cases x <;> simp
  invFun w k := ⟨w (Sum.inl k), w (Sum.inr k)⟩
  left_inv v := by
    ext k
    simp
  right_inv w := by
    ext x
    cases x <;> simp

private noncomputable def stdRealBasis (g : ℕ) : Module.Basis (Fin g ⊕ Fin g) ℝ (Fin g → ℂ) :=
  Module.Basis.ofRepr
    ((stdRealEquiv g).trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin g ⊕ Fin g)).symm)

private lemma mulVec_real_linear {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ f : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ), ∀ x, f x = A.mulVec x := by
  refine ⟨{
    toFun := fun x => A.mulVec x
    map_add' := fun x y => Matrix.mulVec_add A x y
    map_smul' := fun r x => by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
        RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  }, fun _ => rfl⟩

private lemma rational_rep_trace {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ)
    (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ))
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hM : ∀ j, A.mulVec (b j) = ∑ i, (M i j : ℂ) • b i) :
    (M.trace : ℝ) = 2 * A.trace.re := by
  obtain ⟨f, hf⟩ := mulVec_real_linear A
  set std := stdRealBasis g
  have hMb : LinearMap.toMatrix b b f = M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hf, hM j]
    have hsmul : (∑ k, (M k j : ℂ) • b k) = ∑ k, (M k j : ℝ) • b k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ext r
      simp [Complex.real_smul]
    rw [hsmul, map_sum]
    simp [Finsupp.finsetSum_apply, b.repr_self, Finsupp.single_apply]
  have hStdTrace : (LinearMap.toMatrix std std f).trace = 2 * A.trace.re := by
    rw [Matrix.trace]
    simp only [Fintype.sum_sum_type, Matrix.diag_apply]
    have hL : ∀ k : Fin g, (LinearMap.toMatrix std std f) (Sum.inl k) (Sum.inl k) = (A k k).re := by
      intro k
      rw [LinearMap.toMatrix_apply, hf]
      have hstd : std (Sum.inl k) = (Pi.single k (1 : ℂ) : Fin g → ℂ) := by
        ext r
        change (⟨(Finsupp.single (Sum.inl k) (1 : ℝ)) (Sum.inl r),
                 (Finsupp.single (Sum.inl k) (1 : ℝ)) (Sum.inr r)⟩ : ℂ) =
          (Pi.single k (1 : ℂ) : Fin g → ℂ) r
        by_cases hkr : r = k
        · subst hkr
          simp [Complex.ext_iff]
        · simp [hkr, Complex.ext_iff]
      rw [hstd]
      change (A.mulVec (Pi.single k (1 : ℂ) : Fin g → ℂ) k).re = (A k k).re
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hR : ∀ k : Fin g, (LinearMap.toMatrix std std f) (Sum.inr k) (Sum.inr k) = (A k k).re := by
      intro k
      rw [LinearMap.toMatrix_apply, hf]
      have hstd : std (Sum.inr k) = (Pi.single k Complex.I : Fin g → ℂ) := by
        ext r
        change (⟨(Finsupp.single (Sum.inr k) (1 : ℝ)) (Sum.inl r),
                 (Finsupp.single (Sum.inr k) (1 : ℝ)) (Sum.inr r)⟩ : ℂ) =
          (Pi.single k Complex.I : Fin g → ℂ) r
        by_cases hkr : r = k
        · subst hkr
          simp [Complex.ext_iff]
        · simp [hkr, Complex.ext_iff]
      rw [hstd]
      change (A.mulVec (Pi.single k Complex.I : Fin g → ℂ) k).im = (A k k).re
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp_rw [hL, hR]
    have hre : A.trace.re = ∑ k : Fin g, (A k k).re := by
      rw [Matrix.trace]
      exact map_sum Complex.reAddGroupHom (fun k : Fin g => A k k) Finset.univ
    rw [hre]
    ring
  have hconj : LinearMap.toMatrix b b f =
      b.toMatrix std * LinearMap.toMatrix std std f * std.toMatrix b := by
    rw [← LinearMap.toMatrix_id_eq_basis_toMatrix, ← LinearMap.toMatrix_id_eq_basis_toMatrix,
      ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    simp
  have hinv : std.toMatrix b * b.toMatrix std = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix_flip]
  have htr : (LinearMap.toMatrix b b f).trace = (LinearMap.toMatrix std std f).trace := by
    rw [hconj, Matrix.trace_mul_comm (b.toMatrix std * LinearMap.toMatrix std std f) (std.toMatrix b),
      ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [hMb] at htr
  have hMtr : (M.map (Int.cast : ℤ → ℝ)).trace = (M.trace : ℝ) := by
    simp [Matrix.trace, Matrix.diag_apply]
  linarith

private noncomputable def gsVec {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ) : ℕ → (Fin g → ℂ)
  | k =>
    if hk : k < g then
      let e : Fin g → ℂ := Pi.single (⟨k, hk⟩ : Fin g) (1 : ℂ)
      e - ∑ j : Fin k,
        (hermitianForm P e (gsVec P j.1) /
          hermitianForm P (gsVec P j.1) (gsVec P j.1)) • gsVec P j.1
    else 0

private lemma gsVec_upper {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ) :
    ∀ k : ℕ, k < g →
      (∀ m : Fin g, k < m.1 → gsVec P k m = 0) ∧
      (∀ hk : k < g, gsVec P k ⟨k, hk⟩ = 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let e : Fin g → ℂ := Pi.single (⟨k, hk⟩ : Fin g) (1 : ℂ)
    have hunf : gsVec P k =
        e - ∑ j : Fin k,
          (hermitianForm P e (gsVec P j.1) /
            hermitianForm P (gsVec P j.1) (gsVec P j.1)) • gsVec P j.1 := by
      rw [gsVec]
      simp only [hk, ↓reduceDIte, e]
    constructor
    · intro m hkm
      rw [hunf, Pi.sub_apply]
      have hne : m ≠ ⟨k, hk⟩ := fun h => ne_of_gt hkm (congrArg Fin.val h)
      have he0 : e m = 0 := by simp [e, hne]
      rw [he0, zero_sub, neg_eq_zero, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hjg : j.1 < g := lt_trans j.2 hk
      have hjm : j.1 < m.1 := lt_trans j.2 hkm
      rw [Pi.smul_apply, (ih j.1 j.2 hjg).1 m hjm, smul_zero]
    · intro hk'
      rw [hunf, Pi.sub_apply]
      have he1 : e ⟨k, hk'⟩ = 1 := by simp [e]
      rw [he1, Finset.sum_apply]
      have hzero : ∑ j : Fin k,
          ((hermitianForm P e (gsVec P j.1) /
            hermitianForm P (gsVec P j.1) (gsVec P j.1)) • gsVec P j.1) ⟨k, hk'⟩ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjg : j.1 < g := lt_trans j.2 hk
        rw [Pi.smul_apply, (ih j.1 j.2 hjg).1 ⟨k, hk'⟩ j.2, smul_zero]
      rw [hzero, sub_zero]

private lemma gsVec_ne_zero {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ) {k : ℕ} (hk : k < g) :
    gsVec P k ≠ 0 := by
  intro h
  have h1 := (gsVec_upper P k hk).2 hk
  rw [h, Pi.zero_apply] at h1
  exact zero_ne_one h1

private lemma gsVec_norm_ne_zero {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ}
    (hP : IsPosDefHermitian P) {k : ℕ} (hk : k < g) :
    hermitianForm P (gsVec P k) (gsVec P k) ≠ 0 := by
  intro h
  have hpos := hP.2 (gsVec P k) (gsVec_ne_zero P hk)
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma gsVec_orthog_lt {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ}
    (hP : IsPosDefHermitian P) :
    ∀ k : ℕ, k < g → ∀ j : ℕ, j < k →
      hermitianForm P (gsVec P k) (gsVec P j) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hjk
    let e : Fin g → ℂ := Pi.single (⟨k, hk⟩ : Fin g) (1 : ℂ)
    have hunf : gsVec P k =
        e - ∑ l : Fin k,
          (hermitianForm P e (gsVec P l.1) /
            hermitianForm P (gsVec P l.1) (gsVec P l.1)) • gsVec P l.1 := by
      rw [gsVec]
      simp only [hk, ↓reduceDIte, e]
    rw [hunf, hermitianForm_sub_left, hermitianForm_sum_left]
    have hsum : ∑ l : Fin k,
        hermitianForm P
          ((hermitianForm P e (gsVec P l.1) /
            hermitianForm P (gsVec P l.1) (gsVec P l.1)) • gsVec P l.1)
          (gsVec P j) =
        hermitianForm P e (gsVec P j) := by
      rw [Finset.sum_eq_single (⟨j, hjk⟩ : Fin k)]
      · rw [hermitianForm_smul_left]
        exact div_mul_cancel₀ _ (gsVec_norm_ne_zero hP (lt_trans hjk hk))
      · intro l _ hlj
        rw [hermitianForm_smul_left]
        have hne : l.1 ≠ j := fun h => hlj (Fin.ext h)
        have horth : hermitianForm P (gsVec P l.1) (gsVec P j) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hermitianForm_conj_symm hP.1, ih j hjk (lt_trans hjk hk) l.1 hlt, star_zero]
          · exact ih l.1 l.2 (lt_trans l.2 hk) j hgt
        rw [horth, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨j, hjk⟩ : Fin k)) hmem
    rw [hsum, sub_self]

private lemma gsVec_orthog {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ}
    (hP : IsPosDefHermitian P) {i j : Fin g} (hij : i ≠ j) :
    hermitianForm P (gsVec P i.1) (gsVec P j.1) = 0 := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hermitianForm_conj_symm hP.1, gsVec_orthog_lt hP j.1 j.2 i.1 hlt, star_zero]
  · exact gsVec_orthog_lt hP i.1 i.2 j.1 hgt

private lemma mul_eq_one_comm_complex {g : ℕ} (B W : Matrix (Fin g) (Fin g) ℂ)
    (h : B * W = 1) : W * B = 1 := by
  have hdet : B.det * W.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hWdet : W.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  set Winv : Matrix (Fin g) (Fin g) ℂ := W.det⁻¹ • W.adjugate
  have hR : W * Winv = 1 := by
    change W * (W.det⁻¹ • W.adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hWdet, one_smul]
  have hB : B = Winv := by
    calc
      B = B * (W * Winv) := by rw [hR, Matrix.mul_one]
      _ = (B * W) * Winv := by rw [Matrix.mul_assoc]
      _ = Winv := by rw [h, Matrix.one_mul]
  rw [hB, hR]

private lemma rosati_positivity {g : ℕ} {P Pinv : Matrix (Fin g) (Fin g) ℂ}
    (hP : IsPosDefHermitian P) (hPinvR : P * Pinv = 1)
    (A : Matrix (Fin g) (Fin g) ℂ) (hA : A ≠ 0) :
    0 < (rosati P Pinv A * A).trace.re := by
  set W : Matrix (Fin g) (Fin g) ℂ := fun r c => gsVec P c.1 r
  set d : Fin g → ℂ := fun c => hermitianForm P (gsVec P c.1) (gsVec P c.1)
  set Dinv : Matrix (Fin g) (Fin g) ℂ := Matrix.diagonal (fun c => (d c)⁻¹)
  have hWPW : W.conjTranspose * P * W = Matrix.diagonal d := by
    ext i j
    have hentry : (W.conjTranspose * P * W) i j =
        hermitianForm P (gsVec P j.1) (gsVec P i.1) := by
      unfold hermitianForm
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hentry, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [d]
    · simp only [hij, ↓reduceIte]
      exact gsVec_orthog hP (Ne.symm hij)
  have hBW : (Dinv * W.conjTranspose * P) * W = 1 := by
    calc
      (Dinv * W.conjTranspose * P) * W = Dinv * (W.conjTranspose * P * W) := by
        simp only [Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal d := by rw [hWPW]
      _ = Matrix.diagonal (fun c => (d c)⁻¹ * d c) := by
        rw [Matrix.diagonal_mul_diagonal]
      _ = Matrix.diagonal (fun _ => (1 : ℂ)) := by
        congr 1
        ext c
        exact inv_mul_cancel₀ (gsVec_norm_ne_zero hP c.2)
      _ = 1 := Matrix.diagonal_one
  have hWB : W * (Dinv * W.conjTranspose * P) = 1 :=
    mul_eq_one_comm_complex (Dinv * W.conjTranspose * P) W hBW
  have hPinvEq : Pinv = W * Dinv * W.conjTranspose := by
    calc
      Pinv = (W * (Dinv * W.conjTranspose * P)) * Pinv := by rw [hWB, Matrix.one_mul]
      _ = W * Dinv * W.conjTranspose * (P * Pinv) := by simp only [Matrix.mul_assoc]
      _ = W * Dinv * W.conjTranspose := by rw [hPinvR, Matrix.mul_one]
  have hAWcol : ∀ (t c : Fin g), (A * W) t c = A.mulVec (gsVec P c.1) t := fun t c => by
    rw [Matrix.mul_apply]
    rfl
  have htraceEq : (rosati P Pinv A * A).trace =
      ∑ c : Fin g, (d c)⁻¹ * hermitianForm P (A.mulVec (gsVec P c.1)) (A.mulVec (gsVec P c.1)) := by
    unfold rosati
    rw [hPinvEq]
    calc
      (W * Dinv * W.conjTranspose * A.conjTranspose * P * A).trace
          = (W * (Dinv * W.conjTranspose * A.conjTranspose * P * A)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((Dinv * W.conjTranspose * A.conjTranspose * P * A) * W).trace :=
        Matrix.trace_mul_comm W _
      _ = (Dinv * ((A * W).conjTranspose * P * (A * W))).trace := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = ∑ c : Fin g, (d c)⁻¹ * ((A * W).conjTranspose * P * (A * W)) c c := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [Dinv, Matrix.diag_apply, Matrix.diagonal_mul]
      _ = ∑ c : Fin g, (d c)⁻¹ *
            hermitianForm P (A.mulVec (gsVec P c.1)) (A.mulVec (gsVec P c.1)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        set C := A * W
        have hC : ((C.conjTranspose * P) * C) c c =
            ∑ r, ∑ s, star (C r c) * P r s * C s c := by
          rw [Matrix.mul_apply]
          simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hC]
        unfold hermitianForm
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hAWcol r c, hAWcol s c]
  rw [htraceEq]
  have hreSum : (∑ c : Fin g,
      (d c)⁻¹ * hermitianForm P (A.mulVec (gsVec P c.1)) (A.mulVec (gsVec P c.1))).re =
      ∑ c : Fin g,
        ((d c)⁻¹ * hermitianForm P (A.mulVec (gsVec P c.1)) (A.mulVec (gsVec P c.1))).re :=
    map_sum Complex.reAddGroupHom _ Finset.univ
  rw [hreSum]
  have hterm : ∀ c : Fin g,
      ((d c)⁻¹ * hermitianForm P (A.mulVec (gsVec P c.1)) (A.mulVec (gsVec P c.1))).re =
      (d c).re⁻¹ * (hermitianForm P (A.mulVec (gsVec P c.1)) (A.mulVec (gsVec P c.1))).re := by
    intro c
    have hdim : (d c).im = 0 := hermitianForm_self_im hP.1 (gsVec P c.1)
    have hinv : (d c)⁻¹ = (((d c).re⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      congr 1
      exact Complex.ext rfl hdim
    rw [hinv, Complex.re_ofReal_mul]
  simp_rw [hterm]
  have hAWne : A * W ≠ 0 := by
    intro h0
    have hA0 : A = 0 := by
      calc
        A = A * (W * (Dinv * W.conjTranspose * P)) := by rw [hWB, Matrix.mul_one]
        _ = (A * W) * (Dinv * W.conjTranspose * P) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact hA hA0
  have hex : ∃ c : Fin g, A.mulVec (gsVec P c.1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAWne
    ext r c
    rw [hAWcol r c, hall c, Pi.zero_apply, Matrix.zero_apply]
  obtain ⟨c₀, hc₀⟩ := hex
  refine Finset.sum_pos' ?_ ⟨c₀, Finset.mem_univ c₀, ?_⟩
  · intro c _
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hP.2 (gsVec P c.1) (gsVec_ne_zero P c.2))))
      (hermitianForm_self_re_nonneg hP _)
  · exact mul_pos (inv_pos.mpr (hP.2 (gsVec P c₀.1) (gsVec_ne_zero P c₀.2)))
      (hP.2 _ hc₀)

theorem solution : type_of% @OMA.S_mo_382757.main := by
  intro g hg P Pinv hP hPinvL hPinvR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    exact rosati_involution_and_mul hP.1 hPinvL hPinvR A B
  · intro A u v
    exact rosati_adjoint hP.1 hPinvL A u v
  · intro A
    exact rosati_symm_iff_herm hP.1 hPinvL hPinvR A
  · intro H hH
    have hPinvH : P * (Pinv * H) = H := by
      rw [← Matrix.mul_assoc, hPinvR, Matrix.one_mul]
    refine ⟨?_, hPinvH⟩
    rw [rosati_symm_iff_herm hP.1 hPinvL hPinvR, hPinvH]
    exact hH
  · intro A
    exact intersectionForm_eq_trace hg A
  · intro m
    rw [intersectionForm_eq_trace hg, Matrix.trace]
    simp [Matrix.diag_apply, mul_comm]
  · intro A b M hM
    have htr := rational_rep_trace A b M hM
    refine ⟨htr, fun hsym => ?_⟩
    have him := rosati_symm_trace_im hPinvR hsym
    rw [intersectionForm_eq_trace hg]
    refine ⟨him, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.intCast_re]
      linarith
    · simp [him]
  · intro A hA
    have hsym : IsRosatiSymmetric P Pinv (rosati P Pinv A * A) := by
      unfold IsRosatiSymmetric
      have h1 := rosati_involution_and_mul hP.1 hPinvL hPinvR (rosati P Pinv A) A
      have h2 := rosati_involution_and_mul hP.1 hPinvL hPinvR A A
      rw [h1.2, h2.1]
    refine ⟨hsym, ?_, ?_⟩
    · rw [intersectionForm_eq_trace hg]
      exact rosati_symm_trace_im hPinvR hsym
    · rw [intersectionForm_eq_trace hg]
      exact rosati_positivity hP hPinvR A hA
  · intro K _ _ e α A S Sinv hS hA
    rw [intersectionForm_eq_trace hg, hA]
    rw [Matrix.trace_mul_comm (S * (Algebra.leftMulMatrix e α).map (Rat.cast : ℚ → ℂ)) Sinv,
      ← Matrix.mul_assoc, hS, Matrix.one_mul]
    rw [Algebra.trace_eq_matrix_trace e α]
    simp [Matrix.trace, Matrix.diag_apply]

end OMA.P_mo_382757

theorem OMA.solution : type_of% @OMA.S_mo_382757.main := OMA.P_mo_382757.solution
