import OMAStatements.S_mo_471304

open scoped Matrix

namespace OMA.S_mo_471304.Proof

private lemma trace_mul_conjTranspose_eq_sum_normSq {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) :
    (A * Aᴴ).trace = ∑ i : Fin r, ∑ j : Fin r, ((Complex.normSq (A i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa using Complex.mul_conj (A i j)

private lemma traceless_normSq_identity {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    (r : ℂ) * (A * Aᴴ).trace - A.trace * (Aᴴ).trace =
      (r : ℂ) * ((A - (A.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)) *
        (A - (A.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ).trace := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  set c : ℂ := A.trace / (r : ℂ)
  have htr1 : (1 : Matrix (Fin r) (Fin r) ℂ).trace = (r : ℂ) := by
    simp [Matrix.trace]
  have htrH : (Aᴴ).trace = star A.trace := Matrix.trace_conjTranspose A
  have hexp :
      (A - c • (1 : Matrix (Fin r) (Fin r) ℂ)) *
        (A - c • (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ =
      A * Aᴴ - star c • A - c • Aᴴ + (c * star c) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    rw [sub_sub_eq_add_sub, mul_comm (star c) c, add_sub_right_comm, sub_right_comm (A * Aᴴ)]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr1, htrH]
  simp only [smul_eq_mul]
  have hsc : star c = star A.trace / (r : ℂ) := by
    simp [c]
  rw [hsc]
  simp only [c]
  have h1 : (r : ℂ) * (star A.trace / (r : ℂ) * A.trace) = star A.trace * A.trace := by
    rw [← mul_assoc, mul_div_cancel₀ _ hr0]
  have h2 : (r : ℂ) * (A.trace / (r : ℂ) * star A.trace) = A.trace * star A.trace := by
    rw [← mul_assoc, mul_div_cancel₀ _ hr0]
  have h3 : (r : ℂ) * (A.trace / (r : ℂ) * (star A.trace / (r : ℂ)) * (r : ℂ)) =
      A.trace * star A.trace := by
    rw [mul_assoc (A.trace / (r : ℂ)), div_mul_cancel₀ _ hr0, ← mul_assoc, mul_div_cancel₀ _ hr0]
  rw [mul_add, mul_sub, mul_sub, h1, h2, h3]
  ring

private lemma first_term_zero {r n : ℕ}
    (R : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ) (lam : ℝ)
    (hWE : (∑ α : Fin n, R α α) = (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    (r : ℂ) * ∑ α : Fin n, ∑ β : Fin n, (R α α * R β β).trace -
      ∑ α : Fin n, ∑ β : Fin n, (R α α).trace * (R β β).trace = 0 := by
  have h1 : ∑ α : Fin n, ∑ β : Fin n, (R α α * R β β).trace =
      ((∑ α : Fin n, R α α) * (∑ β : Fin n, R β β)).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
  have h2 : ∑ α : Fin n, ∑ β : Fin n, (R α α).trace * (R β β).trace =
      (∑ α : Fin n, R α α).trace * (∑ β : Fin n, R β β).trace := by
    rw [← Finset.sum_mul_sum, Matrix.trace_sum]
  rw [h1, h2, hWE]
  have htr1 : (1 : Matrix (Fin r) (Fin r) ℂ).trace = (r : ℂ) := by
    simp [Matrix.trace]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, htr1]
  ring

private lemma commutes_iff_scalar_trace {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    A = (A.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ) ↔
      ∀ X : Matrix (Fin r) (Fin r) ℂ, A * X - X * A = 0 := by
  constructor
  · intro hA X
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
  · intro hcomm
    have hmul : ∀ X : Matrix (Fin r) (Fin r) ℂ, A * X = X * A := fun X =>
      sub_eq_zero.mp (hcomm X)
    let E : Fin r → Fin r → Matrix (Fin r) (Fin r) ℂ :=
      fun k l => Matrix.of fun p q => if p = k ∧ q = l then 1 else 0
    have hAE : ∀ k l i j : Fin r, (A * E k l) i j = if j = l then A i k else 0 := by
      intro k l i j
      rw [Matrix.mul_apply]
      by_cases hjl : j = l
      · subst hjl
        simp [E]
      · simp [E, hjl]
    have hEA : ∀ k l i j : Fin r, (E k l * A) i j = if i = k then A l j else 0 := by
      intro k l i j
      rw [Matrix.mul_apply]
      by_cases hik : i = k
      · subst hik
        simp [E]
      · simp [E, hik]
    have hoff : ∀ i j : Fin r, i ≠ j → A i j = 0 := by
      intro i j hij
      have h := congr_fun (congr_fun (hmul (E j j)) i) j
      rw [hAE, hEA] at h
      simpa [hij] using h
    have hdiag : ∀ i j : Fin r, A i i = A j j := by
      intro i j
      have h := congr_fun (congr_fun (hmul (E i j)) i) j
      rw [hAE, hEA] at h
      simpa using h
    let i₀ : Fin r := ⟨0, hr⟩
    have hscalar : A = (A i₀ i₀) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hdiag i i₀]
      · simp [Matrix.one_apply_ne hij, hoff i j hij]
    have htr : A.trace = (A i₀ i₀) * (r : ℂ) := by
      conv_lhs => rw [hscalar]
      simp [Matrix.trace, mul_comm]
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hc : A i₀ i₀ = A.trace / (r : ℂ) := by
      rw [htr, mul_div_cancel_right₀ _ hr0]
    rw [← hc]
    exact hscalar

end OMA.S_mo_471304.Proof

theorem OMA.solution : type_of% @OMA.S_mo_471304.main := by
  intro r n hr R hHerm lam hWE
  set S : ℝ :=
    (r : ℝ) * ∑ α : Fin n, ∑ β : Fin n, ∑ i : Fin r, ∑ j : Fin r,
      Complex.normSq ((R α β - ((R α β).trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)) i j)
  have hS_nonneg : 0 ≤ S := by
    refine mul_nonneg (Nat.cast_nonneg r) ?_
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hlubke_eq : OMA.S_mo_471304.lubkeIntegrand R = -((S : ℝ) : ℂ) := by
    unfold OMA.S_mo_471304.lubkeIntegrand
    rw [OMA.S_mo_471304.Proof.first_term_zero R lam hWE, zero_sub]
    congr 1
    have hsum :
        (r : ℂ) * ∑ α : Fin n, ∑ β : Fin n, (R α β * R β α).trace -
          ∑ α : Fin n, ∑ β : Fin n, (R α β).trace * (R β α).trace =
        ∑ α : Fin n, ∑ β : Fin n,
          ((r : ℂ) * (R α β * (R α β)ᴴ).trace - (R α β).trace * ((R α β)ᴴ).trace) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hHerm α β]
    rw [hsum]
    simp_rw [OMA.S_mo_471304.Proof.traceless_normSq_identity hr,
      OMA.S_mo_471304.Proof.trace_mul_conjTranspose_eq_sum_normSq, ← Finset.mul_sum]
    have hcast : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ),
        ((∑ x ∈ s, g x : ℝ) : ℂ) = ∑ x ∈ s, (g x : ℂ) := by
      intro ι s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [ih]
    simp only [S, Complex.ofReal_mul, Complex.ofReal_natCast, hcast]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlubke_eq]
    constructor
    · simp
    · simpa using neg_nonpos.mpr hS_nonneg
  · rw [hlubke_eq, neg_eq_zero, Complex.ofReal_eq_zero]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hS0 : S = 0 ↔
        ∀ α β : Fin n, ∀ i j : Fin r,
          Complex.normSq
            ((R α β - ((R α β).trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)) i j) = 0 := by
      simp only [S, mul_eq_zero, hr_pos.ne', false_or]
      constructor
      · intro h α β i j
        have hα := (Finset.sum_eq_zero_iff_of_nonneg (fun α' _ =>
          Finset.sum_nonneg fun β' _ => Finset.sum_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _)).mp h α (Finset.mem_univ α)
        have hβ := (Finset.sum_eq_zero_iff_of_nonneg (fun β' _ =>
          Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ =>
            Complex.normSq_nonneg _)).mp hα β (Finset.mem_univ β)
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
          Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _)).mp hβ i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
          Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j)
      · intro h
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => h α β i j
    rw [hS0]
    constructor
    · intro h α β
      apply sub_eq_zero.mp
      ext i j
      exact Complex.normSq_eq_zero.mp (h α β i j)
    · intro h α β i j
      have h0 : R α β - ((R α β).trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ) = 0 :=
        sub_eq_zero.mpr (h α β)
      rw [h0]
      simp
  · constructor
    · intro h α β
      exact (OMA.S_mo_471304.Proof.commutes_iff_scalar_trace hr (R α β)).mp (h α β)
    · intro h α β
      exact (OMA.S_mo_471304.Proof.commutes_iff_scalar_trace hr (R α β)).mpr (h α β)
