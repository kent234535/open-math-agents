import OMAStatements.S_mo_441214

open OMA.S_mo_441214

private lemma sqNorm_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sqNorm_pos_of_ne_zero {k : ℕ} {x : Fin k → ℝ} (h : sqNorm x ≠ 0) : 0 < sqNorm x :=
  lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm h)

private lemma sqNorm_eq_zero_iff {k : ℕ} (x : Fin k → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : x i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro h
    subst h
    simp [sqNorm]

private lemma frobSq_sub_rankOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) =
      frobSq A - 2 * (∑ j : Fin n, A.transpose.mulVec u j * v j) + sqNorm u * sqNorm v := by
  have h1 : frobSq (A - rankOne u v) =
      ∑ i : Fin m, ∑ j : Fin n, (A i j ^ 2 - 2 * (A i j * u i * v j) + u i ^ 2 * v j ^ 2) := by
    unfold frobSq rankOne
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.sub_apply, Matrix.of_apply]
    ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcross : ∑ i : Fin m, ∑ j : Fin n, 2 * (A i j * u i * v j) =
      2 * ∑ j : Fin n, A.transpose.mulVec u j * v j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  have hsq : ∑ i : Fin m, ∑ j : Fin n, u i ^ 2 * v j ^ 2 = sqNorm u * sqNorm v := by
    unfold sqNorm
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [hcross, hsq]
  rfl

private lemma frobSq_sub_rankOne_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) =
      frobSq A - 2 * (∑ i : Fin m, A.mulVec v i * u i) + sqNorm u * sqNorm v := by
  rw [frobSq_sub_rankOne]
  congr 2
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma optV_part {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (hu : sqNorm u ≠ 0) :
    frobSq (A - rankOne u v) =
      frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) ∧
    frobSq (A - rankOne u (optV A u)) =
      frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u ∧
    frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) ∧
    (frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) ↔ v = optV A u) := by
  have hred : frobSq (A - rankOne u (optV A u)) =
      frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u := by
    rw [frobSq_sub_rankOne]
    have h1 : ∑ j : Fin n, A.transpose.mulVec u j * optV A u j =
        sqNorm (A.transpose.mulVec u) / sqNorm u := by
      unfold optV sqNorm
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv]
      ring
    have h2 : sqNorm u * sqNorm (optV A u) = sqNorm (A.transpose.mulVec u) / sqNorm u := by
      change sqNorm u * (∑ j : Fin n, (A.transpose.mulVec u j / sqNorm u) ^ 2) =
        (∑ j : Fin n, A.transpose.mulVec u j ^ 2) / sqNorm u
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv, mul_pow]
      calc sqNorm u * (A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹ ^ 2)
          = (sqNorm u * (sqNorm u)⁻¹) * (A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹) := by ring
        _ = A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹ := by rw [mul_inv_cancel₀ hu, one_mul]
    rw [h1, h2]
    ring
  have hpyth : frobSq (A - rankOne u v) =
      frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) := by
    rw [frobSq_sub_rankOne, hred]
    have hdiff : sqNorm u * sqNorm (v - optV A u) =
        sqNorm u * sqNorm v - 2 * (∑ j : Fin n, A.transpose.mulVec u j * v j) +
          sqNorm (A.transpose.mulVec u) / sqNorm u := by
      change sqNorm u * (∑ j : Fin n, (v j - A.transpose.mulVec u j / sqNorm u) ^ 2) =
        sqNorm u * (∑ j : Fin n, v j ^ 2) - 2 * (∑ j : Fin n, A.transpose.mulVec u j * v j) +
          (∑ j : Fin n, A.transpose.mulVec u j ^ 2) / sqNorm u
      have hterm : ∑ j : Fin n, (v j - A.transpose.mulVec u j / sqNorm u) ^ 2 =
          ∑ j : Fin n, (v j ^ 2 - 2 * (A.transpose.mulVec u j * v j) / sqNorm u +
            A.transpose.mulVec u j ^ 2 / sqNorm u ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
      have ha : sqNorm u * ∑ j : Fin n, 2 * (A.transpose.mulVec u j * v j) / sqNorm u =
          2 * ∑ j : Fin n, A.transpose.mulVec u j * v j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_eq_mul_inv]
        calc sqNorm u * (2 * (A.transpose.mulVec u j * v j) * (sqNorm u)⁻¹)
            = (sqNorm u * (sqNorm u)⁻¹) * (2 * (A.transpose.mulVec u j * v j)) := by ring
          _ = 2 * (A.transpose.mulVec u j * v j) := by rw [mul_inv_cancel₀ hu, one_mul]
      have hb : sqNorm u * ∑ j : Fin n, A.transpose.mulVec u j ^ 2 / sqNorm u ^ 2 =
          (∑ j : Fin n, A.transpose.mulVec u j ^ 2) / sqNorm u := by
        rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_eq_mul_inv, ← inv_pow]
        calc sqNorm u * (A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹ ^ 2)
            = (sqNorm u * (sqNorm u)⁻¹) * (A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹) := by ring
          _ = A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹ := by rw [mul_inv_cancel₀ hu, one_mul]
      rw [ha, hb]
    rw [hdiff]
    ring
  have hle : frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) := by
    rw [hpyth]
    exact le_add_of_nonneg_right (mul_nonneg (sqNorm_nonneg u) (sqNorm_nonneg _))
  have huniq : frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) ↔ v = optV A u := by
    rw [hpyth]
    constructor
    · intro h
      have h0 : sqNorm u * sqNorm (v - optV A u) = 0 :=
        add_left_cancel (h.trans (add_zero _).symm)
      have h1 : sqNorm (v - optV A u) = 0 := (mul_eq_zero.mp h0).resolve_left hu
      exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp h1)
    · intro h
      rw [h, sub_self, (sqNorm_eq_zero_iff 0).mpr rfl, mul_zero, add_zero]
  exact ⟨hpyth, hred, hle, huniq⟩

private lemma optU_kkt_part {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : sqNorm v ≠ 0) :
    (∀ i : Fin m, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i) ∧
    (∀ i : Fin m, 0 ≤ optU A v i) ∧
    (∀ i : Fin m, 0 ≤ optMu A v i) ∧
    (∑ i : Fin m, optMu A v i * optU A v i = 0) ∧
    (∀ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) →
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
          ∑ i : Fin m, optMu A v i * u i ∧
      frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v)) ∧
    (∀ u μ : Fin m → ℝ,
      (∀ i : Fin m, 2 * sqNorm v * u i - μ i = 2 * A.mulVec v i) →
      (∀ i : Fin m, 0 ≤ u i) →
      (∀ i : Fin m, 0 ≤ μ i) →
      (∑ i : Fin m, μ i * u i = 0) →
      u = optU A v ∧ μ = optMu A v) := by
  have hvpos : 0 < sqNorm v := sqNorm_pos_of_ne_zero hv
  have hstat : ∀ i : Fin m, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i := by
    intro i
    unfold optU optMu
    have hmul : 2 * sqNorm v * (max (A.mulVec v i) 0 / sqNorm v) = 2 * max (A.mulVec v i) 0 := by
      rw [div_eq_mul_inv]
      calc 2 * sqNorm v * (max (A.mulVec v i) 0 * (sqNorm v)⁻¹)
          = (sqNorm v * (sqNorm v)⁻¹) * (2 * max (A.mulVec v i) 0) := by ring
        _ = 2 * max (A.mulVec v i) 0 := by rw [mul_inv_cancel₀ hv, one_mul]
    rw [hmul]
    by_cases h : 0 ≤ A.mulVec v i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · have hle : A.mulVec v i ≤ 0 := le_of_not_ge h
      rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
      ring
  have hu_nn : ∀ i : Fin m, 0 ≤ optU A v i := fun i =>
    div_nonneg (le_max_right _ _) (le_of_lt hvpos)
  have hmu_nn : ∀ i : Fin m, 0 ≤ optMu A v i := fun i =>
    mul_nonneg zero_le_two (le_max_right _ _)
  have hcomp_pt : ∀ i : Fin m, optMu A v i * optU A v i = 0 := by
    intro i
    unfold optU optMu
    by_cases h : 0 ≤ A.mulVec v i
    · rw [max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right (le_of_not_ge h)]
      ring
  have hcomp : ∑ i : Fin m, optMu A v i * optU A v i = 0 :=
    Finset.sum_eq_zero fun i _ => hcomp_pt i
  have hopt : ∀ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) →
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
          ∑ i : Fin m, optMu A v i * u i ∧
      frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v) := by
    intro u hu
    have hid : frobSq (A - rankOne u v) =
        frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
          ∑ i : Fin m, optMu A v i * u i := by
      rw [frobSq_sub_rankOne_mulVec, frobSq_sub_rankOne_mulVec]
      have hterm : sqNorm u * sqNorm v - sqNorm (optU A v) * sqNorm v -
          sqNorm v * sqNorm (u - optU A v) =
          2 * ∑ i : Fin m, sqNorm v * optU A v i * (u i - optU A v i) := by
        unfold sqNorm
        simp only [Pi.sub_apply]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hlin : 2 * ∑ i : Fin m, sqNorm v * optU A v i * (u i - optU A v i) =
          2 * (∑ i : Fin m, A.mulVec v i * u i) -
            2 * (∑ i : Fin m, A.mulVec v i * optU A v i) +
            ∑ i : Fin m, optMu A v i * u i := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hs : 2 * A.mulVec v i = 2 * sqNorm v * optU A v i - optMu A v i := (hstat i).symm
        have hc := hcomp_pt i
        calc 2 * (sqNorm v * optU A v i * (u i - optU A v i))
            = (2 * sqNorm v * optU A v i - optMu A v i) * u i -
                (2 * sqNorm v * optU A v i - optMu A v i) * optU A v i +
                optMu A v i * u i - optMu A v i * optU A v i := by ring
          _ = 2 * A.mulVec v i * u i - 2 * A.mulVec v i * optU A v i +
                optMu A v i * u i - 0 := by rw [← hs, hc]
          _ = 2 * (A.mulVec v i * u i) - 2 * (A.mulVec v i * optU A v i) +
                optMu A v i * u i := by ring
      have hcomb := hterm.trans hlin
      calc frobSq A - 2 * (∑ i : Fin m, A.mulVec v i * u i) + sqNorm u * sqNorm v
          = frobSq A - 2 * (∑ i : Fin m, A.mulVec v i * u i) +
              (sqNorm (optU A v) * sqNorm v + sqNorm v * sqNorm (u - optU A v) +
                (sqNorm u * sqNorm v - sqNorm (optU A v) * sqNorm v -
                  sqNorm v * sqNorm (u - optU A v))) := by ring
        _ = frobSq A - 2 * (∑ i : Fin m, A.mulVec v i * u i) +
              (sqNorm (optU A v) * sqNorm v + sqNorm v * sqNorm (u - optU A v) +
                (2 * (∑ i : Fin m, A.mulVec v i * u i) -
                  2 * (∑ i : Fin m, A.mulVec v i * optU A v i) +
                  ∑ i : Fin m, optMu A v i * u i)) := by rw [hcomb]
        _ = frobSq A - 2 * (∑ i : Fin m, A.mulVec v i * optU A v i) +
              sqNorm (optU A v) * sqNorm v + sqNorm v * sqNorm (u - optU A v) +
              ∑ i : Fin m, optMu A v i * u i := by ring
    refine ⟨hid, ?_⟩
    rw [hid, add_assoc]
    have h1 : 0 ≤ sqNorm v * sqNorm (u - optU A v) :=
      mul_nonneg (le_of_lt hvpos) (sqNorm_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin m, optMu A v i * u i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hmu_nn i) (hu i)
    exact le_add_of_nonneg_right (add_nonneg h1 h2)
  have huniq : ∀ u μ : Fin m → ℝ,
      (∀ i : Fin m, 2 * sqNorm v * u i - μ i = 2 * A.mulVec v i) →
      (∀ i : Fin m, 0 ≤ u i) →
      (∀ i : Fin m, 0 ≤ μ i) →
      (∑ i : Fin m, μ i * u i = 0) →
      u = optU A v ∧ μ = optMu A v := by
    intro u μ hst hu hμ hsum
    have hpt : ∀ i : Fin m, μ i * u i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hμ j) (hu j)).mp
        hsum i (Finset.mem_univ i)
    have hu_eq : u = optU A v := by
      funext i
      unfold optU
      have hsi := hst i
      have hpi := hpt i
      have hui := hu i
      have hμi := hμ i
      by_cases h : 0 ≤ A.mulVec v i
      · rw [max_eq_left h]
        rcases mul_eq_zero.mp hpi with hμ0 | hu0
        · rw [hμ0, sub_zero] at hsi
          have h2 : sqNorm v * u i = A.mulVec v i := by
            have : 2 * (sqNorm v * u i) = 2 * A.mulVec v i := by
              rw [← mul_assoc]
              exact hsi
            exact mul_left_cancel₀ two_ne_zero this
          rw [← h2, mul_div_cancel_left₀ _ hv]
        · rw [hu0, mul_zero, zero_sub] at hsi
          have hneg : 2 * A.mulVec v i ≤ 0 := by
            rw [← hsi]
            exact neg_nonpos.mpr hμi
          have hle : A.mulVec v i ≤ 0 := nonpos_of_mul_nonpos_right hneg two_pos
          have hA0 : A.mulVec v i = 0 := le_antisymm hle h
          rw [hu0, hA0, zero_div]
      · have hlt : A.mulVec v i < 0 := lt_of_not_ge h
        rw [max_eq_right (le_of_lt hlt), zero_div]
        rcases mul_eq_zero.mp hpi with hμ0 | hu0
        · rw [hμ0, sub_zero] at hsi
          have hnn : 0 ≤ 2 * sqNorm v * u i :=
            mul_nonneg (mul_nonneg zero_le_two (le_of_lt hvpos)) hui
          have hneg : 2 * A.mulVec v i < 0 := mul_neg_of_pos_of_neg two_pos hlt
          rw [← hsi] at hneg
          exact absurd hnn (not_le_of_gt hneg)
        · exact hu0
    have hμ_eq : μ = optMu A v := by
      funext i
      have h1 := hst i
      have h2 := hstat i
      rw [hu_eq] at h1
      have hsub : 2 * sqNorm v * optU A v i - μ i = 2 * sqNorm v * optU A v i - optMu A v i :=
        h1.trans h2.symm
      exact sub_right_injective hsub
    exact ⟨hu_eq, hμ_eq⟩
  exact ⟨hstat, hu_nn, hmu_nn, hcomp, hopt, huniq⟩

private lemma monotone_and_scale_part :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      (∀ i : Fin m, 0 ≤ u i) → sqNorm v ≠ 0 → sqNorm (optU A v) ≠ 0 →
      frobSq (A - rankOne (optU A v) (optV A (optU A v))) ≤
        frobSq (A - rankOne (optU A v) v) ∧
      frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v)) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ),
      0 < c →
      rankOne (c • u) (c⁻¹ • v) = rankOne u v ∧
      optV A (c • u) = c⁻¹ • optV A u ∧
      optU A (c • v) = c⁻¹ • optU A v ∧
      rankOne (optU A (c • v)) (c • v) = rankOne (optU A v) v) := by
  constructor
  · intro m n A u v hu hv hu'
    refine ⟨(optV_part A (optU A v) v hu').2.2.1,
      ((optU_kkt_part A v hv).2.2.2.2.1 u hu).2⟩
  · intro m n A u v c hc
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hsq_smul : ∀ {k : ℕ} (x : Fin k → ℝ), sqNorm (c • x) = c ^ 2 * sqNorm x := by
      intro k x
      unfold sqNorm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hro : rankOne (c • u) (c⁻¹ • v) = rankOne u v := by
      ext i j
      simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      calc c * u i * (c⁻¹ * v j)
          = (c * c⁻¹) * (u i * v j) := by ring
        _ = u i * v j := by rw [mul_inv_cancel₀ hc0, one_mul]
    have hoptV : optV A (c • u) = c⁻¹ • optV A u := by
      funext j
      simp only [optV, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, hsq_smul]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← inv_pow]
      calc c * A.transpose.mulVec u j * ((c⁻¹) ^ 2 * (sqNorm u)⁻¹)
          = (c * c⁻¹) * (c⁻¹ * (A.transpose.mulVec u j * (sqNorm u)⁻¹)) := by ring
        _ = c⁻¹ * (A.transpose.mulVec u j * (sqNorm u)⁻¹) := by rw [mul_inv_cancel₀ hc0, one_mul]
    have hoptU : optU A (c • v) = c⁻¹ • optU A v := by
      funext i
      simp only [optU, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, hsq_smul]
      have hmax : max (c * A.mulVec v i) 0 = c * max (A.mulVec v i) 0 := by
        by_cases h : 0 ≤ A.mulVec v i
        · rw [max_eq_left h, max_eq_left (mul_nonneg (le_of_lt hc) h)]
        · have hle : A.mulVec v i ≤ 0 := le_of_not_ge h
          rw [max_eq_right hle, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hle),
              mul_zero]
      rw [hmax, div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← inv_pow]
      calc c * max (A.mulVec v i) 0 * ((c⁻¹) ^ 2 * (sqNorm v)⁻¹)
          = (c * c⁻¹) * (c⁻¹ * (max (A.mulVec v i) 0 * (sqNorm v)⁻¹)) := by ring
        _ = c⁻¹ * (max (A.mulVec v i) 0 * (sqNorm v)⁻¹) := by rw [mul_inv_cancel₀ hc0, one_mul]
    have hiter : rankOne (optU A (c • v)) (c • v) = rankOne (optU A v) v := by
      rw [hoptU]
      ext i j
      simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      calc c⁻¹ * optU A v i * (c * v j)
          = (c⁻¹ * c) * (optU A v i * v j) := by ring
        _ = optU A v i * v j := by rw [inv_mul_cancel₀ hc0, one_mul]
    exact ⟨hro, hoptV, hoptU, hiter⟩

private lemma rankOne_recovery {m n : ℕ} (u₀ : Fin m → ℝ) (v₀ v : Fin n → ℝ)
    (hu₀ : ∀ i : Fin m, 0 ≤ u₀ i) (hu₀_ne : sqNorm u₀ ≠ 0)
    (hdot : 0 < ∑ j : Fin n, v₀ j * v j) :
    let A := rankOne u₀ v₀
    let u₁ := optU A v
    let v₁ := optV A u₁
    rankOne u₁ v₁ = A ∧ frobSq (A - rankOne u₁ v₁) = 0 := by
  dsimp only
  set s := ∑ j : Fin n, v₀ j * v j
  have hv_ne : sqNorm v ≠ 0 := by
    intro hv0
    have hvz : v = 0 := (sqNorm_eq_zero_iff v).mp hv0
    have hs0 : s = 0 := by simp [s, hvz]
    exact ne_of_gt hdot hs0
  have hvpos : 0 < sqNorm v := sqNorm_pos_of_ne_zero hv_ne
  have hAv : (rankOne u₀ v₀).mulVec v = fun i => s * u₀ i := by
    funext i
    simp only [Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, s, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hu₁ : optU (rankOne u₀ v₀) v = (s / sqNorm v) • u₀ := by
    funext i
    simp only [optU, hAv, Pi.smul_apply, smul_eq_mul]
    rw [max_eq_left (mul_nonneg (le_of_lt hdot) (hu₀ i))]
    ring
  have hc_pos : 0 < s / sqNorm v := div_pos hdot hvpos
  have hATu : (rankOne u₀ v₀).transpose.mulVec u₀ = fun j => sqNorm u₀ * v₀ j := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rankOne, Matrix.of_apply,
      sqNorm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hoptV0 : optV (rankOne u₀ v₀) u₀ = v₀ := by
    funext j
    simp only [optV, hATu, mul_div_cancel_left₀ _ hu₀_ne]
  have hv₁ : optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v) = (s / sqNorm v)⁻¹ • v₀ := by
    rw [hu₁, (monotone_and_scale_part.2 (rankOne u₀ v₀) u₀ v (s / sqNorm v) hc_pos).2.1, hoptV0]
  have hrec : rankOne (optU (rankOne u₀ v₀) v)
      (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v)) = rankOne u₀ v₀ := by
    rw [hv₁, hu₁]
    exact (monotone_and_scale_part.2 (rankOne u₀ v₀) u₀ v₀ (s / sqNorm v) hc_pos).1
  refine ⟨hrec, ?_⟩
  rw [hrec, sub_self]
  simp [frobSq]

theorem OMA.solution : type_of% @OMA.S_mo_441214.main :=
  ⟨optV_part, optU_kkt_part, monotone_and_scale_part, rankOne_recovery⟩
