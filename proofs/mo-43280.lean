import OMAStatements.S_mo_43280

private lemma idempotent_realization
    {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module S M]
    (ρ : R →+* S) {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → R)
    (hidem : ∀ i ∈ s, e i * e i = e i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0)
    (hsum : ∑ i ∈ s, e i = 1) :
    (∀ i ∈ s, ρ (e i) * ρ (e i) = ρ (e i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ (e i) * ρ (e j) = 0) ∧
    (∑ i ∈ s, ρ (e i) = 1) ∧
    (∀ m : M, ∑ i ∈ s, ρ (e i) • m = m) := by
  have h1 : ∀ i ∈ s, ρ (e i) * ρ (e i) = ρ (e i) := by
    intro i hi
    rw [← map_mul, hidem i hi]
  have h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ (e i) * ρ (e j) = 0 := by
    intro i hi j hj hne
    rw [← map_mul, horth i hi j hj hne, map_zero]
  have h3 : ∑ i ∈ s, ρ (e i) = 1 := by
    rw [← map_sum, hsum, map_one]
  refine ⟨h1, h2, h3, fun m => ?_⟩
  rw [← Finset.sum_smul, h3, one_smul]

private lemma bockstein_obstruction
    (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
    (β : ∀ i, H i → H (i + 1))
    (B : (∀ k, H k) → (∀ k, H k))
    (hB : ∀ (x : ∀ k, H k) (i : ℕ), B x (i + 1) = β i (x i))
    (P : ℕ → (∀ k, H k) → (∀ k, H k))
    (hP_same : ∀ (i : ℕ) (x : ∀ k, H k), P i x i = x i)
    (hP_diff : ∀ (i k : ℕ) (x : ∀ k, H k), k ≠ i → P i x k = 0)
    (hcomm : ∀ (i : ℕ) (x : ∀ k, H k), B (P i x) = P i (B x)) :
    ∀ (i : ℕ) (v : H i), β i v = 0 := by
  intro i v
  classical
  let x : ∀ k, H k := fun k => if hk : k = i then hk ▸ v else 0
  have hxi : x i = v := dif_pos rfl
  have h1 : B (P i x) (i + 1) = β i v := by
    rw [hB, hP_same, hxi]
  have h2 : P i (B x) (i + 1) = 0 :=
    hP_diff i (i + 1) (B x) (Nat.succ_ne_self i)
  have h3 := congrFun (hcomm i x) (i + 1)
  rw [h1, h2] at h3
  exact h3

private lemma int_sub_dvd_pow_sub_pow (a b : ℤ) (n : ℕ) : (a - b) ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hdecomp : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_left (a - b) (a ^ k)) (dvd_mul_of_dvd_left ih b)

private lemma int_poly_eval_sub_dvd
    (a b : ℤ) (p : Polynomial ℤ)
    (ha : p.eval a = 1) (hb : p.eval b = 0) :
    (a - b) ∣ 1 := by
  have hdvd : ∀ q : Polynomial ℤ, a - b ∣ q.eval a - q.eval b := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
        simp only [Polynomial.eval_add]
        rw [add_sub_add_comm]
        exact dvd_add hq₁ hq₂
    | monomial n c =>
        simp only [Polynomial.eval_monomial, ← mul_sub]
        exact dvd_mul_of_dvd_right (int_sub_dvd_pow_sub_pow a b n) c
  have hp := hdvd p
  rw [ha, hb, sub_zero] at hp
  exact hp

private lemma no_int_poly_2_4 :
    ¬ ∃ p : Polynomial ℤ, p.eval 2 = 1 ∧ p.eval 4 = 0 := by
  rintro ⟨p, hp2, hp4⟩
  have hdvd := int_poly_eval_sub_dvd 2 4 p hp2 hp4
  rcases hdvd with ⟨k, hk⟩
  omega

private lemma rat_lagrange_1_2_4 :
    ∃ e₀ e₁ e₂ : Polynomial ℚ,
      e₀ + e₁ + e₂ = 1 ∧
      e₀.eval 1 = 1 ∧ e₀.eval 2 = 0 ∧ e₀.eval 4 = 0 ∧
      e₁.eval 1 = 0 ∧ e₁.eval 2 = 1 ∧ e₁.eval 4 = 0 ∧
      e₂.eval 1 = 0 ∧ e₂.eval 2 = 0 ∧ e₂.eval 4 = 1 := by
  let e₀ : Polynomial ℚ :=
    Polynomial.C (1 / 3 : ℚ) * (Polynomial.X - 2) * (Polynomial.X - 4)
  let e₁ : Polynomial ℚ :=
    Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X - 1) * (Polynomial.X - 4)
  let e₂ : Polynomial ℚ :=
    Polynomial.C (1 / 6 : ℚ) * (Polynomial.X - 1) * (Polynomial.X - 2)
  refine ⟨e₀, e₁, e₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [e₀, e₁, e₂]
    have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
    have h4 : (4 : Polynomial ℚ) = Polynomial.C 4 := rfl
    have h1 : (1 : Polynomial ℚ) = Polynomial.C 1 := rfl
    rw [h1, h2, h4]
    have hsplit :
        Polynomial.C (1 / 3 : ℚ) * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4) +
        Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 4) +
        Polynomial.C (1 / 6 : ℚ) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) =
        (Polynomial.C (1 / 3 : ℚ) + Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 6 : ℚ)) *
          Polynomial.X ^ 2 +
        ((-Polynomial.C (2 : ℚ)) * Polynomial.C (-1 / 2 : ℚ) +
          (-Polynomial.C (2 : ℚ)) * Polynomial.C (1 / 6 : ℚ) +
          (-Polynomial.C (4 : ℚ)) * Polynomial.C (1 / 3 : ℚ) +
          (-Polynomial.C (4 : ℚ)) * Polynomial.C (-1 / 2 : ℚ) +
          (-Polynomial.C (1 : ℚ)) * Polynomial.C (-1 / 2 : ℚ) +
          (-Polynomial.C (1 : ℚ)) * Polynomial.C (1 / 6 : ℚ) +
          (-Polynomial.C (2 : ℚ)) * Polynomial.C (1 / 3 : ℚ) -
          (-Polynomial.C (2 : ℚ)) * Polynomial.C (-1 / 2 : ℚ)) * Polynomial.X +
        (Polynomial.C 2 * Polynomial.C 4 * Polynomial.C (1 / 3 : ℚ) +
          Polynomial.C 1 * Polynomial.C 4 * Polynomial.C (-1 / 2 : ℚ) +
          Polynomial.C 1 * Polynomial.C 2 * Polynomial.C (1 / 6 : ℚ)) := by
      ring
    rw [hsplit]
    simp only [← Polynomial.C_neg, ← Polynomial.C_add, ← Polynomial.C_mul]
    norm_num
  · simp [e₀]; norm_num
  · simp [e₀]
  · simp [e₀]
  · simp [e₁]
  · simp [e₁]; norm_num
  · simp [e₁]
  · simp [e₂]
  · simp [e₂]
  · simp [e₂]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e hidem horth hsum
    exact idempotent_realization ρ s e hidem horth hsum
  · intro H _ β B hB P hP_same hP_diff hcomm
    exact bockstein_obstruction H β B hB P hP_same hP_diff hcomm
  · intro R _ deg₁ heven
    refine ⟨?_, fun x hx => ?_⟩
    · rintro ⟨e₀, he₀⟩
      rcases heven e₀ with ⟨k, hk⟩
      omega
    · rw [hx]
      norm_num
  · exact ⟨int_poly_eval_sub_dvd, no_int_poly_2_4, rat_lagrange_1_2_4⟩
