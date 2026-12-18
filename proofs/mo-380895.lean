import OMAStatements.S_mo_380895
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_380895

/-! ## Section 1: Classical Complex Verblunsky / Schur–Möbius Engine & Szegő Recurrence -/

private lemma complex_denom_ne_zero {α z : ℂ}
    (hα : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    1 - star α * z ≠ 0 := by
  intro h
  have hmul : star α * z = 1 := (sub_eq_zero.mp h).symm
  have hns : Complex.normSq (star α * z) = 1 := by rw [hmul, map_one]
  rw [map_mul, Complex.star_def, Complex.normSq_conj] at hns
  have hα_nn : 0 ≤ Complex.normSq α := Complex.normSq_nonneg α
  have hz_nn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  nlinarith

private lemma complex_normSq_diff (α z : ℂ) :
    Complex.normSq (1 - star α * z) - Complex.normSq (z - α) =
      (1 - Complex.normSq α) * (1 - Complex.normSq z) := by
  simp [Complex.normSq_apply, Complex.star_def]
  ring

private lemma complex_mobius_ident {α z : ℂ}
    (hα : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    1 - Complex.normSq (complexMobius α z) =
      (1 - Complex.normSq α) * (1 - Complex.normSq z) / Complex.normSq (1 - star α * z) := by
  have hd : 1 - star α * z ≠ 0 := complex_denom_ne_zero hα hz
  have hdp : 0 < Complex.normSq (1 - star α * z) := Complex.normSq_pos.mpr hd
  unfold complexMobius
  rw [map_div₀, eq_div_iff (ne_of_gt hdp), sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hdp)]
  exact complex_normSq_diff α z

private lemma complex_mobius_left_inv {α z : ℂ}
    (hα : Complex.normSq α < 1) (hz : Complex.normSq z ≤ 1) :
    complexMobius (-α) (complexMobius α z) = z := by
  have hd1 : 1 - star α * z ≠ 0 := complex_denom_ne_zero hα hz
  have hα' : Complex.normSq (-α) < 1 := by simpa using hα
  have hw_le : Complex.normSq (complexMobius α z) ≤ 1 := by
    have hid := complex_mobius_ident hα hz
    have hdp : 0 < Complex.normSq (1 - star α * z) := Complex.normSq_pos.mpr hd1
    have hnum_nn : 0 ≤ (1 - Complex.normSq α) * (1 - Complex.normSq z) :=
      mul_nonneg (by linarith) (by linarith)
    have hdiv_nn : 0 ≤ (1 - Complex.normSq α) * (1 - Complex.normSq z) /
        Complex.normSq (1 - star α * z) := div_nonneg hnum_nn (le_of_lt hdp)
    linarith
  have hd2 : 1 - star (-α) * complexMobius α z ≠ 0 := complex_denom_ne_zero hα' hw_le
  unfold complexMobius at hd2 ⊢
  rw [div_eq_iff hd2]
  have hstar_neg : star (-α) = -star α := star_neg α
  rw [hstar_neg]
  have hnum : (z - α) / (1 - star α * z) - -α =
      (z * (1 - star α * α)) / (1 - star α * z) := by
    rw [eq_div_iff hd1]
    have : (z - α) / (1 - star α * z) * (1 - star α * z) = z - α := div_mul_cancel₀ _ hd1
    calc
      ((z - α) / (1 - star α * z) - -α) * (1 - star α * z)
          = (z - α) / (1 - star α * z) * (1 - star α * z) + α * (1 - star α * z) := by ring
      _ = (z - α) + α * (1 - star α * z) := by rw [this]
      _ = z * (1 - star α * α) := by ring
  have hden : 1 - -star α * ((z - α) / (1 - star α * z)) =
      (1 - star α * α) / (1 - star α * z) := by
    rw [eq_div_iff hd1]
    have : (z - α) / (1 - star α * z) * (1 - star α * z) = z - α := div_mul_cancel₀ _ hd1
    calc
      (1 - -star α * ((z - α) / (1 - star α * z))) * (1 - star α * z)
          = (1 - star α * z) + star α * ((z - α) / (1 - star α * z) * (1 - star α * z)) := by ring
      _ = (1 - star α * z) + star α * (z - α) := by rw [this]
      _ = 1 - star α * α := by ring
  rw [hnum, hden]
  ring

private lemma szego_J_unitary (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    Complex.normSq (szegoPhi α (n + 1) z) -
      Complex.normSq (szegoPhi.szegoPhiStar α (n + 1) z) =
    (1 - Complex.normSq (α n)) *
      (Complex.normSq (z * szegoPhi α n z) -
        Complex.normSq (szegoPhi.szegoPhiStar α n z)) := by
  simp only [szegoPhi, szegoPhi.szegoPhiStar, Complex.normSq_apply, Complex.star_def,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma szego_unit_circle (α : ℕ → ℂ) (n : ℕ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (szegoPhi α n z) = Complex.normSq (szegoPhi.szegoPhiStar α n z) := by
  induction n with
  | zero => simp [szegoPhi, szegoPhi.szegoPhiStar]
  | succ k ih =>
      have hJ := szego_J_unitary α k z
      have hmul : Complex.normSq (z * szegoPhi α k z) = Complex.normSq (szegoPhi α k z) := by
        rw [map_mul, hz, one_mul]
      rw [hmul, ih, sub_self, mul_zero] at hJ
      linarith

private lemma part1_complex :
    (∀ α z : ℂ, Complex.normSq α < 1 → Complex.normSq z ≤ 1 →
        1 - star α * z ≠ 0 ∧
        1 - Complex.normSq (complexMobius α z) =
          (1 - Complex.normSq α) * (1 - Complex.normSq z) / Complex.normSq (1 - star α * z) ∧
        complexMobius (-α) (complexMobius α z) = z ∧
        complexMobius α (complexMobius (-α) z) = z) ∧
    (∀ (α : ℕ → ℂ) (n : ℕ) (z : ℂ),
        Complex.normSq (szegoPhi α (n + 1) z) -
          Complex.normSq (szegoPhi.szegoPhiStar α (n + 1) z) =
        (1 - Complex.normSq (α n)) *
          (Complex.normSq (z * szegoPhi α n z) -
            Complex.normSq (szegoPhi.szegoPhiStar α n z))) ∧
    (∀ (α : ℕ → ℂ) (n : ℕ) (z : ℂ), Complex.normSq z = 1 →
        Complex.normSq (szegoPhi α n z) = Complex.normSq (szegoPhi.szegoPhiStar α n z)) := by
  refine ⟨fun α z hα hz => ?_, szego_J_unitary, szego_unit_circle⟩
  refine ⟨complex_denom_ne_zero hα hz, complex_mobius_ident hα hz,
    complex_mobius_left_inv hα hz, ?_⟩
  have hα' : Complex.normSq (-α) < 1 := by simpa using hα
  have h := complex_mobius_left_inv hα' hz
  rwa [neg_neg] at h

/-! ## Section 2: Quaternionic Hyperbolic Isometry Generalization on `𝔻₄ ⊂ ℍ` -/

private lemma q_one_re : (1 : Quaternion ℝ).re = 1 := rfl
private lemma q_one_imI : (1 : Quaternion ℝ).imI = 0 := rfl
private lemma q_one_imJ : (1 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_one_imK : (1 : Quaternion ℝ).imK = 0 := rfl

private lemma quat_normSq_star (q : Quaternion ℝ) :
    Quaternion.normSq (star q) = Quaternion.normSq q := by
  simp [Quaternion.normSq_def']

private lemma quat_normSq_pos {q : Quaternion ℝ} (hq : q ≠ 0) :
    0 < Quaternion.normSq q :=
  lt_of_le_of_ne Quaternion.normSq_nonneg (fun h => hq (Quaternion.normSq_eq_zero.mp h.symm))

private lemma quat_denom_ne_zero {α q : Quaternion ℝ}
    (hα : Quaternion.normSq α < 1) (hq : Quaternion.normSq q ≤ 1) :
    1 - star α * q ≠ 0 := by
  intro h
  have hmul : star α * q = 1 := (sub_eq_zero.mp h).symm
  have hns : Quaternion.normSq (star α * q) = 1 := by rw [hmul, map_one]
  rw [map_mul, quat_normSq_star] at hns
  have hα_nn : 0 ≤ Quaternion.normSq α := Quaternion.normSq_nonneg
  have hq_nn : 0 ≤ Quaternion.normSq q := Quaternion.normSq_nonneg
  nlinarith

private lemma quat_normSq_diff (α q : Quaternion ℝ) :
    Quaternion.normSq (1 - star α * q) - Quaternion.normSq (q - α) =
      (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) := by
  simp [Quaternion.normSq_def', q_one_re, q_one_imI, q_one_imJ, q_one_imK]
  ring

private lemma quat_mobius_ident {α q : Quaternion ℝ}
    (hα : Quaternion.normSq α < 1) (hq : Quaternion.normSq q ≤ 1) :
    1 - Quaternion.normSq (quatMobius α q) =
      (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
        Quaternion.normSq (1 - star α * q) := by
  have hd : 1 - star α * q ≠ 0 := quat_denom_ne_zero hα hq
  have hdp : 0 < Quaternion.normSq (1 - star α * q) := quat_normSq_pos hd
  unfold quatMobius
  rw [map_mul, map_inv₀, ← div_eq_mul_inv, eq_div_iff (ne_of_gt hdp),
    sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hdp)]
  exact quat_normSq_diff α q

private lemma quat_comm_identity (α q : Quaternion ℝ) :
    (1 - q * star α) * (q - α) = (q - α) * (1 - star α * q) := by
  ext <;> simp [q_one_re, q_one_imI, q_one_imJ, q_one_imK] <;> ring

private lemma quat_mobius_left_inv {α q : Quaternion ℝ}
    (hα : Quaternion.normSq α < 1) (hq : Quaternion.normSq q ≤ 1) :
    quatMobius (-α) (quatMobius α q) = q := by
  have hd1 : 1 - star α * q ≠ 0 := quat_denom_ne_zero hα hq
  let w : Quaternion ℝ := quatMobius α q
  have hw_le : Quaternion.normSq w ≤ 1 := by
    have hid := quat_mobius_ident hα hq
    have hdp : 0 < Quaternion.normSq (1 - star α * q) := quat_normSq_pos hd1
    have hnum_nn : 0 ≤ (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) :=
      mul_nonneg (by linarith) (by linarith)
    have hdiv_nn : 0 ≤ (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
        Quaternion.normSq (1 - star α * q) := div_nonneg hnum_nn (le_of_lt hdp)
    linarith
  have hα' : Quaternion.normSq (-α) < 1 := by simpa using hα
  have hd2 : 1 - star (-α) * w ≠ 0 := quat_denom_ne_zero hα' hw_le
  have hleft : (1 - q * star α) * w = q - α := by
    calc
      (1 - q * star α) * w
          = ((1 - q * star α) * (q - α)) * (1 - star α * q)⁻¹ := by
              simp only [w, quatMobius, mul_assoc]
      _ = ((q - α) * (1 - star α * q)) * (1 - star α * q)⁻¹ := by
              rw [quat_comm_identity]
      _ = q - α := by rw [mul_assoc, mul_inv_cancel₀ hd1, mul_one]
  have hwa : w - (-α) = q * (1 - star (-α) * w) := by
    have h1 : w - q * star α * w = q - α := by
      simpa [sub_mul, one_mul, mul_assoc] using hleft
    have h2 : w + α = q + q * (star α * w) := by
      have := congr_arg (fun x => x + α + q * star α * w) h1
      simpa [sub_eq_add_neg, add_assoc, mul_assoc] using this
    have hsn : 1 - star (-α) * w = 1 + star α * w := by
      ext <;> simp [q_one_re, q_one_imI, q_one_imJ, q_one_imK] <;> ring
    calc
      w - (-α) = w + α := sub_neg_eq_add w α
      _ = q + q * (star α * w) := h2
      _ = q * (1 + star α * w) := by rw [mul_add, mul_one]
      _ = q * (1 - star (-α) * w) := by rw [hsn]
  change (w - (-α)) * (1 - star (-α) * w)⁻¹ = q
  rw [hwa, mul_assoc, mul_inv_cancel₀ hd2, mul_one]

private lemma quat_mobius_ball4 {α q : Quaternion ℝ}
    (hα : α ∈ quatBall4) (hq : q ∈ quatBall4) :
    quatMobius α q ∈ quatBall4 := by
  have hα' : Quaternion.normSq α < 1 := hα
  have hq' : Quaternion.normSq q < 1 := hq
  have hid := quat_mobius_ident hα' (le_of_lt hq')
  have hd : 1 - star α * q ≠ 0 := quat_denom_ne_zero hα' (le_of_lt hq')
  have hdp : 0 < Quaternion.normSq (1 - star α * q) := quat_normSq_pos hd
  have hpos : 0 < (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
      Quaternion.normSq (1 - star α * q) :=
    div_pos (mul_pos (by linarith) (by linarith)) hdp
  change Quaternion.normSq (quatMobius α q) < 1
  linarith

private lemma quat_mobius_sphere3 {α q : Quaternion ℝ}
    (hα : α ∈ quatBall4) (hq : q ∈ quatSphere3) :
    quatMobius α q ∈ quatSphere3 := by
  have hα' : Quaternion.normSq α < 1 := hα
  have hq' : Quaternion.normSq q = 1 := hq
  have hid := quat_mobius_ident hα' (le_of_eq hq')
  rw [hq', sub_self, mul_zero, zero_div] at hid
  change Quaternion.normSq (quatMobius α q) = 1
  linarith

private lemma part2_quaternionic :
    (∀ α q : Quaternion ℝ, α ∈ quatBall4 → Quaternion.normSq q ≤ 1 →
        1 - star α * q ≠ 0 ∧
        1 - Quaternion.normSq (quatMobius α q) =
          (1 - Quaternion.normSq α) * (1 - Quaternion.normSq q) /
            Quaternion.normSq (1 - star α * q) ∧
        quatMobius (-α) (quatMobius α q) = q ∧
        quatMobius α (quatMobius (-α) q) = q) ∧
    (∀ (α : ℕ → Quaternion ℝ), (∀ n, α n ∈ quatBall4) →
        ∀ n q,
          (q ∈ quatBall4 → quatSchurCompose α n q ∈ quatBall4) ∧
          (q ∈ quatSphere3 → quatSchurCompose α n q ∈ quatSphere3)) := by
  refine ⟨fun α q hα hq => ?_, fun α hα n => ?_⟩
  · have hα_lt : Quaternion.normSq α < 1 := hα
    refine ⟨quat_denom_ne_zero hα_lt hq, quat_mobius_ident hα_lt hq,
      quat_mobius_left_inv hα_lt hq, ?_⟩
    have hα' : Quaternion.normSq (-α) < 1 := by simpa using hα_lt
    have h := quat_mobius_left_inv hα' hq
    rwa [neg_neg] at h
  · induction n with
    | zero => intro q; exact ⟨id, id⟩
    | succ k ih =>
        intro q
        exact ⟨fun hq => quat_mobius_ball4 (hα k) ((ih q).1 hq),
          fun hq => quat_mobius_sphere3 (hα k) ((ih q).2 hq)⟩

/-! ## Section 3: Non-Uniqueness of Boundary Measures on `S³ = ∂𝔻₄` and `S² = ∂𝔻₃` -/

private def quatI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

private def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

private lemma quatI_re : quatI.re = 0 := rfl
private lemma quatI_imI : quatI.imI = 1 := rfl
private lemma quatI_imJ : quatI.imJ = 0 := rfl
private lemma quatI_imK : quatI.imK = 0 := rfl

private lemma quatJ_re : quatJ.re = 0 := rfl
private lemma quatJ_imI : quatJ.imI = 0 := rfl
private lemma quatJ_imJ : quatJ.imJ = 1 := rfl
private lemma quatJ_imK : quatJ.imK = 0 := rfl

private lemma quatI_sq : quatI * quatI = -1 := by
  ext <;> simp [quatI_re, quatI_imI, quatI_imJ, quatI_imK,
    q_one_re, q_one_imI, q_one_imJ, q_one_imK]

private lemma quatJ_sq : quatJ * quatJ = -1 := by
  ext <;> simp [quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
    q_one_re, q_one_imI, q_one_imJ, q_one_imK]

private lemma star_quatI : star quatI = -quatI := by
  ext <;> simp [quatI_re, quatI_imI, quatI_imJ, quatI_imK]

private lemma star_quatJ : star quatJ = -quatJ := by
  ext <;> simp [quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]

private lemma quatI_in_sphere2 : quatI ∈ quatSphere2 := by
  refine ⟨quatI_imK, ?_⟩
  simp [Quaternion.normSq_def', quatI_re, quatI_imI, quatI_imJ, quatI_imK]

private lemma neg_quatI_in_sphere2 : -quatI ∈ quatSphere2 := by
  refine ⟨by simp [quatI_imK], ?_⟩
  simp [Quaternion.normSq_def', quatI_re, quatI_imI, quatI_imJ, quatI_imK]

private lemma quatJ_in_sphere2 : quatJ ∈ quatSphere2 := by
  refine ⟨quatJ_imK, ?_⟩
  simp [Quaternion.normSq_def', quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]

private lemma neg_quatJ_in_sphere2 : -quatJ ∈ quatSphere2 := by
  refine ⟨by simp [quatJ_imK], ?_⟩
  simp [Quaternion.normSq_def', quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]

private noncomputable def symmProbOn {S : Set (Quaternion ℝ)}
    (u : Quaternion ℝ) (hu : u ∈ S) (hnu : -u ∈ S) : DiscreteProbOn S where
  n := 2
  pts := ![u, -u]
  w := ![1 / 2, 1 / 2]
  hpts := fun k => by fin_cases k <;> assumption
  hw_nn := fun k => by fin_cases k <;> norm_num
  hw_sum := by norm_num [Fin.sum_univ_two]

private lemma expect_symmProbOn {A : Type*} [AddCommMonoid A] [Module ℝ A]
    {S : Set (Quaternion ℝ)} (u : Quaternion ℝ) (hu : u ∈ S) (hnu : -u ∈ S)
    (f : Quaternion ℝ → A) :
    expect (symmProbOn u hu hnu) f = (1 / 2 : ℝ) • f u + (1 / 2 : ℝ) • f (-u) := by
  change ∑ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k • f ((![u, -u] : Fin 2 → Quaternion ℝ) k) = _
  rw [Fin.sum_univ_two]
  simp

private lemma symm_pow_sum_eq {u v : Quaternion ℝ} (hu : u * u = -1) (hv : v * v = -1) :
    ∀ n : ℕ, u ^ n + (-u) ^ n = v ^ n + (-v) ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      have ih := symm_pow_sum_eq hu hv n
      have hu2 : (-u) * (-u) = -1 := by rw [neg_mul_neg u u, hu]
      have hv2 : (-v) * (-v) = -1 := by rw [neg_mul_neg v v, hv]
      have hneg_one : ∀ x : Quaternion ℝ, x * (-1) = -x := fun x => by ext <;> simp [q_one_re, q_one_imI, q_one_imJ, q_one_imK]
      calc
        u ^ (n + 2) + (-u) ^ (n + 2)
            = u ^ n * (u * u) + (-u) ^ n * ((-u) * (-u)) := by
                simp only [pow_succ, mul_assoc]
        _ = -(u ^ n + (-u) ^ n) := by
              rw [hu, hu2, hneg_one, hneg_one, neg_add_rev, add_comm]
        _ = -(v ^ n + (-v) ^ n) := by rw [ih]
        _ = v ^ n * (v * v) + (-v) ^ n * ((-v) * (-v)) := by
              rw [hv, hv2, hneg_one, hneg_one, neg_add_rev, add_comm]
        _ = v ^ (n + 2) + (-v) ^ (n + 2) := by simp only [pow_succ, mul_assoc]

private lemma symm_nonuniqueness {S : Set (Quaternion ℝ)}
    (hi : quatI ∈ S) (hni : -quatI ∈ S)
    (hj : quatJ ∈ S) (hnj : -quatJ ∈ S) :
    ∃ μ₁ μ₂ : DiscreteProbOn S,
      (∀ n : ℕ, expect μ₁ (fun q => q ^ n) = expect μ₂ (fun q => q ^ n)) ∧
      (∀ n : ℕ, expect μ₁ (fun q => (star q) ^ n) = expect μ₂ (fun q => (star q) ^ n)) ∧
      expect μ₁ (fun q => q.imI ^ 2) ≠ expect μ₂ (fun q => q.imI ^ 2) := by
  refine ⟨symmProbOn quatI hi hni, symmProbOn quatJ hj hnj, ?_, ?_, ?_⟩
  · intro n
    rw [expect_symmProbOn, expect_symmProbOn, ← smul_add, ← smul_add,
      symm_pow_sum_eq quatI_sq quatJ_sq n]
  · intro n
    have hsi : star (-quatI) = quatI := by rw [star_neg quatI, star_quatI, neg_neg]
    have hsj : star (-quatJ) = quatJ := by rw [star_neg quatJ, star_quatJ, neg_neg]
    rw [expect_symmProbOn, expect_symmProbOn, hsi, hsj, star_quatI, star_quatJ,
      ← smul_add, ← smul_add, add_comm ((-quatI) ^ n), add_comm ((-quatJ) ^ n),
      symm_pow_sum_eq quatI_sq quatJ_sq n]
  · rw [expect_symmProbOn, expect_symmProbOn]
    simp [quatI_imI, quatJ_imI]

private lemma part3_sphere3_nonuniqueness :
    ∃ μ₁ μ₂ : DiscreteProbOn quatSphere3,
      (∀ n : ℕ, expect μ₁ (fun q => q ^ n) = expect μ₂ (fun q => q ^ n)) ∧
      (∀ n : ℕ, expect μ₁ (fun q => (star q) ^ n) = expect μ₂ (fun q => (star q) ^ n)) ∧
      expect μ₁ (fun q => q.imI ^ 2) ≠ expect μ₂ (fun q => q.imI ^ 2) :=
  symm_nonuniqueness quatI_in_sphere2.2 neg_quatI_in_sphere2.2
    quatJ_in_sphere2.2 neg_quatJ_in_sphere2.2

/-! ## Section 4: Part (4a) — Rudin–Bergman Automorphism on `𝔹² ⊂ ℂ²` -/

private lemma c2_cauchy_schwarz (z a : Fin 2 → ℂ) :
    Complex.normSq (c2Inner z a) ≤ c2NormSq z * c2NormSq a := by
  have hlag : c2NormSq z * c2NormSq a - Complex.normSq (c2Inner z a) =
      Complex.normSq (z 0 * a 1 - z 1 * a 0) := by
    simp [c2NormSq, c2Inner, Complex.normSq_apply, Complex.star_def]
    ring
  have hnn : 0 ≤ Complex.normSq (z 0 * a 1 - z 1 * a 0) := Complex.normSq_nonneg _
  linarith

private lemma c2_denom_ne_zero {a z : Fin 2 → ℂ}
    (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    (1 : ℂ) - c2Inner z a ≠ 0 := by
  intro h
  have h1 : c2Inner z a = 1 := (sub_eq_zero.mp h).symm
  have hns : Complex.normSq (c2Inner z a) = 1 := by rw [h1, map_one]
  have hcs := c2_cauchy_schwarz z a
  have ha_nn : 0 ≤ c2NormSq a :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hz_nn : 0 ≤ c2NormSq z :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  nlinarith

private lemma c2_lincomb_normSq (u : ℂ) (s : ℝ) (a z : Fin 2 → ℂ) :
    c2NormSq (fun j => u * a j - (s : ℂ) * z j) =
      Complex.normSq u * c2NormSq a + s ^ 2 * c2NormSq z -
        2 * s * (u * star (c2Inner z a)).re := by
  simp [c2NormSq, c2Inner, Complex.normSq_apply, Complex.star_def]
  ring

private lemma bergman_norm_ident {a z : Fin 2 → ℂ}
    (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    1 - c2NormSq (bergmanAut a z) =
      (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) := by
  have hd : (1 : ℂ) - c2Inner z a ≠ 0 := c2_denom_ne_zero ha hz
  have hdp : 0 < Complex.normSq ((1 : ℂ) - c2Inner z a) := Complex.normSq_pos.mpr hd
  set s : ℝ := Real.sqrt (1 - c2NormSq a) with hs_def
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - c2NormSq a := Real.sq_sqrt (by linarith)
  have ha_eq : c2NormSq a = 1 - s ^ 2 := by linarith [hs_sq]
  have h1s_pos : 0 < 1 + s := by linarith
  set t : ℂ := c2Inner z a
  set u : ℂ := (1 : ℂ) - t / ((1 + s : ℝ) : ℂ)
  have hN_sq :
      Complex.normSq ((1 : ℂ) - t) - c2NormSq (fun j => u * a j - (s : ℂ) * z j) =
      (1 - c2NormSq a) * (1 - c2NormSq z) := by
    rw [c2_lincomb_normSq, ha_eq]
    have hdiv_re : (t / ((1 + s : ℝ) : ℂ)).re = t.re / (1 + s) := Complex.div_ofReal_re t (1 + s)
    have hdiv_im : (t / ((1 + s : ℝ) : ℂ)).im = t.im / (1 + s) := Complex.div_ofReal_im t (1 + s)
    simp only [u, Complex.normSq_apply, Complex.star_def,
      Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      hdiv_re, hdiv_im]
    field_simp [ne_of_gt h1s_pos]
    ring
  have hberg_ns : c2NormSq (bergmanAut a z) =
      c2NormSq (fun j => u * a j - (s : ℂ) * z j) / Complex.normSq ((1 : ℂ) - t) := by
    simp only [c2NormSq, bergmanAut, hs_def, t, u, map_div₀]
    rw [add_div]
  rw [hberg_ns, eq_div_iff (ne_of_gt hdp), sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hdp)]
  exact hN_sq

private lemma bergman_involutive {a z : Fin 2 → ℂ}
    (ha : c2NormSq a < 1) (hz : c2NormSq z ≤ 1) :
    bergmanAut a (bergmanAut a z) = z := by
  have hd : (1 : ℂ) - c2Inner z a ≠ 0 := c2_denom_ne_zero ha hz
  set s : ℝ := Real.sqrt (1 - c2NormSq a) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - c2NormSq a := Real.sq_sqrt (by linarith)
  have hs_c : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
  have h1s_c : ((1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith : 0 < 1 + s)
  have ha_sq_c : (c2NormSq a : ℂ) = (1 : ℂ) - (s : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [hs_sq] : c2NormSq a = 1 - s ^ 2)
  have hinner_a : c2Inner a a = (c2NormSq a : ℂ) := by
    apply Complex.ext
    · simp [c2Inner, c2NormSq, Complex.normSq_apply, Complex.star_def]
    · simp [c2Inner, Complex.star_def]; ring
  set w : Fin 2 → ℂ := bergmanAut a z with hw_def
  have hinner_w : c2Inner w a =
      ((c2NormSq a : ℂ) - c2Inner z a) / ((1 : ℂ) - c2Inner z a) := by
    have hna : a 0 * star (a 0) + a 1 * star (a 1) = (1 : ℂ) - (s : ℂ) ^ 2 := by
      simpa [c2Inner, ha_sq_c] using hinner_a
    have hza : z 0 * star (a 0) + z 1 * star (a 1) = c2Inner z a := rfl
    have hnum_eq :
        (((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a 0 - (s : ℂ) * z 0) * star (a 0) +
        (((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a 1 - (s : ℂ) * z 1) * star (a 1) =
        (c2NormSq a : ℂ) - c2Inner z a := by
      have hfactor :
          (((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a 0 - (s : ℂ) * z 0) * star (a 0) +
          (((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a 1 - (s : ℂ) * z 1) * star (a 1) =
          ((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * (a 0 * star (a 0) + a 1 * star (a 1)) -
            (s : ℂ) * (z 0 * star (a 0) + z 1 * star (a 1)) := by ring
      rw [hfactor, hna, hza, ha_sq_c]
      have h1s_eq : ((1 + s : ℝ) : ℂ) = 1 + (s : ℂ) := by push_cast; rfl
      rw [h1s_eq] at h1s_c ⊢
      field_simp [h1s_c]
      ring
    calc
      c2Inner w a
          = ((((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a 0 - (s : ℂ) * z 0) * star (a 0) +
             (((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a 1 - (s : ℂ) * z 1) * star (a 1)) /
            ((1 : ℂ) - c2Inner z a) := by
              simp only [w, c2Inner, bergmanAut, hs_def]
              ring
      _ = ((c2NormSq a : ℂ) - c2Inner z a) / ((1 : ℂ) - c2Inner z a) := by rw [hnum_eq]
  have h1mw : (1 : ℂ) - c2Inner w a = ((s : ℂ) ^ 2) / ((1 : ℂ) - c2Inner z a) := by
    rw [hinner_w, ha_sq_c]
    field_simp [hd]
    ring
  ext j
  change (((1 : ℂ) - c2Inner w a / ((1 + s : ℝ) : ℂ)) * a j - (s : ℂ) * w j) /
      ((1 : ℂ) - c2Inner w a) = z j
  rw [h1mw, hinner_w]
  have hwj : w j = (((1 : ℂ) - c2Inner z a / ((1 + s : ℝ) : ℂ)) * a j - (s : ℂ) * z j) /
      ((1 : ℂ) - c2Inner z a) := rfl
  rw [hwj, ha_sq_c]
  have h1s_eq : ((1 + s : ℝ) : ℂ) = 1 + (s : ℂ) := by push_cast; rfl
  rw [h1s_eq] at h1s_c ⊢
  field_simp [hd, hs_c, h1s_c]
  ring

private lemma part4a_bergman (a z : Fin 2 → ℂ)
    (ha : a ∈ complexBall2) (hz : c2NormSq z ≤ 1) :
    (1 : ℂ) - c2Inner z a ≠ 0 ∧
    1 - c2NormSq (bergmanAut a z) =
      (1 - c2NormSq a) * (1 - c2NormSq z) / Complex.normSq ((1 : ℂ) - c2Inner z a) ∧
    (z ∈ complexBall2 → bergmanAut a z ∈ complexBall2) ∧
    (z ∈ complexSphere3 → bergmanAut a z ∈ complexSphere3) ∧
    bergmanAut a (bergmanAut a z) = z := by
  have ha' : c2NormSq a < 1 := ha
  have hd := c2_denom_ne_zero ha' hz
  have hid := bergman_norm_ident ha' hz
  have hdp : 0 < Complex.normSq ((1 : ℂ) - c2Inner z a) := Complex.normSq_pos.mpr hd
  refine ⟨hd, hid, ?_, ?_, bergman_involutive ha' hz⟩
  · intro hzB
    have hzB' : c2NormSq z < 1 := hzB
    have hpos : 0 < (1 - c2NormSq a) * (1 - c2NormSq z) /
        Complex.normSq ((1 : ℂ) - c2Inner z a) :=
      div_pos (mul_pos (by linarith) (by linarith)) hdp
    change c2NormSq (bergmanAut a z) < 1
    linarith
  · intro hzS
    have hzS' : c2NormSq z = 1 := hzS
    rw [hzS', sub_self, mul_zero, zero_div] at hid
    change c2NormSq (bergmanAut a z) = 1
    linarith

/-! ## Section 5: Part (4b) — Hyperbolic 3-Ball `𝔻₃` and `S² = ∂𝔻₃` -/

private lemma quat_mobius_span_imK (α q : Quaternion ℝ) :
    ((q - α) * (1 - star q * α)).imK =
      (1 - Quaternion.normSq α) * q.imK +
        (2 * (star q * α).re - 1 - Quaternion.normSq q) * α.imK := by
  simp [Quaternion.normSq_def', q_one_re, q_one_imI, q_one_imJ, q_one_imK]
  ring

private lemma quat_mobius_imK_zero {α q : Quaternion ℝ}
    (hαK : α.imK = 0) (hqK : q.imK = 0) :
    (quatMobius α q).imK = 0 := by
  unfold quatMobius
  rw [Quaternion.inv_def]
  have hstar : star (1 - star α * q) = 1 - star q * α := by
    ext <;> simp [q_one_re, q_one_imI, q_one_imJ, q_one_imK] <;> ring
  have hmul_smul : ∀ (a b : Quaternion ℝ) (r : ℝ), (a * (r • b)).imK = r * (a * b).imK := by
    intro a b r
    simp
    ring
  have hspan : ((q - α) * (1 - star q * α)).imK = 0 := by
    rw [quat_mobius_span_imK, hαK, hqK]
    ring
  rw [hstar, hmul_smul, hspan, mul_zero]

private lemma part4b_ball3_sphere2 :
    (∀ α q : Quaternion ℝ, α ∈ quatBall3 →
        (q ∈ quatBall3 → quatMobius α q ∈ quatBall3) ∧
        (q ∈ quatSphere2 → quatMobius α q ∈ quatSphere2)) ∧
    (∃ ν₁ ν₂ : DiscreteProbOn quatSphere2,
        (∀ n : ℕ, expect ν₁ (fun q => q ^ n) = expect ν₂ (fun q => q ^ n)) ∧
        (∀ n : ℕ, expect ν₁ (fun q => (star q) ^ n) = expect ν₂ (fun q => (star q) ^ n)) ∧
        expect ν₁ (fun q => q.imI ^ 2) ≠ expect ν₂ (fun q => q.imI ^ 2)) := by
  refine ⟨fun α q hα => ?_, symm_nonuniqueness quatI_in_sphere2 neg_quatI_in_sphere2
    quatJ_in_sphere2 neg_quatJ_in_sphere2⟩
  exact ⟨fun hq => ⟨quat_mobius_imK_zero hα.1 hq.1, quat_mobius_ball4 hα.2 hq.2⟩,
    fun hq => ⟨quat_mobius_imK_zero hα.1 hq.1, quat_mobius_sphere3 hα.2 hq.2⟩⟩

end OMA.S_mo_380895

theorem OMA.solution : type_of% @OMA.S_mo_380895.main :=
  ⟨OMA.S_mo_380895.part1_complex,
   OMA.S_mo_380895.part2_quaternionic,
   OMA.S_mo_380895.part3_sphere3_nonuniqueness,
   OMA.S_mo_380895.part4a_bergman,
   OMA.S_mo_380895.part4b_ball3_sphere2⟩
