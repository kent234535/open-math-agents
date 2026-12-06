import OMAStatements.S_mo_182053

open OMA.S_mo_182053

theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, hA⟩
  let p : Event := ![0, 0, 0, 0]
  let r : Event := ![2, 1, 0, 0]
  let q : Event := ![4, 0, 0, 0]
  have hpr_int : interval p r = 3 := by
    simp [interval, p, r]
    norm_num
  have hrq_int : interval r q = 3 := by
    simp [interval, r, q]
    norm_num
  have hpq_int : interval p q = 16 := by
    simp [interval, p, q]
    norm_num
  have hpr := hA p r (by simp [p, r]) (by rw [hpr_int]; norm_num)
  have hrq := hA r q (by simp [r, q]; norm_num) (by rw [hrq_int]; norm_num)
  have hpq := hA p q (by simp [p, q]) (by rw [hpq_int]; norm_num)
  have hub : 2 * Real.sqrt 3 ∈ upperBounds ((fun f : Event → ℝ => |f q - f p|) '' A) := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : |f r - f p| ≤ Real.sqrt 3 := by
      rw [← hpr_int]
      exact hpr.1 ⟨f, hf, rfl⟩
    have h2 : |f q - f r| ≤ Real.sqrt 3 := by
      rw [← hrq_int]
      exact hrq.1 ⟨f, hf, rfl⟩
    have htri : |f q - f p| ≤ |f q - f r| + |f r - f p| := by
      have heq : f q - f p = (f q - f r) + (f r - f p) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have hle : Real.sqrt (interval p q) ≤ 2 * Real.sqrt 3 := hpq.2 hub
  rw [hpq_int] at hle
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt16] at hle
  have hsq : (4 : ℝ) ^ 2 ≤ (2 * Real.sqrt 3) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hsq3 : (2 * Real.sqrt 3) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith
