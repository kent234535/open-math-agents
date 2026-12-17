import OMAStatements.S_mo_442621
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.S_mo_442621

open Matrix

/-! ### Fast $5 \times 5$ determinant helpers -/

private lemma det_upper_unit_five {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R)
    (hdiag : ∀ i : Fin 5, A i i = 1) (hlow : ∀ i j : Fin 5, j < i → A i j = 0) :
    A.det = 1 := by
  have h4 : ∀ (B : Matrix (Fin 4) (Fin 4) R),
      (∀ i, B i i = 1) → (∀ i j, j < i → B i j = 0) → B.det = 1 := by
    intro B hd hl
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h01 : (Fin.succAbove (1 : Fin 4) 0) = 0 := by decide
    have h02 : (Fin.succAbove (2 : Fin 4) 0) = 0 := by decide
    have h03 : (Fin.succAbove (3 : Fin 4) 0) = 0 := by decide
    have h12 : (Fin.succAbove (2 : Fin 4) 1) = 1 := by decide
    have h13 : (Fin.succAbove (3 : Fin 4) 1) = 1 := by decide
    have h23 : (Fin.succAbove (3 : Fin 4) 2) = 2 := by decide
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero,
      h01, h02, h03, h12, h13, h23, hd 0, hd 1, hd 2, hd 3,
      hl 1 0 (by decide), hl 2 0 (by decide), hl 3 0 (by decide),
      hl 2 1 (by decide), hl 3 1 (by decide), hl 3 2 (by decide)]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hcol0 : ∀ j : Fin 5, 0 < j →
      (A.submatrix Fin.succ (Fin.succAbove j)).det = 0 := by
    intro j hj
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hj0 : Fin.succAbove j (0 : Fin 4) = 0 := by
      fin_cases j <;> simp at hj <;> decide
    simp only [Matrix.submatrix_apply, hj0, hlow i.succ 0 (Fin.succ_pos i), mul_zero, zero_mul]
  have h00 : (A.submatrix Fin.succ Fin.succ).det = 1 := by
    apply h4
    · intro i; simp [hdiag i.succ]
    · intro i j hij; simp [hlow i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)]
  simp [hdiag 0, h00, hcol0 1 (by decide), hcol0 2 (by decide),
    hcol0 3 (by decide), hcol0 4 (by decide)]

private lemma det_antidiag_five (d : ℝ) :
    Matrix.det (![![0, 0, 0, 0, (1 : ℝ)],
       ![0, 0, 0, 1, 0],
       ![0, 0, d, 0, 0],
       ![0, 1, 0, 0, 0],
       ![1, 0, 0, 0, 0]] : Matrix (Fin 5) (Fin 5) ℝ) = d := by
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![0, 0, 0, 0, (1 : ℝ)],
      ![0, 0, 0, 1, 0],
      ![0, 0, d, 0, 0],
      ![0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0]]
  change A.det = d
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have h0 : A 0 0 = 0 := rfl
  have h1 : A 0 1 = 0 := rfl
  have h2 : A 0 2 = 0 := rfl
  have h3 : A 0 3 = 0 := rfl
  have h4 : A 0 4 = 1 := rfl
  simp only [h0, h1, h2, h3, h4, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [A, Fin.succAbove]
  ring

/-! ### Part 1: Real rank 2 ($\operatorname{SO}(Q, \mathbb{R}) \cong \operatorname{SO}(3,2)$) -/

private lemma real_rank_two :
    ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.det ≠ 0 ∧ Pᵀ * qMatR * P = stdMat := by
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![1, 0, 0, 0, 0],
      ![0, 1 / 2, 0, 1 / 2, 0],
      ![0, 0, 1, 0, 0],
      ![0, 1 / (2 * s), 0, -1 / (2 * s), 0],
      ![0, 0, 0, 0, 1]]
  refine ⟨P, ?_, ?_⟩
  · have hdet : P.det = -1 / (2 * s) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
      have h0 : P 0 0 = 1 := rfl
      have h1 : P 0 1 = 0 := rfl
      have h2 : P 0 2 = 0 := rfl
      have h3 : P 0 3 = 0 := rfl
      have h4 : P 0 4 = 0 := rfl
      simp only [h0, h1, h2, h3, h4, zero_mul, mul_zero, add_zero, one_mul, mul_one,
        pow_zero, Fin.val_zero, Fin.succAbove_zero]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
      simp [P, Fin.succAbove]
      field_simp [hs_ne]
      ring
    rw [hdet]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs_ne)
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, qMatR, Matrix.map_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [P, qMat, stdMat] <;>
      (field_simp [hs_ne]; linarith [hs_sq])

/-! ### Part 2: $\mathbb{Q}$-rank is exactly $1$ -/

private lemma anisotropic_ternary_int (a b c : ℤ) (h : a ^ 2 + b ^ 2 = 3 * c ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  suffices ∀ n : ℕ, ∀ a b c : ℤ,
      a.natAbs + b.natAbs + c.natAbs ≤ n → a ^ 2 + b ^ 2 = 3 * c ^ 2 →
      a = 0 ∧ b = 0 ∧ c = 0 from
    this (a.natAbs + b.natAbs + c.natAbs) a b c le_rfl h
  intro n
  induction n with
  | zero =>
    intro a b c hle _
    have hsum0 : a.natAbs + b.natAbs + c.natAbs = 0 := Nat.le_zero.mp hle
    have hab0 : a.natAbs + b.natAbs = 0 := (Nat.add_eq_zero_iff.mp hsum0).1
    have hc : c.natAbs = 0 := (Nat.add_eq_zero_iff.mp hsum0).2
    have ha : a.natAbs = 0 := (Nat.add_eq_zero_iff.mp hab0).1
    have hb : b.natAbs = 0 := (Nat.add_eq_zero_iff.mp hab0).2
    exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb, Int.natAbs_eq_zero.mp hc⟩
  | succ n ih =>
    intro a b c hle heq
    have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := by
      rw [heq]
      exact Int.mul_emod_right 3 (c ^ 2)
    have hmod3 : ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 = 0 := by
      have h1 : (a ^ 2 + b ^ 2) % 3 = ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 := by
        simp [sq, Int.add_emod, Int.mul_emod]
      linarith
    have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
    have ha3 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by norm_num)
    have hb3 : b % 3 < 3 := Int.emod_lt_of_pos b (by norm_num)
    have hab_div : a % 3 = 0 ∧ b % 3 = 0 := by
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by
        rcases eq_or_lt_of_le ha0 with h0 | h0
        · left; linarith
        · right
          rcases eq_or_lt_of_le (show 1 ≤ a % 3 by linarith) with h1 | h1
          · left; linarith
          · right; linarith
      have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by
        rcases eq_or_lt_of_le hb0 with h0 | h0
        · left; linarith
        · right
          rcases eq_or_lt_of_le (show 1 ≤ b % 3 by linarith) with h1 | h1
          · left; linarith
          · right; linarith
      rcases ha_cases with ha' | ha' | ha' <;> rcases hb_cases with hb' | hb' | hb' <;>
        simp [ha', hb'] at hmod3 ⊢
    obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero hab_div.1
    obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero hab_div.2
    have hc_sq : 3 * (a' ^ 2 + b' ^ 2) = c ^ 2 := by linarith
    have hc_mod : (c % 3) ^ 2 % 3 = 0 := by
      have h1 : c ^ 2 % 3 = (c % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
      rw [← h1, ← hc_sq]
      exact Int.mul_emod_right 3 _
    have hc0 : 0 ≤ c % 3 := Int.emod_nonneg c (by norm_num)
    have hc3 : c % 3 < 3 := Int.emod_lt_of_pos c (by norm_num)
    have hc_div : c % 3 = 0 := by
      have hc_cases : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by
        rcases eq_or_lt_of_le hc0 with h0 | h0
        · left; linarith
        · right
          rcases eq_or_lt_of_le (show 1 ≤ c % 3 by linarith) with h1 | h1
          · left; linarith
          · right; linarith
      rcases hc_cases with hc' | hc' | hc' <;> simp [hc'] at hc_mod ⊢
    obtain ⟨c', rfl⟩ := Int.dvd_of_emod_eq_zero hc_div
    have heq' : a' ^ 2 + b' ^ 2 = 3 * c' ^ 2 := by linarith
    have hnat : (3 * a').natAbs + (3 * b').natAbs + (3 * c').natAbs =
        3 * (a'.natAbs + b'.natAbs + c'.natAbs) := by
      simp [Int.natAbs_mul]
      ring
    by_cases hzero : a'.natAbs + b'.natAbs + c'.natAbs = 0
    · have hab0 : a'.natAbs + b'.natAbs = 0 := (Nat.add_eq_zero_iff.mp hzero).1
      have hc'0 : c' = 0 := Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp hzero).2
      have ha'0 : a' = 0 := Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp hab0).1
      have hb'0 : b' = 0 := Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp hab0).2
      simp [ha'0, hb'0, hc'0]
    · have hle' : a'.natAbs + b'.natAbs + c'.natAbs ≤ n := by
        rw [hnat] at hle
        have hpos : 1 ≤ a'.natAbs + b'.natAbs + c'.natAbs := Nat.pos_of_ne_zero hzero
        linarith
      obtain ⟨ha'0, hb'0, hc'0⟩ := ih a' b' c' hle' heq'
      simp [ha'0, hb'0, hc'0]

private lemma anisotropic_ternary_rat (x y z : ℚ) (h : x ^ 2 + y ^ 2 - 3 * z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  let a : ℤ := x.num * y.den * z.den
  let b : ℤ := y.num * x.den * z.den
  let c : ℤ := z.num * x.den * y.den
  have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_pos.ne'
  have hzd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_pos.ne'
  have hq : ((a ^ 2 + b ^ 2 : ℤ) : ℚ) = ((3 * c ^ 2 : ℤ) : ℚ) := by
    have hx : x = x.num / x.den := (Rat.num_div_den x).symm
    have hy : y = y.num / y.den := (Rat.num_div_den y).symm
    have hz : z = z.num / z.den := (Rat.num_div_den z).symm
    rw [hx, hy, hz] at h
    push_cast [a, b, c]
    field_simp [hxd, hyd, hzd] at h ⊢
    linarith
  have hint : a ^ 2 + b ^ 2 = 3 * c ^ 2 := by exact_mod_cast hq
  obtain ⟨ha, hb, hc⟩ := anisotropic_ternary_int a b c hint
  have hxdZ : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_pos.ne'
  have hydZ : (y.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr y.den_pos.ne'
  have hzdZ : (z.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr z.den_pos.ne'
  have hxnum : x.num = 0 := by
    have h1 : x.num * (y.den * z.den : ℤ) = 0 := by
      have : x.num * (y.den * z.den : ℤ) = a := by ring
      rw [this, ha]
    exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hydZ hzdZ)
  have hynum : y.num = 0 := by
    have h1 : y.num * (x.den * z.den : ℤ) = 0 := by
      have : y.num * (x.den * z.den : ℤ) = b := by ring
      rw [this, hb]
    exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hxdZ hzdZ)
  have hznum : z.num = 0 := by
    have h1 : z.num * (x.den * y.den : ℤ) = 0 := by
      have : z.num * (x.den * y.den : ℤ) = c := by ring
      rw [this, hc]
    exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hxdZ hydZ)
  exact ⟨Rat.num_eq_zero.mp hxnum, Rat.num_eq_zero.mp hynum, Rat.num_eq_zero.mp hznum⟩

private lemma qFormQ_eval (w : Fin 5 → ℚ) :
    dotProduct w (qMatQ.mulVec w) = 2 * (w 0 * w 4 + w 1 ^ 2 + w 2 ^ 2 - 3 * w 3 ^ 2) := by
  simp only [dotProduct, mulVec, qMatQ, Matrix.map_apply, Fin.sum_univ_five]
  simp [qMat]
  ring

private lemma rat_isotropic_exists :
    ∃ v : Fin 5 → ℚ, v ≠ 0 ∧ dotProduct v (qMatQ.mulVec v) = 0 := by
  refine ⟨![1, 0, 0, 0, 0], ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · rw [qFormQ_eval]
    simp

private lemma rat_no_2d_isotropic :
    ¬ ∃ u v : Fin 5 → ℚ, LinearIndependent ℚ ![u, v] ∧
      ∀ a b : ℚ, dotProduct (a • u + b • v) (qMatQ.mulVec (a • u + b • v)) = 0 := by
  rintro ⟨u, v, hli, hiso⟩
  have hli_pair : ∀ a b : ℚ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hsum : ∑ i : Fin 2, (![a, b] i) • (![u, v] i) = 0 := by
      simpa [Fin.sum_univ_two] using hab
    have h0 := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
    exact ⟨h0 0, h0 1⟩
  have hzero_coord0 : ∀ w : Fin 5 → ℚ, w 0 = 0 → dotProduct w (qMatQ.mulVec w) = 0 →
      w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
    intro w hw0 hqw
    rw [qFormQ_eval, hw0] at hqw
    apply anisotropic_ternary_rat (w 1) (w 2) (w 3)
    linarith
  by_cases huv0 : u 0 = 0 ∧ v 0 = 0
  · obtain ⟨hu1, hu2, hu3⟩ := hzero_coord0 u huv0.1 (by simpa using hiso 1 0)
    obtain ⟨hv1, hv2, hv3⟩ := hzero_coord0 v huv0.2 (by simpa using hiso 0 1)
    have hdep : v 4 • u + (-u 4) • v = 0 := by
      ext i
      fin_cases i <;> simp [huv0.1, huv0.2, hu1, hu2, hu3, hv1, hv2, hv3]; ring
    obtain ⟨_, hu4⟩ := hli_pair (v 4) (-u 4) hdep
    have hu_zero : u = 0 := by
      ext i
      fin_cases i <;> simp [huv0.1, hu1, hu2, hu3, neg_eq_zero.mp hu4]
    exact one_ne_zero (hli_pair 1 0 (by simp [hu_zero])).1
  · let w : Fin 5 → ℚ := v 0 • u + (-u 0) • v
    have hw0 : w 0 = 0 := by simp [w]; ring
    have hqw : dotProduct w (qMatQ.mulVec w) = 0 := hiso (v 0) (-u 0)
    obtain ⟨hw1, hw2, hw3⟩ := hzero_coord0 w hw0 hqw
    have hw_ne : w ≠ 0 := by
      intro hwz
      obtain ⟨hv0, hu0⟩ := hli_pair (v 0) (-u 0) hwz
      exact huv0 ⟨neg_eq_zero.mp hu0, hv0⟩
    have hw4 : w 4 ≠ 0 := by
      intro h4
      apply hw_ne
      ext i
      fin_cases i <;> simp [hw0, hw1, hw2, hw3, h4]
    have hcontra : ∀ a b : ℚ, (a • u + b • v) 0 = 0 := by
      intro a b
      let z : Fin 5 → ℚ := a • u + b • v
      have h1 : dotProduct z (qMatQ.mulVec z) = 0 := hiso a b
      have h2 := hiso (a + v 0) (b + -u 0)
      have hsum : (a + v 0) • u + (b + -u 0) • v = z + w := by
        ext i; simp [z, w]; ring
      rw [hsum, qFormQ_eval] at h2
      rw [qFormQ_eval] at h1
      have hcross : z 0 * w 4 = 0 := by
        simp only [Pi.add_apply, hw0, hw1, hw2, hw3, add_zero] at h2
        linarith
      exact (mul_eq_zero.mp hcross).resolve_right hw4
    have hu0 : u 0 = 0 := by simpa using hcontra 1 0
    have hv0 : v 0 = 0 := by simpa using hcontra 0 1
    exact huv0 ⟨hu0, hv0⟩

/-! ### Part 3: Minimal $\mathbb{Q}$-parabolic unipotent radical $U_{\mathbb{Q}} \cong \mathbb{R}^3$ -/

private lemma uQ_orth_det_unip (a b c : ℝ) :
    (uQ a b c)ᵀ * qMatR * uQ a b c = qMatR ∧ (uQ a b c).det = 1 ∧ (uQ a b c - 1) ^ 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, qMatR, Matrix.map_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [uQ, qMat] <;> ring
  · apply det_upper_unit_five
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  · let N : Matrix (Fin 5) (Fin 5) ℝ :=
      ![![0, -2 * a, -2 * b, 6 * c, -a ^ 2 - b ^ 2 + 3 * c ^ 2],
        ![0, 0, 0, 0, a],
        ![0, 0, 0, 0, b],
        ![0, 0, 0, 0, c],
        ![0, 0, 0, 0, 0]]
    have hN : uQ a b c - 1 = N := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [uQ, N]
    rw [hN, pow_succ, pow_two]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [N]

private lemma uQ_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    uQ a₁ b₁ c₁ * uQ a₂ b₂ c₂ = uQ (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [uQ] <;> ring

private lemma uQ_int_iff (a b c : ℝ) :
    (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
      M.map (Int.castRingHom ℝ) = uQ a b c) ↔
    (∃ m n k : ℤ, a = m ∧ b = n ∧ c = k) := by
  constructor
  · rintro ⟨M, _, _, hM⟩
    refine ⟨M 1 4, M 2 4, M 3 4, ?_, ?_, ?_⟩
    · have h := congr_fun (congr_fun hM 1) 4; simpa [uQ, Matrix.map_apply] using h.symm
    · have h := congr_fun (congr_fun hM 2) 4; simpa [uQ, Matrix.map_apply] using h.symm
    · have h := congr_fun (congr_fun hM 3) 4; simpa [uQ, Matrix.map_apply] using h.symm
  · rintro ⟨m, n, k, rfl, rfl, rfl⟩
    let M : Matrix (Fin 5) (Fin 5) ℤ :=
      ![![1, -2 * m, -2 * n, 6 * k, -m ^ 2 - n ^ 2 + 3 * k ^ 2],
        ![0, 1, 0, 0, m],
        ![0, 0, 1, 0, n],
        ![0, 0, 0, 1, k],
        ![0, 0, 0, 0, 1]]
    refine ⟨M, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;> simp [M, qMat] <;> ring
    · apply det_upper_unit_five
      · intro i; fin_cases i <;> rfl
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
    · ext i j
      simp only [Matrix.map_apply]
      fin_cases i <;> fin_cases j <;> simp [M, uQ]

private lemma uQ_nontrivial : uQ 1 0 0 ≠ 1 := by
  intro h
  have h14 := congr_fun (congr_fun h 1) 4
  simp [uQ] at h14

/-! ### Part 4: Full real unipotent radical $R_u(P)$ recovers the flag $(L, W)$ -/

private lemma qMatR_symm : qMatRᵀ = qMatR := by
  ext i j
  simp only [Matrix.transpose_apply, qMatR, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [qMat]

private lemma qMatR_det : qMatR.det = 24 := by
  let Q : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![0, 0, 0, 0, (1 : ℝ)],
      ![0, 2, 0, 0, 0],
      ![0, 0, 2, 0, 0],
      ![0, 0, 0, -6, 0],
      ![1, 0, 0, 0, 0]]
  have hq : qMatR = Q := by
    ext i j
    simp only [qMatR, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp [qMat, Q]
  rw [hq, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have h0 : Q 0 0 = 0 := rfl
  have h1 : Q 0 1 = 0 := rfl
  have h2 : Q 0 2 = 0 := rfl
  have h3 : Q 0 3 = 0 := rfl
  have h4 : Q 0 4 = 1 := rfl
  simp only [h0, h1, h2, h3, h4, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Q, Fin.succAbove]
  norm_num

private lemma bForm_symm (x y : Fin 5 → ℝ) :
    dotProduct x (qMatR.mulVec y) = dotProduct y (qMatR.mulVec x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, qMatR_symm, dotProduct_comm]

private lemma exists_dual_vectors_fin5 (r₁ r₂ : Fin 5 → ℝ)
    (hli : LinearIndependent ℝ ![r₁, r₂]) :
    ∃ y₅ y₄ : Fin 5 → ℝ,
      dotProduct r₁ y₅ = 1 ∧ dotProduct r₂ y₅ = 0 ∧
      dotProduct r₁ y₄ = 0 ∧ dotProduct r₂ y₄ = 1 := by
  let φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![dotProduct r₁ x, dotProduct r₂ x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : Module.finrank ℝ (LinearMap.range φ) < 2 := by
      have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      simpa using h1
    obtain ⟨w, hw_ne, hw_orth⟩ :
        ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ z ∈ LinearMap.range φ, dotProduct w z = 0 := by
      let b := Module.finBasis ℝ (LinearMap.range φ)
      let ψ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ (LinearMap.range φ)) → ℝ) :=
        { toFun := fun v i => dotProduct v (b i).1
          map_add' := fun x y => by ext i; simp [add_dotProduct]
          map_smul' := fun c x => by ext i; simp [smul_dotProduct] }
      have hker : LinearMap.ker ψ ≠ ⊥ := by
        intro hbot
        have h1 := LinearMap.finrank_range_add_finrank_ker ψ
        have h2 : Module.finrank ℝ (LinearMap.range ψ) ≤ Module.finrank ℝ (LinearMap.range φ) := by
          simpa using Submodule.finrank_le (LinearMap.range ψ)
        rw [hbot, finrank_bot, add_zero] at h1
        simp at h1
        linarith
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      refine ⟨w, hw_ne, fun z hz => ?_⟩
      have hsum : ∑ i, b.repr ⟨z, hz⟩ i • (b i).1 = z := by
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
          congr_arg Subtype.val (b.sum_repr ⟨z, hz⟩)
      rw [← hsum, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hi : dotProduct w (b i).1 = 0 := congr_fun (LinearMap.mem_ker.mp hw_mem) i
      rw [hi, mul_zero]
    have hcomb : w 0 • r₁ + w 1 • r₂ = 0 := by
      ext j
      have hj := hw_orth (φ (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      simp [φ, dotProduct, Fin.sum_univ_two, Pi.single_apply] at hj ⊢
      linarith
    have hsum : ∑ i : Fin 2, w i • (![r₁, r₂] i) = 0 := by
      simpa [Fin.sum_univ_two] using hcomb
    have h0 := Fintype.linearIndependent_iff.mp hli w hsum
    exact hw_ne (funext h0)
  obtain ⟨y₅, hy₅⟩ := hsurj ![1, 0]
  obtain ⟨y₄, hy₄⟩ := hsurj ![0, 1]
  refine ⟨y₅, y₄, ?_, ?_, ?_, ?_⟩
  · simpa [φ] using congr_fun hy₅ 0
  · simpa [φ] using congr_fun hy₅ 1
  · simpa [φ] using congr_fun hy₄ 0
  · simpa [φ] using congr_fun hy₄ 1

private lemma witt_gram_eq (v₁ v₂ v₃ v₄ v₅ : Fin 5 → ℝ)
    (h11 : dotProduct v₁ (qMatR.mulVec v₁) = 0)
    (h12 : dotProduct v₁ (qMatR.mulVec v₂) = 0)
    (h13 : dotProduct v₁ (qMatR.mulVec v₃) = 0)
    (h14 : dotProduct v₁ (qMatR.mulVec v₄) = 0)
    (h15 : dotProduct v₁ (qMatR.mulVec v₅) = 1)
    (h21 : dotProduct v₂ (qMatR.mulVec v₁) = 0)
    (h22 : dotProduct v₂ (qMatR.mulVec v₂) = 0)
    (h23 : dotProduct v₂ (qMatR.mulVec v₃) = 0)
    (h24 : dotProduct v₂ (qMatR.mulVec v₄) = 1)
    (h25 : dotProduct v₂ (qMatR.mulVec v₅) = 0)
    (h33 : dotProduct v₃ (qMatR.mulVec v₃) = 2)
    (h43 : dotProduct v₄ (qMatR.mulVec v₃) = 0)
    (h53 : dotProduct v₅ (qMatR.mulVec v₃) = 0)
    (h44 : dotProduct v₄ (qMatR.mulVec v₄) = 0)
    (h45 : dotProduct v₄ (qMatR.mulVec v₅) = 0)
    (h55 : dotProduct v₅ (qMatR.mulVec v₅) = 0) :
    let cols : Fin 5 → Fin 5 → ℝ := ![v₁, v₂, v₃, v₄, v₅]
    let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => cols j i)
    Mᵀ * qMatR * M = stdMat := by
  intro cols M
  ext i j
  have hij : (Mᵀ * qMatR * M) i j = dotProduct (cols i) (qMatR.mulVec (cols j)) := by
    simp [M, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Fin.sum_univ_five]
    ring
  rw [hij]
  fin_cases i <;> fin_cases j <;>
    dsimp only [cols, stdMat]
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · rw [bForm_symm]; exact h13
  · rw [bForm_symm]; exact h23
  · exact h33
  · rw [bForm_symm]; exact h43
  · rw [bForm_symm]; exact h53
  · rw [bForm_symm]; exact h14
  · rw [bForm_symm]; exact h24
  · exact h43
  · exact h44
  · exact h45
  · rw [bForm_symm]; exact h15
  · rw [bForm_symm]; exact h25
  · exact h53
  · rw [bForm_symm]; exact h45
  · exact h55

private lemma exists_witt_basis (v₁ v₂ : Fin 5 → ℝ)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hiso : ∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) :
    ∃ M : Matrix (Fin 5) (Fin 5) ℝ, M.det ≠ 0 ∧ Mᵀ * qMatR * M = stdMat ∧
      (∀ i, M i 0 = v₁ i) ∧ (∀ i, M i 1 = v₂ i) := by
  have h11 : dotProduct v₁ (qMatR.mulVec v₁) = 0 := by simpa using hiso 1 0
  have h22 : dotProduct v₂ (qMatR.mulVec v₂) = 0 := by simpa using hiso 0 1
  have h12 : dotProduct v₁ (qMatR.mulVec v₂) = 0 := by
    have h := hiso 1 1
    simp only [one_smul, mulVec_add, add_dotProduct, dotProduct_add] at h
    rw [bForm_symm v₂ v₁, h11, h22] at h
    linarith
  have h21 : dotProduct v₂ (qMatR.mulVec v₁) = 0 := by rw [bForm_symm, h12]
  have hq_inv : IsUnit qMatR.det := by rw [qMatR_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hli_r : LinearIndependent ℝ ![qMatR.mulVec v₁, qMatR.mulVec v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : qMatR.mulVec (∑ i : Fin 2, g i • ![v₁, v₂] i) = 0 := by
      simpa [Fin.sum_univ_two, mulVec_add, mulVec_smul] using hg
    have hzero : ∑ i : Fin 2, g i • ![v₁, v₂] i = 0 := by
      have := congr_arg qMatR⁻¹.mulVec hg'
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hq_inv] using this
    exact Fintype.linearIndependent_iff.mp hli g hzero
  obtain ⟨y₅, y₄, hy51, hy52, hy41, hy42⟩ :=
    exists_dual_vectors_fin5 (qMatR.mulVec v₁) (qMatR.mulVec v₂) hli_r
  have hb1y5 : dotProduct v₁ (qMatR.mulVec y₅) = 1 := by rw [bForm_symm, dotProduct_comm]; exact hy51
  have hb2y5 : dotProduct v₂ (qMatR.mulVec y₅) = 0 := by rw [bForm_symm, dotProduct_comm]; exact hy52
  have hb1y4 : dotProduct v₁ (qMatR.mulVec y₄) = 0 := by rw [bForm_symm, dotProduct_comm]; exact hy41
  have hb2y4 : dotProduct v₂ (qMatR.mulVec y₄) = 1 := by rw [bForm_symm, dotProduct_comm]; exact hy42
  let v₅ : Fin 5 → ℝ := y₅ - (dotProduct y₅ (qMatR.mulVec y₅) / 2) • v₁
  have hb15 : dotProduct v₁ (qMatR.mulVec v₅) = 1 := by
    simp [v₅, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hb1y5, h11]
  have hb25 : dotProduct v₂ (qMatR.mulVec v₅) = 0 := by
    simp [v₅, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hb2y5, h21]
  have hb55 : dotProduct v₅ (qMatR.mulVec v₅) = 0 := by
    simp only [v₅, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [bForm_symm y₅ v₁, hb1y5, h11]
    ring
  let v₄ : Fin 5 → ℝ :=
    y₄ - dotProduct y₄ (qMatR.mulVec v₅) • v₁ - (dotProduct y₄ (qMatR.mulVec y₄) / 2) • v₂
  have hb14 : dotProduct v₁ (qMatR.mulVec v₄) = 0 := by
    simp [v₄, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hb1y4, h11, h12]
  have hb24 : dotProduct v₂ (qMatR.mulVec v₄) = 1 := by
    simp [v₄, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hb2y4, h21, h22]
  have hb45 : dotProduct v₄ (qMatR.mulVec v₅) = 0 := by
    simp only [v₄, sub_dotProduct, smul_dotProduct, smul_eq_mul, hb15, hb25]
    ring
  have hb44 : dotProduct v₄ (qMatR.mulVec v₄) = 0 := by
    simp only [v₄, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [bForm_symm y₄ v₁, bForm_symm y₄ v₂, hb1y4, hb2y4, h11, h12, h21, h22]
    ring
  let ψ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x =>
        ![dotProduct v₁ (qMatR.mulVec x), dotProduct v₂ (qMatR.mulVec x),
          dotProduct v₄ (qMatR.mulVec x), dotProduct v₅ (qMatR.mulVec x)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mulVec_add, dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mulVec_smul, dotProduct_smul] }
  have hker : LinearMap.ker ψ ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have h2 : Module.finrank ℝ (LinearMap.range ψ) ≤ 4 := by
      simpa using Submodule.finrank_le (LinearMap.range ψ)
    rw [hbot, finrank_bot, add_zero] at h1
    simp at h1
    linarith
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hb1z : dotProduct v₁ (qMatR.mulVec z) = 0 := congr_fun (LinearMap.mem_ker.mp hz_mem) 0
  have hb2z : dotProduct v₂ (qMatR.mulVec z) = 0 := congr_fun (LinearMap.mem_ker.mp hz_mem) 1
  have hb4z : dotProduct v₄ (qMatR.mulVec z) = 0 := congr_fun (LinearMap.mem_ker.mp hz_mem) 2
  have hb5z : dotProduct v₅ (qMatR.mulVec z) = 0 := congr_fun (LinearMap.mem_ker.mp hz_mem) 3
  let cols0 : Fin 5 → Fin 5 → ℝ := ![v₁, v₂, z, v₄, v₅]
  let M₀ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => cols0 j i)
  have hM0_gram : M₀ᵀ * qMatR * M₀ =
      (![![0, 0, 0, 0, 1],
         ![0, 0, 0, 1, 0],
         ![0, 0, dotProduct z (qMatR.mulVec z), 0, 0],
         ![0, 1, 0, 0, 0],
         ![1, 0, 0, 0, 0]] : Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i j
    have hij : (M₀ᵀ * qMatR * M₀) i j = dotProduct (cols0 i) (qMatR.mulVec (cols0 j)) := by
      simp [M₀, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Fin.sum_univ_five]
      ring
    rw [hij]
    fin_cases i <;> fin_cases j <;>
      simp [cols0, h11, h12, h21, h22, hb14, hb15, hb24, hb25, hb44, hb45, hb55,
        hb1z, hb2z, hb4z, hb5z,
        bForm_symm v₄ v₁, bForm_symm v₅ v₁, bForm_symm v₄ v₂, bForm_symm v₅ v₂,
        bForm_symm v₅ v₄, bForm_symm z v₁, bForm_symm z v₂, bForm_symm z v₄, bForm_symm z v₅]
  have hM0_det_ne : M₀.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlin : c 0 • v₁ + c 1 • v₂ + c 2 • z + c 3 • v₄ + c 4 • v₅ = 0 := by
      ext i
      have hi := congr_fun hc_mul i
      simpa [M₀, cols0, mulVec, dotProduct, Fin.sum_univ_five, mul_comm] using hi
    have hc4 : c 4 = 0 := by
      have h := congr_arg (fun x => dotProduct v₁ (qMatR.mulVec x)) hlin
      simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h11, h12, hb1z, hb14, hb15] at h
      exact h
    have hc3 : c 3 = 0 := by
      have h := congr_arg (fun x => dotProduct v₂ (qMatR.mulVec x)) hlin
      simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h21, h22, hb2z, hb24, hb25] at h
      exact h
    have hc0 : c 0 = 0 := by
      have h := congr_arg (fun x => dotProduct v₅ (qMatR.mulVec x)) hlin
      simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
        bForm_symm v₅ v₁, bForm_symm v₅ v₂, bForm_symm v₅ v₄, hb15, hb25, hb5z, hb45, hb55] at h
      exact h
    have hc1 : c 1 = 0 := by
      have h := congr_arg (fun x => dotProduct v₄ (qMatR.mulVec x)) hlin
      simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
        bForm_symm v₄ v₁, bForm_symm v₄ v₂, hb14, hb24, hb4z, hb44, hb45] at h
      exact h
    have hc2 : c 2 = 0 := by
      simp [hc0, hc1, hc3, hc4] at hlin
      exact hlin.resolve_right hz_ne
    apply hc_ne
    ext i
    fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4]
  have hzz_pos : 0 < dotProduct z (qMatR.mulVec z) := by
    have hdet_eq : (M₀ᵀ * qMatR * M₀).det = dotProduct z (qMatR.mulVec z) := by
      rw [hM0_gram]
      exact det_antidiag_five (dotProduct z (qMatR.mulVec z))
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, qMatR_det] at hdet_eq
    nlinarith [sq_pos_of_ne_zero hM0_det_ne]
  let α : ℝ := Real.sqrt (2 / dotProduct z (qMatR.mulVec z))
  have hα_sq : α ^ 2 = 2 / dotProduct z (qMatR.mulVec z) :=
    Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hzz_pos))
  let v₃ : Fin 5 → ℝ := α • z
  let cols : Fin 5 → Fin 5 → ℝ := ![v₁, v₂, v₃, v₄, v₅]
  let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => cols j i)
  have h33 : dotProduct v₃ (qMatR.mulVec v₃) = 2 := by
    simp only [v₃, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hne : dotProduct z (qMatR.mulVec z) ≠ 0 := ne_of_gt hzz_pos
    calc α * (α * dotProduct z (qMatR.mulVec z))
        = α ^ 2 * dotProduct z (qMatR.mulVec z) := by ring
      _ = (2 / dotProduct z (qMatR.mulVec z)) * dotProduct z (qMatR.mulVec z) := by rw [hα_sq]
      _ = 2 := div_mul_cancel₀ 2 hne
  have h13 : dotProduct v₁ (qMatR.mulVec v₃) = 0 := by simp [v₃, mulVec_smul, dotProduct_smul, hb1z]
  have h23 : dotProduct v₂ (qMatR.mulVec v₃) = 0 := by simp [v₃, mulVec_smul, dotProduct_smul, hb2z]
  have h43 : dotProduct v₄ (qMatR.mulVec v₃) = 0 := by simp [v₃, mulVec_smul, dotProduct_smul, hb4z]
  have h53 : dotProduct v₅ (qMatR.mulVec v₃) = 0 := by simp [v₃, mulVec_smul, dotProduct_smul, hb5z]
  have hM_gram : Mᵀ * qMatR * M = stdMat :=
    witt_gram_eq v₁ v₂ v₃ v₄ v₅ h11 h12 h13 hb14 hb15 h21 h22 h23 hb24 hb25 h33 h43 h53 hb44 hb45 hb55
  have hM_det : M.det ≠ 0 := by
    intro h0
    have hstd : stdMat.det = 2 := det_antidiag_five 2
    have h1 := congr_arg Matrix.det hM_gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, hstd] at h1
    norm_num at h1
  exact ⟨M, hM_det, hM_gram, fun _ => rfl, fun _ => rfl⟩

private def uStdA : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, -1],
    ![0, 0, 0, 0, 1]]

private def uStdD : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1, 0, 0, 0, 0],
    ![0, 1, 2, -1, 0],
    ![0, 0, 1, -1, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

private lemma conj_in_minParabolicUnip (v₁ v₂ : Fin 5 → ℝ)
    (M U : Matrix (Fin 5) (Fin 5) ℝ)
    (hMdet : M.det ≠ 0) (hMgram : Mᵀ * qMatR * M = stdMat)
    (hM0 : ∀ i, M i 0 = v₁ i) (hM1 : ∀ i, M i 1 = v₂ i)
    (hUorth : Uᵀ * stdMat * U = stdMat) (hUdet : U.det = 1)
    (hUstrict : ∀ i j : Fin 5, (i = j → U i j = 1) ∧ (j < i → U i j = 0)) :
    M * U * M⁻¹ ∈ minParabolicUnip v₁ v₂ := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMu
  have hq : qMatR = (M⁻¹)ᵀ * stdMat * M⁻¹ := by
    calc qMatR = 1ᵀ * qMatR * 1 := by simp
      _ = (M * M⁻¹)ᵀ * qMatR * (M * M⁻¹) := by rw [hMM]
      _ = (M⁻¹)ᵀ * (Mᵀ * qMatR * M) * M⁻¹ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M⁻¹)ᵀ * stdMat * M⁻¹ := by rw [hMgram]
  have hMe0 : M.mulVec (Pi.single 0 1) = v₁ := by
    ext i; simp [mulVec, dotProduct, Pi.single_apply, hM0]
  have hMe1 : M.mulVec (Pi.single 1 1) = v₂ := by
    ext i; simp [mulVec, dotProduct, Pi.single_apply, hM1]
  have hB_pull : ∀ a b : Fin 5 → ℝ,
      dotProduct (M.mulVec a) (qMatR.mulVec (M.mulVec b)) = dotProduct a (stdMat.mulVec b) := by
    intro a b
    rw [mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← Matrix.mul_assoc, hMgram,
      ← dotProduct_mulVec]
  have hUM : ∀ x : Fin 5 → ℝ,
      (M * U * M⁻¹).mulVec x - x = M.mulVec ((U - 1).mulVec (M⁻¹.mulVec x)) := by
    intro x
    calc (M * U * M⁻¹).mulVec x - x
        = M.mulVec (U.mulVec (M⁻¹.mulVec x)) - M.mulVec (M⁻¹.mulVec x) := by
          simp [mulVec_mulVec, Matrix.mul_assoc, hMM]
      _ = M.mulVec (U.mulVec (M⁻¹.mulVec x) - M⁻¹.mulVec x) := (mulVec_sub M _ _).symm
      _ = M.mulVec ((U - 1).mulVec (M⁻¹.mulVec x)) := by rw [sub_mulVec, one_mulVec]
  have hU_sub : ∀ y : Fin 5 → ℝ, ∀ i : Fin 5,
      ((U - 1).mulVec y) i = ∑ j : Fin 5, if i < j then U i j * y j else 0 := by
    intro y i
    simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, ne_of_lt hij]
    · simp [(hUstrict i i).1 rfl]
    · simp [not_lt.mpr (le_of_lt hij), ne_of_gt hij, (hUstrict i j).2 hij]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (M * U * M⁻¹)ᵀ * qMatR * (M * U * M⁻¹)
        = (M⁻¹)ᵀ * Uᵀ * Mᵀ * qMatR * M * U * M⁻¹ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M⁻¹)ᵀ * (Uᵀ * (Mᵀ * qMatR * M) * U) * M⁻¹ := by
          simp [Matrix.mul_assoc]
      _ = (M⁻¹)ᵀ * stdMat * M⁻¹ := by rw [hMgram, hUorth]
      _ = qMatR := hq.symm
  · rw [Matrix.det_mul, Matrix.det_mul, hUdet, mul_one, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', mul_inv_cancel₀ hMdet]
  · rw [← hMe0, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hM'M, Matrix.mul_one]
    have hUe0 : U.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
      ext i
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      fin_cases i
      · exact (hUstrict 0 0).1 rfl
      · exact (hUstrict 1 0).2 (by decide)
      · exact (hUstrict 2 0).2 (by decide)
      · exact (hUstrict 3 0).2 (by decide)
      · exact (hUstrict 4 0).2 (by decide)
    rw [← mulVec_mulVec, hUe0]
  · refine ⟨U 0 1, ?_⟩
    rw [← hMe1, hUM, mulVec_mulVec (Pi.single 1 1), hM'M, one_mulVec, ← hMe0, ← mulVec_smul]
    congr 1
    ext i
    rw [hU_sub]
    fin_cases i <;> simp [Fin.sum_univ_five, Pi.single_apply]
  · intro w hw1 hw2
    let y : Fin 5 → ℝ := M⁻¹.mulVec w
    have hMy : M.mulVec y = w := by simp [y, mulVec_mulVec, hMM]
    have hy4 : y 4 = 0 := by
      have h := hB_pull (Pi.single 0 1) y
      rw [hMe0, hMy, hw1] at h
      simpa [stdMat, dotProduct, mulVec, Fin.sum_univ_five, Pi.single_apply] using h.symm
    have hy3 : y 3 = 0 := by
      have h := hB_pull (Pi.single 1 1) y
      rw [hMe1, hMy, hw2] at h
      simpa [stdMat, dotProduct, mulVec, Fin.sum_univ_five, Pi.single_apply] using h.symm
    refine ⟨((U - 1).mulVec y) 0, ((U - 1).mulVec y) 1, ?_⟩
    rw [hUM, ← hMe0, ← hMe1, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]
    congr 1
    ext i
    change ((U - 1).mulVec y) i = _
    fin_cases i
    · simp
    · simp
    · rw [hU_sub]; simp [Fin.sum_univ_five, hy3, hy4]
    · rw [hU_sub]; simp [Fin.sum_univ_five, hy4]
    · rw [hU_sub]; simp [Fin.sum_univ_five]
  · intro x hx1
    let y : Fin 5 → ℝ := M⁻¹.mulVec x
    have hMy : M.mulVec y = x := by simp [y, mulVec_mulVec, hMM]
    have hy4 : y 4 = 0 := by
      have h := hB_pull (Pi.single 0 1) y
      rw [hMe0, hMy, hx1] at h
      simpa [stdMat, dotProduct, mulVec, Fin.sum_univ_five, Pi.single_apply] using h.symm
    constructor
    · rw [hUM, ← hMe0, hB_pull]
      have h4 : ((U - 1).mulVec y) 4 = 0 := by rw [hU_sub]; simp [Fin.sum_univ_five]
      change dotProduct (Pi.single 0 1) (stdMat.mulVec ((U - 1).mulVec y)) = 0
      simpa [stdMat, dotProduct, mulVec, Fin.sum_univ_five, Pi.single_apply] using h4
    · rw [hUM, ← hMe1, hB_pull]
      have h3 : ((U - 1).mulVec y) 3 = 0 := by rw [hU_sub]; simp [Fin.sum_univ_five, hy4]
      change dotProduct (Pi.single 1 1) (stdMat.mulVec ((U - 1).mulVec y)) = 0
      simpa [stdMat, dotProduct, mulVec, Fin.sum_univ_five, Pi.single_apply] using h3
  · intro x
    rw [hUM, ← hMe0, hB_pull]
    have h4 : ((U - 1).mulVec (M⁻¹.mulVec x)) 4 = 0 := by rw [hU_sub]; simp [Fin.sum_univ_five]
    simpa [stdMat, dotProduct, mulVec, Fin.sum_univ_five, Pi.single_apply] using h4

private lemma minParabolicUnip_recovers_flag (v₁ v₂ : Fin 5 → ℝ)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hiso : ∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) :
    (∀ x : Fin 5 → ℝ, (∀ g ∈ minParabolicUnip v₁ v₂, g.mulVec x = x) ↔
      ∃ c : ℝ, x = c • v₁) ∧
    (∀ x : Fin 5 → ℝ,
      (∀ g ∈ minParabolicUnip v₁ v₂, ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
      ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂) := by
  obtain ⟨M, hMdet, hMgram, hM0, hM1⟩ := exists_witt_basis v₁ v₂ hli hiso
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMu
  have hMe0 : M.mulVec (Pi.single 0 1) = v₁ := by
    ext i; simp [mulVec, dotProduct, Pi.single_apply, hM0]
  have hMe1 : M.mulVec (Pi.single 1 1) = v₂ := by
    ext i; simp [mulVec, dotProduct, Pi.single_apply, hM1]
  have hgA : M * uStdA * M⁻¹ ∈ minParabolicUnip v₁ v₂ := by
    apply conj_in_minParabolicUnip v₁ v₂ M uStdA hMdet hMgram hM0 hM1
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;> simp [uStdA, stdMat]
    · apply det_upper_unit_five
      · intro i; fin_cases i <;> rfl
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [uStdA]
  have hgD : M * uStdD * M⁻¹ ∈ minParabolicUnip v₁ v₂ := by
    apply conj_in_minParabolicUnip v₁ v₂ M uStdD hMdet hMgram hM0 hM1
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;> simp [uStdD, stdMat]; norm_num
    · apply det_upper_unit_five
      · intro i; fin_cases i <;> rfl
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [uStdD]
  have hM_inj : Function.Injective M.mulVec := by
    intro a b hab
    have := congr_arg M⁻¹.mulVec hab
    simpa [mulVec_mulVec, hM'M] using this
  constructor
  · intro x
    constructor
    · intro hx
      let y := M⁻¹.mulVec x
      have hMy : M.mulVec y = x := by simp [y, mulVec_mulVec, hMM]
      have hA : uStdA.mulVec y = y := by
        apply hM_inj
        have := hx _ hgA
        simpa [y, mulVec_mulVec, Matrix.mul_assoc, hMM] using this
      have hD : uStdD.mulVec y = y := by
        apply hM_inj
        have := hx _ hgD
        simpa [y, mulVec_mulVec, Matrix.mul_assoc, hMM] using this
      have hy1 : y 1 = 0 := by
        have h := congr_fun hA 0
        simp [uStdA, mulVec, dotProduct, Fin.sum_univ_five] at h; linarith
      have hy4 : y 4 = 0 := by
        have h := congr_fun hA 3
        simp [uStdA, mulVec, dotProduct, Fin.sum_univ_five] at h; linarith
      have hy3 : y 3 = 0 := by
        have h := congr_fun hD 2
        simp [uStdD, mulVec, dotProduct, Fin.sum_univ_five] at h; linarith
      have hy2 : y 2 = 0 := by
        have h := congr_fun hD 1
        simp [uStdD, mulVec, dotProduct, Fin.sum_univ_five, hy3] at h; linarith
      refine ⟨y 0, ?_⟩
      rw [← hMy, ← hMe0, ← mulVec_smul]
      congr 1
      ext i
      fin_cases i <;> simp [hy1, hy2, hy3, hy4]
    · rintro ⟨c, rfl⟩ g hg
      rw [mulVec_smul, hg.2.2.1]
  · intro x
    constructor
    · intro hx
      let y := M⁻¹.mulVec x
      have hMy : M.mulVec y = x := by simp [y, mulVec_mulVec, hMM]
      obtain ⟨cA, hcA⟩ := hx _ hgA
      obtain ⟨cD, hcD⟩ := hx _ hgD
      have hA : uStdA.mulVec y - y = cA • Pi.single 0 1 := by
        apply hM_inj
        rw [mulVec_sub, mulVec_smul, hMe0, hMy]
        simpa [y, mulVec_mulVec, Matrix.mul_assoc, hMM] using hcA
      have hD : uStdD.mulVec y - y = cD • Pi.single 0 1 := by
        apply hM_inj
        rw [mulVec_sub, mulVec_smul, hMe0, hMy]
        simpa [y, mulVec_mulVec, Matrix.mul_assoc, hMM] using hcD
      have hy4 : y 4 = 0 := by
        have h := congr_fun hA 3
        simp [uStdA, mulVec, dotProduct, Fin.sum_univ_five] at h; linarith
      have hy3 : y 3 = 0 := by
        have h := congr_fun hD 2
        simp [uStdD, mulVec, dotProduct, Fin.sum_univ_five] at h; linarith
      have hy2 : y 2 = 0 := by
        have h := congr_fun hD 1
        simp [uStdD, mulVec, dotProduct, Fin.sum_univ_five, hy3] at h; linarith
      refine ⟨y 0, y 1, ?_⟩
      rw [← hMy, ← hMe0, ← hMe1, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]
      congr 1
      ext i
      fin_cases i <;> simp [hy2, hy3, hy4]
    · rintro ⟨c₁, c₂, rfl⟩ g hg
      obtain ⟨c, hc⟩ := hg.2.2.2.1
      refine ⟨c₂ * c, ?_⟩
      rw [mulVec_add, mulVec_smul, mulVec_smul, hg.2.2.1]
      have h1 : c₁ • v₁ + c₂ • g.mulVec v₂ - (c₁ • v₁ + c₂ • v₂) = c₂ • (g.mulVec v₂ - v₂) := by
        ext i; simp; ring
      rw [h1, hc, smul_smul]

/-! ### Part 5: Obstruction for $R_u(P) \cap \operatorname{SO}(Q, \mathbb{Z})$ -/

private lemma rational_solution_space_finrank (S : Set (Fin 5 → ℚ))
    (k : ℕ) (w : Fin k → Fin 5 → ℝ)
    (hw_li : LinearIndependent ℝ w)
    (hw_sol : ∀ j : Fin k, ∀ r ∈ S, dotProduct (fun i => (r i : ℝ)) (w j) = 0) :
    ∃ u : Fin k → Fin 5 → ℚ, LinearIndependent ℚ u ∧
      ∀ j : Fin k, ∀ r ∈ S, dotProduct r (u j) = 0 := by
  let R : Submodule ℚ (Fin 5 → ℚ) := Submodule.span ℚ S
  let m : ℕ := Module.finrank ℚ R
  let bR := Module.finBasis ℚ R
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
  let bC := Module.finBasis ℚ C
  have hmn : m + Module.finrank ℚ C = 5 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq R C
    rw [hC.sup_eq_top, hC.inf_eq_bot] at h
    simpa [m] using h.symm
  let TQ : (Fin 5 → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun x i => dotProduct (bR i).1 x
      map_add' := fun x y => by ext i; simp [dotProduct_add]
      map_smul' := fun c x => by ext i; simp [dotProduct_smul] }
  let TR : (Fin 5 → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => dotProduct (fun t => ((bR i).1 t : ℝ)) x
      map_add' := fun x y => by ext i; simp [dotProduct_add]
      map_smul' := fun c x => by ext i; simp [dotProduct_smul] }
  let e : Fin m ⊕ Fin (Module.finrank ℚ C) ≃ Fin 5 :=
    (Fintype.equivFinOfCardEq (by simp [hmn]))
  let rowQ : Fin 5 → Fin 5 → ℚ := fun i =>
    match e.symm i with
    | Sum.inl p => (bR p).1
    | Sum.inr q => (bC q).1
  let AQ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of rowQ
  have hAQ_det : AQ.det ≠ 0 := by
    intro h0
    have hT0 : AQᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hT0
    have hsum : (∑ p : Fin m, c (e (Sum.inl p)) • (bR p).1) +
        (∑ q : Fin (Module.finrank ℚ C), c (e (Sum.inr q)) • (bC q).1) = 0 := by
      ext j
      have hj : ∑ x : Fin 5, c x * rowQ x j = 0 := by
        have h := congr_fun hc_mul j
        rw [mulVec_transpose] at h
        simpa [AQ, vecMul, dotProduct] using h
      rw [← e.sum_comp (fun x => c x * rowQ x j)] at hj
      simpa [rowQ, Fintype.sum_sum_type] using hj
    have hmemR : ∑ p : Fin m, c (e (Sum.inl p)) • (bR p).1 ∈ R :=
      Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (bR p).2
    have hmemC : ∑ q : Fin (Module.finrank ℚ C), c (e (Sum.inr q)) • (bC q).1 ∈ C :=
      Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (bC q).2
    have hneg : ∑ p : Fin m, c (e (Sum.inl p)) • (bR p).1 =
        -(∑ q : Fin (Module.finrank ℚ C), c (e (Sum.inr q)) • (bC q).1) :=
      eq_neg_of_add_eq_zero_left hsum
    have hR0 : ∑ p : Fin m, c (e (Sum.inl p)) • (bR p).1 = 0 := by
      have hboth : ∑ p : Fin m, c (e (Sum.inl p)) • (bR p).1 ∈ R ⊓ C :=
        ⟨hmemR, hneg ▸ Submodule.neg_mem C hmemC⟩
      rw [hC.inf_eq_bot] at hboth
      exact hboth
    have hC0 : ∑ q : Fin (Module.finrank ℚ C), c (e (Sum.inr q)) • (bC q).1 = 0 := by
      rw [hR0, zero_add] at hsum; exact hsum
    have hcR : ∀ p : Fin m, c (e (Sum.inl p)) = 0 := by
      have hsub : ∑ p : Fin m, c (e (Sum.inl p)) • bR p = 0 := Subtype.ext (by simpa using hR0)
      exact Fintype.linearIndependent_iff.mp bR.linearIndependent _ hsub
    have hcC : ∀ q : Fin (Module.finrank ℚ C), c (e (Sum.inr q)) = 0 := by
      have hsub : ∑ q : Fin (Module.finrank ℚ C), c (e (Sum.inr q)) • bC q = 0 :=
        Subtype.ext (by simpa using hC0)
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsub
    apply hc_ne
    ext i
    have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
    rw [hi]
    cases h : e.symm i with
    | inl p => exact hcR p
    | inr q => exact hcC q
  let AR : Matrix (Fin 5) (Fin 5) ℝ := AQ.map (Rat.castHom ℝ)
  have hAR_det : AR.det ≠ 0 := by
    have hdet : AR.det = (AQ.det : ℝ) := by
      simpa [AR] using (RingHom.map_det (Rat.castHom ℝ) AQ).symm
    rw [hdet]
    exact Rat.cast_ne_zero.mpr hAQ_det
  have hTR_surj : Function.Surjective TR := by
    intro y
    let y' : Fin 5 → ℝ := fun i =>
      match e.symm i with
      | Sum.inl p => y p
      | Sum.inr _ => 0
    refine ⟨AR⁻¹.mulVec y', ?_⟩
    have hprod : AR.mulVec (AR⁻¹.mulVec y') = y' := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv AR (isUnit_iff_ne_zero.mpr hAR_det), one_mulVec]
    ext p
    have hp := congr_fun hprod (e (Sum.inl p))
    simpa [TR, AR, AQ, rowQ, y', mulVec] using hp
  have hkerR_dim : Module.finrank ℝ (LinearMap.ker TR) = 5 - m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker TR
    rw [LinearMap.range_eq_top.mpr hTR_surj] at h1
    simp at h1
    exact Nat.eq_sub_of_add_eq' h1
  have hkerQ_dim : 5 - m ≤ Module.finrank ℚ (LinearMap.ker TQ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker TQ
    have h2 : Module.finrank ℚ (LinearMap.range TQ) ≤ m := by
      simpa using Submodule.finrank_le (LinearMap.range TQ)
    simp at h1
    exact Nat.sub_le_of_le_add (by linarith)
  have hw_ker : ∀ j : Fin k, w j ∈ LinearMap.ker TR := by
    intro j
    rw [LinearMap.mem_ker]
    ext p
    have hp : (bR p).1 ∈ Submodule.span ℚ S := (bR p).2
    refine Submodule.span_induction (p := fun r _ => dotProduct (fun t => (r t : ℝ)) (w j) = 0)
      (fun r hr => hw_sol j r hr) ?_ ?_ ?_ hp
    · simp [dotProduct]
    · intro x y _ _ hx hy
      have : (fun t => ((x + y) t : ℝ)) = (fun t => (x t : ℝ)) + (fun t => (y t : ℝ)) := by
        ext t; simp
      rw [this, add_dotProduct, hx, hy, add_zero]
    · intro a x _ hx
      have : (fun t => ((a • x) t : ℝ)) = (a : ℝ) • (fun t => (x t : ℝ)) := by
        ext t; simp
      rw [this, smul_dotProduct, hx, smul_zero]
  have hk_le : k ≤ Module.finrank ℝ (LinearMap.ker TR) := by
    let w' : Fin k → LinearMap.ker TR := fun j => ⟨w j, hw_ker j⟩
    have hli' : LinearIndependent ℝ w' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : ∑ j : Fin k, c j • w j = 0 := by
        simpa [w'] using congr_arg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hw_li c h0
    simpa using hli'.fintype_card_le_finrank
  have hk_le_Q : k ≤ Module.finrank ℚ (LinearMap.ker TQ) := by linarith
  let bK := Module.finBasis ℚ (LinearMap.ker TQ)
  let u : Fin k → Fin 5 → ℚ := fun j => (bK (Fin.castLE hk_le_Q j)).1
  refine ⟨u, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsub : ∑ j : Fin k, c j • bK (Fin.castLE hk_le_Q j) = 0 :=
      Subtype.ext (by simpa [u] using hc)
    have hli_sub := bK.linearIndependent.comp (Fin.castLE hk_le_Q) (Fin.castLE_injective hk_le_Q)
    exact Fintype.linearIndependent_iff.mp hli_sub c hsub
  · intro j r hr
    have hrR : r ∈ R := Submodule.subset_span hr
    have hsum : ∑ p : Fin m, bR.repr ⟨r, hrR⟩ p • (bR p).1 = r := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congr_arg Subtype.val (bR.sum_repr ⟨r, hrR⟩)
    rw [← hsum, sum_dotProduct]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    have hp : dotProduct (bR p).1 (u j) = 0 :=
      congr_fun (LinearMap.mem_ker.mp (bK (Fin.castLE hk_le_Q j)).2) p
    rw [hp, mul_zero]

private lemma minParabolicUnip_inter_int_obstruction (v₁ v₂ : Fin 5 → ℝ)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hiso : ∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) :
    ¬ ((∀ x : Fin 5 → ℝ,
          (∀ g ∈ minParabolicUnip v₁ v₂,
            (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
              M.map (Int.castRingHom ℝ) = g) → g.mulVec x = x) ↔
          ∃ c : ℝ, x = c • v₁) ∧
       (∀ x : Fin 5 → ℝ,
          (∀ g ∈ minParabolicUnip v₁ v₂,
            (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
              M.map (Int.castRingHom ℝ) = g) → ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
          ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂)) := by
  rintro ⟨h1, h2⟩
  let S₁ : Set (Fin 5 → ℚ) :=
    {r | ∃ (M : Matrix (Fin 5) (Fin 5) ℤ) (i : Fin 5),
      Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧ M.map (Int.castRingHom ℝ) ∈ minParabolicUnip v₁ v₂ ∧
      r = fun j => ((M - 1) i j : ℚ)}
  have hv1_ne : v₁ ≠ 0 := by
    have h := hli.ne_zero (0 : Fin 2)
    simpa using h
  have hv1_li : LinearIndependent ℝ ![v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h0 : c 0 • v₁ = 0 := by simpa using hc
    exact (smul_eq_zero.mp h0).resolve_right hv1_ne
  have hrow_sub : ∀ (M : Matrix (Fin 5) (Fin 5) ℤ) (i : Fin 5) (x : Fin 5 → ℝ),
      dotProduct (fun j => (((M - 1) i j : ℚ) : ℝ)) x =
        ((M.map (Int.castRingHom ℝ)).mulVec x - x) i := by
    intro M i x
    simp only [Rat.cast_intCast]
    simp only [Pi.sub_apply, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.map_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hv1_sol : ∀ j : Fin 1, ∀ r ∈ S₁, dotProduct (fun i => (r i : ℝ)) (![v₁] j) = 0 := by
    intro j r hr
    fin_cases j
    rcases hr with ⟨M, i, hMo, hMd, hMu, rfl⟩
    have hfix : (M.map (Int.castRingHom ℝ)).mulVec v₁ = v₁ :=
      (h1 v₁).mpr ⟨1, by simp⟩ _ hMu ⟨M, hMo, hMd, rfl⟩
    change dotProduct (fun j => (((M - 1) i j : ℚ) : ℝ)) v₁ = 0
    rw [hrow_sub, hfix, sub_self, Pi.zero_apply]
  obtain ⟨u₁_fam, hu₁_li, hu₁_sol⟩ := rational_solution_space_finrank S₁ 1 ![v₁] hv1_li hv1_sol
  let u₁ : Fin 5 → ℚ := u₁_fam 0
  have hu₁_ne : u₁ ≠ 0 := hu₁_li.ne_zero 0
  let u₁R : Fin 5 → ℝ := fun i => (u₁ i : ℝ)
  have hu₁R_in_L : ∃ c : ℝ, u₁R = c • v₁ := by
    apply (h1 u₁R).mp
    rintro g hg ⟨M, hMo, hMd, rfl⟩
    ext i
    have hr : (fun j => ((M - 1) i j : ℚ)) ∈ S₁ := ⟨M, i, hMo, hMd, hg, rfl⟩
    have h0 := hu₁_sol 0 _ hr
    have h0R : dotProduct (fun j => (((M - 1) i j : ℚ) : ℝ)) u₁R = 0 := by
      have := congr_arg (Rat.castHom ℝ) h0
      simpa [dotProduct, u₁R] using this
    rw [hrow_sub] at h0R
    exact sub_eq_zero.mp h0R
  obtain ⟨c₀, hc₀⟩ := hu₁R_in_L
  have hex_p : ∃ p : Fin 5, u₁ p ≠ 0 := by
    by_contra h
    push Not at h
    exact hu₁_ne (funext h)
  obtain ⟨p, hp⟩ := hex_p
  let S₂ : Set (Fin 5 → ℚ) :=
    {r | ∃ (M : Matrix (Fin 5) (Fin 5) ℤ) (i : Fin 5),
      Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧ M.map (Int.castRingHom ℝ) ∈ minParabolicUnip v₁ v₂ ∧
      r = fun j => u₁ p * ((M - 1) i j : ℚ) - u₁ i * ((M - 1) p j : ℚ)}
  have hcollinear : ∀ y : Fin 5 → ℝ,
      (∃ c : ℝ, y = c • v₁) ↔ ∀ i : Fin 5, (u₁ p : ℝ) * y i - (u₁ i : ℝ) * y p = 0 := by
    intro y
    constructor
    · rintro ⟨c, rfl⟩ i
      have hup : (u₁ p : ℝ) = c₀ * v₁ p := congr_fun hc₀ p
      have hui : (u₁ i : ℝ) = c₀ * v₁ i := congr_fun hc₀ i
      rw [hup, hui]
      simp; ring
    · intro hall
      refine ⟨(y p / (u₁ p : ℝ)) * c₀, ?_⟩
      ext i
      have hi := hall i
      have hui : (u₁ i : ℝ) = c₀ * v₁ i := congr_fun hc₀ i
      have hpR : (u₁ p : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hp
      rw [hui] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hpR]
      linarith
  have hrow2 : ∀ (M : Matrix (Fin 5) (Fin 5) ℤ) (i : Fin 5) (x : Fin 5 → ℝ),
      dotProduct (fun t => ((u₁ p * ((M - 1) i t : ℚ) - u₁ i * ((M - 1) p t : ℚ) : ℚ) : ℝ)) x =
        (u₁ p : ℝ) * ((M.map (Int.castRingHom ℝ)).mulVec x - x) i -
        (u₁ i : ℝ) * ((M.map (Int.castRingHom ℝ)).mulVec x - x) p := by
    intro M i x
    rw [← hrow_sub M i x, ← hrow_sub M p x]
    simp only [dotProduct, Rat.cast_sub, Rat.cast_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hw_sol : ∀ j : Fin 2, ∀ r ∈ S₂, dotProduct (fun t => (r t : ℝ)) (![v₁, v₂] j) = 0 := by
    intro j r hr
    rcases hr with ⟨M, i, hMo, hMd, hMu, rfl⟩
    have hmem : ∃ c : ℝ, (M.map (Int.castRingHom ℝ)).mulVec (![v₁, v₂] j) - ![v₁, v₂] j = c • v₁ := by
      apply (h2 (![v₁, v₂] j)).mpr
      · fin_cases j
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      · exact hMu
      · exact ⟨M, hMo, hMd, rfl⟩
    rw [hrow2]
    exact (hcollinear _).mp hmem i
  obtain ⟨q_fam, hq_li, hq_sol⟩ := rational_solution_space_finrank S₂ 2 ![v₁, v₂] hli hw_sol
  have hq_in_W : ∀ k : Fin 2, ∃ c₁ c₂ : ℝ, (fun t => (q_fam k t : ℝ)) = c₁ • v₁ + c₂ • v₂ := by
    intro k
    apply (h2 (fun t => (q_fam k t : ℝ))).mp
    rintro g hg ⟨M, hMo, hMd, rfl⟩
    rw [hcollinear]
    intro i
    have hr : (fun j => u₁ p * ((M - 1) i j : ℚ) - u₁ i * ((M - 1) p j : ℚ)) ∈ S₂ :=
      ⟨M, i, hMo, hMd, hg, rfl⟩
    have h0 := hq_sol k _ hr
    have h0R : dotProduct (fun t => ((u₁ p * ((M - 1) i t : ℚ) - u₁ i * ((M - 1) p t : ℚ) : ℚ) : ℝ))
        (fun t => (q_fam k t : ℝ)) = 0 := by
      have := congr_arg (Rat.castHom ℝ) h0
      simpa [dotProduct] using this
    rw [← hrow2]
    exact h0R
  obtain ⟨a₁, b₁, hq0⟩ := hq_in_W 0
  obtain ⟨a₂, b₂, hq1⟩ := hq_in_W 1
  apply rat_no_2d_isotropic
  refine ⟨q_fam 0, q_fam 1, ?_, ?_⟩
  · have hpair : ![q_fam 0, q_fam 1] = q_fam := by ext i j; fin_cases i <;> rfl
    rw [hpair]
    exact hq_li
  · intro a b
    have hcast : ((dotProduct (a • q_fam 0 + b • q_fam 1)
        (qMatQ.mulVec (a • q_fam 0 + b • q_fam 1)) : ℚ) : ℝ) = 0 := by
      have hvec : (fun t => ((a • q_fam 0 + b • q_fam 1) t : ℝ)) =
          ((a : ℝ) * a₁ + (b : ℝ) * a₂) • v₁ + ((a : ℝ) * b₁ + (b : ℝ) * b₂) • v₂ := by
        ext t
        have h0 := congr_fun hq0 t
        have h1 := congr_fun hq1 t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul] at h0 h1 ⊢
        rw [h0, h1]
        ring
      have hqR : ((dotProduct (a • q_fam 0 + b • q_fam 1)
          (qMatQ.mulVec (a • q_fam 0 + b • q_fam 1)) : ℚ) : ℝ) =
          dotProduct (fun t => ((a • q_fam 0 + b • q_fam 1) t : ℝ))
            (qMatR.mulVec (fun t => ((a • q_fam 0 + b • q_fam 1) t : ℝ))) := by
        simp [qMatQ, qMatR, dotProduct, mulVec, Matrix.map_apply, Fin.sum_univ_five]
      rw [hqR, hvec]
      exact hiso ((a : ℝ) * a₁ + (b : ℝ) * a₂) ((a : ℝ) * b₁ + (b : ℝ) * b₂)
    exact Rat.cast_eq_zero.mp hcast

end OMA.S_mo_442621

theorem OMA.solution : type_of% @OMA.S_mo_442621.main :=
  ⟨OMA.S_mo_442621.real_rank_two, OMA.S_mo_442621.rat_isotropic_exists,
    OMA.S_mo_442621.rat_no_2d_isotropic, OMA.S_mo_442621.uQ_orth_det_unip,
    OMA.S_mo_442621.uQ_mul, OMA.S_mo_442621.uQ_int_iff, OMA.S_mo_442621.uQ_nontrivial,
    OMA.S_mo_442621.minParabolicUnip_recovers_flag,
    OMA.S_mo_442621.minParabolicUnip_inter_int_obstruction⟩
