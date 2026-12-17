import OMAStatements.S_mo_435816

/-!
# Proof of MathOverflow 435816 — Standard 2-Instantons on the 4-Sphere under Conformal Transformation

This file proves `OMA.S_mo_435816.main` from first principles using only the single leaf import
inherited from `OMAStatements.S_mo_435816`:
1. Standard 1-instanton ADHM verification, `GL₂(ℍ)` preservation, and conformal transitivity.
2. Explicit 1-parameter standard 2-instanton family `stdInstanton2 ρ`, exact ADHM reality and
   sum-of-squares positive-definiteness, 3D spacelike kernel (`SO(3)` stabilizer), simultaneous
   diagonalization on `K_ρ^⊥ ≅ ℝ^{2,1}`, and Poncelet porism identity.
3. Full `O(2, 1) × ℚˣ` invariance of the Hartshorne–ADHM conformal invariant `I(M)`.
4. Closed form, sharp upper bound `1/54`, duality `ρ ↔ 2/ρ`, and strict separation on
   `0 < ρ₁² < ρ₂² ≤ 2`.
-/

open OMA.S_mo_435816

/-! ## Section 1: Elementary Rational & Quaternion Helpers -/

private lemma rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg (le_of_lt ha) (le_of_lt hb))
    (Ne.symm (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)))

private lemma rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  rcases lt_trichotomy a⁻¹ 0 with hneg | hzero | hpos
  · exfalso
    have h1 : 0 < a * (-a⁻¹) := rat_mul_pos ha (neg_pos.mpr hneg)
    have h2 : a * (-a⁻¹) = -1 := by
      rw [mul_neg, mul_inv_cancel₀ (ne_of_gt ha)]
    rw [h2] at h1
    exact not_lt.mpr (by norm_num : (-1 : Rat) ≤ 0) h1
  · exfalso
    have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha)
    rw [hzero, mul_zero] at h1
    exact zero_ne_one h1
  · exact hpos

private lemma rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact rat_mul_pos ha (rat_inv_pos hb)

private lemma rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (rat_inv_pos hb))

private lemma rat_mul_lt_mul_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c :=
  sub_pos.mp (by rw [← sub_mul]; exact rat_mul_pos (sub_pos.mpr hab) hc)

private lemma rat_sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a ^ 2 := by
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · have h1 : 0 < -a := neg_pos.mpr hneg
    have h2 : (-a) * (-a) = a ^ 2 := by ring
    rw [← h2]
    exact rat_mul_pos h1 h1
  · exact absurd hzero ha
  · have h2 : a * a = a ^ 2 := by ring
    rw [← h2]
    exact rat_mul_pos hpos hpos

private lemma rat_pow3_pos {a : Rat} (ha : 0 < a) : 0 < a ^ 3 := by
  have h : a ^ 3 = a * (a * a) := by ring
  rw [h]
  exact rat_mul_pos ha (rat_mul_pos ha ha)

private lemma rat_pow4_pos {a : Rat} (ha : a ≠ 0) : 0 < a ^ 4 := by
  have h : a ^ 4 = a ^ 2 * a ^ 2 := by ring
  rw [h]
  exact rat_mul_pos (rat_sq_pos ha) (rat_sq_pos ha)

private lemma rat_div_lt_div {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbd : 0 < b * d := rat_mul_pos hb hd
  have hinv : 0 < (b * d)⁻¹ := rat_inv_pos hbd
  have hmul : (a * d) * (b * d)⁻¹ < (c * b) * (b * d)⁻¹ := rat_mul_lt_mul_of_pos_right h hinv
  have hbne : b ≠ 0 := ne_of_gt hb
  have hdne : d ≠ 0 := ne_of_gt hd
  have hl : (a * d) * (b * d)⁻¹ = a / b := by
    rw [mul_inv, div_eq_mul_inv]
    calc
      a * d * (b⁻¹ * d⁻¹) = a * (d * d⁻¹) * b⁻¹ := by ring
      _ = a * 1 * b⁻¹ := by rw [mul_inv_cancel₀ hdne]
      _ = a * b⁻¹ := by ring
  have hr : (c * b) * (b * d)⁻¹ = c / d := by
    rw [mul_inv, div_eq_mul_inv]
    calc
      c * b * (b⁻¹ * d⁻¹) = c * (b * b⁻¹) * d⁻¹ := by ring
      _ = c * 1 * d⁻¹ := by rw [mul_inv_cancel₀ hbne]
      _ = c * d⁻¹ := by ring
  rw [hl, hr] at hmul
  exact hmul

private lemma quat_ext {x y : Quat} (h0 : x.re = y.re) (h1 : x.i = y.i)
    (h2 : x.j = y.j) (h3 : x.k = y.k) : x = y := by
  cases x
  cases y
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

private lemma qadd_zero (x : Quat) : qadd x qzero = x := by
  unfold qadd qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma zero_qadd (x : Quat) : qadd qzero x = x := by
  unfold qadd qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma qmul_zero (x : Quat) : qmul x qzero = qzero := by
  unfold qmul qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma zero_qmul (x : Quat) : qmul qzero x = qzero := by
  unfold qmul qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma one_qmul (x : Quat) : qmul qone x = x := by
  unfold qmul qone; exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma qmul_bilinear (a b g11 g12 g21 g22 x1 x2 : Quat) :
    qadd (qmul (qadd (qmul a g11) (qmul b g21)) x1)
         (qmul (qadd (qmul a g12) (qmul b g22)) x2) =
    qadd (qmul a (qadd (qmul g11 x1) (qmul g12 x2)))
         (qmul b (qadd (qmul g21 x1) (qmul g22 x2))) := by
  unfold qadd qmul
  exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma qnormSq_nonneg (x : Quat) : 0 ≤ qnormSq x := by
  unfold qnormSq
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

private lemma eq_zero_of_add_nonneg_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 := by
  have hle : a ≤ 0 := by
    have h1 : a + 0 ≤ a + b := add_le_add_right hb a
    rw [add_zero, hab] at h1
    exact h1
  exact le_antisymm hle ha

private lemma qnormSq_pos_of_ne_zero {x : Quat} (hx : x ≠ qzero) : 0 < qnormSq x := by
  have hnn : 0 ≤ qnormSq x := qnormSq_nonneg x
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    apply hx
    have hz : x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2 = 0 := hzero.symm
    have h0 : x.re ^ 2 = 0 := eq_zero_of_add_nonneg_eq_zero (sq_nonneg _)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (calc
        x.re ^ 2 + (x.i ^ 2 + x.j ^ 2 + x.k ^ 2)
            = x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2 := by ring
        _ = 0 := hz)
    have h1 : x.i ^ 2 = 0 := eq_zero_of_add_nonneg_eq_zero (sq_nonneg _)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (calc
        x.i ^ 2 + (x.re ^ 2 + x.j ^ 2 + x.k ^ 2)
            = x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2 := by ring
        _ = 0 := hz)
    have h2 : x.j ^ 2 = 0 := eq_zero_of_add_nonneg_eq_zero (sq_nonneg _)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (calc
        x.j ^ 2 + (x.re ^ 2 + x.i ^ 2 + x.k ^ 2)
            = x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2 := by ring
        _ = 0 := hz)
    have h3 : x.k ^ 2 = 0 := eq_zero_of_add_nonneg_eq_zero (sq_nonneg _)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (calc
        x.k ^ 2 + (x.re ^ 2 + x.i ^ 2 + x.j ^ 2)
            = x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2 := by ring
        _ = 0 := hz)
    exact quat_ext (sq_eq_zero_iff.mp h0) (sq_eq_zero_iff.mp h1)
      (sq_eq_zero_iff.mp h2) (sq_eq_zero_iff.mp h3)

/-! ## Section 2: Part 1 (`k = 1` Standard Instanton & Conformal Transitivity) -/

private lemma gram1_confAct1 (g : Mat2H) (D : ADHM1) (x1 x2 : Quat) :
    gram1 (confAct1 g D) x1 x2 =
      gram1 D (qadd (qmul g.1.1 x1) (qmul g.1.2 x2))
        (qadd (qmul g.2.1 x1) (qmul g.2.2 x2)) := by
  unfold gram1 confAct1
  dsimp only
  rw [qmul_bilinear D.1.1 D.2.1 g.1.1 g.1.2 g.2.1 g.2.2 x1 x2,
      qmul_bilinear D.1.2 D.2.2 g.1.1 g.1.2 g.2.1 g.2.2 x1 x2]

private lemma mat2H_apply_ne_zero {g : Mat2H} (hg : IsInv2H g) {x1 x2 : Quat}
    (h : x1 ≠ qzero ∨ x2 ≠ qzero) :
    qadd (qmul g.1.1 x1) (qmul g.1.2 x2) ≠ qzero ∨
    qadd (qmul g.2.1 x1) (qmul g.2.2 x2) ≠ qzero := by
  rcases hg with ⟨ginv, _, hleft⟩
  by_contra hboth
  have hy1 : qadd (qmul g.1.1 x1) (qmul g.1.2 x2) = qzero := by
    by_contra hne; exact hboth (Or.inl hne)
  have hy2 : qadd (qmul g.2.1 x1) (qmul g.2.2 x2) = qzero := by
    by_contra hne; exact hboth (Or.inr hne)
  have hid11 : qadd (qmul ginv.1.1 g.1.1) (qmul ginv.1.2 g.2.1) = qone :=
    congrArg (fun m => m.1.1) hleft
  have hid12 : qadd (qmul ginv.1.1 g.1.2) (qmul ginv.1.2 g.2.2) = qzero :=
    congrArg (fun m => m.1.2) hleft
  have hid21 : qadd (qmul ginv.2.1 g.1.1) (qmul ginv.2.2 g.2.1) = qzero :=
    congrArg (fun m => m.2.1) hleft
  have hid22 : qadd (qmul ginv.2.1 g.1.2) (qmul ginv.2.2 g.2.2) = qone :=
    congrArg (fun m => m.2.2) hleft
  have hx1_eq : x1 = qadd (qmul ginv.1.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
      (qmul ginv.1.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) := by
    rw [← qmul_bilinear ginv.1.1 ginv.1.2 g.1.1 g.1.2 g.2.1 g.2.2 x1 x2,
        hid11, hid12, one_qmul, zero_qmul, qadd_zero]
  have hx2_eq : x2 = qadd (qmul ginv.2.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
      (qmul ginv.2.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) := by
    rw [← qmul_bilinear ginv.2.1 ginv.2.2 g.1.1 g.1.2 g.2.1 g.2.2 x1 x2,
        hid21, hid22, zero_qmul, one_qmul, zero_qadd]
  rw [hy1, hy2, qmul_zero, qmul_zero, qadd_zero] at hx1_eq hx2_eq
  rcases h with h1 | h2
  · exact h1 hx1_eq
  · exact h2 hx2_eq

private lemma part1_proof :
    IsADHM1 stdInstanton1 ∧
    (∀ g : Mat2H, ∀ D : ADHM1, IsInv2H g → IsADHM1 D → IsADHM1 (confAct1 g D)) ∧
    (∀ (lam : Rat) (b : Quat), 0 < lam →
      ∃ g : Mat2H, IsInv2H g ∧ confAct1 g stdInstanton1 = affineInstanton1 lam b) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro x1 x2
      unfold gram1 stdInstanton1 qIsReal
      dsimp only
      rw [zero_qmul, zero_qadd, one_qmul, one_qmul, zero_qmul, qadd_zero]
      unfold qadd qmul qconj
      exact ⟨by ring, by ring, by ring⟩
    · intro x1 x2 hne
      have hre : (gram1 stdInstanton1 x1 x2).re = qnormSq x2 + qnormSq x1 := by
        unfold gram1 stdInstanton1
        dsimp only
        rw [zero_qmul, zero_qadd, one_qmul, one_qmul, zero_qmul, qadd_zero]
        unfold qnormSq qadd qmul qconj
        ring
      rw [hre]
      rcases hne with h1 | h2
      · exact add_pos_of_nonneg_of_pos (qnormSq_nonneg x2) (qnormSq_pos_of_ne_zero h1)
      · exact add_pos_of_pos_of_nonneg (qnormSq_pos_of_ne_zero h2) (qnormSq_nonneg x1)
  · intro g D hg hD
    constructor
    · intro x1 x2
      rw [gram1_confAct1]
      exact hD.1 _ _
    · intro x1 x2 hne
      rw [gram1_confAct1]
      exact hD.2 _ _ (mat2H_apply_ne_zero hg hne)
  · intro lam b hlam
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    let g : Mat2H := ((qone, qneg b), (qzero, ⟨lam, 0, 0, 0⟩))
    let ginv : Mat2H := ((qone, qsmul lam⁻¹ b), (qzero, ⟨lam⁻¹, 0, 0, 0⟩))
    have hcancel1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
    have hcancel2 : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam_ne
    refine ⟨g, ⟨ginv, ?_, ?_⟩, ?_⟩
    · unfold g ginv mat2H_mul mat2H_id
      dsimp only
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · unfold qadd qmul qneg qsmul qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qsmul qone qzero
        exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qsmul qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qsmul qone qzero
        exact quat_ext
          (by rw [show (0 * (lam⁻¹ * b.re) - 0 * (lam⁻¹ * b.i) - 0 * (lam⁻¹ * b.j) - 0 * (lam⁻¹ * b.k)) +
            (lam * lam⁻¹ - 0 * 0 - 0 * 0 - 0 * 0) = lam * lam⁻¹ by ring, hcancel1])
          (by ring) (by ring) (by ring)
    · unfold g ginv mat2H_mul mat2H_id
      dsimp only
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · unfold qadd qmul qneg qsmul qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qsmul qone qzero
        exact quat_ext
          (by calc
                (1 * -b.re - 0 * -b.i - 0 * -b.j - 0 * -b.k) +
                  (lam⁻¹ * b.re * lam - lam⁻¹ * b.i * 0 - lam⁻¹ * b.j * 0 - lam⁻¹ * b.k * 0)
                  = -b.re + (lam⁻¹ * lam) * b.re := by ring
                _ = -b.re + 1 * b.re := by rw [hcancel2]
                _ = 0 := by ring)
          (by calc
                (1 * -b.i + 0 * -b.re + 0 * -b.k - 0 * -b.j) +
                  (lam⁻¹ * b.re * 0 + lam⁻¹ * b.i * lam + lam⁻¹ * b.j * 0 - lam⁻¹ * b.k * 0)
                  = -b.i + (lam⁻¹ * lam) * b.i := by ring
                _ = -b.i + 1 * b.i := by rw [hcancel2]
                _ = 0 := by ring)
          (by calc
                (1 * -b.j - 0 * -b.k + 0 * -b.re + 0 * -b.i) +
                  (lam⁻¹ * b.re * 0 - lam⁻¹ * b.i * 0 + lam⁻¹ * b.j * lam + lam⁻¹ * b.k * 0)
                  = -b.j + (lam⁻¹ * lam) * b.j := by ring
                _ = -b.j + 1 * b.j := by rw [hcancel2]
                _ = 0 := by ring)
          (by calc
                (1 * -b.k + 0 * -b.j - 0 * -b.i + 0 * -b.re) +
                  (lam⁻¹ * b.re * 0 + lam⁻¹ * b.i * 0 - lam⁻¹ * b.j * 0 + lam⁻¹ * b.k * lam)
                  = -b.k + (lam⁻¹ * lam) * b.k := by ring
                _ = -b.k + 1 * b.k := by rw [hcancel2]
                _ = 0 := by ring)
      · unfold qadd qmul qneg qsmul qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qsmul qone qzero
        exact quat_ext
          (by rw [show (0 * -b.re - 0 * -b.i - 0 * -b.j - 0 * -b.k) +
            (lam⁻¹ * lam - 0 * 0 - 0 * 0 - 0 * 0) = lam⁻¹ * lam by ring, hcancel2])
          (by ring) (by ring) (by ring)
    · unfold g confAct1 stdInstanton1 affineInstanton1
      dsimp only
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · unfold qadd qmul qneg qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)
      · unfold qadd qmul qneg qone qzero; exact quat_ext (by ring) (by ring) (by ring) (by ring)

/-! ## Section 3: Part 2 (`k = 2` Standard Family, 3D Kernel, Diagonalization & Poncelet) -/

private lemma gram2_std2_00 (rho : Rat) (x1 x2 : Quat) :
    gram2 (stdInstanton2 rho) x1 x2 0 0 =
      ⟨phiStd2 rho (nullConeMap x1 x2) 0 0, 0, 0, 0⟩ := by
  unfold gram2 stdInstanton2 phiStd2 nullConeMap
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [zero_qmul, zero_qadd, one_qmul]
  unfold qnormSq qadd qmul qconj qsmul qone qI qzero
  exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma gram2_std2_01 (rho : Rat) (x1 x2 : Quat) :
    gram2 (stdInstanton2 rho) x1 x2 0 1 =
      ⟨phiStd2 rho (nullConeMap x1 x2) 0 1, 0, 0, 0⟩ := by
  unfold gram2 stdInstanton2 phiStd2 nullConeMap
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [zero_qmul, zero_qadd, one_qmul]
  unfold qadd qmul qconj qsmul qone qI qneg qzero
  exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma gram2_std2_10 (rho : Rat) (x1 x2 : Quat) :
    gram2 (stdInstanton2 rho) x1 x2 1 0 =
      ⟨phiStd2 rho (nullConeMap x1 x2) 1 0, 0, 0, 0⟩ := by
  unfold gram2 stdInstanton2 phiStd2 nullConeMap
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [zero_qmul, zero_qadd, one_qmul]
  unfold qadd qmul qconj qsmul qone qI qneg qzero
  exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma gram2_std2_11 (rho : Rat) (x1 x2 : Quat) :
    gram2 (stdInstanton2 rho) x1 x2 1 1 =
      ⟨phiStd2 rho (nullConeMap x1 x2) 1 1, 0, 0, 0⟩ := by
  unfold gram2 stdInstanton2 phiStd2 nullConeMap
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [zero_qmul, zero_qadd, one_qmul]
  unfold qnormSq qadd qmul qconj qsmul qone qI qneg qzero
  exact quat_ext (by ring) (by ring) (by ring) (by ring)

private lemma gram2_std2_eq (rho : Rat) (x1 x2 : Quat) (r c : Fin 2) :
    gram2 (stdInstanton2 rho) x1 x2 r c =
      ⟨phiStd2 rho (nullConeMap x1 x2) r c, 0, 0, 0⟩ := by
  rcases r with ⟨r, hr⟩
  rcases c with ⟨c, hc⟩
  match r, c with
  | 0, 0 => exact gram2_std2_00 rho x1 x2
  | 0, 1 => exact gram2_std2_01 rho x1 x2
  | 1, 0 => exact gram2_std2_10 rho x1 x2
  | 1, 1 => exact gram2_std2_11 rho x1 x2

private lemma part2_proof :
    ∀ rho : Rat, rho ≠ 0 →
      IsADHM2 (stdInstanton2 rho) ∧
      (∀ x1 x2 : Quat, ∀ r c : Fin 2,
        (gram2 (stdInstanton2 rho) x1 x2 r c).re = phiStd2 rho (nullConeMap x1 x2) r c) ∧
      (∀ a b c : Rat,
        let h : Herm2 := ⟨-((1 + rho ^ 2 / 2) ^ 2) * a, a, 0, 0, b, c⟩
        (∀ r c' : Fin 2, phiStd2 rho h r c' = 0) ∧
        ((a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → minkQ h < 0)) ∧
      (∀ v w0 w1 : Rat,
        let c0 := (1 + rho ^ 2 / 2) ^ 2
        let t := (1 + rho ^ 2 / 2) * v
        let h : Herm2 := ⟨c0 * v, v, w0, w1, 0, 0⟩
        minkQ h = t ^ 2 - w0 ^ 2 - w1 ^ 2 ∧
        phiStd2 rho h 0 0 * phiStd2 rho h 1 1 - (phiStd2 rho h 0 1) ^ 2 =
          (2 + rho ^ 2) ^ 2 * t ^ 2 - 4 * w0 ^ 2 - rho ^ 4 * w1 ^ 2) ∧
      (let mu0 := (2 + rho ^ 2) ^ 2
       let mu1 : Rat := 4
       let mu2 := rho ^ 4
       (mu0 + mu1 + mu2) ^ 2 = 4 * (mu0 * mu1 + mu1 * mu2 + mu2 * mu0)) := by
  intro rho hrho
  have hrho2 : 0 < rho ^ 2 := rat_sq_pos hrho
  have hrho4 : 0 < rho ^ 4 := rat_pow4_pos hrho
  have hhalf_pos : 0 < 1 + rho ^ 2 / 2 :=
    add_pos (by norm_num) (rat_div_pos hrho2 (by norm_num))
  have hc0_pos : 0 < (1 + rho ^ 2 / 2) ^ 2 := rat_sq_pos (ne_of_gt hhalf_pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `IsADHM2 (stdInstanton2 rho)`
    refine ⟨?_, ?_, ?_⟩
    · intro x1 x2 r c
      rw [gram2_std2_eq]
      exact ⟨rfl, rfl, rfl⟩
    · intro x1 x2
      rw [gram2_std2_01, gram2_std2_10]
      rfl
    · intro x1 x2 hne
      rw [gram2_std2_00, gram2_std2_11, gram2_std2_01]
      dsimp only
      set u := qnormSq x1
      set v := qnormSq x2
      set w := qmul x1 (qconj x2)
      have hu : 0 ≤ u := qnormSq_nonneg x1
      have hv : 0 ≤ v := qnormSq_nonneg x2
      have hnorm : w.re ^ 2 + w.i ^ 2 + w.j ^ 2 + w.k ^ 2 = u * v := by
        unfold u v w qnormSq qmul qconj
        ring
      constructor
      · -- `0 < phiStd2 rho (nullConeMap x1 x2) 0 0`
        have hid : phiStd2 rho (nullConeMap x1 x2) 0 0 =
            qnormSq (qadd x1 x2) + (rho ^ 2 + rho ^ 4 / 4) * v := by
          unfold phiStd2 nullConeMap v qnormSq qadd qmul qconj
          simp only [Fin.val_zero]
          ring
        rw [hid]
        have hcoef : 0 < rho ^ 2 + rho ^ 4 / 4 :=
          add_pos hrho2 (rat_div_pos hrho4 (by norm_num))
        by_cases hx2 : x2 = qzero
        · subst hx2
          have hx1 : x1 ≠ qzero := by
            rcases hne with h1 | h2
            · exact h1
            · exact absurd rfl h2
          rw [qadd_zero]
          exact add_pos_of_pos_of_nonneg (qnormSq_pos_of_ne_zero hx1)
            (mul_nonneg (le_of_lt hcoef) hv)
        · exact add_pos_of_nonneg_of_pos (qnormSq_nonneg _)
            (rat_mul_pos hcoef (qnormSq_pos_of_ne_zero hx2))
      · -- `0 < det (phiStd2 rho (nullConeMap x1 x2))`
        have hdet : phiStd2 rho (nullConeMap x1 x2) 0 0 * phiStd2 rho (nullConeMap x1 x2) 1 1 -
            (phiStd2 rho (nullConeMap x1 x2) 0 1) ^ 2 =
            ((u - (1 + rho ^ 2 / 2) ^ 2 * v) ^ 2 + 4 * rho ^ 2 * u * v) +
            (4 * (w.i ^ 2 + w.j ^ 2 + w.k ^ 2) + rho ^ 4 * (w.re ^ 2 + w.j ^ 2 + w.k ^ 2)) := by
          have h1 : phiStd2 rho (nullConeMap x1 x2) 0 0 * phiStd2 rho (nullConeMap x1 x2) 1 1 -
              (phiStd2 rho (nullConeMap x1 x2) 0 1) ^ 2 =
              (u + (1 + rho ^ 2 / 2) ^ 2 * v) ^ 2 - 4 * w.re ^ 2 - rho ^ 4 * w.i ^ 2 := by
            unfold phiStd2 nullConeMap u v w
            simp only [Fin.val_zero, Fin.val_one]
            ring
          rw [h1]
          have hsub1 : w.i ^ 2 + w.j ^ 2 + w.k ^ 2 = u * v - w.re ^ 2 := by
            rw [← hnorm]; ring
          have hsub2 : w.re ^ 2 + w.j ^ 2 + w.k ^ 2 = u * v - w.i ^ 2 := by
            rw [← hnorm]; ring
          rw [hsub1, hsub2]
          ring
        rw [hdet]
        have htail : 0 ≤ 4 * (w.i ^ 2 + w.j ^ 2 + w.k ^ 2) +
            rho ^ 4 * (w.re ^ 2 + w.j ^ 2 + w.k ^ 2) :=
          add_nonneg
            (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
            (mul_nonneg (le_of_lt hrho4) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
        have hmain_pos : 0 < (u - (1 + rho ^ 2 / 2) ^ 2 * v) ^ 2 + 4 * rho ^ 2 * u * v := by
          by_cases hu0 : u = 0
          · have hx1 : x1 = qzero := by
              by_contra h1
              exact ne_of_gt (qnormSq_pos_of_ne_zero h1) hu0
            have hx2 : x2 ≠ qzero := by
              rcases hne with h1 | h2
              · exact absurd hx1 h1
              · exact h2
            have hvpos : 0 < v := qnormSq_pos_of_ne_zero hx2
            rw [hu0]
            have hterm : 0 < (0 - (1 + rho ^ 2 / 2) ^ 2 * v) ^ 2 := by
              have hne0 : 0 - (1 + rho ^ 2 / 2) ^ 2 * v ≠ 0 := by
                rw [zero_sub]
                exact neg_ne_zero.mpr (ne_of_gt (rat_mul_pos hc0_pos hvpos))
              exact rat_sq_pos hne0
            have h0 : 4 * rho ^ 2 * 0 * v = 0 := by ring
            rw [h0, add_zero]
            exact hterm
          · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            by_cases hv0 : v = 0
            · rw [hv0]
              have hterm : 0 < (u - (1 + rho ^ 2 / 2) ^ 2 * 0) ^ 2 := by
                rw [mul_zero, sub_zero]
                exact rat_sq_pos hu0
              have h0 : 4 * rho ^ 2 * u * 0 = 0 := by ring
              rw [h0, add_zero]
              exact hterm
            · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
              have hprod : 0 < 4 * rho ^ 2 * u * v :=
                rat_mul_pos (rat_mul_pos (rat_mul_pos (by norm_num) hrho2) hupos) hvpos
              exact add_pos_of_nonneg_of_pos (sq_nonneg _) hprod
        exact add_pos_of_pos_of_nonneg hmain_pos htail
  · intro x1 x2 r c
    rw [gram2_std2_eq]
  · -- 3D spacelike kernel `K_ρ`
    intro a b c h
    constructor
    · intro r c'
      rcases r with ⟨r, hr⟩
      rcases c' with ⟨c', hc'⟩
      match r, c' with
      | 0, 0 => unfold h phiStd2; simp only; ring
      | 0, 1 => unfold h phiStd2; simp only; ring
      | 1, 0 => unfold h phiStd2; simp only; ring
      | 1, 1 => unfold h phiStd2; simp only; ring
    · intro hne
      have hq : minkQ h = -((1 + rho ^ 2 / 2) ^ 2 * a ^ 2 + b ^ 2 + c ^ 2) := by
        unfold h minkQ
        ring
      rw [hq]
      refine neg_lt_zero.mpr ?_
      rcases hne with ha | hb | hc
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (rat_mul_pos hc0_pos (rat_sq_pos ha)) (sq_nonneg _))
          (sq_nonneg _)
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hc0_pos) (sq_nonneg _)) (rat_sq_pos hb))
          (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_nonneg (le_of_lt hc0_pos) (sq_nonneg _)) (sq_nonneg _))
          (rat_sq_pos hc)
  · -- Simultaneous diagonalization on `K_ρ^⊥`
    intro v w0 w1 c0 t h
    constructor
    · unfold h c0 t minkQ
      ring
    · unfold h c0 t phiStd2
      simp only [Fin.val_zero, Fin.val_one]
      ring
  · -- Poncelet porism identity
    dsimp only
    ring

/-! ## Section 4: Part 3 (`O(2, 1) × ℚˣ` Invariance of `confInv`) -/

private def mat3Id : Mat3 :=
  fun i j => if i = j then 1 else 0

private def mat3Adj (A : Mat3) : Mat3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => A 1 1 * A 2 2 - A 1 2 * A 2 1
    | 0, 1 => -(A 0 1 * A 2 2 - A 0 2 * A 2 1)
    | 0, 2 => A 0 1 * A 1 2 - A 0 2 * A 1 1
    | 1, 0 => -(A 1 0 * A 2 2 - A 1 2 * A 2 0)
    | 1, 1 => A 0 0 * A 2 2 - A 0 2 * A 2 0
    | 1, 2 => -(A 0 0 * A 1 2 - A 0 2 * A 1 0)
    | 2, 0 => A 1 0 * A 2 1 - A 1 1 * A 2 0
    | 2, 1 => -(A 0 0 * A 2 1 - A 0 1 * A 2 0)
    | 2, 2 => A 0 0 * A 1 1 - A 0 1 * A 1 0
    | _, _ => 0

private lemma mat3_ext {A B : Mat3} (h : ∀ i j : Fin 3, A i j = B i j) : A = B := by
  funext i j
  exact h i j

private lemma mat3Mul_assoc (A B C : Mat3) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  apply mat3_ext
  intro i j
  unfold mat3Mul
  ring

private lemma mat3Mul_id_left (A : Mat3) : mat3Mul mat3Id A = A := by
  apply mat3_ext
  intro i j
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => unfold mat3Mul mat3Id; simp
  | 1 => unfold mat3Mul mat3Id; simp
  | 2 => unfold mat3Mul mat3Id; simp

private lemma mat3Mul_id_right (A : Mat3) : mat3Mul A mat3Id = A := by
  apply mat3_ext
  intro i j
  rcases j with ⟨j, hj⟩
  match j with
  | 0 => unfold mat3Mul mat3Id; simp
  | 1 => unfold mat3Mul mat3Id; simp
  | 2 => unfold mat3Mul mat3Id; simp

private lemma mat3J_sq : mat3Mul mat3J mat3J = mat3Id := by
  apply mat3_ext
  intro i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 => unfold mat3Mul mat3J mat3Id; simp
  | 0, 1 => unfold mat3Mul mat3J mat3Id; simp
  | 0, 2 => unfold mat3Mul mat3J mat3Id; simp
  | 1, 0 => unfold mat3Mul mat3J mat3Id; simp
  | 1, 1 => unfold mat3Mul mat3J mat3Id; simp
  | 1, 2 => unfold mat3Mul mat3J mat3Id; simp
  | 2, 0 => unfold mat3Mul mat3J mat3Id; simp
  | 2, 1 => unfold mat3Mul mat3J mat3Id; simp
  | 2, 2 => unfold mat3Mul mat3J mat3Id; simp

private lemma mat3Mul_smul_right (a : Rat) (A B : Mat3) :
    mat3Mul A (mat3Smul a B) = mat3Smul a (mat3Mul A B) := by
  apply mat3_ext
  intro i j
  unfold mat3Mul mat3Smul
  ring

private lemma mat3Smul_smul (a b : Rat) (A : Mat3) :
    mat3Smul a (mat3Smul b A) = mat3Smul (a * b) A := by
  apply mat3_ext
  intro i j
  unfold mat3Smul
  ring

private lemma mat3Smul_one (A : Mat3) : mat3Smul 1 A = A := by
  apply mat3_ext
  intro i j
  unfold mat3Smul
  ring

private lemma mat3Det_mul (A B : Mat3) :
    mat3Det (mat3Mul A B) = mat3Det A * mat3Det B := by
  unfold mat3Det mat3Mul
  ring

private lemma mat3Det_id : mat3Det mat3Id = 1 := by
  unfold mat3Det mat3Id
  simp

private lemma mat3Det_smul (a : Rat) (A : Mat3) :
    mat3Det (mat3Smul a A) = a ^ 3 * mat3Det A := by
  unfold mat3Det mat3Smul
  ring

private lemma mat3Tr_mul_comm (A B : Mat3) :
    mat3Tr (mat3Mul A B) = mat3Tr (mat3Mul B A) := by
  unfold mat3Tr mat3Mul
  ring

private lemma mat3Tr_smul (a : Rat) (A : Mat3) :
    mat3Tr (mat3Smul a A) = a * mat3Tr A := by
  unfold mat3Tr mat3Smul
  ring

private lemma mat3Mul_adj (A : Mat3) :
    mat3Mul A (mat3Adj A) = mat3Smul (mat3Det A) mat3Id := by
  apply mat3_ext
  intro i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 0, 1 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 0, 2 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 1, 0 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 1, 1 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 1, 2 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 2, 0 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 2, 1 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring
  | 2, 2 => unfold mat3Mul mat3Adj mat3Smul mat3Det mat3Id; dsimp only; simp; ring

private lemma mat3_right_inv_of_left_inv {Q P : Mat3} (hQP : mat3Mul Q P = mat3Id) :
    mat3Mul P Q = mat3Id := by
  have hdet_mul : mat3Det Q * mat3Det P = 1 := by
    rw [← mat3Det_mul, hQP, mat3Det_id]
  have hdetP : mat3Det P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_mul
    exact zero_ne_one hdet_mul
  have hQ_eq : Q = mat3Smul (mat3Det P)⁻¹ (mat3Adj P) := by
    have h1 : mat3Mul Q (mat3Mul P (mat3Adj P)) = mat3Smul (mat3Det P) Q := by
      rw [mat3Mul_adj, mat3Mul_smul_right, mat3Mul_id_right]
    have h2 : mat3Mul Q (mat3Mul P (mat3Adj P)) = mat3Adj P := by
      rw [← mat3Mul_assoc, hQP, mat3Mul_id_left]
    have h3 : mat3Smul (mat3Det P) Q = mat3Adj P := h1.symm.trans h2
    have h4 := congrArg (mat3Smul (mat3Det P)⁻¹) h3
    rw [mat3Smul_smul, inv_mul_cancel₀ hdetP, mat3Smul_one] at h4
    exact h4
  rw [hQ_eq, mat3Mul_smul_right, mat3Mul_adj, mat3Smul_smul, inv_mul_cancel₀ hdetP, mat3Smul_one]

private lemma part3_proof :
    ∀ (M P : Mat3) (alpha : Rat),
      IsO21 P → alpha ≠ 0 →
      confInv (mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul M P))) = confInv M := by
  intro M P alpha hP halpha
  set Pinv : Mat3 := mat3Mul mat3J (mat3Mul (mat3T P) mat3J)
  have hleft : mat3Mul Pinv P = mat3Id := by
    dsimp only [Pinv]
    rw [mat3Mul_assoc, mat3Mul_assoc, hP, mat3J_sq]
  have hright : mat3Mul P Pinv = mat3Id := mat3_right_inv_of_left_inv hleft
  have hconj : mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P)) =
      mat3Mul Pinv (mat3Mul (mat3Mul mat3J M) P) := by
    dsimp only [Pinv]
    calc
      mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P))
          = mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul (mat3Mul mat3Id M) P)) := by
              rw [mat3Mul_id_left]
      _ = mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul (mat3Mul (mat3Mul mat3J mat3J) M) P)) := by
              rw [mat3J_sq]
      _ = mat3Mul (mat3Mul mat3J (mat3Mul (mat3T P) mat3J)) (mat3Mul (mat3Mul mat3J M) P) := by
              simp only [mat3Mul_assoc]
  have htr : mat3Tr (mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P))) =
      mat3Tr (mat3Mul mat3J M) := by
    rw [hconj, mat3Tr_mul_comm, mat3Mul_assoc, hright, mat3Mul_id_right]
  have hdet : mat3Det (mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P))) =
      mat3Det (mat3Mul mat3J M) := by
    rw [hconj, mat3Det_mul Pinv, mat3Det_mul (mat3Mul mat3J M)]
    have hdet_inv : mat3Det Pinv * mat3Det P = 1 := by
      rw [← mat3Det_mul, hleft, mat3Det_id]
    calc
      mat3Det Pinv * (mat3Det (mat3Mul mat3J M) * mat3Det P)
          = (mat3Det Pinv * mat3Det P) * mat3Det (mat3Mul mat3J M) := by ring
      _ = 1 * mat3Det (mat3Mul mat3J M) := by rw [hdet_inv]
      _ = mat3Det (mat3Mul mat3J M) := one_mul _
  unfold confInv
  rw [mat3Mul_smul_right, mat3Det_smul, mat3Tr_smul, hdet, htr]
  have hpow : (alpha * mat3Tr (mat3Mul mat3J M)) ^ 3 =
      alpha ^ 3 * (mat3Tr (mat3Mul mat3J M)) ^ 3 := by ring
  rw [hpow]
  have ha3 : alpha ^ 3 ≠ 0 := pow_ne_zero 3 halpha
  rw [mul_div_mul_left _ _ ha3]

/-! ## Section 5: Part 4 (Closed Form, Sharp Bound `1/54`, Duality, and Strict Separation) -/

private lemma confInv_stdDetMat (rho : Rat) :
    confInv (stdDetMat rho) =
      rho ^ 4 * (rho ^ 2 + 2) ^ 2 / (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) := by
  have hdet : mat3Det (mat3Mul mat3J (stdDetMat rho)) = 4 * rho ^ 4 * (rho ^ 2 + 2) ^ 2 := by
    unfold mat3Det mat3Mul mat3J stdDetMat
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have htr : mat3Tr (mat3Mul mat3J (stdDetMat rho)) = 2 * (rho ^ 4 + 2 * rho ^ 2 + 4) := by
    unfold mat3Tr mat3Mul mat3J stdDetMat
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  unfold confInv
  rw [hdet, htr]
  have hnum : 4 * rho ^ 4 * (rho ^ 2 + 2) ^ 2 = 4 * (rho ^ 4 * (rho ^ 2 + 2) ^ 2) := by ring
  have hden : (2 * (rho ^ 4 + 2 * rho ^ 2 + 4)) ^ 3 =
      4 * (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (by norm_num)

private lemma poly_den_pos (s : Rat) (hs : 0 ≤ s) : 0 < s ^ 2 + 2 * s + 4 :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg s) (mul_nonneg (by norm_num) hs)) (by norm_num)

private lemma part4_proof :
    (∀ rho : Rat, rho ≠ 0 →
      confInv (stdDetMat rho) = rho ^ 4 * (rho ^ 2 + 2) ^ 2 / (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) ∧
      confInv (stdDetMat rho) ≤ 1 / 54 ∧
      (confInv (stdDetMat rho) = 1 / 54 ↔ rho ^ 2 = 2) ∧
      confInv (stdDetMat (2 / rho)) = confInv (stdDetMat rho)) ∧
    (∀ rho1 rho2 : Rat, 0 < rho1 ^ 2 → rho1 ^ 2 < rho2 ^ 2 → rho2 ^ 2 ≤ 2 →
      confInv (stdDetMat rho1) < confInv (stdDetMat rho2) ∧
      ¬ ∃ (P : Mat3) (alpha : Rat),
        IsO21 P ∧ alpha ≠ 0 ∧
        mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul (stdDetMat rho1) P)) = stdDetMat rho2) := by
  constructor
  · intro rho hrho
    have hclosed := confInv_stdDetMat rho
    set s := rho ^ 2
    have hs : 0 < s := rat_sq_pos hrho
    have hDpos : 0 < s ^ 2 + 2 * s + 4 := poly_den_pos s (le_of_lt hs)
    have hD3pos : 0 < (s ^ 2 + 2 * s + 4) ^ 3 := rat_pow3_pos hDpos
    have hdiff : 1 / 54 - confInv (stdDetMat rho) =
        (s - 2) ^ 2 * (s + 1) ^ 2 * (s + 4) ^ 2 / (54 * (s ^ 2 + 2 * s + 4) ^ 3) := by
      rw [hclosed]
      have hden1 : (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3 : Rat) =
          2 * (s ^ 2 + 2 * s + 4) ^ 3 := by dsimp only [s]; ring
      have hnum1 : rho ^ 4 * (rho ^ 2 + 2) ^ 2 = s ^ 2 * (s + 2) ^ 2 := by dsimp only [s]; ring
      rw [hden1, hnum1]
      have hD3ne : (s ^ 2 + 2 * s + 4) ^ 3 ≠ 0 := ne_of_gt hD3pos
      have h54 : (54 : Rat) ≠ 0 := by norm_num
      have h2D : 2 * (s ^ 2 + 2 * s + 4) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) hD3ne
      rw [div_sub_div _ _ h54 h2D]
      have hnum_eq : 1 * (2 * (s ^ 2 + 2 * s + 4) ^ 3) - 54 * (s ^ 2 * (s + 2) ^ 2) =
          2 * ((s - 2) ^ 2 * (s + 1) ^ 2 * (s + 4) ^ 2) := by ring
      have hden_eq : 54 * (2 * (s ^ 2 + 2 * s + 4) ^ 3) =
          2 * (54 * (s ^ 2 + 2 * s + 4) ^ 3) := by ring
      rw [hnum_eq, hden_eq]
      exact mul_div_mul_left _ _ (by norm_num)
    refine ⟨hclosed, ?_, ?_, ?_⟩
    · -- `confInv (stdDetMat rho) ≤ 1 / 54`
      have hnn : 0 ≤ 1 / 54 - confInv (stdDetMat rho) := by
        rw [hdiff]
        exact rat_div_nonneg
          (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (rat_mul_pos (by decide) hD3pos)
      exact sub_nonneg.mp hnn
    · -- `confInv (stdDetMat rho) = 1 / 54 ↔ rho ^ 2 = 2`
      constructor
      · intro heq
        have hzero : (s - 2) ^ 2 * (s + 1) ^ 2 * (s + 4) ^ 2 /
            (54 * (s ^ 2 + 2 * s + 4) ^ 3) = 0 := by
          rw [← hdiff, heq, sub_self]
        have hden_ne : (54 * (s ^ 2 + 2 * s + 4) ^ 3 : Rat) ≠ 0 :=
          mul_ne_zero (by norm_num) (ne_of_gt hD3pos)
        have hnum_z : (s - 2) ^ 2 * (s + 1) ^ 2 * (s + 4) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hzero).resolve_right hden_ne
        have hs1 : (s + 1) ^ 2 ≠ 0 := ne_of_gt (rat_sq_pos (ne_of_gt (add_pos hs (by norm_num))))
        have hs4 : (s + 4) ^ 2 ≠ 0 := ne_of_gt (rat_sq_pos (ne_of_gt (add_pos hs (by norm_num))))
        have h12 : (s - 2) ^ 2 * (s + 1) ^ 2 = 0 := (mul_eq_zero.mp hnum_z).resolve_right hs4
        have h2z : (s - 2) ^ 2 = 0 := (mul_eq_zero.mp h12).resolve_right hs1
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2z)
      · intro hs2
        have hzero : 1 / 54 - confInv (stdDetMat rho) = 0 := by
          rw [hdiff, hs2]
          norm_num
        exact (sub_eq_zero.mp hzero).symm
    · -- Conformal duality `confInv (stdDetMat (2 / rho)) = confInv (stdDetMat rho)`
      rw [confInv_stdDetMat (2 / rho), hclosed]
      have hrho2_ne : rho ^ 2 ≠ 0 := pow_ne_zero 2 hrho
      have hrho4_ne : rho ^ 4 ≠ 0 := pow_ne_zero 4 hrho
      have hrho12_ne : rho ^ 12 ≠ 0 := pow_ne_zero 12 hrho
      have hnum : (2 / rho) ^ 4 * ((2 / rho) ^ 2 + 2) ^ 2 =
          (rho ^ 4 * (rho ^ 2 + 2) ^ 2) * (64 / rho ^ 12) := by
        rw [div_pow, div_pow]
        have h1 : (2 ^ 2 / rho ^ 2 + 2) ^ 2 = (4 + 2 * rho ^ 2) ^ 2 / rho ^ 4 := by
          have hadd : 2 ^ 2 / rho ^ 2 + 2 = (4 + 2 * rho ^ 2) / rho ^ 2 := by
            rw [add_div, mul_div_cancel_right₀ _ hrho2_ne]
            norm_num
          rw [hadd, div_pow]
          have : (rho ^ 2) ^ 2 = rho ^ 4 := by ring
          rw [this]
        rw [h1, div_mul_div_comm, ← mul_div_assoc,
            div_eq_div_iff (mul_ne_zero hrho4_ne hrho4_ne) hrho12_ne]
        ring
      have hden : 2 * ((2 / rho) ^ 4 + 2 * (2 / rho) ^ 2 + 4) ^ 3 =
          (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) * (64 / rho ^ 12) := by
        rw [div_pow, div_pow]
        have h1 : 2 ^ 4 / rho ^ 4 + 2 * (2 ^ 2 / rho ^ 2) + 4 =
            (4 * (rho ^ 4 + 2 * rho ^ 2 + 4)) / rho ^ 4 := by
          rw [eq_div_iff hrho4_ne]
          have h2 : (2 ^ 4 / rho ^ 4 + 2 * (2 ^ 2 / rho ^ 2) + 4) * rho ^ 4 =
              (2 ^ 4 / rho ^ 4) * rho ^ 4 + 2 * ((2 ^ 2 / rho ^ 2) * rho ^ 2) * rho ^ 2 + 4 * rho ^ 4 := by
            ring
          rw [h2, div_mul_cancel₀ _ hrho4_ne, div_mul_cancel₀ _ hrho2_ne]
          ring
        rw [h1, div_pow, ← mul_div_assoc, ← mul_div_assoc]
        have h12 : (rho ^ 4) ^ 3 = rho ^ 12 := by ring
        rw [h12]
        congr 1
        ring
      rw [hnum, hden]
      have hfac_ne : (64 / rho ^ 12 : Rat) ≠ 0 := div_ne_zero (by norm_num) hrho12_ne
      exact mul_div_mul_right _ _ hfac_ne
  · -- Strict separation on `0 < rho1^2 < rho2^2 ≤ 2`
    intro rho1 rho2 h1 h12 h2
    set s1 := rho1 ^ 2
    set s2 := rho2 ^ 2
    have hlt : confInv (stdDetMat rho1) < confInv (stdDetMat rho2) := by
      rw [confInv_stdDetMat rho1, confInv_stdDetMat rho2]
      have hs2pos : 0 < s2 := lt_trans h1 h12
      have hs1_ne : s1 ≠ 0 := ne_of_gt h1
      have hs2_ne : s2 ≠ 0 := ne_of_gt hs2pos
      have hD1 : 0 < s1 ^ 2 + 2 * s1 + 4 := poly_den_pos s1 (le_of_lt h1)
      have hD2 : 0 < s2 ^ 2 + 2 * s2 + 4 := poly_den_pos s2 (le_of_lt hs2pos)
      have hrew1 : rho1 ^ 4 * (rho1 ^ 2 + 2) ^ 2 / (2 * (rho1 ^ 4 + 2 * rho1 ^ 2 + 4) ^ 3) =
          s1 ^ 2 * (s1 + 2) ^ 2 / (2 * (s1 ^ 2 + 2 * s1 + 4) ^ 3) := by
        dsimp only [s1]
        have h1' : rho1 ^ 4 = (rho1 ^ 2) ^ 2 := by ring
        rw [h1']
      have hrew2 : rho2 ^ 4 * (rho2 ^ 2 + 2) ^ 2 / (2 * (rho2 ^ 4 + 2 * rho2 ^ 2 + 4) ^ 3) =
          s2 ^ 2 * (s2 + 2) ^ 2 / (2 * (s2 ^ 2 + 2 * s2 + 4) ^ 3) := by
        dsimp only [s2]
        have h2' : rho2 ^ 4 = (rho2 ^ 2) ^ 2 := by ring
        rw [h2']
      rw [hrew1, hrew2]
      set a : Rat := s2 + 4 / s2 + 2
      set b : Rat := s1 + 4 / s1 + 2
      have ha : 0 < a := add_pos (add_pos hs2pos (rat_div_pos (by norm_num) hs2pos)) (by norm_num)
      have hba : a < b := by
        have hdiff_u : b - a = (s2 - s1) * (4 - s1 * s2) / (s1 * s2) := by
          dsimp only [a, b]
          rw [eq_div_iff (mul_ne_zero hs1_ne hs2_ne)]
          have hl : (s1 + 4 / s1 + 2 - (s2 + 4 / s2 + 2)) * (s1 * s2) =
              (s1 - s2) * s1 * s2 + 4 * ((1 / s1) * s1) * s2 - 4 * ((1 / s2) * s2) * s1 := by
            ring
          rw [hl, one_div_mul_cancel hs1_ne, one_div_mul_cancel hs2_ne]
          ring
        have h4 : s1 * s2 < 4 := by
          have h1lt2 : s1 < 2 := lt_of_lt_of_le h12 h2
          have hmul1 : s1 * s2 < 2 * s2 := rat_mul_lt_mul_of_pos_right h1lt2 hs2pos
          have hmul2 : 2 * s2 ≤ 2 * 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
          exact lt_of_lt_of_le hmul1 (le_trans hmul2 (by norm_num))
        have hpos_u : 0 < b - a := by
          rw [hdiff_u]
          exact rat_div_pos (rat_mul_pos (sub_pos.mpr h12) (sub_pos.mpr h4)) (rat_mul_pos h1 hs2pos)
        exact sub_pos.mp hpos_u
      have hb : 0 < b := lt_trans ha hba
      have hu1_eq : s1 ^ 2 * (s1 + 2) ^ 2 / (2 * (s1 ^ 2 + 2 * s1 + 4) ^ 3) =
          (b + 2) / (2 * b ^ 3) := by
        have hb_eq : b = (s1 ^ 2 + 2 * s1 + 4) / s1 := by
          dsimp only [b]
          rw [eq_div_iff hs1_ne]
          have hmul : (s1 + 4 / s1 + 2) * s1 = s1 * s1 + (4 / s1) * s1 + 2 * s1 := by ring
          rw [hmul, div_mul_cancel₀ _ hs1_ne]
          ring
        have hb2_eq : b + 2 = (s1 + 2) ^ 2 / s1 := by
          rw [hb_eq, eq_div_iff hs1_ne]
          have hmul : ((s1 ^ 2 + 2 * s1 + 4) / s1 + 2) * s1 =
              ((s1 ^ 2 + 2 * s1 + 4) / s1) * s1 + 2 * s1 := by ring
          rw [hmul, div_mul_cancel₀ _ hs1_ne]
          ring
        rw [hb2_eq, hb_eq, div_pow, ← mul_div_assoc]
        have hs1_3 : s1 ^ 3 ≠ 0 := pow_ne_zero 3 hs1_ne
        have hD1_3 : (s1 ^ 2 + 2 * s1 + 4) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hD1)
        rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (by norm_num) hD1_3)
          (mul_ne_zero hs1_ne (mul_ne_zero (by norm_num) hD1_3))]
        ring
      have hu2_eq : s2 ^ 2 * (s2 + 2) ^ 2 / (2 * (s2 ^ 2 + 2 * s2 + 4) ^ 3) =
          (a + 2) / (2 * a ^ 3) := by
        have ha_eq : a = (s2 ^ 2 + 2 * s2 + 4) / s2 := by
          dsimp only [a]
          rw [eq_div_iff hs2_ne]
          have hmul : (s2 + 4 / s2 + 2) * s2 = s2 * s2 + (4 / s2) * s2 + 2 * s2 := by ring
          rw [hmul, div_mul_cancel₀ _ hs2_ne]
          ring
        have ha2_eq : a + 2 = (s2 + 2) ^ 2 / s2 := by
          rw [ha_eq, eq_div_iff hs2_ne]
          have hmul : ((s2 ^ 2 + 2 * s2 + 4) / s2 + 2) * s2 =
              ((s2 ^ 2 + 2 * s2 + 4) / s2) * s2 + 2 * s2 := by ring
          rw [hmul, div_mul_cancel₀ _ hs2_ne]
          ring
        rw [ha2_eq, ha_eq, div_pow, ← mul_div_assoc]
        have hs2_3 : s2 ^ 3 ≠ 0 := pow_ne_zero 3 hs2_ne
        have hD2_3 : (s2 ^ 2 + 2 * s2 + 4) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hD2)
        rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (by norm_num) hD2_3)
          (mul_ne_zero hs2_ne (mul_ne_zero (by norm_num) hD2_3))]
        ring
      rw [hu1_eq, hu2_eq]
      refine rat_div_lt_div (rat_mul_pos (by norm_num) (rat_pow3_pos hb))
        (rat_mul_pos (by norm_num) (rat_pow3_pos ha)) ?_
      have hfactor : (a + 2) * (2 * b ^ 3) - (b + 2) * (2 * a ^ 3) =
          2 * (b - a) * (a * b * (b + a) + 2 * (b ^ 2 + a * b + a ^ 2)) := by ring
      have hpos : 0 < (a + 2) * (2 * b ^ 3) - (b + 2) * (2 * a ^ 3) := by
        rw [hfactor]
        have hsum : 0 < a * b * (b + a) + 2 * (b ^ 2 + a * b + a ^ 2) :=
          add_pos (rat_mul_pos (rat_mul_pos ha hb) (add_pos hb ha))
            (rat_mul_pos (by norm_num)
              (add_pos (add_pos (rat_sq_pos (ne_of_gt hb)) (rat_mul_pos ha hb)) (rat_sq_pos (ne_of_gt ha))))
        exact rat_mul_pos (rat_mul_pos (by norm_num) (sub_pos.mpr hba)) hsum
      exact sub_pos.mp hpos
    refine ⟨hlt, ?_⟩
    rintro ⟨P, alpha, hP, halpha, heq⟩
    have hinv := part3_proof (stdDetMat rho1) P alpha hP halpha
    rw [heq] at hinv
    exact ne_of_lt hlt hinv.symm

/-! ## Section 6: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_435816.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
