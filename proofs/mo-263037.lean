import OMAStatements.S_mo_263037

open OMA.S_mo_263037

/-!
# First-Principles Proof for mo-263037

Complete proof of all four parts of OMA.S_mo_263037.main:
1. Master Orbit-Torus Dichotomy for SO_4(k) inside SO_5(k) via explicit 5x5 hyperbolic
   boost matrices, 2x2 minor construction of hyperbolic partners, and Sylvester's
   determinant identity.
2. Orbit Distinction Obstruction forcing chi_1 = delta_1 or chi_2 = delta_2.
3. Mackey Filtration Vanishing by induction along finite H-invariant filtrations.
4. Existence of generic Satake parameters (s_1, s_2) avoiding any finite set of
   reducibility walls and failing distinction on every H-orbit.
-/

/-! ## Section 1: Bilinear Form Basics, Sylvester Identity, and Hyperbolic Boosts -/

private lemma bilin_expand {k : Type} [Field k] (c : k) (u v : Fin 5 → k) :
    bilin c u v = u 0 * v 4 + u 1 * v 3 + c * u 2 * v 2 + u 3 * v 1 + u 4 * v 0 := by
  simp [bilin, dotProduct, Matrix.mulVec, formJ, Fin.sum_univ_five]
  ring

private lemma bilin_symm {k : Type} [Field k] (c : k) (u v : Fin 5 → k) :
    bilin c u v = bilin c v u := by
  rw [bilin_expand, bilin_expand]
  ring

private lemma bilin_add_left {k : Type} [Field k] (c : k) (u₁ u₂ v : Fin 5 → k) :
    bilin c (u₁ + u₂) v = bilin c u₁ v + bilin c u₂ v := by
  simp only [bilin_expand, Pi.add_apply]
  ring

private lemma bilin_add_right {k : Type} [Field k] (c : k) (u v₁ v₂ : Fin 5 → k) :
    bilin c u (v₁ + v₂) = bilin c u v₁ + bilin c u v₂ := by
  simp only [bilin_expand, Pi.add_apply]
  ring

private lemma bilin_smul_left {k : Type} [Field k] (c : k) (r : k) (u v : Fin 5 → k) :
    bilin c (r • u) v = r * bilin c u v := by
  simp only [bilin_expand, Pi.smul_apply, smul_eq_mul]
  ring

private lemma bilin_smul_right {k : Type} [Field k] (c : k) (r : k) (u v : Fin 5 → k) :
    bilin c u (r • v) = r * bilin c u v := by
  simp only [bilin_expand, Pi.smul_apply, smul_eq_mul]
  ring

private lemma bilin_sub_left {k : Type} [Field k] (c : k) (u₁ u₂ v : Fin 5 → k) :
    bilin c (u₁ - u₂) v = bilin c u₁ v - bilin c u₂ v := by
  simp only [bilin_expand, Pi.sub_apply]
  ring

private lemma bilin_sub_right {k : Type} [Field k] (c : k) (u v₁ v₂ : Fin 5 → k) :
    bilin c u (v₁ - v₂) = bilin c u v₁ - bilin c u v₂ := by
  simp only [bilin_expand, Pi.sub_apply]
  ring

private lemma bilin_anisoVec {k : Type} [Field k] (c : k) (u : Fin 5 → k) :
    bilin c u (anisoVec k) = c * u 2 := by
  simp [bilin_expand, anisoVec]

private lemma formJ_mulVec_apply {k : Type} [Field k] (c : k) (v : Fin 5 → k) :
    (formJ k c).mulVec v 0 = v 4 ∧
    (formJ k c).mulVec v 1 = v 3 ∧
    (formJ k c).mulVec v 2 = c * v 2 ∧
    (formJ k c).mulVec v 3 = v 1 ∧
    (formJ k c).mulVec v 4 = v 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, formJ]

private lemma det_one_add_mul_comm {k : Type} [Field k]
    (U : Matrix (Fin 5) (Fin 2) k) (V : Matrix (Fin 2) (Fin 5) k) :
    (1 + U * V).det = (1 + V * U).det := by
  have h1 : Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) k) 0 (-V) 1 *
      Matrix.fromBlocks 1 U 0 (1 + V * U) = Matrix.fromBlocks 1 U (-V) 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_add, Matrix.neg_mul]
  have h2 : Matrix.fromBlocks (1 + U * V) U 0 (1 : Matrix (Fin 2) (Fin 2) k) *
      Matrix.fromBlocks 1 0 (-V) 1 = Matrix.fromBlocks 1 U (-V) 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_neg]
  have hd1 := congrArg Matrix.det h1
  have hd2 := congrArg Matrix.det h2
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, mul_one] at hd1 hd2
  exact hd2.trans hd1.symm

private def boostU {k : Type} [Field k] (e f : Fin 5 → k) (a : kˣ) :
    Matrix (Fin 5) (Fin 2) k :=
  Matrix.of fun i j => if j = 0 then ((a : k) - 1) * e i else ((a⁻¹ : kˣ) - 1) * f i

private def boostV {k : Type} [Field k] (c : k) (e f : Fin 5 → k) :
    Matrix (Fin 2) (Fin 5) k :=
  Matrix.of fun j i => if j = 0 then ((formJ k c).mulVec f) i else ((formJ k c).mulVec e) i

private def boostMat {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ) :
    Matrix (Fin 5) (Fin 5) k :=
  1 + boostU e f a * boostV c e f

private lemma boostMat_mulVec {k : Type} [Field k] (c : k) (e f v : Fin 5 → k) (a : kˣ) :
    (boostMat c e f a).mulVec v =
      v + (((a : k) - 1) * bilin c f v) • e + (((a⁻¹ : kˣ) - 1) * bilin c e v) • f := by
  ext i
  simp only [boostMat, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hv0 : (boostV c e f).mulVec v 0 = bilin c f v := by
    change ∑ j : Fin 5, ((formJ k c).mulVec f) j * v j = bilin c f v
    rw [Fin.sum_univ_five, bilin_expand]
    have hf := formJ_mulVec_apply c f
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
    ring
  have hv1 : (boostV c e f).mulVec v 1 = bilin c e v := by
    change ∑ j : Fin 5, ((formJ k c).mulVec e) j * v j = bilin c e v
    rw [Fin.sum_univ_five, bilin_expand]
    have he := formJ_mulVec_apply c e
    rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
    ring
  have hu : (boostU e f a).mulVec ((boostV c e f).mulVec v) i =
      ((a : k) - 1) * bilin c f v * e i + ((a⁻¹ : kˣ) - 1) * bilin c e v * f i := by
    change ∑ j : Fin 2, boostU e f a i j * (boostV c e f).mulVec v j = _
    rw [Fin.sum_univ_two, hv0, hv1]
    simp only [boostU, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    ring
  rw [hu]
  ring

private lemma boostMat_bilin {k : Type} [Field k] (c : k) (e f u v : Fin 5 → k) (a : kˣ)
    (he : bilin c e e = 0) (hf : bilin c f f = 0) (hef : bilin c e f = 1) :
    bilin c ((boostMat c e f a).mulVec u) ((boostMat c e f a).mulVec v) = bilin c u v := by
  have hfe : bilin c f e = 1 := by rw [bilin_symm, hef]
  have ha : (a : k) * (a⁻¹ : kˣ) = 1 := by
    exact_mod_cast a.mul_inv
  have hcoef : ((a : k) - 1) + ((a⁻¹ : kˣ) - 1) + ((a : k) - 1) * ((a⁻¹ : kˣ) - 1) = 0 := by
    calc ((a : k) - 1) + ((a⁻¹ : kˣ) - 1) + ((a : k) - 1) * ((a⁻¹ : kˣ) - 1)
        = (a : k) * (a⁻¹ : kˣ) - 1 := by ring
      _ = 0 := by rw [ha, sub_self]
  rw [boostMat_mulVec, boostMat_mulVec]
  simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right, he, hf, hef, hfe]
  have hbu_e : bilin c u e = bilin c e u := bilin_symm c u e
  have hbu_f : bilin c u f = bilin c f u := bilin_symm c u f
  rw [hbu_e, hbu_f]
  calc _ = bilin c u v +
          (((a : k) - 1) + ((a⁻¹ : kˣ) - 1) + ((a : k) - 1) * ((a⁻¹ : kˣ) - 1)) *
            (bilin c f u * bilin c e v + bilin c e u * bilin c f v) := by ring
    _ = bilin c u v := by rw [hcoef, zero_mul, add_zero]

private lemma boostMat_orth {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ)
    (he : bilin c e e = 0) (hf : bilin c f f = 0) (hef : bilin c e f = 1) :
    (boostMat c e f a).transpose * formJ k c * boostMat c e f a = formJ k c := by
  ext i j
  have hL : dotProduct ((boostMat c e f a).mulVec (Pi.single i 1))
      ((formJ k c).mulVec ((boostMat c e f a).mulVec (Pi.single j 1))) =
      ((boostMat c e f a).transpose * formJ k c * boostMat c e f a) i j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hR : ((formJ k c).mulVec (Pi.single j 1)) i = formJ k c i j := by
    simp [Matrix.mulVec_single]
  have h_eq : dotProduct ((boostMat c e f a).mulVec (Pi.single i 1))
      ((formJ k c).mulVec ((boostMat c e f a).mulVec (Pi.single j 1))) =
      ((formJ k c).mulVec (Pi.single j 1)) i := by
    simpa [bilin, dotProduct_single] using
      boostMat_bilin c e f (Pi.single i 1) (Pi.single j 1) a he hf hef
  rw [← hL, h_eq, hR]

private lemma boostMat_det {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ)
    (he : bilin c e e = 0) (hf : bilin c f f = 0) (hef : bilin c e f = 1) :
    (boostMat c e f a).det = 1 := by
  have hfe : bilin c f e = 1 := by rw [bilin_symm, hef]
  rw [boostMat, det_one_add_mul_comm, Matrix.det_fin_two]
  have h00 : ((1 : Matrix (Fin 2) (Fin 2) k) + boostV c e f * boostU e f a) 0 0 = (a : k) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, boostV, boostU,
      Matrix.of_apply, ↓reduceIte, Fin.sum_univ_five]
    have hfJ := formJ_mulVec_apply c f
    rw [hfJ.1, hfJ.2.1, hfJ.2.2.1, hfJ.2.2.2.1, hfJ.2.2.2.2]
    have hfe' : f 0 * e 4 + f 1 * e 3 + c * f 2 * e 2 + f 3 * e 1 + f 4 * e 0 = 1 := by
      simpa [bilin_expand] using hfe
    calc 1 + (f 4 * (((a : k) - 1) * e 0) + f 3 * (((a : k) - 1) * e 1) +
            c * f 2 * (((a : k) - 1) * e 2) + f 1 * (((a : k) - 1) * e 3) +
            f 0 * (((a : k) - 1) * e 4))
        = 1 + ((a : k) - 1) * (f 0 * e 4 + f 1 * e 3 + c * f 2 * e 2 + f 3 * e 1 + f 4 * e 0) := by
            ring
      _ = (a : k) := by rw [hfe']; ring
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) k) + boostV c e f * boostU e f a) 1 1 = (a⁻¹ : kˣ) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, boostV, boostU,
      Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.sum_univ_five]
    have heJ := formJ_mulVec_apply c e
    rw [heJ.1, heJ.2.1, heJ.2.2.1, heJ.2.2.2.1, heJ.2.2.2.2]
    have hef' : e 0 * f 4 + e 1 * f 3 + c * e 2 * f 2 + e 3 * f 1 + e 4 * f 0 = 1 := by
      simpa [bilin_expand] using hef
    calc 1 + (e 4 * (((a⁻¹ : kˣ) - 1) * f 0) + e 3 * (((a⁻¹ : kˣ) - 1) * f 1) +
            c * e 2 * (((a⁻¹ : kˣ) - 1) * f 2) + e 1 * (((a⁻¹ : kˣ) - 1) * f 3) +
            e 0 * (((a⁻¹ : kˣ) - 1) * f 4))
        = 1 + ((a⁻¹ : kˣ) - 1) *
            (e 0 * f 4 + e 1 * f 3 + c * e 2 * f 2 + e 3 * f 1 + e 4 * f 0) := by ring
      _ = (a⁻¹ : kˣ) := by rw [hef']; ring
  have h01 : ((1 : Matrix (Fin 2) (Fin 2) k) + boostV c e f * boostU e f a) 0 1 = 0 := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
      Matrix.mul_apply, boostV, boostU, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Fin.sum_univ_five]
    have hfJ := formJ_mulVec_apply c f
    rw [hfJ.1, hfJ.2.1, hfJ.2.2.1, hfJ.2.2.2.1, hfJ.2.2.2.2]
    have hf' : f 0 * f 4 + f 1 * f 3 + c * f 2 * f 2 + f 3 * f 1 + f 4 * f 0 = 0 := by
      simpa [bilin_expand] using hf
    calc f 4 * (((a⁻¹ : kˣ) - 1) * f 0) + f 3 * (((a⁻¹ : kˣ) - 1) * f 1) +
          c * f 2 * (((a⁻¹ : kˣ) - 1) * f 2) + f 1 * (((a⁻¹ : kˣ) - 1) * f 3) +
          f 0 * (((a⁻¹ : kˣ) - 1) * f 4)
        = ((a⁻¹ : kˣ) - 1) *
            (f 0 * f 4 + f 1 * f 3 + c * f 2 * f 2 + f 3 * f 1 + f 4 * f 0) := by ring
      _ = 0 := by rw [hf', mul_zero]
  have h10 : ((1 : Matrix (Fin 2) (Fin 2) k) + boostV c e f * boostU e f a) 1 0 = 0 := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
      Matrix.mul_apply, boostV, boostU, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Fin.sum_univ_five]
    have heJ := formJ_mulVec_apply c e
    rw [heJ.1, heJ.2.1, heJ.2.2.1, heJ.2.2.2.1, heJ.2.2.2.2]
    have he' : e 0 * e 4 + e 1 * e 3 + c * e 2 * e 2 + e 3 * e 1 + e 4 * e 0 = 0 := by
      simpa [bilin_expand] using he
    calc e 4 * (((a : k) - 1) * e 0) + e 3 * (((a : k) - 1) * e 1) +
          c * e 2 * (((a : k) - 1) * e 2) + e 1 * (((a : k) - 1) * e 3) +
          e 0 * (((a : k) - 1) * e 4)
        = ((a : k) - 1) *
            (e 0 * e 4 + e 1 * e 3 + c * e 2 * e 2 + e 3 * e 1 + e 4 * e 0) := by ring
      _ = 0 := by rw [he', mul_zero]
  rw [h00, h11, h01, h10, mul_zero, sub_zero]
  exact_mod_cast a.mul_inv

private def hyperbolicBoost {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ)
    (he : bilin c e e = 0) (hf : bilin c f f = 0) (hef : bilin c e f = 1) : SO5 k c where
  mat := boostMat c e f a
  orth := boostMat_orth c e f a he hf hef
  det_one := boostMat_det c e f a he hf hef

/-! ## Section 2: Explicit Construction of Hyperbolic Partners and Master Dichotomy -/

private lemma exists_nonzero_minor {k : Type} [Field k] (x y : Fin 5 → k)
    (hind : ∀ r s : k, r • x + s • y = 0 → r = 0 ∧ s = 0) :
    ∃ p q : Fin 5, x p * y q - x q * y p ≠ 0 := by
  by_contra h
  push Not at h
  have hx_ne : ∃ p : Fin 5, x p ≠ 0 := by
    by_contra hx0
    push Not at hx0
    have hzero : (1 : k) • x + (0 : k) • y = 0 := by
      ext i
      simp [hx0 i]
    exact one_ne_zero (hind 1 0 hzero).1
  obtain ⟨p, hp⟩ := hx_ne
  have hdep : (y p) • x + (-x p) • y = 0 := by
    ext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hpq : x p * y q - x q * y p = 0 := h p q
    have hmul : x p * y q = x q * y p := sub_eq_zero.mp hpq
    calc y p * x q + -x p * y q = -(x p * y q - x q * y p) := by ring
      _ = 0 := by rw [hpq, neg_zero]
  have h0 := (hind (y p) (-x p) hdep).2
  exact hp (neg_eq_zero.mp h0)

private lemma exists_hyperbolic_partner {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (c : k)
    (e u : Fin 5 → k)
    (he2 : e 2 = 0) (hu2 : u 2 = 0)
    (hee : bilin c e e = 0) (heu : bilin c e u = 0)
    (hind : ∀ r s : k, r • e + s • u = 0 → r = 0 ∧ s = 0) :
    ∃ f : Fin 5 → k, f 2 = 0 ∧ bilin c f f = 0 ∧ bilin c e f = 1 ∧ bilin c u f = 0 := by
  let x : Fin 5 → k := (formJ k c).mulVec e
  let y : Fin 5 → k := (formJ k c).mulVec u
  have hx2 : x 2 = 0 := by
    have h := (formJ_mulVec_apply c e).2.2.1
    change (formJ k c).mulVec e 2 = 0
    rw [h, he2, mul_zero]
  have hy2 : y 2 = 0 := by
    have h := (formJ_mulVec_apply c u).2.2.1
    change (formJ k c).mulVec u 2 = 0
    rw [h, hu2, mul_zero]
  have hxy_ind : ∀ r s : k, r • x + s • y = 0 → r = 0 ∧ s = 0 := by
    intro r s hrs
    apply hind r s
    ext i
    have hJ : ∀ j : Fin 5, r * x j + s * y j = 0 := fun j => by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hrs j
    have heJ := formJ_mulVec_apply c e
    have huJ := formJ_mulVec_apply c u
    fin_cases i
    · simpa [x, y, heJ.2.2.2.2, huJ.2.2.2.2] using hJ 4
    · simpa [x, y, heJ.2.2.2.1, huJ.2.2.2.1] using hJ 3
    · simp [he2, hu2]
    · simpa [x, y, heJ.2.1, huJ.2.1] using hJ 1
    · simpa [x, y, heJ.1, huJ.1] using hJ 0
  obtain ⟨p, q, hd⟩ := exists_nonzero_minor x y hxy_ind
  have hp2 : p ≠ 2 := by
    intro hp
    subst hp
    apply hd
    rw [hx2, hy2]
    ring
  have hq2 : q ≠ 2 := by
    intro hq
    subst hq
    apply hd
    rw [hx2, hy2]
    ring
  let d : k := x p * y q - x q * y p
  let w : Fin 5 → k := (y q / d) • Pi.single p 1 + (-y p / d) • Pi.single q 1
  have hw2 : w 2 = 0 := by
    simp [w, Pi.single_eq_of_ne hp2.symm, Pi.single_eq_of_ne hq2.symm]
  have hdot : ∀ z : Fin 5 → k, dotProduct z w = z p * (y q / d) + z q * (-y p / d) := fun z => by
    simp only [w, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    ring
  have hew : bilin c e w = 1 := by
    have h1 : bilin c e w = dotProduct x w := by
      simp only [bilin, x, dotProduct, Fin.sum_univ_five]
      have heJ := formJ_mulVec_apply c e
      have hwJ := formJ_mulVec_apply c w
      rw [heJ.1, heJ.2.1, heJ.2.2.1, heJ.2.2.2.1, heJ.2.2.2.2,
        hwJ.1, hwJ.2.1, hwJ.2.2.1, hwJ.2.2.2.1, hwJ.2.2.2.2]
      ring
    rw [h1, hdot x]
    change x p * (y q / (x p * y q - x q * y p)) + x q * (-y p / (x p * y q - x q * y p)) = 1
    field_simp [hd]
    ring
  have huw : bilin c u w = 0 := by
    have h1 : bilin c u w = dotProduct y w := by
      simp only [bilin, y, dotProduct, Fin.sum_univ_five]
      have huJ := formJ_mulVec_apply c u
      have hwJ := formJ_mulVec_apply c w
      rw [huJ.1, huJ.2.1, huJ.2.2.1, huJ.2.2.2.1, huJ.2.2.2.2,
        hwJ.1, hwJ.2.1, hwJ.2.2.1, hwJ.2.2.2.1, hwJ.2.2.2.2]
      ring
    rw [h1, hdot y]
    ring
  let f : Fin 5 → k := w - (bilin c w w / 2) • e
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · simp [f, hw2, he2]
  · simp only [f, bilin_sub_left, bilin_sub_right, bilin_smul_left, bilin_smul_right,
      hee, hew, bilin_symm c w e]
    field_simp [h2]
    ring
  · simp only [f, bilin_sub_right, bilin_smul_right, hee, hew]
    ring
  · simp only [f, bilin_sub_right, bilin_smul_right, huw, bilin_symm c u e, heu]
    ring

private lemma so4_orbit_torus_dichotomy
    (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
    (F : IsotropicFlag k c) :
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g a 1) ∨
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g 1 a) := by
  by_cases h1 : F.e1 2 = 0
  · left
    let u : Fin 5 → k := fun i => if i = 2 then 0 else F.e2 i
    have hu2 : u 2 = 0 := by simp [u]
    have heu : bilin c F.e1 u = 0 := by
      have h := F.ortho12
      simp only [bilin_expand, u, h1] at h ⊢
      simpa using h
    have hind : ∀ r s : k, r • F.e1 + s • u = 0 → r = 0 ∧ s = 0 := by
      intro r s hrs
      by_cases h2z : F.e2 2 = 0
      · have hu_eq : u = F.e2 := by
          ext i
          by_cases hi : i = 2
          · subst hi; simp [u, h2z]
          · simp [u, hi]
        rw [hu_eq] at hrs
        exact F.indep r s hrs
      · have huu : bilin c u u = -(c * F.e2 2 * F.e2 2) := by
          have h := F.iso2
          rw [bilin_expand] at h ⊢
          have hu_eval : u 0 = F.e2 0 ∧ u 1 = F.e2 1 ∧ u 2 = 0 ∧ u 3 = F.e2 3 ∧ u 4 = F.e2 4 := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [u]
          rw [hu_eval.1, hu_eval.2.1, hu_eval.2.2.1, hu_eval.2.2.2.1, hu_eval.2.2.2.2]
          calc F.e2 0 * F.e2 4 + F.e2 1 * F.e2 3 + c * 0 * 0 + F.e2 3 * F.e2 1 + F.e2 4 * F.e2 0
              = (F.e2 0 * F.e2 4 + F.e2 1 * F.e2 3 + c * F.e2 2 * F.e2 2 +
                  F.e2 3 * F.e2 1 + F.e2 4 * F.e2 0) - c * F.e2 2 * F.e2 2 := by ring
            _ = -(c * F.e2 2 * F.e2 2) := by rw [h, zero_sub]
        have huu_ne : bilin c u u ≠ 0 := by
          rw [huu]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc h2z) h2z)
        have hs0 : s = 0 := by
          by_contra hs
          have hsu : s • u = (-r) • F.e1 := by
            ext i
            have hi := congrFun hrs i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            calc s * u i = (r * F.e1 i + s * u i) - r * F.e1 i := by ring
              _ = -r * F.e1 i := by rw [hi]; ring
          have hcalc : s * s * bilin c u u = 0 := by
            calc s * s * bilin c u u
                = bilin c (s • u) (s • u) := by
                    rw [bilin_smul_left, bilin_smul_right]; ring
              _ = bilin c ((-r) • F.e1) ((-r) • F.e1) := by rw [hsu]
              _ = 0 := by rw [bilin_smul_left, bilin_smul_right, F.iso1, mul_zero, mul_zero]
          exact mul_ne_zero (mul_ne_zero hs hs) huu_ne hcalc
        subst hs0
        have hr0 : r = 0 := (F.indep r 0 (by simpa using hrs)).1
        exact ⟨hr0, rfl⟩
    obtain ⟨f, hf2, hff, hef, huf⟩ :=
      exists_hyperbolic_partner h2 c F.e1 u h1 hu2 F.iso1 heu hind
    have hf_e2 : bilin c f F.e2 = 0 := by
      have h := huf
      rw [bilin_expand] at h ⊢
      have hu_eval : u 0 = F.e2 0 ∧ u 1 = F.e2 1 ∧ u 2 = 0 ∧ u 3 = F.e2 3 ∧ u 4 = F.e2 4 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [u]
      rw [hu_eval.1, hu_eval.2.1, hu_eval.2.2.1, hu_eval.2.2.2.1, hu_eval.2.2.2.2] at h
      rw [hf2] at h ⊢
      calc f 0 * F.e2 4 + f 1 * F.e2 3 + c * 0 * F.e2 2 + f 3 * F.e2 1 + f 4 * F.e2 0
          = F.e2 0 * f 4 + F.e2 1 * f 3 + c * 0 * 0 + F.e2 3 * f 1 + F.e2 4 * f 0 := by ring
        _ = 0 := h
    intro a
    let g := hyperbolicBoost c F.e1 f a F.iso1 hff hef
    refine ⟨g, ?_, ?_, ?_⟩
    · change (boostMat c F.e1 f a).mulVec (anisoVec k) = anisoVec k
      rw [boostMat_mulVec]
      have hb1 : bilin c F.e1 (anisoVec k) = 0 := by rw [bilin_anisoVec, h1, mul_zero]
      have hb2 : bilin c f (anisoVec k) = 0 := by rw [bilin_anisoVec, hf2, mul_zero]
      rw [hb1, hb2]
      simp
    · change (boostMat c F.e1 f a).mulVec F.e1 = (a : k) • F.e1
      rw [boostMat_mulVec, F.iso1, bilin_symm c f F.e1, hef]
      ext i
      simp
      ring
    · refine ⟨0, ?_⟩
      change (boostMat c F.e1 f a).mulVec F.e2 = (0 : k) • F.e1 + (1 : k) • F.e2
      rw [boostMat_mulVec, hf_e2, F.ortho12]
      simp
  · right
    let β : k := F.e2 2 / F.e1 2
    let e2' : Fin 5 → k := F.e2 - β • F.e1
    have he2'_2 : e2' 2 = 0 := by
      simp only [e2', β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1]
      ring
    have he2'_iso : bilin c e2' e2' = 0 := by
      simp only [e2', bilin_sub_left, bilin_sub_right, bilin_smul_left, bilin_smul_right,
        F.iso1, F.iso2, F.ortho12, bilin_symm c F.e2 F.e1]
      ring
    have he2'_e1 : bilin c e2' F.e1 = 0 := by
      simp only [e2', bilin_sub_left, bilin_smul_left, F.iso1, bilin_symm c F.e2 F.e1, F.ortho12]
      ring
    let u : Fin 5 → k := fun i => if i = 2 then 0 else F.e1 i
    have hu2 : u 2 = 0 := by simp [u]
    have he2'_u : bilin c e2' u = 0 := by
      have h := he2'_e1
      simp only [bilin_expand, u, he2'_2] at h ⊢
      simpa using h
    have hind : ∀ r s : k, r • e2' + s • u = 0 → r = 0 ∧ s = 0 := by
      intro r s hrs
      have huu : bilin c u u = -(c * F.e1 2 * F.e1 2) := by
        have h := F.iso1
        rw [bilin_expand] at h ⊢
        have hu_eval : u 0 = F.e1 0 ∧ u 1 = F.e1 1 ∧ u 2 = 0 ∧ u 3 = F.e1 3 ∧ u 4 = F.e1 4 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [u]
        rw [hu_eval.1, hu_eval.2.1, hu_eval.2.2.1, hu_eval.2.2.2.1, hu_eval.2.2.2.2]
        calc F.e1 0 * F.e1 4 + F.e1 1 * F.e1 3 + c * 0 * 0 + F.e1 3 * F.e1 1 + F.e1 4 * F.e1 0
            = (F.e1 0 * F.e1 4 + F.e1 1 * F.e1 3 + c * F.e1 2 * F.e1 2 +
                F.e1 3 * F.e1 1 + F.e1 4 * F.e1 0) - c * F.e1 2 * F.e1 2 := by ring
          _ = -(c * F.e1 2 * F.e1 2) := by rw [h, zero_sub]
      have huu_ne : bilin c u u ≠ 0 := by
        rw [huu]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc h1) h1)
      have hs0 : s = 0 := by
        by_contra hs
        have hsu : s • u = (-r) • e2' := by
          ext i
          have hi := congrFun hrs i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          calc s * u i = (r * e2' i + s * u i) - r * e2' i := by ring
            _ = -r * e2' i := by rw [hi]; ring
        have hcalc : s * s * bilin c u u = 0 := by
          calc s * s * bilin c u u
              = bilin c (s • u) (s • u) := by
                  rw [bilin_smul_left, bilin_smul_right]; ring
            _ = bilin c ((-r) • e2') ((-r) • e2') := by rw [hsu]
            _ = 0 := by rw [bilin_smul_left, bilin_smul_right, he2'_iso, mul_zero, mul_zero]
        exact mul_ne_zero (mul_ne_zero hs hs) huu_ne hcalc
      subst hs0
      have hr_e2' : (-r * β) • F.e1 + r • F.e2 = 0 := by
        ext i
        have hi := congrFun hrs i
        simp only [e2', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          zero_mul, add_zero, Pi.zero_apply] at hi ⊢
        calc -r * β * F.e1 i + r * F.e2 i = r * (F.e2 i - β * F.e1 i) := by ring
          _ = 0 := hi
      have hr0 : r = 0 := (F.indep (-r * β) r hr_e2').2
      exact ⟨hr0, rfl⟩
    obtain ⟨f, hf2, hff, he2'f, huf⟩ :=
      exists_hyperbolic_partner h2 c e2' u he2'_2 hu2 he2'_iso he2'_u hind
    have hf_e1 : bilin c f F.e1 = 0 := by
      have h := huf
      rw [bilin_expand] at h ⊢
      have hu_eval : u 0 = F.e1 0 ∧ u 1 = F.e1 1 ∧ u 2 = 0 ∧ u 3 = F.e1 3 ∧ u 4 = F.e1 4 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [u]
      rw [hu_eval.1, hu_eval.2.1, hu_eval.2.2.1, hu_eval.2.2.2.1, hu_eval.2.2.2.2] at h
      rw [hf2] at h ⊢
      calc f 0 * F.e1 4 + f 1 * F.e1 3 + c * 0 * F.e1 2 + f 3 * F.e1 1 + f 4 * F.e1 0
          = F.e1 0 * f 4 + F.e1 1 * f 3 + c * 0 * 0 + F.e1 3 * f 1 + F.e1 4 * f 0 := by ring
        _ = 0 := h
    intro a
    let g := hyperbolicBoost c e2' f a he2'_iso hff he2'f
    refine ⟨g, ?_, ?_, ?_⟩
    · change (boostMat c e2' f a).mulVec (anisoVec k) = anisoVec k
      rw [boostMat_mulVec]
      have hb1 : bilin c e2' (anisoVec k) = 0 := by rw [bilin_anisoVec, he2'_2, mul_zero]
      have hb2 : bilin c f (anisoVec k) = 0 := by rw [bilin_anisoVec, hf2, mul_zero]
      rw [hb1, hb2]
      simp
    · change (boostMat c e2' f a).mulVec F.e1 = (1 : k) • F.e1
      rw [boostMat_mulVec, hf_e1, he2'_e1]
      simp
    · refine ⟨(1 - (a : k)) * β, ?_⟩
      change (boostMat c e2' f a).mulVec F.e2 = ((1 - (a : k)) * β) • F.e1 + (a : k) • F.e2
      have hfe2 : bilin c f F.e2 = 1 := by
        have h1' : bilin c f e2' = 1 := by rw [bilin_symm, he2'f]
        simp only [e2', bilin_sub_right, bilin_smul_right, hf_e1, mul_zero, sub_zero] at h1'
        exact h1'
      have he2'e2 : bilin c e2' F.e2 = 0 := by
        simp only [e2', bilin_sub_left, bilin_smul_left, F.iso2, F.ortho12, mul_zero, sub_zero]
      rw [boostMat_mulVec, hfe2, he2'e2]
      ext i
      simp only [e2', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-! ## Section 3: Orbit Distinction Obstruction and Mackey Filtration Vanishing -/

private lemma orbit_distinguished_obstruction
    (k E : Type) [Field k] [Field E] (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
    (F : IsotropicFlag k c) (chi1 chi2 delta1 delta2 : kˣ →* Eˣ)
    (hdist : OrbitDistinguished F chi1 chi2 delta1 delta2) :
    chi1 = delta1 ∨ chi2 = delta2 := by
  rcases so4_orbit_torus_dichotomy k h2 c hc F with hL | hR
  · left
    ext a
    obtain ⟨g, hSO4, hstab⟩ := hL a
    have h := hdist g a 1 hSO4 hstab
    simp only [map_one, mul_one] at h
    exact congrArg Units.val h
  · right
    ext a
    obtain ⟨g, hSO4, hstab⟩ := hR a
    have h := hdist g 1 a hSO4 hstab
    simp only [map_one, one_mul] at h
    exact congrArg Units.val h

private lemma mackey_vanishing
    (H E V : Type) [Field E] [AddCommGroup V] [Module E V]
    (act : H → V →ₗ[E] V) (m : ℕ) (fil : MackeyFiltration H E V act m)
    (hstep : ∀ (r : Fin m) (f : V →ₗ[E] E),
      (∀ h x, f (act h x) = f x) →
      (∀ x ∈ fil.step r.castSucc, f x = 0) →
      ∀ x ∈ fil.step r.succ, f x = 0)
    (f : V →ₗ[E] E) (hinv : ∀ h x, f (act h x) = f x) : f = 0 := by
  have hind : ∀ n (hn : n ≤ m), ∀ x ∈ fil.step ⟨n, Nat.lt_succ_of_le hn⟩, f x = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ x hx
      have hx' : x ∈ fil.step 0 := hx
      rw [fil.bot_eq, Submodule.mem_bot] at hx'
      rw [hx', map_zero]
    | succ k ih =>
      intro hk x hx
      have hlt : k < m := Nat.lt_of_succ_le hk
      exact hstep ⟨k, hlt⟩ f hinv (ih (Nat.le_of_lt hlt)) x hx
  ext x
  have htop : x ∈ fil.step (Fin.last m) := by
    rw [fil.top_eq]
    trivial
  exact hind m (le_refl m) x htop

/-! ## Section 4: Generic Non-Distinguished Satake Parameters -/

private lemma exists_unit_not_mem {E : Type} [Field E] [CharZero E] (S : Finset Eˣ) :
    ∃ s : Eˣ, s ∉ S := by
  classical
  let emb : ℕ ↪ Eˣ := {
    toFun := fun n => Units.mk0 ((n + 1 : ℕ) : E) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    inj' := fun m n h => by
      have hval : ((m + 1 : ℕ) : E) = ((n + 1 : ℕ) : E) := congrArg Units.val h
      have hnat : m + 1 = n + 1 := Nat.cast_injective hval
      omega
  }
  have hcard : (Finset.image emb (Finset.range (S.card + 1))).card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_range]
  have hlt : S.card < (Finset.image emb (Finset.range (S.card + 1))).card := by
    omega
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨s, hs⟩

private lemma exists_generic_nondistinguished
    (k E : Type) [Field k] [Field E] [CharZero E]
    (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
    (v : SurjectiveValuation k)
    (m : ℕ)
    (orbits : Fin m → IsotropicFlag k c)
    (delta1 delta2 : Fin m → (kˣ →* Eˣ))
    (bad : Finset Eˣ) :
    ∃ s1 s2 : Eˣ,
      s1 ∉ bad ∧ s2 ∉ bad ∧ s1 * s2 ∉ bad ∧ s1 * s2⁻¹ ∉ bad ∧
      ∀ r : Fin m,
        ¬ OrbitDistinguished (orbits r)
            (unramChar v s1) (unramChar v s2) (delta1 r) (delta2 r) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := v.surj 1
  let bad1 : Finset Eˣ := bad ∪ Finset.univ.image (fun r : Fin m => delta1 r ϖ)
  obtain ⟨s1, hs1⟩ := exists_unit_not_mem bad1
  have hs1_bad : s1 ∉ bad := fun h => hs1 (Finset.mem_union_left _ h)
  have hs1_orb : ∀ r : Fin m, s1 ≠ delta1 r ϖ := fun r hr =>
    hs1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩))
  let bad2 : Finset Eˣ :=
    bad ∪ Finset.univ.image (fun r : Fin m => delta2 r ϖ) ∪
      bad.image (fun x => s1⁻¹ * x) ∪ bad.image (fun x => x⁻¹ * s1)
  obtain ⟨s2, hs2⟩ := exists_unit_not_mem bad2
  have hs2_bad : s2 ∉ bad := fun h =>
    hs2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hs2_orb : ∀ r : Fin m, s2 ≠ delta2 r ϖ := fun r hr =>
    hs2 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩))))
  have hs12_bad : s1 * s2 ∉ bad := fun h =>
    hs2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨s1 * s2, h, by simp⟩)))
  have hs12inv_bad : s1 * s2⁻¹ ∉ bad := fun h =>
    hs2 (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨s1 * s2⁻¹, h, by simp [mul_comm]⟩))
  refine ⟨s1, s2, hs1_bad, hs2_bad, hs12_bad, hs12inv_bad, fun r hdist => ?_⟩
  rcases orbit_distinguished_obstruction k E h2 c hc (orbits r)
      (unramChar v s1) (unramChar v s2) (delta1 r) (delta2 r) hdist with hEq1 | hEq2
  · have hval : unramChar v s1 ϖ = delta1 r ϖ := congrArg (fun f => f ϖ) hEq1
    simp only [unramChar, MonoidHom.coe_mk, OneHom.coe_mk, hϖ, zpow_one] at hval
    exact hs1_orb r hval
  · have hval : unramChar v s2 ϖ = delta2 r ϖ := congrArg (fun f => f ϖ) hEq2
    simp only [unramChar, MonoidHom.coe_mk, OneHom.coe_mk, hϖ, zpow_one] at hval
    exact hs2_orb r hval

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_263037.main :=
  ⟨fun k _ h2 c hc F => so4_orbit_torus_dichotomy k h2 c hc F,
   fun k E _ _ h2 c hc F chi1 chi2 delta1 delta2 hdist =>
     orbit_distinguished_obstruction k E h2 c hc F chi1 chi2 delta1 delta2 hdist,
   fun H E V _ _ _ act m fil hstep f hinv =>
     mackey_vanishing H E V act m fil hstep f hinv,
   fun k E _ _ _ h2 c hc v m orbits delta1 delta2 bad =>
     exists_generic_nondistinguished k E h2 c hc v m orbits delta1 delta2 bad⟩
