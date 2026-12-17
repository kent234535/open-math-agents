import OMAStatements.S_mo_257607

namespace OMA.P_mo_257607

open OMA.S_mo_257607

/-! ### 1. Hyperbolic plane on `F × F × {0}` -/

private theorem octNorm_zero {F : Type} [Field F] (a b c : F) :
    octNorm a b c (octZero : Oct F) = 0 := by
  simp [octNorm, octZero, quatNorm, quadNorm]

private theorem cayleyQuad_hyperbolic {F : Type} [Field F] (a b c ξ₁ ξ₂ : F) :
    cayleyQuad a b c (1, 0, octZero) = 0 ∧
    cayleyQuad a b c (ξ₁, ξ₂, octZero) = ξ₁ * ξ₂ := by
  simp [cayleyQuad, octNorm_zero]

/-! ### 2. `Quad F` algebra lemmas -/

private theorem quad_ext {F : Type} {z w : Quad F}
    (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; subst h1; subst h2; rfl

private theorem quadAdd_assoc {F : Type} [Field F] (x y z : Quad F) :
    quadAdd (quadAdd x y) z = quadAdd x (quadAdd y z) := by
  apply quad_ext <;> simp [quadAdd, add_assoc]

private theorem quadAdd_comm {F : Type} [Field F] (x y : Quad F) :
    quadAdd x y = quadAdd y x := by
  apply quad_ext <;> simp [quadAdd, add_comm]

private theorem quadAdd_neg_cancel {F : Type} [Field F] (x : Quad F) :
    quadAdd x (quadNeg x) = ⟨0, 0⟩ := by
  apply quad_ext <;> simp [quadAdd, quadNeg]

private theorem quadAdd_zero_right {F : Type} [Field F] (x : Quad F) :
    quadAdd x ⟨0, 0⟩ = x := by
  apply quad_ext <;> simp [quadAdd]

private theorem quadSmul_add {F : Type} [Field F] (s : F) (x y : Quad F) :
    quadSmul s (quadAdd x y) = quadAdd (quadSmul s x) (quadSmul s y) := by
  apply quad_ext <;> simp [quadSmul, quadAdd, mul_add]

private theorem quadSmul_neg {F : Type} [Field F] (s : F) (x : Quad F) :
    quadSmul s (quadNeg x) = quadNeg (quadSmul s x) := by
  apply quad_ext <;> simp [quadSmul, quadNeg]

private theorem quadSmul_smul {F : Type} [Field F] (s t : F) (x : Quad F) :
    quadSmul s (quadSmul t x) = quadSmul (s * t) x := by
  apply quad_ext <;> simp [quadSmul, mul_assoc]

private theorem quadConj_conj {F : Type} [Field F] (z : Quad F) :
    quadConj (quadConj z) = z := by
  apply quad_ext <;> simp [quadConj]

private theorem quadConj_add {F : Type} [Field F] (z w : Quad F) :
    quadConj (quadAdd z w) = quadAdd (quadConj z) (quadConj w) := by
  apply quad_ext <;> simp [quadConj, quadAdd, add_comm]

private theorem quadConj_neg {F : Type} [Field F] (z : Quad F) :
    quadConj (quadNeg z) = quadNeg (quadConj z) := by
  apply quad_ext <;> simp [quadConj, quadNeg]

private theorem quadConj_smul {F : Type} [Field F] (s : F) (z : Quad F) :
    quadConj (quadSmul s z) = quadSmul s (quadConj z) := by
  apply quad_ext <;> simp [quadConj, quadSmul]

private theorem quadMul_comm {F : Type} [Field F] (a : F) (z w : Quad F) :
    quadMul a z w = quadMul a w z := by
  apply quad_ext
  · simp only [quadMul]
    rw [mul_comm z.re w.re, mul_assoc a, mul_comm z.im w.im, ← mul_assoc a]
  · simp only [quadMul]
    rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]

private theorem quadMul_assoc {F : Type} [Field F] (a : F) (x y z : Quad F) :
    quadMul a (quadMul a x y) z = quadMul a x (quadMul a y z) := by
  apply quad_ext
  · simp only [quadMul]
    rw [add_mul, mul_add, add_mul, mul_add, mul_add]
    have h1 : a * (x.re * y.im) * z.im = a * x.re * (y.im * z.im) := by
      rw [← mul_assoc a x.re, mul_assoc (a * x.re)]
    have h2 : a * x.re * (y.im * z.im) = x.re * (a * y.im * z.im) := by
      rw [mul_comm a x.re, mul_assoc x.re a, ← mul_assoc a y.im]
    have h3 : a * x.im * y.im * z.re = a * x.im * (y.im * z.re) := by rw [mul_assoc]
    have h4 : a * (x.im * y.re) * z.im = a * x.im * (y.re * z.im) := by
      rw [← mul_assoc a x.im, mul_assoc (a * x.im)]
    rw [mul_assoc x.re, h1, h2, h3, h4, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (a * x.im * (y.im * z.re)), add_assoc]
    congr 1
    rw [add_comm]
  · simp only [quadMul]
    rw [add_mul, add_mul, mul_add, mul_add]
    have h1 : a * x.im * y.im * z.im = x.im * (a * y.im * z.im) := by
      rw [mul_comm a x.im, mul_assoc x.im a, mul_assoc x.im (a * y.im)]
    have h2 : x.re * y.im * z.re = x.re * (y.im * z.re) := by rw [mul_assoc]
    have h3 : x.im * y.re * z.re = x.im * (y.re * z.re) := by rw [mul_assoc]
    rw [mul_assoc x.re, h1, h2, h3, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (x.im * (a * y.im * z.im)), add_assoc]
    congr 1
    rw [add_comm]

private theorem quadMul_add_left {F : Type} [Field F] (a : F) (x y z : Quad F) :
    quadMul a (quadAdd x y) z = quadAdd (quadMul a x z) (quadMul a y z) := by
  apply quad_ext
  · simp only [quadMul, quadAdd]
    rw [add_mul, mul_add, add_mul, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (y.re * z.re), add_assoc]
  · simp only [quadMul, quadAdd]
    rw [add_mul, add_mul, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (y.re * z.im), add_assoc]

private theorem quadMul_add_right {F : Type} [Field F] (a : F) (x y z : Quad F) :
    quadMul a x (quadAdd y z) = quadAdd (quadMul a x y) (quadMul a x z) := by
  rw [quadMul_comm, quadMul_add_left, quadMul_comm a y x, quadMul_comm a z x]

private theorem quadMul_neg_left {F : Type} [Field F] (a : F) (x y : Quad F) :
    quadMul a (quadNeg x) y = quadNeg (quadMul a x y) := by
  apply quad_ext <;> simp [quadMul, quadNeg, add_comm]

private theorem quadMul_neg_right {F : Type} [Field F] (a : F) (x y : Quad F) :
    quadMul a x (quadNeg y) = quadNeg (quadMul a x y) := by
  rw [quadMul_comm, quadMul_neg_left, quadMul_comm]

private theorem quadMul_smul_left {F : Type} [Field F] (a s : F) (x y : Quad F) :
    quadMul a (quadSmul s x) y = quadSmul s (quadMul a x y) := by
  apply quad_ext
  · simp only [quadMul, quadSmul]
    rw [mul_add, mul_assoc, mul_left_comm a s, mul_assoc s]
  · simp only [quadMul, quadSmul]
    rw [mul_add, mul_assoc, mul_assoc]

private theorem quadMul_smul_right {F : Type} [Field F] (a s : F) (x y : Quad F) :
    quadMul a x (quadSmul s y) = quadSmul s (quadMul a x y) := by
  rw [quadMul_comm, quadMul_smul_left, quadMul_comm]

private theorem quadConj_mul {F : Type} [Field F] (a : F) (x y : Quad F) :
    quadConj (quadMul a x y) = quadMul a (quadConj x) (quadConj y) := by
  apply quad_ext <;> simp [quadConj, quadMul, add_comm]

private theorem quadMul_conj_right {F : Type} [Field F] (a : F) (z : Quad F) :
    quadMul a z (quadConj z) = ⟨quadNorm a z, 0⟩ := by
  apply quad_ext
  · simp only [quadMul, quadConj, quadNorm]
    rw [mul_neg, ← sub_eq_add_neg, mul_assoc]
  · simp only [quadMul, quadConj]
    rw [mul_neg, mul_comm z.im z.re, neg_add_cancel]

private theorem quadMul_scalar_left {F : Type} [Field F] (a s : F) (z : Quad F) :
    quadMul a ⟨s, 0⟩ z = quadSmul s z := by
  apply quad_ext <;> simp [quadMul, quadSmul]

private theorem quadMul_scalar_right {F : Type} [Field F] (a s : F) (z : Quad F) :
    quadMul a z ⟨s, 0⟩ = quadSmul s z := by
  rw [quadMul_comm, quadMul_scalar_left]

/-! ### 3. `Quat F` algebra lemmas -/

private theorem quat_ext {F : Type} {p q : Quat F}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl

private theorem quatAdd_assoc {F : Type} [Field F] (p q r : Quat F) :
    quatAdd (quatAdd p q) r = quatAdd p (quatAdd q r) := by
  apply quat_ext <;> exact quadAdd_assoc _ _ _

private theorem quatAdd_comm {F : Type} [Field F] (p q : Quat F) :
    quatAdd p q = quatAdd q p := by
  apply quat_ext <;> exact quadAdd_comm _ _

private theorem quatAdd_neg_cancel {F : Type} [Field F] (p : Quat F) :
    quatAdd p (quatNeg p) = ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ := by
  apply quat_ext <;> exact quadAdd_neg_cancel _

private theorem quatAdd_zero_right {F : Type} [Field F] (p : Quat F) :
    quatAdd p ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ = p := by
  apply quat_ext <;> exact quadAdd_zero_right _

private theorem quatSmul_add {F : Type} [Field F] (s : F) (p q : Quat F) :
    quatSmul s (quatAdd p q) = quatAdd (quatSmul s p) (quatSmul s q) := by
  apply quat_ext <;> exact quadSmul_add s _ _

private theorem quatSmul_smul {F : Type} [Field F] (s t : F) (p : Quat F) :
    quatSmul s (quatSmul t p) = quatSmul (s * t) p := by
  apply quat_ext <;> exact quadSmul_smul s t _

private theorem quatConj_conj {F : Type} [Field F] (p : Quat F) :
    quatConj (quatConj p) = p := by
  apply quat_ext
  · exact quadConj_conj p.fst
  · apply quad_ext <;> simp [quatConj, quadNeg]

private theorem quatConj_smul {F : Type} [Field F] (s : F) (p : Quat F) :
    quatConj (quatSmul s p) = quatSmul s (quatConj p) := by
  apply quat_ext
  · exact quadConj_smul s p.fst
  · exact (quadSmul_neg s p.snd).symm

private theorem quatMul_add_left {F : Type} [Field F] (a b : F) (p q r : Quat F) :
    quatMul a b (quatAdd p q) r = quatAdd (quatMul a b p r) (quatMul a b q r) := by
  apply quat_ext
  · simp only [quatMul, quatAdd]
    rw [quadMul_add_left, quadMul_add_right, quadSmul_add, quadAdd_assoc, quadAdd_assoc]
    congr 1
    rw [← quadAdd_assoc, quadAdd_comm (quadMul a q.fst r.fst), quadAdd_assoc]
  · simp only [quatMul, quatAdd]
    rw [quadMul_add_right, quadMul_add_left, quadAdd_assoc, quadAdd_assoc]
    congr 1
    rw [← quadAdd_assoc, quadAdd_comm (quadMul a r.snd q.fst), quadAdd_assoc]

private theorem quatMul_add_right {F : Type} [Field F] (a b : F) (p q r : Quat F) :
    quatMul a b p (quatAdd q r) = quatAdd (quatMul a b p q) (quatMul a b p r) := by
  apply quat_ext
  · simp only [quatMul, quatAdd]
    rw [quadMul_add_right, quadConj_add, quadMul_add_left, quadSmul_add,
      quadAdd_assoc, quadAdd_assoc]
    congr 1
    rw [← quadAdd_assoc, quadAdd_comm (quadMul a p.fst r.fst), quadAdd_assoc]
  · simp only [quatMul, quatAdd]
    rw [quadMul_add_left, quadConj_add, quadMul_add_right, quadAdd_assoc, quadAdd_assoc]
    congr 1
    rw [← quadAdd_assoc, quadAdd_comm (quadMul a r.snd p.fst), quadAdd_assoc]

private theorem quatMul_neg_left {F : Type} [Field F] (a b : F) (p q : Quat F) :
    quatMul a b (quatNeg p) q = quatNeg (quatMul a b p q) := by
  apply quat_ext
  · simp only [quatMul, quatNeg]
    rw [quadMul_neg_left, quadMul_neg_right, quadSmul_neg]
    apply quad_ext <;> simp [quadAdd, quadNeg, add_comm]
  · simp only [quatMul, quatNeg]
    rw [quadMul_neg_right, quadMul_neg_left]
    apply quad_ext <;> simp [quadAdd, quadNeg, add_comm]

private theorem quatMul_smul_left {F : Type} [Field F] (a b s : F) (p q : Quat F) :
    quatMul a b (quatSmul s p) q = quatSmul s (quatMul a b p q) := by
  apply quat_ext
  · simp only [quatMul, quatSmul]
    rw [quadMul_smul_left, quadMul_smul_right, quadSmul_smul, mul_comm b s, ← quadSmul_smul,
      ← quadSmul_add]
  · simp only [quatMul, quatSmul]
    rw [quadMul_smul_right, quadMul_smul_left, ← quadSmul_add]

private theorem quatMul_smul_right {F : Type} [Field F] (a b s : F) (p q : Quat F) :
    quatMul a b p (quatSmul s q) = quatSmul s (quatMul a b p q) := by
  apply quat_ext
  · simp only [quatMul, quatSmul]
    rw [quadMul_smul_right, quadConj_smul, quadMul_smul_left, quadSmul_smul, mul_comm b s,
      ← quadSmul_smul, ← quadSmul_add]
  · simp only [quatMul, quatSmul]
    rw [quadMul_smul_left, quadConj_smul, quadMul_smul_right, ← quadSmul_add]

private theorem quatConj_mul {F : Type} [Field F] (a b : F) (p q : Quat F) :
    quatConj (quatMul a b p q) = quatMul a b (quatConj q) (quatConj p) := by
  apply quat_ext
  · simp only [quatConj, quatMul]
    rw [quadConj_add, quadConj_mul, quadConj_smul, quadConj_mul, quadConj_conj]
    rw [quadConj_neg, quadMul_neg_left, quadMul_neg_right]
    have hnn : ∀ z : Quad F, quadNeg (quadNeg z) = z := fun z => by
      apply quad_ext <;> simp [quadNeg]
    rw [hnn, quadMul_comm a (quadConj q.fst) (quadConj p.fst),
      quadMul_comm a q.snd (quadConj p.snd)]
  · simp only [quatConj, quatMul]
    rw [quadMul_neg_left, quadMul_neg_left, quadConj_conj]
    rw [quadMul_comm a p.snd (quadConj q.fst), quadMul_comm a q.snd p.fst]
    apply quad_ext <;> simp [quadAdd, quadNeg, add_comm]

private theorem quadAdd_4_perm {F : Type} [Field F] (A B C D : Quad F) :
    quadAdd (quadAdd A B) (quadAdd C D) = quadAdd (quadAdd A C) (quadAdd D B) := by
  rw [quadAdd_assoc A B, quadAdd_comm B (quadAdd C D), quadAdd_assoc C D B,
    ← quadAdd_assoc A C (quadAdd D B)]

private theorem quatMul_assoc {F : Type} [Field F] (a b : F) (p q r : Quat F) :
    quatMul a b (quatMul a b p q) r = quatMul a b p (quatMul a b q r) := by
  apply quat_ext
  · simp only [quatMul]
    rw [quadMul_add_left, quadMul_smul_left, quadMul_add_right, quadSmul_add]
    rw [quadMul_add_right, quadMul_smul_right, quadConj_add, quadMul_add_left, quadSmul_add]
    rw [quadConj_mul, quadConj_mul, quadConj_conj]
    repeat rw [quadMul_assoc]
    rw [quadAdd_4_perm]
    congr 1
    · congr 1
      congr 1
      rw [quadMul_comm a q.snd p.fst, ← quadMul_assoc, quadMul_comm a (quadConj r.snd) p.fst,
        quadMul_assoc]
    · congr 1
      · congr 1
        rw [quadMul_comm a p.snd (quadConj q.fst)]
      · congr 1
        rw [quadMul_comm a p.snd r.fst]
  · simp only [quatMul]
    rw [quadMul_add_right, quadMul_smul_right, quadMul_add_left, quadMul_add_left,
      quadConj_add, quadConj_smul, quadConj_mul, quadConj_mul, quadConj_conj,
      quadMul_add_right, quadMul_smul_right]
    repeat rw [quadMul_assoc]
    rw [quadAdd_4_perm]
    congr 1
    · congr 1
      · rw [quadMul_comm a p.fst q.fst]
      · rw [quadMul_comm a p.fst (quadConj r.fst)]
    · congr 1
      congr 1
      rw [quadMul_comm a (quadConj q.snd) p.snd, ← quadMul_assoc,
        quadMul_comm a r.snd p.snd, quadMul_assoc]

private theorem quatMul_conj_right {F : Type} [Field F] (a b : F) (p : Quat F) :
    quatMul a b p (quatConj p) = ⟨⟨quatNorm a b p, 0⟩, ⟨0, 0⟩⟩ := by
  apply quat_ext
  · simp only [quatMul, quatConj, quatNorm]
    rw [quadMul_conj_right, quadConj_neg, quadMul_neg_left, quadMul_comm,
      quadMul_conj_right, quadSmul_neg]
    apply quad_ext <;> simp [quadAdd, quadNeg, quadSmul, sub_eq_add_neg]
  · simp only [quatMul, quatConj]
    rw [quadConj_conj, quadMul_neg_left, quadMul_comm a p.snd p.fst]
    apply quad_ext <;> simp [quadAdd, quadNeg]

private theorem quatMul_conj_left {F : Type} [Field F] (a b : F) (p : Quat F) :
    quatMul a b (quatConj p) p = ⟨⟨quatNorm a b p, 0⟩, ⟨0, 0⟩⟩ := by
  have h := quatMul_conj_right a b (quatConj p)
  rw [quatConj_conj] at h
  have hnorm : quatNorm a b (quatConj p) = quatNorm a b p := by
    simp [quatNorm, quatConj, quadNorm, quadConj, quadNeg]
  rw [hnorm] at h
  exact h

private theorem quatMul_scalar_left {F : Type} [Field F] (a b s : F) (p : Quat F) :
    quatMul a b ⟨⟨s, 0⟩, ⟨0, 0⟩⟩ p = quatSmul s p := by
  apply quat_ext
  · simp only [quatMul, quatSmul]
    rw [quadMul_scalar_left]
    apply quad_ext <;> simp [quadAdd, quadSmul, quadMul, quadConj]
  · simp only [quatMul, quatSmul]
    rw [quadMul_scalar_right]
    apply quad_ext <;> simp [quadAdd, quadSmul, quadMul, quadConj]

private theorem quatMul_scalar_right {F : Type} [Field F] (a b s : F) (p : Quat F) :
    quatMul a b p ⟨⟨s, 0⟩, ⟨0, 0⟩⟩ = quatSmul s p := by
  apply quat_ext
  · simp only [quatMul, quatSmul]
    rw [quadMul_scalar_right]
    apply quad_ext <;> simp [quadAdd, quadSmul, quadMul, quadConj]
  · simp only [quatMul, quatSmul]
    have hconj : quadConj (⟨s, 0⟩ : Quad F) = ⟨s, 0⟩ := by
      apply quad_ext <;> simp [quadConj]
    rw [hconj, quadMul_scalar_right]
    apply quad_ext <;> simp [quadAdd, quadSmul, quadMul]

private theorem quatNorm_conj {F : Type} [Field F] (a b : F) (p : Quat F) :
    quatNorm a b (quatConj p) = quatNorm a b p := by
  simp [quatNorm, quatConj, quadNorm, quadConj, quadNeg]

private theorem quatNorm_smul {F : Type} [Field F] (a b s : F) (p : Quat F) :
    quatNorm a b (quatSmul s p) = s * s * quatNorm a b p := by
  simp only [quatNorm, quatSmul, quadNorm, quadSmul]
  have h1 : s * p.fst.re * (s * p.fst.re) = s * s * (p.fst.re * p.fst.re) := by
    rw [mul_assoc s, mul_left_comm p.fst.re s, ← mul_assoc s s]
  have h2 : s * p.fst.im * (s * p.fst.im) = s * s * (p.fst.im * p.fst.im) := by
    rw [mul_assoc s, mul_left_comm p.fst.im s, ← mul_assoc s s]
  have h3 : s * p.snd.re * (s * p.snd.re) = s * s * (p.snd.re * p.snd.re) := by
    rw [mul_assoc s, mul_left_comm p.snd.re s, ← mul_assoc s s]
  have h4 : s * p.snd.im * (s * p.snd.im) = s * s * (p.snd.im * p.snd.im) := by
    rw [mul_assoc s, mul_left_comm p.snd.im s, ← mul_assoc s s]
  rw [h1, h2, h3, h4]
  rw [mul_sub, mul_sub, mul_sub]
  congr 1
  · congr 1
    rw [mul_left_comm a (s * s)]
  · rw [mul_left_comm b (s * s), mul_sub, mul_left_comm a (s * s), mul_left_comm b (s * s), ← mul_sub]

private theorem quatNorm_mul {F : Type} [Field F] (a b : F) (p q : Quat F) :
    quatNorm a b (quatMul a b p q) = quatNorm a b p * quatNorm a b q := by
  have h1 :
      quatMul a b (quatMul a b p q) (quatConj (quatMul a b p q)) =
      ⟨⟨quatNorm a b (quatMul a b p q), 0⟩, ⟨0, 0⟩⟩ :=
    quatMul_conj_right a b (quatMul a b p q)
  have h2 :
      quatMul a b (quatMul a b p q) (quatConj (quatMul a b p q)) =
      ⟨⟨quatNorm a b p * quatNorm a b q, 0⟩, ⟨0, 0⟩⟩ := by
    rw [quatConj_mul, quatMul_assoc, ← quatMul_assoc a b q (quatConj q),
      quatMul_conj_right, quatMul_scalar_left, quatMul_smul_right, quatMul_conj_right]
    apply quat_ext <;> (apply quad_ext <;> simp [quatSmul, quadSmul, mul_comm])
  have heq := h1.symm.trans h2
  exact congrArg (fun r : Quat F => r.fst.re) heq

private theorem quatRe_mul_comm {F : Type} [Field F] (a b : F) (p q : Quat F) :
    (quatMul a b p q).fst.re = (quatMul a b q p).fst.re := by
  simp only [quatMul, quadAdd, quadMul, quadSmul, quadConj]
  rw [mul_comm p.fst.re q.fst.re, mul_assoc a p.fst.im, mul_comm p.fst.im q.fst.im,
    ← mul_assoc a q.fst.im]
  congr 1
  congr 1
  rw [mul_comm q.snd.re p.snd.re, mul_neg, mul_neg]
  congr 1
  rw [neg_mul, neg_mul, mul_assoc a q.snd.im, mul_comm q.snd.im p.snd.im, ← mul_assoc a p.snd.im]

private theorem quatNorm_add {F : Type} [Field F] (a b : F) (p q : Quat F) :
    quatNorm a b (quatAdd p q) =
      quatNorm a b p + quatNorm a b q + 2 * (quatMul a b p (quatConj q)).fst.re := by
  simp only [quatNorm, quatAdd, quadNorm, quadAdd, quatMul, quadMul, quadSmul, quadConj,
    quadNeg, quatConj]
  rw [two_mul]
  have hq : ∀ x y : F, (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
    intro x y
    rw [add_mul, mul_add, mul_add, mul_comm y x, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (x * y + x * y)]
  rw [hq p.fst.re q.fst.re, hq p.fst.im q.fst.im, hq p.snd.re q.snd.re, hq p.snd.im q.snd.im]
  simp only [mul_neg, neg_mul, neg_neg, mul_add, mul_sub]
  have hre_gen : ∀ u1 u2 u3 v1 v2 v3 : F,
      (u1 + u2 + (u3 + u3)) - (v1 + v2 + (v3 + v3)) =
      (u1 - v1) + (u2 - v2) + ((u3 + -v3) + (u3 + -v3)) := by
    intro u1 u2 u3 v1 v2 v3
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [add_left_comm u3 (-v1), add_left_comm u3 (-v1), add_left_comm u2 (-v1),
      add_left_comm u3 (-v2), add_left_comm u3 (-v2), add_left_comm u3 (-v3)]
  have him_gen : ∀ u1 u2 u3 v1 v2 v3 : F,
      (u1 + u2 + (u3 + u3)) - (v1 + v2 + (v3 + v3)) =
      (u1 - v1) + (u2 - v2) - ((-u3 + v3) + (-u3 + v3)) := by
    intro u1 u2 u3 v1 v2 v3
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [add_left_comm u3 (-v1), add_left_comm u3 (-v1), add_left_comm u2 (-v1),
      add_left_comm u3 (-v2), add_left_comm u3 (-v2), add_left_comm u3 (-v3)]
  have hcomb : ∀ A1 A2 A3 B1 B2 B3 : F,
      (A1 + A2 + (A3 + A3)) - (B1 + B2 - (B3 + B3)) =
      (A1 - B1) + (A2 - B2) + ((A3 + B3) + (A3 + B3)) := by
    intro A1 A2 A3 B1 B2 B3
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    ac_rfl
  rw [hre_gen, him_gen, mul_comm q.snd.re p.snd.re, mul_assoc a q.snd.im p.snd.im,
    mul_comm q.snd.im p.snd.im, mul_assoc a p.fst.im q.fst.im]
  exact hcomb _ _ _ _ _ _

/-! ### 4. Octonion norm multiplicativity, right alternativity, and Pfister dichotomy -/

private theorem oct_ext {F : Type} {x y : Oct F}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private theorem octNorm_mul_and_alt {F : Type} [Field F] (a b c : F) (x y : Oct F) :
    octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y ∧
    octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y := by
  constructor
  · unfold octNorm octMul
    dsimp only
    rw [quatNorm_add, quatNorm_add, quatNorm_smul, quatNorm_mul, quatNorm_mul,
      quatNorm_mul, quatNorm_mul, quatNorm_conj, quatNorm_conj]
    rw [quatConj_smul, quatMul_smul_right, quatConj_mul, quatConj_conj]
    rw [quatConj_mul, quatConj_conj]
    have hre1 :
        (quatSmul c (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd))).fst.re =
        c * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re := rfl
    rw [hre1]
    have hcyc :
        (quatMul a b (quatMul a b y.snd x.fst) (quatMul a b y.fst (quatConj x.snd))).fst.re =
        (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re := by
      rw [quatMul_assoc, quatRe_mul_comm a b y.snd, ← quatMul_assoc, ← quatMul_assoc,
        quatMul_assoc a b (quatMul a b x.fst y.fst)]
    rw [hcyc]
    have hcancel :
        quatNorm a b x.fst * quatNorm a b y.fst +
          c * c * (quatNorm a b y.snd * quatNorm a b x.snd) +
          2 * (c * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re) -
        c * (quatNorm a b y.snd * quatNorm a b x.fst +
          quatNorm a b x.snd * quatNorm a b y.fst +
          2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re) =
        (quatNorm a b x.fst - c * quatNorm a b x.snd) *
        (quatNorm a b y.fst - c * quatNorm a b y.snd) := by
      rw [mul_add, mul_add, mul_sub, sub_mul, sub_mul]
      rw [mul_left_comm 2 c, ← mul_assoc c 2]
      have h1 : c * c * (quatNorm a b y.snd * quatNorm a b x.snd) =
          c * quatNorm a b x.snd * (c * quatNorm a b y.snd) := by
        rw [mul_comm (quatNorm a b y.snd), mul_assoc, mul_left_comm c (quatNorm a b x.snd),
          ← mul_assoc c]
      have h2 : c * (quatNorm a b y.snd * quatNorm a b x.fst) =
          quatNorm a b x.fst * (c * quatNorm a b y.snd) := by
        rw [mul_comm (quatNorm a b y.snd), ← mul_assoc, mul_comm c, mul_assoc]
      have h3 : c * (quatNorm a b x.snd * quatNorm a b y.fst) =
          c * quatNorm a b x.snd * quatNorm a b y.fst := by rw [← mul_assoc]
      rw [h1, h2, h3]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      have hzero :
          c * 2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re +
          -(c * 2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re) = 0 :=
        add_neg_cancel _
      calc
        quatNorm a b x.fst * quatNorm a b y.fst +
            (c * quatNorm a b x.snd * (c * quatNorm a b y.snd) +
              (c * 2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re +
                (-(quatNorm a b x.fst * (c * quatNorm a b y.snd)) +
                  (-(c * quatNorm a b x.snd * quatNorm a b y.fst) +
                    -(c * 2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re)))))
            = quatNorm a b x.fst * quatNorm a b y.fst +
                (c * quatNorm a b x.snd * (c * quatNorm a b y.snd) +
                  (-(quatNorm a b x.fst * (c * quatNorm a b y.snd)) +
                    (-(c * quatNorm a b x.snd * quatNorm a b y.fst) +
                      (c * 2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re +
                        -(c * 2 * (quatMul a b (quatMul a b x.fst y.fst) (quatMul a b (quatConj x.snd) y.snd)).fst.re))))) := by
              ac_rfl
        _ = quatNorm a b x.fst * quatNorm a b y.fst +
              (c * quatNorm a b x.snd * (c * quatNorm a b y.snd) +
                (-(quatNorm a b x.fst * (c * quatNorm a b y.snd)) +
                  -(c * quatNorm a b x.snd * quatNorm a b y.fst))) := by
              rw [hzero, add_zero]
        _ = quatNorm a b x.fst * quatNorm a b y.fst +
              (-(c * quatNorm a b x.snd * quatNorm a b y.fst) +
                (-(quatNorm a b x.fst * (c * quatNorm a b y.snd)) +
                  c * quatNorm a b x.snd * (c * quatNorm a b y.snd))) := by
              ac_rfl
    exact hcancel
  · unfold octMul octConj octSmul octNorm
    apply oct_ext
    · dsimp only
      rw [quatMul_add_left, quatMul_smul_left, quatMul_add_right]
      have hcn : quatConj (quatNeg x.snd) = quatNeg (quatConj x.snd) := by
        apply quat_ext
        · exact quadConj_neg x.snd.fst
        · apply quad_ext <;> simp [quatConj, quatNeg, quadNeg]
      rw [hcn, quatMul_neg_left, quatMul_neg_left, quatSmul_add]
      rw [quatMul_assoc, quatMul_conj_right, quatMul_scalar_right]
      rw [← quatMul_assoc a b (quatConj x.snd) x.snd, quatMul_conj_left, quatMul_scalar_left]
      rw [quatMul_assoc a b (quatConj x.snd) y.snd (quatConj x.fst)]
      have hsmul_neg : ∀ (s : F) (p : Quat F), quatSmul s (quatNeg p) = quatNeg (quatSmul s p) :=
        fun s p => by apply quat_ext <;> exact quadSmul_neg s _
      rw [hsmul_neg, hsmul_neg, quatSmul_smul]
      rw [quatAdd_assoc, quatAdd_comm (quatSmul c (quatMul a b (quatConj x.snd) (quatMul a b y.snd (quatConj x.fst)))),
        ← quatAdd_assoc, quatAdd_assoc (quatSmul (quatNorm a b x.fst) y.fst)]
      have hcancel1 : ∀ A B X : Quat F,
          quatAdd A (quatAdd (quatAdd B (quatNeg X)) X) = quatAdd A B := by
        intro A B X
        rw [quatAdd_assoc B (quatNeg X) X, quatAdd_comm (quatNeg X) X,
          quatAdd_neg_cancel, quatAdd_zero_right]
      rw [hcancel1]
      apply quat_ext <;> (apply quad_ext <;> simp [quatAdd, quatNeg, quatSmul, quadAdd, quadNeg, quadSmul, add_mul, sub_eq_add_neg])
    · dsimp only
      rw [quatConj_conj, quatMul_neg_left, quatMul_add_right, quatMul_smul_right,
        quatMul_add_left, quatMul_assoc a b x.snd y.fst x.fst,
        ← quatMul_assoc a b x.snd (quatConj x.snd) y.snd, quatMul_conj_right,
        quatMul_scalar_left, quatMul_assoc a b y.snd (quatConj x.fst) x.fst,
        quatMul_conj_left, quatMul_scalar_right, quatSmul_smul]
      have hneg_add : ∀ p q : Quat F, quatNeg (quatAdd p q) = quatAdd (quatNeg p) (quatNeg q) :=
        fun p q => by apply quat_ext <;> (apply quad_ext <;> simp [quatAdd, quatNeg, quadAdd, quadNeg, add_comm])
      rw [hneg_add, quatAdd_assoc, quatAdd_comm (quatNeg (quatSmul (c * quatNorm a b x.snd) y.snd)),
        ← quatAdd_assoc]
      have hcancel2 : ∀ X A B : Quat F,
          quatAdd (quatAdd (quatNeg X) (quatAdd X A)) B = quatAdd A B := by
        intro X A B
        rw [← quatAdd_assoc (quatNeg X) X A, quatAdd_comm (quatNeg X) X, quatAdd_neg_cancel,
          quatAdd_comm ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ A, quatAdd_zero_right]
      rw [hcancel2]
      apply quat_ext <;> (apply quad_ext <;> simp [quatAdd, quatNeg, quatSmul, quadAdd, quadNeg, quadSmul, add_mul, sub_eq_add_neg])

private theorem pfister_left_mul_dichotomy {F : Type} [Field F] (a b c : F) (u : Oct F)
    (hu0 : u ≠ octZero) (hnu : octNorm a b c u = 0) :
    (∀ x : Oct F, octNorm a b c (octMul a b c u x) = 0) ∧
    (∀ z : Oct F, octMul a b c u z = octZero → octNorm a b c z = 0) := by
  constructor
  · intro x
    rw [(octNorm_mul_and_alt a b c u x).1, hnu, zero_mul]
  · intro z huz
    by_contra hnz
    have halt := (octNorm_mul_and_alt a b c z u).2
    rw [huz] at halt
    have hzero : octMul a b c octZero (octConj z) = octZero := by
      apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;>
        simp [octMul, octZero, quatMul, quatAdd, quatSmul, quadMul, quadAdd, quadSmul, quadConj]))
    rw [hzero] at halt
    have hsmul1 : octSmul (octNorm a b c z)⁻¹ (octSmul (octNorm a b c z) u) = u := by
      apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;>
        simp [octSmul, quatSmul, quadSmul, ← mul_assoc, inv_mul_cancel₀ hnz]))
    have hsmul0 : octSmul (octNorm a b c z)⁻¹ (octZero : Oct F) = octZero := by
      apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;>
        simp [octSmul, octZero, quatSmul, quadSmul]))
    have huEq : u = octZero := by
      rw [← hsmul1, ← halt, hsmul0]
    exact hu0 huEq

/-! ### 5. Anisotropic octonion branch (`i_W(q) = 1` over `ℚ` for `a = b = c = -1`) -/

private theorem sq_add_eq_zero_rat {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hx0 : x ≤ 0 := by
    have : x + y ≤ 0 := le_of_eq h
    have hy' : x + 0 ≤ x + y := add_le_add_right hy x
    rw [add_zero] at hy'
    exact le_trans hy' this
  have hxEq : x = 0 := le_antisymm hx0 hx
  rw [hxEq, zero_add] at h
  exact ⟨hxEq, h⟩

private theorem rat_mul_self_nonneg (x : ℚ) : 0 ≤ x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx hx
  · have h := mul_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)
    rwa [neg_mul_neg] at h

private theorem octNorm_aniso_rat (u : Oct ℚ) (h : octNorm (-1) (-1) (-1) u = 0) :
    u = octZero := by
  simp only [octNorm, quatNorm, quadNorm, neg_one_mul, sub_neg_eq_add] at h
  have h1 : 0 ≤ u.fst.fst.re * u.fst.fst.re := rat_mul_self_nonneg _
  have h2 : 0 ≤ u.fst.fst.im * u.fst.fst.im := rat_mul_self_nonneg _
  have h3 : 0 ≤ u.fst.snd.re * u.fst.snd.re := rat_mul_self_nonneg _
  have h4 : 0 ≤ u.fst.snd.im * u.fst.snd.im := rat_mul_self_nonneg _
  have h5 : 0 ≤ u.snd.fst.re * u.snd.fst.re := rat_mul_self_nonneg _
  have h6 : 0 ≤ u.snd.fst.im * u.snd.fst.im := rat_mul_self_nonneg _
  have h7 : 0 ≤ u.snd.snd.re * u.snd.snd.re := rat_mul_self_nonneg _
  have h8 : 0 ≤ u.snd.snd.im * u.snd.snd.im := rat_mul_self_nonneg _
  rcases sq_add_eq_zero_rat (add_nonneg (add_nonneg h1 h2) (add_nonneg h3 h4))
    (add_nonneg (add_nonneg h5 h6) (add_nonneg h7 h8)) h with ⟨ha, hb⟩
  rcases sq_add_eq_zero_rat (add_nonneg h1 h2) (add_nonneg h3 h4) ha with ⟨ha1, ha2⟩
  rcases sq_add_eq_zero_rat (add_nonneg h5 h6) (add_nonneg h7 h8) hb with ⟨hb1, hb2⟩
  rcases sq_add_eq_zero_rat h1 h2 ha1 with ⟨e1, e2⟩
  rcases sq_add_eq_zero_rat h3 h4 ha2 with ⟨e3, e4⟩
  rcases sq_add_eq_zero_rat h5 h6 hb1 with ⟨e5, e6⟩
  rcases sq_add_eq_zero_rat h7 h8 hb2 with ⟨e7, e8⟩
  apply oct_ext
  · apply quat_ext
    · apply quad_ext <;> exact mul_self_eq_zero.mp (by assumption)
    · apply quad_ext <;> exact mul_self_eq_zero.mp (by assumption)
  · apply quat_ext
    · apply quad_ext <;> exact mul_self_eq_zero.mp (by assumption)
    · apply quad_ext <;> exact mul_self_eq_zero.mp (by assumption)

private theorem cayleyQuad_smul {F : Type} [Field F] (a b c s : F) (v : F × F × Oct F) :
    cayleyQuad a b c (vecSmul s v) = s * s * cayleyQuad a b c v := by
  unfold cayleyQuad vecSmul octNorm octSmul
  dsimp only
  rw [quatNorm_smul, quatNorm_smul]
  have h1 : s * v.1 * (s * v.2.1) = s * s * (v.1 * v.2.1) := by
    rw [mul_assoc s, mul_left_comm v.1 s, ← mul_assoc s s]
  rw [h1, mul_left_comm c (s * s), ← mul_sub, ← mul_sub]

private theorem cayleyQuad_add_smul {F : Type} [Field F] (a b c s t : F) (v w : F × F × Oct F) :
    cayleyQuad a b c (vecAdd (vecSmul s v) (vecSmul t w)) =
      s * s * cayleyQuad a b c v + t * t * cayleyQuad a b c w +
      s * t * cayleyPolar a b c v w := by
  have hlin : cayleyPolar a b c (vecSmul s v) (vecSmul t w) = s * t * cayleyPolar a b c v w := by
    unfold cayleyPolar cayleyQuad vecAdd vecSmul octAdd octSmul octNorm
    dsimp only
    rw [quatNorm_add, quatNorm_add, quatNorm_add, quatNorm_add]
    rw [quatConj_smul, quatMul_smul_left, quatMul_smul_right,
      quatConj_smul, quatMul_smul_left, quatMul_smul_right]
    have hre : ∀ (r : F) (p : Quat F), (quatSmul r p).fst.re = r * p.fst.re := fun _ _ => rfl
    rw [hre, hre, hre, hre]
    have hlin1 :
        (s * v.1 + t * w.1) * (s * v.2.1 + t * w.2.1) - s * v.1 * (s * v.2.1) - t * w.1 * (t * w.2.1) =
        s * t * (v.1 * w.2.1 + w.1 * v.2.1) := by
      rw [add_mul, mul_add, mul_add]
      have k1 : s * v.1 * (t * w.2.1) = s * t * (v.1 * w.2.1) := by
        rw [mul_assoc s, mul_left_comm v.1 t, ← mul_assoc s t]
      have k2 : t * w.1 * (s * v.2.1) = s * t * (w.1 * v.2.1) := by
        rw [mul_assoc t, mul_left_comm w.1 s, ← mul_assoc t s, mul_comm t s]
      rw [k1, k2, mul_add]
      simp only [sub_eq_add_neg, add_assoc]
      calc
        s * v.1 * (s * v.2.1) +
            (s * t * (v.1 * w.2.1) +
              (s * t * (w.1 * v.2.1) +
                (t * w.1 * (t * w.2.1) +
                  (-(s * v.1 * (s * v.2.1)) + -(t * w.1 * (t * w.2.1))))))
            = (s * v.1 * (s * v.2.1) + -(s * v.1 * (s * v.2.1))) +
              ((t * w.1 * (t * w.2.1) + -(t * w.1 * (t * w.2.1))) +
                (s * t * (v.1 * w.2.1) + s * t * (w.1 * v.2.1))) := by ac_rfl
        _ = s * t * (v.1 * w.2.1) + s * t * (w.1 * v.2.1) := by
              rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
    have hlin2 :
        (v.1 + w.1) * (v.2.1 + w.2.1) - v.1 * v.2.1 - w.1 * w.2.1 =
        v.1 * w.2.1 + w.1 * v.2.1 := by
      rw [add_mul, mul_add, mul_add]
      simp only [sub_eq_add_neg, add_assoc]
      calc
        v.1 * v.2.1 + (v.1 * w.2.1 + (w.1 * v.2.1 + (w.1 * w.2.1 + (-(v.1 * v.2.1) + -(w.1 * w.2.1)))))
            = (v.1 * v.2.1 + -(v.1 * v.2.1)) + ((w.1 * w.2.1 + -(w.1 * w.2.1)) + (v.1 * w.2.1 + w.1 * v.2.1)) := by ac_rfl
        _ = v.1 * w.2.1 + w.1 * v.2.1 := by
              rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
    have hcancel : ∀ (P Q R A B C D E G : F),
        P - (A + B + C - (D + E + G)) - (Q - (A - D)) - (R - (B - E)) =
        (P - Q - R) - (C - G) := by
      intro P Q R A B C D E G
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      calc
        P + (-A + (-B + (-C + (D + (E + (G + (-Q + (A + (-D + (-R + (B + -E)))))))))))
            = (A + -A) + ((B + -B) + ((D + -D) + ((E + -E) + (P + (-Q + (-R + (-C + G))))))) := by ac_rfl
        _ = P + (-Q + (-R + (-C + G))) := by simp
    have hsimp_left :
        (s * v.1 + t * w.1) * (s * v.2.1 + t * w.2.1) -
            (quatNorm a b (quatSmul s v.2.2.fst) + quatNorm a b (quatSmul t w.2.2.fst) +
              2 * (s * (t * (quatMul a b v.2.2.fst (quatConj w.2.2.fst)).fst.re)) -
              c * (quatNorm a b (quatSmul s v.2.2.snd) + quatNorm a b (quatSmul t w.2.2.snd) +
                2 * (s * (t * (quatMul a b v.2.2.snd (quatConj w.2.2.snd)).fst.re)))) -
          (s * v.1 * (s * v.2.1) - (quatNorm a b (quatSmul s v.2.2.fst) - c * quatNorm a b (quatSmul s v.2.2.snd))) -
          (t * w.1 * (t * w.2.1) - (quatNorm a b (quatSmul t w.2.2.fst) - c * quatNorm a b (quatSmul t w.2.2.snd))) =
        ((s * v.1 + t * w.1) * (s * v.2.1 + t * w.2.1) - s * v.1 * (s * v.2.1) - t * w.1 * (t * w.2.1)) -
          (2 * (s * (t * (quatMul a b v.2.2.fst (quatConj w.2.2.fst)).fst.re)) -
            c * (2 * (s * (t * (quatMul a b v.2.2.snd (quatConj w.2.2.snd)).fst.re)))) := by
      rw [mul_add c, mul_add c]
      exact hcancel _ _ _ _ _ _ _ _ _
    have hsimp_right :
        (v.1 + w.1) * (v.2.1 + w.2.1) -
            (quatNorm a b v.2.2.fst + quatNorm a b w.2.2.fst +
              2 * (quatMul a b v.2.2.fst (quatConj w.2.2.fst)).fst.re -
              c * (quatNorm a b v.2.2.snd + quatNorm a b w.2.2.snd +
                2 * (quatMul a b v.2.2.snd (quatConj w.2.2.snd)).fst.re)) -
          (v.1 * v.2.1 - (quatNorm a b v.2.2.fst - c * quatNorm a b v.2.2.snd)) -
          (w.1 * w.2.1 - (quatNorm a b w.2.2.fst - c * quatNorm a b w.2.2.snd)) =
        ((v.1 + w.1) * (v.2.1 + w.2.1) - v.1 * v.2.1 - w.1 * w.2.1) -
          (2 * (quatMul a b v.2.2.fst (quatConj w.2.2.fst)).fst.re -
            c * (2 * (quatMul a b v.2.2.snd (quatConj w.2.2.snd)).fst.re)) := by
      rw [mul_add c, mul_add c]
      exact hcancel _ _ _ _ _ _ _ _ _
    rw [hsimp_left, hsimp_right, hlin1, hlin2, mul_sub, mul_sub]
    congr 1
    congr 1
    · rw [← mul_assoc s t, mul_left_comm 2 (s * t)]
    · rw [← mul_assoc s t, mul_left_comm 2 (s * t), mul_left_comm c (s * t)]
  have hpol :
      cayleyQuad a b c (vecAdd (vecSmul s v) (vecSmul t w)) =
      cayleyQuad a b c (vecSmul s v) + cayleyQuad a b c (vecSmul t w) +
      cayleyPolar a b c (vecSmul s v) (vecSmul t w) := by
    unfold cayleyPolar
    simp only [sub_eq_add_neg, add_assoc]
    calc
      cayleyQuad a b c (vecAdd (vecSmul s v) (vecSmul t w))
          = (cayleyQuad a b c (vecSmul s v) + -cayleyQuad a b c (vecSmul s v)) +
            ((cayleyQuad a b c (vecSmul t w) + -cayleyQuad a b c (vecSmul t w)) +
              cayleyQuad a b c (vecAdd (vecSmul s v) (vecSmul t w))) := by simp
      _ = cayleyQuad a b c (vecSmul s v) +
            (cayleyQuad a b c (vecSmul t w) +
              (cayleyQuad a b c (vecAdd (vecSmul s v) (vecSmul t w)) +
                (-cayleyQuad a b c (vecSmul s v) + -cayleyQuad a b c (vecSmul t w)))) := by ac_rfl
  rw [hpol, cayleyQuad_smul, cayleyQuad_smul, hlin]

private theorem cayleyPolar_zero_oct (a b c : ℚ) (η : ℚ) (w : ℚ × ℚ × Oct ℚ) :
    cayleyPolar a b c (0, η, octZero) w = w.1 * η := by
  unfold cayleyPolar cayleyQuad vecAdd
  dsimp only
  have h0 : octAdd octZero w.2.2 = w.2.2 := by
    apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;> simp [octAdd, octZero, quatAdd, quadAdd]))
  rw [h0, octNorm_zero, zero_mul, sub_zero, sub_zero, zero_add, mul_add]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  calc
    w.1 * η + (w.1 * w.2.1 + (-octNorm a b c w.2.2 + (-(w.1 * w.2.1) + octNorm a b c w.2.2)))
        = (w.1 * w.2.1 + -(w.1 * w.2.1)) + ((octNorm a b c w.2.2 + -octNorm a b c w.2.2) + w.1 * η) := by ac_rfl
    _ = w.1 * η := by simp

private theorem aniso_witt_index_one (v w : ℚ × ℚ × Oct ℚ)
    (hv : cayleyQuad (-1) (-1) (-1) v = 0)
    (hw : cayleyQuad (-1) (-1) (-1) w = 0)
    (hvw : cayleyPolar (-1) (-1) (-1) v w = 0) :
    ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧ vecAdd (vecSmul s v) (vecSmul t w) = (0, 0, octZero) := by
  by_cases hv1 : v.1 = 0
  · have hnv : octNorm (-1) (-1) (-1) v.2.2 = 0 := by
      unfold cayleyQuad at hv
      rw [hv1, zero_mul, zero_sub, neg_eq_zero] at hv
      exact hv
    have hvo : v.2.2 = octZero := octNorm_aniso_rat v.2.2 hnv
    by_cases hv2 : v.2.1 = 0
    · refine ⟨1, 0, Or.inl (by decide), ?_⟩
      apply Prod.ext
      · simp [vecAdd, vecSmul, hv1]
      · apply Prod.ext
        · simp [vecAdd, vecSmul, hv2]
        · apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;>
            simp [vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd, quadSmul, hvo, octZero]))
    · have hvEq : v = (0, v.2.1, octZero) := Prod.ext hv1 (Prod.ext rfl hvo)
      rw [hvEq, cayleyPolar_zero_oct] at hvw
      have hw1 : w.1 = 0 := (mul_eq_zero.mp hvw).resolve_right hv2
      have hnw : octNorm (-1) (-1) (-1) w.2.2 = 0 := by
        unfold cayleyQuad at hw
        rw [hw1, zero_mul, zero_sub, neg_eq_zero] at hw
        exact hw
      have hwo : w.2.2 = octZero := octNorm_aniso_rat w.2.2 hnw
      refine ⟨w.2.1, -v.2.1, Or.inr (neg_ne_zero.mpr hv2), ?_⟩
      apply Prod.ext
      · simp [vecAdd, vecSmul, hv1, hw1]
      · apply Prod.ext
        · simp [vecAdd, vecSmul, mul_comm v.2.1 w.2.1]
        · apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;>
            simp [vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd, quadSmul, hvo, hwo, octZero]))
  · let u := vecAdd (vecSmul w.1 v) (vecSmul (-v.1) w)
    have hu1 : u.1 = 0 := by
      simp [u, vecAdd, vecSmul, mul_comm w.1 v.1]
    have hqu : cayleyQuad (-1) (-1) (-1) u = 0 := by
      dsimp only [u]
      rw [cayleyQuad_add_smul, hv, hw, hvw]
      simp
    have hnu : octNorm (-1) (-1) (-1) u.2.2 = 0 := by
      unfold cayleyQuad at hqu
      rw [hu1, zero_mul, zero_sub, neg_eq_zero] at hqu
      exact hqu
    have huo : u.2.2 = octZero := octNorm_aniso_rat u.2.2 hnu
    have huEq : u = (0, u.2.1, octZero) := Prod.ext hu1 (Prod.ext rfl huo)
    have hqvu : cayleyQuad (-1) (-1) (-1) (vecAdd u v) = 0 := by
      have hcomb : vecAdd u v = vecAdd (vecSmul (w.1 + 1) v) (vecSmul (-v.1) w) := by
        apply Prod.ext
        · simp only [u, vecAdd, vecSmul]
          rw [add_mul, one_mul, add_assoc, add_comm (-v.1 * w.1), ← add_assoc]
        · apply Prod.ext
          · simp only [u, vecAdd, vecSmul]
            rw [add_mul, one_mul, add_assoc, add_comm (-v.1 * w.2.1), ← add_assoc]
          · apply oct_ext <;> (apply quat_ext <;> (apply quad_ext <;>
              simp only [u, vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd, quadSmul] <;>
              rw [add_mul, one_mul, add_assoc, add_comm (-v.1 * _), ← add_assoc]))
      rw [hcomb, cayleyQuad_add_smul, hv, hw, hvw]
      simp
    have hpol_uv : cayleyPolar (-1) (-1) (-1) u v = 0 := by
      unfold cayleyPolar
      rw [hqvu, hqu, hv]
      simp
    rw [huEq, cayleyPolar_zero_oct] at hpol_uv
    have hu2 : u.2.1 = 0 := (mul_eq_zero.mp hpol_uv).resolve_left hv1
    refine ⟨w.1, -v.1, Or.inr (neg_ne_zero.mpr hv1), ?_⟩
    exact huEq.trans (Prod.ext rfl (Prod.ext hu2 rfl))

/-! ### 6. Split octonion branch (`i_W(q) = 5` for `c = 1` over any field `F`) -/

private theorem split_witt_index_five {F : Type} [Field F] (a b : F) :
    ∃ e : Fin 5 → F × F × Oct F,
      (∀ i : Fin 5, cayleyQuad a b 1 (e i) = 0) ∧
      (∀ i j : Fin 5, cayleyPolar a b 1 (e i) (e j) = 0) ∧
      (∀ s : Fin 5 → F,
        vecAdd (vecSmul (s 0) (e 0))
          (vecAdd (vecSmul (s 1) (e 1))
            (vecAdd (vecSmul (s 2) (e 2))
              (vecAdd (vecSmul (s 3) (e 3)) (vecSmul (s 4) (e 4))))) = (0, 0, octZero) →
        ∀ i : Fin 5, s i = 0) := by
  let q1 : Quat F := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
  let q2 : Quat F := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩
  let q3 : Quat F := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
  let q4 : Quat F := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩
  let e : Fin 5 → F × F × Oct F := fun i =>
    match i.1 with
    | 0 => (1, 0, octZero)
    | 1 => (0, 0, ⟨q1, q1⟩)
    | 2 => (0, 0, ⟨q2, q2⟩)
    | 3 => (0, 0, ⟨q3, q3⟩)
    | _ => (0, 0, ⟨q4, q4⟩)
  have hdiag : ∀ i : Fin 5, (e i).2.1 = 0 ∧ (e i).2.2.fst = (e i).2.2.snd := by
    intro i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, rfl⟩
    | _ + 5 => omega
  have hq_diag : ∀ v : F × F × Oct F, v.2.1 = 0 → v.2.2.fst = v.2.2.snd →
      cayleyQuad a b 1 v = 0 := by
    intro v h2 heq
    unfold cayleyQuad octNorm
    rw [h2, mul_zero, one_mul, heq, sub_self, sub_zero]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    exact hq_diag (e i) (hdiag i).1 (hdiag i).2
  · intro i j
    unfold cayleyPolar
    rw [hq_diag (e i) (hdiag i).1 (hdiag i).2, hq_diag (e j) (hdiag j).1 (hdiag j).2]
    have hadd : cayleyQuad a b 1 (vecAdd (e i) (e j)) = 0 := by
      apply hq_diag
      · simp [vecAdd, (hdiag i).1, (hdiag j).1]
      · simp [vecAdd, octAdd, (hdiag i).2, (hdiag j).2]
    rw [hadd]
    simp
  · intro s hsum i
    have he0 : e 0 = (1, 0, octZero) := rfl
    have he1 : e 1 = (0, 0, ⟨q1, q1⟩) := rfl
    have he2 : e 2 = (0, 0, ⟨q2, q2⟩) := rfl
    have he3 : e 3 = (0, 0, ⟨q3, q3⟩) := rfl
    have he4 : e 4 = (0, 0, ⟨q4, q4⟩) := rfl
    have h0 : s 0 = 0 := by
      have := congrArg Prod.fst hsum
      simpa [he0, he1, he2, he3, he4, vecAdd, vecSmul] using this
    have h1 : s 1 = 0 := by
      have := congrArg (fun v : F × F × Oct F => v.2.2.fst.fst.re) hsum
      simpa [he0, he1, he2, he3, he4, q1, q2, q3, q4, vecAdd, vecSmul, octAdd, octSmul, octZero,
        quatAdd, quatSmul, quadAdd, quadSmul] using this
    have h2 : s 2 = 0 := by
      have := congrArg (fun v : F × F × Oct F => v.2.2.fst.fst.im) hsum
      simpa [he0, he1, he2, he3, he4, q1, q2, q3, q4, vecAdd, vecSmul, octAdd, octSmul, octZero,
        quatAdd, quatSmul, quadAdd, quadSmul] using this
    have h3 : s 3 = 0 := by
      have := congrArg (fun v : F × F × Oct F => v.2.2.fst.snd.re) hsum
      simpa [he0, he1, he2, he3, he4, q1, q2, q3, q4, vecAdd, vecSmul, octAdd, octSmul, octZero,
        quatAdd, quatSmul, quadAdd, quadSmul] using this
    have h4 : s 4 = 0 := by
      have := congrArg (fun v : F × F × Oct F => v.2.2.fst.snd.im) hsum
      simpa [he0, he1, he2, he3, he4, q1, q2, q3, q4, vecAdd, vecSmul, octAdd, octSmul, octZero,
        quatAdd, quatSmul, quadAdd, quadSmul] using this
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | _ + 5 => omega

end OMA.P_mo_257607

theorem OMA.solution : type_of% @OMA.S_mo_257607.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ a b c ξ₁ ξ₂
    exact OMA.P_mo_257607.cayleyQuad_hyperbolic a b c ξ₁ ξ₂
  · intro F _ a b c x y
    exact OMA.P_mo_257607.octNorm_mul_and_alt a b c x y
  · intro F _ a b c u hu0 hnu
    exact OMA.P_mo_257607.pfister_left_mul_dichotomy a b c u hu0 hnu
  · exact OMA.P_mo_257607.aniso_witt_index_one
  · intro F _ a b
    exact OMA.P_mo_257607.split_witt_index_five a b
