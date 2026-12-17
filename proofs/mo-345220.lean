/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_345220

/-!
# Proof of `mo-345220`: `Filtcoh(X) → Coh(X)` is Not Flat

We prove `OMA.S_mo_345220.main` by:
1. Checking directly that `xOp` and `yOp` satisfy the commuting relations `x y = y x = 0`,
   `x² = t x`, `y² = t y` on `(k[t])³`;
2. Characterizing `IsInvariantLine k A a c` over any `k[t]`-algebra `A` by the two equations
   `a = -t c` and `t c (1 - c) = 0`, and proving that `B = (k[t])[c] / (t c (1 - c))` represents
   this functor via its exact universal property;
3. Showing `¬ Module.Flat (Polynomial k) B`: multiplication by the regular element `t ∈ k[t]`
   annihilates the nonzero element `c (1 - c) ∈ B`, contradicting `Module.Flat.isSMulRegular_of_isRegular`;
4. Computing the fiber over `t = 0` (`𝔸¹_k`) versus `t ≠ 0` (`{(0, 0), (-t, 1)}`).
-/

namespace OMA.S_mo_345220.Proof

private theorem operators_relations (k : Type) [Field k]
    (v : Polynomial k × Polynomial k × Polynomial k) :
    xOp k (Polynomial k) (yOp k (Polynomial k) v) =
      yOp k (Polynomial k) (xOp k (Polynomial k) v) ∧
    xOp k (Polynomial k) (xOp k (Polynomial k) v) =
      (Polynomial.X : Polynomial k) • xOp k (Polynomial k) v ∧
    yOp k (Polynomial k) (yOp k (Polynomial k) v) =
      (Polynomial.X : Polynomial k) • yOp k (Polynomial k) v ∧
    xOp k (Polynomial k) (yOp k (Polynomial k) v) = (0, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [xOp, yOp, Prod.smul_def, smul_eq_mul]

private theorem isInvariantLine_iff (k : Type) [Field k] (A : Type) [CommRing A]
    [Algebra (Polynomial k) A] (a c : A) :
    IsInvariantLine k A a c ↔
      a = -(algebraMap (Polynomial k) A Polynomial.X * c) ∧
      algebraMap (Polynomial k) A Polynomial.X * (c * (1 - c)) = 0 := by
  set tA : A := algebraMap (Polynomial k) A Polynomial.X
  constructor
  · rintro ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩
    have hx1 : (0 : A) = lam * a := by
      simpa [xOp, tA, Prod.smul_def, smul_eq_mul] using congrArg Prod.fst hlam
    have hx2 : a + tA = lam := by
      simpa [xOp, tA, Prod.smul_def, smul_eq_mul] using congrArg (fun p => p.2.1) hlam
    have hx3 : (0 : A) = lam * c := by
      simpa [xOp, tA, Prod.smul_def, smul_eq_mul] using congrArg (fun p => p.2.2) hlam
    have hy2 : (0 : A) = mu := by
      simpa [yOp, tA, Prod.smul_def, smul_eq_mul] using congrArg (fun p => p.2.1) hmu
    have hy3 : a + tA * c = mu * c := by
      simpa [yOp, tA, Prod.smul_def, smul_eq_mul] using congrArg (fun p => p.2.2) hmu
    have ha : a = -(tA * c) := by
      rw [← hy2, zero_mul] at hy3
      exact eq_neg_of_add_eq_zero_left hy3
    have hrel : tA * (c * (1 - c)) = 0 := by
      rw [← hx2, ha] at hx3
      calc
        tA * (c * (1 - c)) = (-(tA * c) + tA) * c := by ring
        _ = 0 := hx3.symm
    have _ := hx1
    exact ⟨ha, hrel⟩
  · rintro ⟨ha, hrel⟩
    refine ⟨⟨a + tA, ?_⟩, ⟨0, ?_⟩⟩
    · apply Prod.ext
      · simp only [xOp, Prod.smul_def, smul_eq_mul, ha]
        calc
          (0 : A) = -(tA * (tA * (c * (1 - c)))) := by rw [hrel, mul_zero, neg_zero]
          _ = (-(tA * c) + tA) * -(tA * c) := by ring
      · apply Prod.ext
        · simp [xOp, tA, Prod.smul_def, smul_eq_mul]
        · simp only [xOp, Prod.smul_def, smul_eq_mul, ha]
          calc
            (0 : A) = tA * (c * (1 - c)) := hrel.symm
            _ = (-(tA * c) + tA) * c := by ring
    · apply Prod.ext
      · simp [yOp]
      · apply Prod.ext
        · simp [yOp]
        · simp [yOp, tA, ha]

private noncomputable def relPoly (k : Type) [Field k] : Polynomial (Polynomial k) :=
  Polynomial.C (Polynomial.X : Polynomial k) * (Polynomial.X * (1 - Polynomial.X))

private noncomputable def relIdeal (k : Type) [Field k] : Ideal (Polynomial (Polynomial k)) :=
  Ideal.span {relPoly k}

private theorem chart_representable_and_not_flat (k : Type) [Field k] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial k) B)
      (u : B × B),
      IsInvariantLine k B u.1 u.2 ∧
      (∀ (A : Type) [CommRing A] [Algebra (Polynomial k) A] (a c : A),
        IsInvariantLine k A a c →
          ∃! f : B →ₐ[Polynomial k] A, f u.1 = a ∧ f u.2 = c) ∧
      ¬ Module.Flat (Polynomial k) B := by
  let I : Ideal (Polynomial (Polynomial k)) := relIdeal k
  let mk : Polynomial (Polynomial k) →ₐ[Polynomial k] (Polynomial (Polynomial k) ⧸ I) :=
    Ideal.Quotient.mkₐ (Polynomial k) I
  let cBar : Polynomial (Polynomial k) ⧸ I := mk Polynomial.X
  let tBar : Polynomial (Polynomial k) ⧸ I := mk (Polynomial.C (Polynomial.X : Polynomial k))
  let aBar : Polynomial (Polynomial k) ⧸ I := -(tBar * cBar)
  have htBar : (Ideal.Quotient.algebra (Polynomial k)).algebraMap Polynomial.X = tBar :=
    (mk.commutes (Polynomial.X : Polynomial k)).symm
  refine ⟨Polynomial (Polynomial k) ⧸ I, inferInstance, inferInstance, (aBar, cBar), ?_, ?_, ?_⟩
  · rw [isInvariantLine_iff, htBar]
    refine ⟨rfl, ?_⟩
    have hmk : tBar * (cBar * (1 - cBar)) = mk (relPoly k) := by
      simp [tBar, cBar, relPoly, map_mul, map_sub, map_one]
    rw [hmk]
    change Ideal.Quotient.mk I (relPoly k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  · intro A _ _ a c hinv
    rcases (isInvariantLine_iff k A a c).mp hinv with ⟨ha, hrel⟩
    let phi : Polynomial (Polynomial k) →ₐ[Polynomial k] A := Polynomial.aeval c
    have hphi_rel : phi (relPoly k) = 0 := by
      simp [phi, relPoly, hrel]
    have hker : ∀ x ∈ I, phi x = 0 := by
      intro x hx
      have hle : I ≤ RingHom.ker phi.toRingHom := by
        dsimp only [I, relIdeal]
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hphi_rel
      exact hle hx
    let f : (Polynomial (Polynomial k) ⧸ I) →ₐ[Polynomial k] A := Ideal.Quotient.liftₐ I phi hker
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · have hf_c : f cBar = c := by
        change phi Polynomial.X = c
        simp [phi]
      have hf_t : f tBar = algebraMap (Polynomial k) A Polynomial.X := by
        rw [← htBar, AlgHom.commutes]
      simp only [aBar, map_neg, map_mul, hf_t, hf_c, ha]
    · change phi Polynomial.X = c
      simp [phi]
    · intro g ⟨_, hgc⟩
      apply Ideal.Quotient.algHom_ext (Polynomial k)
      apply Polynomial.algHom_ext
      change g cBar = f cBar
      rw [hgc]
      change c = phi Polynomial.X
      simp [phi]
  · intro hflat
    have ht_reg : IsRegular (Polynomial.X : Polynomial k) :=
      isRegular_iff_ne_zero.mpr Polynomial.X_ne_zero
    have hsmul : IsSMulRegular (Polynomial (Polynomial k) ⧸ I) (Polynomial.X : Polynomial k) :=
      Module.Flat.isSMulRegular_of_isRegular ht_reg
    have hkill : (Polynomial.X : Polynomial k) • (cBar * (1 - cBar)) =
        (Polynomial.X : Polynomial k) • (0 : Polynomial (Polynomial k) ⧸ I) := by
      rw [smul_zero]
      have hmk : (Polynomial.X : Polynomial k) • (cBar * (1 - cBar)) = mk (relPoly k) := by
        have h1 : cBar * (1 - cBar) = mk (Polynomial.X * (1 - Polynomial.X)) := by
          simp [cBar]
        rw [h1, ← map_smul, Polynomial.smul_eq_C_mul]
        rfl
      rw [hmk]
      change Ideal.Quotient.mk I (relPoly k) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hzero : cBar * (1 - cBar) = 0 := hsmul hkill
    have hmem : (Polynomial.X * (1 - Polynomial.X) : Polynomial (Polynomial k)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [mk, cBar, Ideal.Quotient.mkₐ_eq_mk] using hzero
    dsimp only [I, relIdeal] at hmem
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    let ev0 : Polynomial (Polynomial k) →+* Polynomial k :=
      Polynomial.mapRingHom (Polynomial.evalRingHom (0 : k))
    have hev := congrArg ev0 hq
    have hrel0 : ev0 (relPoly k) = 0 := by
      simp [ev0, relPoly]
    have hlhs : ev0 (Polynomial.X * (1 - Polynomial.X)) =
        (Polynomial.X : Polynomial k) * (1 - Polynomial.X) := by
      simp [ev0]
    rw [hlhs, map_mul, hrel0, zero_mul] at hev
    have hcoeff := congrArg (fun p : Polynomial k => p.coeff 1) hev
    have h1 : ((Polynomial.X : Polynomial k) * (1 - Polynomial.X)).coeff 1 = 1 := by
      rw [mul_sub, mul_one, ← sq, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        Polynomial.coeff_X_pow]
      simp
    rw [h1, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff

private theorem fiber_jump (k : Type) [Field k] (t : k) :
    letI : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
    (t = 0 → ∀ c : k, IsInvariantLine k k 0 c) ∧
    (t ≠ 0 → ∀ a c : k, IsInvariantLine k k a c ↔ (a = 0 ∧ c = 0) ∨ (a = -t ∧ c = 1)) := by
  let _ : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
  have hX : algebraMap (Polynomial k) k Polynomial.X = t := by
    change Polynomial.aeval t Polynomial.X = t
    simp
  refine ⟨?_, ?_⟩
  · intro ht0 c
    rw [isInvariantLine_iff, hX, ht0]
    simp
  · intro ht0 a c
    rw [isInvariantLine_iff, hX]
    constructor
    · rintro ⟨ha, hrel⟩
      have hmul : c * (1 - c) = 0 := (mul_eq_zero.mp hrel).resolve_left ht0
      rcases mul_eq_zero.mp hmul with hc0 | hc1
      · left
        refine ⟨?_, hc0⟩
        simp [ha, hc0]
      · right
        have hc : c = 1 := (sub_eq_zero.mp hc1).symm
        refine ⟨?_, hc⟩
        simp [ha, hc]
    · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · simp [ha, hc]
      · simp [ha, hc]

end OMA.S_mo_345220.Proof

/-- Proof of `OMA.S_mo_345220.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_345220.main := by
  intro k _
  exact ⟨OMA.S_mo_345220.Proof.operators_relations k,
    OMA.S_mo_345220.Proof.chart_representable_and_not_flat k,
    OMA.S_mo_345220.Proof.fiber_jump k⟩
