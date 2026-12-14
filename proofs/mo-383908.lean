import OMAStatements.S_mo_383908

/-!
# Proof of `mo-383908`: Isometry Groups of Symmetric Spaces

This file proves `OMA.S_mo_383908.main` in four self-contained sections using only
`OMAStatements.S_mo_383908` (zero additional Mathlib imports):

1. **Section 1 (General Cartan Involutions & Isometries)**:
   Every `φ ∈ Aut(L)` conjugates a Cartan involution `θ` to a Cartan involution `φ * θ * φ⁻¹`,
   preserves the Killing-induced Riemannian metric `cartanMetric`, and preserves the `-1`-eigenspace
   `p_θ` if and only if `φ * θ * φ⁻¹ = θ`.
2. **Section 2 (Killing Form of `sl(2, K)` & Explicit Non-`p`-Preserving Isometry)**:
   Explicit computation `killingForm K (sl (Fin 2) K) X Y = 4 * trace (X * Y)` via the Chevalley
   basis `{H, E, F}`, proof that `θ(X) = -Xᵀ` is a Cartan involution, and explicit witness
   `φ = Ad(diag(2, 1/2))` that fails to preserve `p_θ` yet acts as a Killing-metric isometry.
3. **Section 3 (General Component Group Isomorphism)**:
   Proof that `G = G° · K` implies `K / (K ∩ G°) ≃* G / G°` via the First Isomorphism Theorem.
4. **Section 4 (Classification of `Aut(sl(2, K))` and `Out(sl(2, K)) ≃* ℤˣ`)**:
   Explicit algebraic proof that every `φ ∈ Aut(sl(2, K))` equals `Ad(g)` for some `g ∈ GL₂(K)`,
   characterization `Ad(g) ∈ Int(sl(2, K)) ↔ 0 < det g` over any Euclidean ordered field `K`,
   normality of `Int(sl(2, K))`, and explicit isomorphism `Out(sl(2, K)) ≃* ℤˣ`.
-/

namespace OMA.P_mo_383908

open OMA.S_mo_383908
open LieAlgebra.SpecialLinear

/-! ## Section 1: General Cartan Involutions and Isometry Action -/

section GeneralCartan

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [LieRing L] [LieAlgebra K L]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma lieAut_mul_apply (f g : LieAut K L) (x : L) :
    (f * g).toEquiv x = f.toEquiv (g.toEquiv x) := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma lieAut_inv_apply (f : LieAut K L) (x : L) :
    f⁻¹.toEquiv x = f.toEquiv.symm x := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma lieAut_ext {f g : LieAut K L} (h : ∀ x, f.toEquiv x = g.toEquiv x) : f = g := by
  cases f; cases g
  apply congrArg LieAut.mk
  ext x
  exact h x

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma theta_invol_apply {θ : LieAut K L} (hθ : θ * θ = 1) (x : L) :
    θ.toEquiv (θ.toEquiv x) = x := by
  have h := congrArg (fun f : LieAut K L => f.toEquiv x) hθ
  exact h

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma cartanMetric_conj (θ φ : LieAut K L) (x y : L) :
    cartanMetric K L (φ * θ * φ⁻¹) (φ.toEquiv x) (φ.toEquiv y) =
      cartanMetric K L θ x y := by
  unfold cartanMetric
  have harg : (φ * θ * φ⁻¹).toEquiv (φ.toEquiv y) = φ.toEquiv (θ.toEquiv y) := by
    rw [lieAut_mul_apply, lieAut_mul_apply, lieAut_inv_apply, φ.toEquiv.symm_apply_apply]
  rw [harg, LieAlgebra.killingForm_of_equiv_apply]

private lemma isCartanInvolution_conj {θ : LieAut K L} (hθ : IsCartanInvolution K L θ)
    (φ : LieAut K L) : IsCartanInvolution K L (φ * θ * φ⁻¹) := by
  refine ⟨?_, ?_⟩
  · calc (φ * θ * φ⁻¹) * (φ * θ * φ⁻¹)
        = φ * θ * (φ⁻¹ * φ) * θ * φ⁻¹ := by simp only [mul_assoc]
      _ = φ * (θ * θ) * φ⁻¹ := by rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hθ.1, mul_one, mul_inv_cancel]
  · intro y hy
    let x : L := φ.toEquiv.symm y
    have hx : x ≠ 0 := by
      intro h0
      apply hy
      have h1 : φ.toEquiv x = y := φ.toEquiv.apply_symm_apply y
      rw [h0, map_zero] at h1
      exact h1.symm
    have hyx : φ.toEquiv x = y := φ.toEquiv.apply_symm_apply y
    have hmet := cartanMetric_conj θ φ x x
    rw [hyx] at hmet
    change 0 < cartanMetric K L (φ * θ * φ⁻¹) y y
    rw [hmet]
    exact hθ.2 x hx

private lemma killingForm_orth_k_p {θ : LieAut K L} {u v : L}
    (hu : θ.toEquiv u = u) (hv : θ.toEquiv v = -v) :
    killingForm K L u v = 0 := by
  have h1 : killingForm K L u v = -killingForm K L u v := by
    calc killingForm K L u v
        = killingForm K L (θ.toEquiv u) (θ.toEquiv v) :=
          (LieAlgebra.killingForm_of_equiv_apply θ.toEquiv u v).symm
      _ = killingForm K L u (-v) := by rw [hu, hv]
      _ = -killingForm K L u v := map_neg (killingForm K L u) v
  have h2 : (2 : K) * killingForm K L u v = 0 := by
    have := eq_sub_of_add_eq' (show killingForm K L u v + killingForm K L u v = 0 by
      linarith)
    linarith
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  exact (mul_eq_zero.mp h2).resolve_left htwo

private lemma preserves_cartanP_iff_comm {θ : LieAut K L} (hθ : IsCartanInvolution K L θ)
    (φ : LieAut K L) :
    (∀ x : L, x ∈ cartanP K L θ ↔ φ.toEquiv x ∈ cartanP K L θ) ↔
      φ * θ * φ⁻¹ = θ := by
  constructor
  · intro hP
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    have hcomm : ∀ x : L, θ.toEquiv (φ.toEquiv x) = φ.toEquiv (θ.toEquiv x) := by
      have hcomm_p : ∀ x : L, θ.toEquiv x = -x →
          θ.toEquiv (φ.toEquiv x) = φ.toEquiv (θ.toEquiv x) := by
        intro x hx
        have hpx : φ.toEquiv x ∈ cartanP K L θ := (hP x).mp hx
        change θ.toEquiv (φ.toEquiv x) = -φ.toEquiv x at hpx
        rw [hpx, hx, map_neg]
      have hcomm_k : ∀ x : L, θ.toEquiv x = x →
          θ.toEquiv (φ.toEquiv x) = φ.toEquiv (θ.toEquiv x) := by
        intro x hx
        set z : L := φ.toEquiv x - θ.toEquiv (φ.toEquiv x)
        have hzP : z ∈ cartanP K L θ := by
          change θ.toEquiv (φ.toEquiv x - θ.toEquiv (φ.toEquiv x)) =
            -(φ.toEquiv x - θ.toEquiv (φ.toEquiv x))
          rw [map_sub, theta_invol_apply hθ.1, neg_sub]
        have hinvzP : φ.toEquiv.symm z ∈ cartanP K L θ := by
          apply (hP (φ.toEquiv.symm z)).mpr
          rw [φ.toEquiv.apply_symm_apply]
          exact hzP
        have hB1 : killingForm K L (φ.toEquiv x) z = 0 := by
          calc killingForm K L (φ.toEquiv x) z
              = killingForm K L (φ.toEquiv x) (φ.toEquiv (φ.toEquiv.symm z)) := by
                rw [φ.toEquiv.apply_symm_apply]
            _ = killingForm K L x (φ.toEquiv.symm z) :=
                LieAlgebra.killingForm_of_equiv_apply φ.toEquiv x (φ.toEquiv.symm z)
            _ = 0 := killingForm_orth_k_p hx hinvzP
        have hB2 : killingForm K L (θ.toEquiv (φ.toEquiv x)) z = 0 := by
          calc killingForm K L (θ.toEquiv (φ.toEquiv x)) z
              = killingForm K L (θ.toEquiv (θ.toEquiv (φ.toEquiv x))) (θ.toEquiv z) :=
                (LieAlgebra.killingForm_of_equiv_apply θ.toEquiv _ _).symm
            _ = killingForm K L (φ.toEquiv x) (-z) := by
                rw [theta_invol_apply hθ.1]; exact congrArg (killingForm K L (φ.toEquiv x)) hzP
            _ = -killingForm K L (φ.toEquiv x) z := map_neg _ _
            _ = 0 := by rw [hB1, neg_zero]
        have hBzz : killingForm K L z z = 0 := by
          have hsub := congrArg (fun f : L →ₗ[K] K => f z)
            (LinearMap.map_sub (killingForm K L) (φ.toEquiv x) (θ.toEquiv (φ.toEquiv x)))
          change killingForm K L (φ.toEquiv x - θ.toEquiv (φ.toEquiv x)) z = 0
          rw [hsub, LinearMap.sub_apply, hB1, hB2, sub_zero]
        have hz0 : z = 0 := by
          by_contra hne
          have hpos := hθ.2 z hne
          have htz : θ.toEquiv z = -z := hzP
          rw [htz, map_neg, neg_neg, hBzz] at hpos
          exact lt_irrefl 0 hpos
        have heq : φ.toEquiv x = θ.toEquiv (φ.toEquiv x) := sub_eq_zero.mp hz0
        rw [hx, ← heq]
      intro x
      let xk : L := (2 : K)⁻¹ • (x + θ.toEquiv x)
      let xp : L := (2 : K)⁻¹ • (x - θ.toEquiv x)
      have hdecomp : x = xk + xp := by
        dsimp only [xk, xp]
        rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul,
          inv_mul_cancel₀ htwo, one_smul]
      have hxk : θ.toEquiv xk = xk := by
        dsimp only [xk]
        rw [map_smul, map_add, theta_invol_apply hθ.1, add_comm]
      have hxp : θ.toEquiv xp = -xp := by
        dsimp only [xp]
        rw [map_smul, map_sub, theta_invol_apply hθ.1, ← smul_neg, neg_sub]
      rw [hdecomp, map_add, map_add, map_add, map_add, hcomm_k xk hxk, hcomm_p xp hxp]
    apply lieAut_ext
    intro x
    rw [lieAut_mul_apply, lieAut_mul_apply, lieAut_inv_apply, ← hcomm (φ.toEquiv.symm x),
      φ.toEquiv.apply_symm_apply]
  · intro hconj x
    have hcomm : ∀ y : L, φ.toEquiv (θ.toEquiv y) = θ.toEquiv (φ.toEquiv y) := by
      intro y
      have h := congrArg (fun f : LieAut K L => f.toEquiv (φ.toEquiv y)) hconj
      simpa [lieAut_mul_apply, lieAut_inv_apply] using h
    constructor
    · intro hx
      change θ.toEquiv (φ.toEquiv x) = -φ.toEquiv x
      rw [← hcomm x, hx, map_neg]
    · intro hfx
      change θ.toEquiv x = -x
      apply φ.toEquiv.injective
      change φ.toEquiv (θ.toEquiv x) = φ.toEquiv (-x)
      rw [hcomm x, map_neg]
      exact hfx

private lemma part1_general (θ φ : LieAut K L) (hθ : IsCartanInvolution K L θ) :
    IsCartanInvolution K L (φ * θ * φ⁻¹) ∧
    (∀ x y : L,
      cartanMetric K L (φ * θ * φ⁻¹) (φ.toEquiv x) (φ.toEquiv y) =
        cartanMetric K L θ x y) ∧
    ((∀ x : L, x ∈ cartanP K L θ ↔ φ.toEquiv x ∈ cartanP K L θ) ↔
      φ * θ * φ⁻¹ = θ) :=
  ⟨isCartanInvolution_conj hθ φ, cartanMetric_conj θ φ, preserves_cartanP_iff_comm hθ φ⟩

end GeneralCartan

/-! ## Section 2: Killing Form of `sl(2, K)` and Explicit Non-`p`-Preserving Isometry -/

section Sl2Killing

variable (K : Type*) [Field K]

private def sl2H : sl (Fin 2) K :=
  ⟨!![1, 0; 0, -1], by change (!![(1 : K), 0; 0, -1]).trace = 0; simp [Matrix.trace]⟩

private def sl2E : sl (Fin 2) K :=
  ⟨!![0, 1; 0, 0], by change (!![(0 : K), 1; 0, 0]).trace = 0; simp [Matrix.trace]⟩

private def sl2F : sl (Fin 2) K :=
  ⟨!![0, 0; 1, 0], by change (!![(0 : K), 0; 1, 0]).trace = 0; simp [Matrix.trace]⟩

private lemma sl2_entry11 (X : sl (Fin 2) K) : X.1 1 1 = -X.1 0 0 := by
  have htr : X.1.trace = 0 := X.2
  rw [Matrix.trace, Fin.sum_univ_two] at htr
  exact eq_neg_of_add_eq_zero_right htr

private def sl2EquivFin3 : sl (Fin 2) K ≃ₗ[K] (Fin 3 → K) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change (!![v 0, v 1; v 2, -v 0]).trace = 0
    simp [Matrix.trace]⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2_entry11 K X]
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' X Y := by
    ext i
    fin_cases i <;> simp
  map_smul' c X := by
    ext i
    fin_cases i <;> simp

private noncomputable def sl2Basis : Module.Basis (Fin 3) K (sl (Fin 2) K) :=
  Module.Basis.ofEquivFun (sl2EquivFin3 K)

private lemma sl2Basis_zero : sl2Basis K 0 = sl2H K := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Basis, sl2EquivFin3, sl2H]

private lemma sl2Basis_one : sl2Basis K 1 = sl2E K := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Basis, sl2EquivFin3, sl2E]

private lemma sl2Basis_two : sl2Basis K 2 = sl2F K := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Basis, sl2EquivFin3, sl2F]

private lemma sl2_decomp (X : sl (Fin 2) K) :
    X = X.1 0 0 • sl2H K + X.1 0 1 • sl2E K + X.1 1 0 • sl2F K := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, sl2_entry11 K X]

private lemma sl2_bracket_val (X Y : sl (Fin 2) K) :
    (⁅X, Y⁆ : sl (Fin 2) K).1 = X.1 * Y.1 - Y.1 * X.1 := rfl

private lemma killingForm_sl2 (X Y : sl (Fin 2) K) :
    killingForm K (sl (Fin 2) K) X Y = 4 * (X.1 * Y.1).trace := by
  rw [killingForm_apply_apply]
  have htr := LinearMap.trace_eq_matrix_trace K (sl2Basis K)
    ((LieAlgebra.ad K (sl (Fin 2) K) X).comp (LieAlgebra.ad K (sl (Fin 2) K) Y))
  rw [htr, Matrix.trace, Fin.sum_univ_three]
  have hrepr : ∀ (Z : sl (Fin 2) K) (i : Fin 3),
      (sl2Basis K).repr Z i = sl2EquivFin3 K Z i := fun _ _ => rfl
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, hrepr,
    sl2Basis_zero, sl2Basis_one, sl2Basis_two]
  have hx11 := sl2_entry11 K X
  have hy11 := sl2_entry11 K Y
  simp only [sl2EquivFin3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, sl2_bracket_val, sl2H, sl2E, sl2F,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    hx11, hy11]
  ring

end Sl2Killing

section Part2Witness

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma sl2CartanTheta_isCartan :
    IsCartanInvolution K (sl (Fin 2) K) (sl2CartanTheta K) := by
  refine ⟨?_, ?_⟩
  · apply lieAut_ext
    intro X
    apply Subtype.ext
    change -(-X.1.transpose).transpose = X.1
    simp
  · intro X hX
    rw [killingForm_sl2]
    have hx11 := sl2_entry11 K X
    have hval : -(4 * (X.1 * ((sl2CartanTheta K).toEquiv X).1).trace) =
        4 * (2 * (X.1 0 0 * X.1 0 0) + X.1 0 1 * X.1 0 1 + X.1 1 0 * X.1 1 0) := by
      change -(4 * (X.1 * (-X.1.transpose)).trace) = _
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.neg_apply,
        Matrix.transpose_apply, hx11]
      ring
    rw [hval]
    have h4 : (0 : K) < 4 := by positivity
    apply mul_pos h4
    have hne : X.1 0 0 ≠ 0 ∨ X.1 0 1 ≠ 0 ∨ X.1 1 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hX
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hall.1, hall.2.1, hall.2.2, hx11]
    have ha : 0 ≤ X.1 0 0 * X.1 0 0 := mul_self_nonneg _
    have hb : 0 ≤ X.1 0 1 * X.1 0 1 := mul_self_nonneg _
    have hc : 0 ≤ X.1 1 0 * X.1 1 0 := mul_self_nonneg _
    rcases hne with h0 | h1 | h2
    · have hp : 0 < X.1 0 0 * X.1 0 0 := mul_self_pos.mpr h0
      linarith
    · have hp : 0 < X.1 0 1 * X.1 0 1 := mul_self_pos.mpr h1
      linarith
    · have hp : 0 < X.1 1 0 * X.1 1 0 := mul_self_pos.mpr h2
      linarith

private lemma part2_sl2_witness :
    IsCartanInvolution K (sl (Fin 2) K) (sl2CartanTheta K) ∧
    ∃ φ : LieAut K (sl (Fin 2) K),
      (∃ x ∈ cartanP K (sl (Fin 2) K) (sl2CartanTheta K),
        φ.toEquiv x ∉ cartanP K (sl (Fin 2) K) (sl2CartanTheta K)) ∧
      IsCartanInvolution K (sl (Fin 2) K) (φ * sl2CartanTheta K * φ⁻¹) ∧
      (∀ x y : sl (Fin 2) K,
        cartanMetric K (sl (Fin 2) K) (φ * sl2CartanTheta K * φ⁻¹)
          (φ.toEquiv x) (φ.toEquiv y) =
        cartanMetric K (sl (Fin 2) K) (sl2CartanTheta K) x y) := by
  have hθ := sl2CartanTheta_isCartan (K := K)
  refine ⟨hθ, ?_⟩
  let g : Matrix (Fin 2) (Fin 2) K := !![2, 0; 0, (2 : K)⁻¹]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hg : g.det ≠ 0 := by
    have hdet : g.det = 1 := by
      simp [g, Matrix.det_fin_two]
    rw [hdet]
    exact one_ne_zero
  let φ := sl2Ad K g hg
  refine ⟨φ, ?_, isCartanInvolution_conj hθ φ, cartanMetric_conj (sl2CartanTheta K) φ⟩
  let x : sl (Fin 2) K := ⟨!![0, 1; 1, 0], by
    change (!![(0 : K), 1; 1, 0]).trace = 0
    simp [Matrix.trace]⟩
  refine ⟨x, ?_, ?_⟩
  · apply Subtype.ext
    ext i j
    change -x.1.transpose i j = -x.1 i j
    fin_cases i <;> fin_cases j <;> simp [x]
  · intro hmem
    change (sl2CartanTheta K).toEquiv (φ.toEquiv x) = -(φ.toEquiv x) at hmem
    have hginv : g⁻¹ = !![(2 : K)⁻¹, 0; 0, 2] := by
      have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 := congrArg (fun M : sl (Fin 2) K => M.1 0 1) hmem
    change -((g * x.1 * g⁻¹).transpose 0 1) = -((g * x.1 * g⁻¹) 0 1) at h01
    rw [hginv] at h01
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, g, x,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have h4 : (2 : K)⁻¹ * (2 : K)⁻¹ = 2 * 2 := by linarith
    have h16 : (1 : K) = 16 := by
      calc (1 : K) = (2 * (2 : K)⁻¹) * (2 * (2 : K)⁻¹) := by
            rw [mul_inv_cancel₀ htwo, one_mul]
        _ = (2 * 2) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ring
        _ = (2 * 2) * (2 * 2) := by rw [h4]
        _ = 16 := by norm_num
    linarith

end Part2Witness

/-! ## Section 3: General Component Group Isomorphism `K / (K ∩ G°) ≃* G / G°` -/

section Part3ComponentGroup

private lemma part3_component_iso {G : Type*} [Group G] (G0 : Subgroup G) [G0.Normal]
    (K_sub : Subgroup G) (hdecomp : ∀ g : G, ∃ g0 ∈ G0, ∃ k ∈ K_sub, g = g0 * k) :
    Nonempty ((K_sub ⧸ (G0.subgroupOf K_sub)) ≃* (G ⧸ G0)) := by
  let f : K_sub →* (G ⧸ G0) := (QuotientGroup.mk' G0).comp K_sub.subtype
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rcases hdecomp g with ⟨g0, hg0, k, hk, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      change (k : G ⧸ G0) = ((g0 * k : G) : G ⧸ G0)
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g0).mpr hg0, one_mul]
  have hker : f.ker = G0.subgroupOf K_sub := by
    ext k
    change (QuotientGroup.mk' G0) (k : G) = 1 ↔ (k : G) ∈ G0
    exact QuotientGroup.eq_one_iff (k : G)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩

end Part3ComponentGroup

/-! ## Section 4: Classification of `Aut(sl(2, K))` and `Out(sl(2, K)) ≃* ℤˣ` -/

section Part4Sl2Out

open scoped Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma sl2_brackets_HEF :
    ⁅sl2H K, sl2E K⁆ = (2 : K) • sl2E K ∧
    ⁅sl2H K, sl2F K⁆ = (-2 : K) • sl2F K ∧
    ⁅sl2E K, sl2F K⁆ = sl2H K := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Subtype.ext
    rw [sl2_bracket_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2H, sl2E, sl2F] <;>
      ring

private lemma sl2_aut_eq_sl2Ad (φ : LieAut K (sl (Fin 2) K)) :
    ∃ (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0), φ = sl2Ad K g hg := by
  set H' : Matrix (Fin 2) (Fin 2) K := (φ.toEquiv (sl2H K)).1
  set E' : Matrix (Fin 2) (Fin 2) K := (φ.toEquiv (sl2E K)).1
  set F' : Matrix (Fin 2) (Fin 2) K := (φ.toEquiv (sl2F K)).1
  have hHtr : H' 1 1 = -H' 0 0 := sl2_entry11 K (φ.toEquiv (sl2H K))
  -- Step 1: `H' * H' = 1` from Killing form invariance.
  have hKillH : killingForm K (sl (Fin 2) K) (φ.toEquiv (sl2H K)) (φ.toEquiv (sl2H K)) =
      killingForm K (sl (Fin 2) K) (sl2H K) (sl2H K) :=
    LieAlgebra.killingForm_of_equiv_apply φ.toEquiv (sl2H K) (sl2H K)
  rw [killingForm_sl2, killingForm_sl2] at hKillH
  have hsq_eq : H' 0 0 * H' 0 0 + H' 0 1 * H' 1 0 = 1 := by
    have htr_H : ((sl2H K).1 * (sl2H K).1).trace = 2 := by
      simp [sl2H, Matrix.trace, Fin.sum_univ_two]
      norm_num
    have htr_H' : (H' * H').trace = 2 * (H' 0 0 * H' 0 0 + H' 0 1 * H' 1 0) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hHtr]
      ring
    change 4 * (H' * H').trace = 4 * ((sl2H K).1 * (sl2H K).1).trace at hKillH
    rw [htr_H, htr_H'] at hKillH
    linarith
  have hHsq : H' * H' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hHtr,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] <;>
      linarith
  -- Step 2: Brackets among `H', E', F'`.
  rcases sl2_brackets_HEF (K := K) with ⟨hHE, hHF, hEF⟩
  have hHE' : H' * E' - E' * H' = (2 : K) • E' := by
    have h := congrArg (fun Z : sl (Fin 2) K => Z.1)
      (by rw [← φ.toEquiv.map_lie, hHE, map_smul] :
        ⁅φ.toEquiv (sl2H K), φ.toEquiv (sl2E K)⁆ = (2 : K) • φ.toEquiv (sl2E K))
    exact h
  have hHF' : H' * F' - F' * H' = (-2 : K) • F' := by
    have h := congrArg (fun Z : sl (Fin 2) K => Z.1)
      (by rw [← φ.toEquiv.map_lie, hHF, map_smul] :
        ⁅φ.toEquiv (sl2H K), φ.toEquiv (sl2F K)⁆ = (-2 : K) • φ.toEquiv (sl2F K))
    exact h
  have hEF' : E' * F' - F' * E' = H' := by
    have h := congrArg (fun Z : sl (Fin 2) K => Z.1)
      (by rw [← φ.toEquiv.map_lie, hEF] :
        ⁅φ.toEquiv (sl2E K), φ.toEquiv (sl2F K)⁆ = φ.toEquiv (sl2H K))
    exact h
  -- Step 3: Construct a nonzero `+1`-eigenvector `v₁` of `H'`.
  have hv1_ex : ∃ v₁ : Fin 2 → K, v₁ ≠ 0 ∧ H' *ᵥ v₁ = v₁ := by
    by_cases ha : H' 0 0 + 1 = 0
    · have ha1 : H' 0 0 = -1 := by linarith
      have hbc : H' 0 1 * H' 1 0 = 0 := by
        rw [ha1] at hsq_eq
        linarith
      refine ⟨![H' 0 1, 2], ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 1
        simp at h1
      · have hcb : H' 1 0 * H' 0 1 = 0 := by rw [mul_comm]; exact hbc
        ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha1]
          linarith
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hHtr, ha1, hcb]
    · refine ⟨![H' 0 0 + 1, H' 1 0], ?_, ?_⟩
      · intro h0
        exact ha (congrFun h0 0)
      · ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hHtr] <;>
          linarith
  rcases hv1_ex with ⟨v₁, hv1_ne, hHv1⟩
  -- Step 4: Set `v₂ = F' *ᵥ v₁` and verify all eigenvector / raising-lowering equations.
  let v₂ : Fin 2 → K := F' *ᵥ v₁
  have hEv1 : E' *ᵥ v₁ = 0 := by
    have h3 : H' *ᵥ (E' *ᵥ v₁) = (3 : K) • (E' *ᵥ v₁) := by
      have hsub : (H' * E' - E' * H') *ᵥ v₁ = ((2 : K) • E') *ᵥ v₁ :=
        congrArg (fun M => M *ᵥ v₁) hHE'
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHv1,
        Matrix.smul_mulVec] at hsub
      ext i
      have hi := congrFun hsub i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have h9 : E' *ᵥ v₁ = (9 : K) • (E' *ᵥ v₁) := by
      calc E' *ᵥ v₁ = (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ (E' *ᵥ v₁) := by simp
        _ = (H' * H') *ᵥ (E' *ᵥ v₁) := by rw [hHsq]
        _ = H' *ᵥ (H' *ᵥ (E' *ᵥ v₁)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = H' *ᵥ ((3 : K) • (E' *ᵥ v₁)) := by rw [h3]
        _ = (3 : K) • (H' *ᵥ (E' *ᵥ v₁)) := Matrix.mulVec_smul _ _ _
        _ = (3 : K) • ((3 : K) • (E' *ᵥ v₁)) := by rw [h3]
        _ = (9 : K) • (E' *ᵥ v₁) := by rw [smul_smul]; norm_num
    ext i
    have hi := congrFun h9 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hHv2 : H' *ᵥ v₂ = -v₂ := by
    have hsub : (H' * F' - F' * H') *ᵥ v₁ = ((-2 : K) • F') *ᵥ v₁ :=
      congrArg (fun M => M *ᵥ v₁) hHF'
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHv1,
      Matrix.smul_mulVec] at hsub
    ext i
    have hi := congrFun hsub i
    simp only [v₂, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  have hEv2 : E' *ᵥ v₂ = v₁ := by
    have hsub : (E' * F' - F' * E') *ᵥ v₁ = H' *ᵥ v₁ :=
      congrArg (fun M => M *ᵥ v₁) hEF'
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEv1,
      Matrix.mulVec_zero, sub_zero, hHv1] at hsub
    exact hsub
  have hFv2 : F' *ᵥ v₂ = 0 := by
    have h3 : H' *ᵥ (F' *ᵥ v₂) = (-3 : K) • (F' *ᵥ v₂) := by
      have hsub : (H' * F' - F' * H') *ᵥ v₂ = ((-2 : K) • F') *ᵥ v₂ :=
        congrArg (fun M => M *ᵥ v₂) hHF'
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHv2,
        Matrix.mulVec_neg, sub_neg_eq_add, Matrix.smul_mulVec] at hsub
      ext i
      have hi := congrFun hsub i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have h9 : F' *ᵥ v₂ = (9 : K) • (F' *ᵥ v₂) := by
      calc F' *ᵥ v₂ = (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ (F' *ᵥ v₂) := by simp
        _ = (H' * H') *ᵥ (F' *ᵥ v₂) := by rw [hHsq]
        _ = H' *ᵥ (H' *ᵥ (F' *ᵥ v₂)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = H' *ᵥ ((-3 : K) • (F' *ᵥ v₂)) := by rw [h3]
        _ = (-3 : K) • (H' *ᵥ (F' *ᵥ v₂)) := Matrix.mulVec_smul _ _ _
        _ = (-3 : K) • ((-3 : K) • (F' *ᵥ v₂)) := by rw [h3]
        _ = (9 : K) • (F' *ᵥ v₂) := by rw [smul_smul]; norm_num
    ext i
    have hi := congrFun h9 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  -- Step 5: Assemble `g = [v₁ | v₂]`, prove `g.det ≠ 0`, and check `φ = sl2Ad K g hg`.
  let g : Matrix (Fin 2) (Fin 2) K := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hv2_ne : v₂ ≠ 0 := by
    intro h0
    apply hv1_ne
    rw [← hEv2, h0, Matrix.mulVec_zero]
  have hg : g.det ≠ 0 := by
    intro hdet0
    have hcross : v₁ 0 * v₂ 1 = v₂ 0 * v₁ 1 := by
      simp only [g, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hdet0
      linarith
    have hkill : ∀ c : Fin 2, v₂ c • v₁ = v₁ c • v₂ := by
      intro c
      ext i
      fin_cases c <;> fin_cases i <;> simp [smul_eq_mul] <;> linarith
    have hv2_zero : ∀ c : Fin 2, v₂ c = 0 := by
      intro c
      have h1 : H' *ᵥ (v₂ c • v₁) = H' *ᵥ (v₁ c • v₂) := congrArg (H' *ᵥ ·) (hkill c)
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hHv1, hHv2, smul_neg] at h1
      have h2 : (2 : K) • (v₂ c • v₁) = 0 := by
        rw [two_smul]
        calc v₂ c • v₁ + v₂ c • v₁ = v₂ c • v₁ + v₁ c • v₂ := by rw [hkill c]
          _ = -(v₁ c • v₂) + v₁ c • v₂ := by rw [h1]
          _ = 0 := neg_add_cancel _
      have h3 : v₂ c • v₁ = 0 := by
        ext i
        have hi := congrFun h2 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith
      rcases smul_eq_zero.mp h3 with hvc | hv10
      · exact hvc
      · exact absurd hv10 hv1_ne
    apply hv2_ne
    ext i
    exact hv2_zero i
  have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have hmul_eq : ∀ (M N : Matrix (Fin 2) (Fin 2) K), M * g = g * N → M = g * N * g⁻¹ := by
    intro M N hMN
    calc M = M * (g * g⁻¹) := by rw [Matrix.mul_nonsing_inv g hunit, Matrix.mul_one]
      _ = (M * g) * g⁻¹ := by rw [Matrix.mul_assoc]
      _ = g * N * g⁻¹ := by rw [hMN]
  have hHg : H' * g = g * (sl2H K).1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [g, sl2H, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hHv1 0
    · simpa [g, sl2H, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hHv2 0
    · simpa [g, sl2H, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hHv1 1
    · simpa [g, sl2H, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hHv2 1
  have hEg : E' * g = g * (sl2E K).1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [g, sl2E, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hEv1 0
    · simpa [g, sl2E, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hEv2 0
    · simpa [g, sl2E, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hEv1 1
    · simpa [g, sl2E, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hEv2 1
  have hFg : F' * g = g * (sl2F K).1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [g, sl2F, v₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [g, sl2F, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hFv2 0
    · simp [g, sl2F, v₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [g, sl2F, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hFv2 1
  refine ⟨g, hg, ?_⟩
  apply lieAut_ext
  intro X
  rw [sl2_decomp K X]
  simp only [map_add, map_smul]
  have eqH : φ.toEquiv (sl2H K) = (sl2Ad K g hg).toEquiv (sl2H K) :=
    Subtype.ext (hmul_eq H' (sl2H K).1 hHg)
  have eqE : φ.toEquiv (sl2E K) = (sl2Ad K g hg).toEquiv (sl2E K) :=
    Subtype.ext (hmul_eq E' (sl2E K).1 hEg)
  have eqF : φ.toEquiv (sl2F K) = (sl2Ad K g hg).toEquiv (sl2F K) :=
    Subtype.ext (hmul_eq F' (sl2F K).1 hFg)
  rw [eqH, eqE, eqF]

private lemma sl2Ad_mul (g₁ g₂ : Matrix (Fin 2) (Fin 2) K) (h₁ : g₁.det ≠ 0) (h₂ : g₂.det ≠ 0) :
    sl2Ad K g₁ h₁ * sl2Ad K g₂ h₂ =
      sl2Ad K (g₁ * g₂) (by rw [Matrix.det_mul]; exact mul_ne_zero h₁ h₂) := by
  apply lieAut_ext
  intro X
  apply Subtype.ext
  change g₁ * (g₂ * X.1 * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂) * X.1 * (g₁ * g₂)⁻¹
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma sl2Ad_inv (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) :
    (sl2Ad K g hg)⁻¹ = sl2Ad K g⁻¹ (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hg) := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  apply lieAut_ext
  intro X
  apply Subtype.ext
  change g⁻¹ * X.1 * g = g⁻¹ * X.1 * (g⁻¹)⁻¹
  rw [Matrix.nonsing_inv_nonsing_inv g hu]

private lemma sl2InnerAut_normal : (sl2InnerAut K).Normal := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ φ
  rcases sl2_aut_eq_sl2Ad φ with ⟨g, hg, rfl⟩
  have ha0 : a.det ≠ 0 := by rw [ha]; exact one_ne_zero
  have hginv0 : g⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hg
  have hdet : (g * a * g⁻¹).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ha, mul_one,
      mul_inv_cancel₀ hg]
  refine ⟨g * a * g⁻¹, hdet, ?_⟩
  rw [sl2Ad_mul, sl2Ad_inv, sl2Ad_mul]

private lemma sl2Ad_mem_inner_iff (hsqrt : ∀ r : K, 0 < r → ∃ s : K, s * s = r)
    (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) :
    sl2Ad K g hg ∈ sl2InnerAut K ↔ 0 < g.det := by
  constructor
  · rintro ⟨h, hh, heq⟩
    have hh0 : h.det ≠ 0 := by rw [hh]; exact one_ne_zero
    have hhu : IsUnit h.det := isUnit_iff_ne_zero.mpr hh0
    have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
    let m : Matrix (Fin 2) (Fin 2) K := h⁻¹ * g
    have hcomm : ∀ X : sl (Fin 2) K, m * X.1 = X.1 * m := by
      intro X
      have hX := congrArg (fun f : LieAut K (sl (Fin 2) K) => (f.toEquiv X).1) heq
      change g * X.1 * g⁻¹ = h * X.1 * h⁻¹ at hX
      calc m * X.1 = h⁻¹ * (g * X.1 * g⁻¹) * g := by
            simp only [m, Matrix.mul_assoc]
            rw [Matrix.nonsing_inv_mul g hgu, Matrix.mul_one]
        _ = h⁻¹ * (h * X.1 * h⁻¹) * g := by rw [hX]
        _ = X.1 * m := by
            simp only [m, ← Matrix.mul_assoc]
            rw [Matrix.nonsing_inv_mul h hhu, Matrix.one_mul]
    have hH := hcomm (sl2H K)
    have hE := hcomm (sl2E K)
    have hm01 : m 0 1 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hH
      simp only [sl2H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hm10 : m 1 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hH
      simp only [sl2H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hm00 : m 0 0 = m 1 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hE
      simp only [sl2E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hmdet : m.det = m 0 0 * m 0 0 := by
      rw [Matrix.det_fin_two, hm01, hm10, ← hm00]
      ring
    have hgdet : g.det = m 0 0 * m 0 0 := by
      have hm_eq : g = h * m := by
        simp only [m, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv h hhu, Matrix.one_mul]
      rw [hm_eq, Matrix.det_mul, hh, one_mul, hmdet]
    have hm00_ne : m 0 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hgdet
      exact hg hgdet
    rw [hgdet]
    exact mul_self_pos.mpr hm00_ne
  · intro hpos
    rcases hsqrt g.det hpos with ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hs
      exact ne_of_gt hpos hs.symm
    let h : Matrix (Fin 2) (Fin 2) K := s⁻¹ • g
    have hh : h.det = 1 := by
      simp only [h, Matrix.det_smul, Fintype.card_fin]
      calc (s⁻¹) ^ 2 * g.det = (s * s)⁻¹ * (s * s) := by rw [← hs, sq, mul_inv]
        _ = 1 := inv_mul_cancel₀ (mul_ne_zero hs0 hs0)
    refine ⟨h, hh, ?_⟩
    have hhu : IsUnit h.det := by rw [hh]; exact isUnit_one
    have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
    have hhinv : h⁻¹ = s • g⁻¹ := by
      apply Matrix.inv_eq_right_inv
      change (s⁻¹ • g) * (s • g⁻¹) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
        Matrix.mul_nonsing_inv g hgu]
    apply lieAut_ext
    intro X
    apply Subtype.ext
    change g * X.1 * g⁻¹ = h * X.1 * h⁻¹
    rw [hhinv]
    change g * X.1 * g⁻¹ = (s⁻¹ • g) * X.1 * (s • g⁻¹)
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hs0, one_smul]

private lemma part4_sl2_out (hsqrt : ∀ r : K, 0 < r → ∃ s : K, s * s = r) :
    ∃ hnorm : (sl2InnerAut K).Normal,
      (∀ φ : LieAut K (sl (Fin 2) K),
        ∃ (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0), φ = sl2Ad K g hg) ∧
      (letI := hnorm
       Nonempty ((LieAut K (sl (Fin 2) K) ⧸ sl2InnerAut K) ≃* ℤˣ)) := by
  have hnorm : (sl2InnerAut K).Normal := sl2InnerAut_normal (K := K)
  refine ⟨hnorm, sl2_aut_eq_sl2Ad (K := K), ?_⟩
  let _ := hnorm
  classical
  let sgnHom : LieAut K (sl (Fin 2) K) →* ℤˣ :=
    { toFun := fun φ => if φ ∈ sl2InnerAut K then (1 : ℤˣ) else (-1 : ℤˣ)
      map_one' := by simp
      map_mul' := fun φ₁ φ₂ => by
        by_cases h1 : φ₁ ∈ sl2InnerAut K <;> by_cases h2 : φ₂ ∈ sl2InnerAut K
        · simp [h1, h2, Subgroup.mul_mem _ h1 h2]
        · have h12 : φ₁ * φ₂ ∉ sl2InnerAut K := by
            intro hm
            exact h2 (by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) hm)
          simp [h1, h2, h12]
        · have h12 : φ₁ * φ₂ ∉ sl2InnerAut K := by
            intro hm
            exact h1 (by simpa using Subgroup.mul_mem _ hm (Subgroup.inv_mem _ h2))
          simp [h1, h2, h12]
        · rcases sl2_aut_eq_sl2Ad φ₁ with ⟨g₁, hg₁, rfl⟩
          rcases sl2_aut_eq_sl2Ad φ₂ with ⟨g₂, hg₂, rfl⟩
          have hd1 : g₁.det < 0 := by
            have hn : ¬ 0 < g₁.det := mt (sl2Ad_mem_inner_iff hsqrt g₁ hg₁).mpr h1
            exact lt_of_le_of_ne (le_of_not_gt hn) hg₁
          have hd2 : g₂.det < 0 := by
            have hn : ¬ 0 < g₂.det := mt (sl2Ad_mem_inner_iff hsqrt g₂ hg₂).mpr h2
            exact lt_of_le_of_ne (le_of_not_gt hn) hg₂
          have h12 : sl2Ad K g₁ hg₁ * sl2Ad K g₂ hg₂ ∈ sl2InnerAut K := by
            rw [sl2Ad_mul]
            exact (sl2Ad_mem_inner_iff hsqrt (g₁ * g₂) _).mpr
              (by rw [Matrix.det_mul]; exact mul_pos_of_neg_of_neg hd1 hd2)
          simp [h1, h2, h12] }
  have hsurj : Function.Surjective sgnHom := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, by simp [sgnHom]⟩
    · let j : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
      have hj : j.det ≠ 0 := by
        have hdet : j.det = -1 := by simp [j, Matrix.det_fin_two]
        rw [hdet]
        exact neg_ne_zero.mpr one_ne_zero
      have hnot : sl2Ad K j hj ∉ sl2InnerAut K := by
        rw [sl2Ad_mem_inner_iff hsqrt j hj]
        have hdet : j.det = -1 := by simp [j, Matrix.det_fin_two]
        rw [hdet]
        linarith
      exact ⟨sl2Ad K j hj, by simp [sgnHom, hnot]⟩
  have hker : sgnHom.ker = sl2InnerAut K := by
    ext φ
    change (if φ ∈ sl2InnerAut K then (1 : ℤˣ) else (-1 : ℤˣ)) = 1 ↔ φ ∈ sl2InnerAut K
    by_cases h : φ ∈ sl2InnerAut K <;> simp [h]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective sgnHom hsurj)⟩

end Part4Sl2Out

end OMA.P_mo_383908

theorem OMA.solution : type_of% @OMA.S_mo_383908.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ θ φ hθ
    exact OMA.P_mo_383908.part1_general θ φ hθ
  · intro K _ _ _
    exact OMA.P_mo_383908.part2_sl2_witness
  · intro G _ G0 _ K_sub hdecomp
    exact OMA.P_mo_383908.part3_component_iso G0 K_sub hdecomp
  · intro K _ _ _ hsqrt
    exact OMA.P_mo_383908.part4_sl2_out hsqrt
