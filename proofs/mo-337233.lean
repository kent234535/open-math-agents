import OMAStatements.S_mo_337233
import Mathlib

namespace OMA.P_mo_337233

open OMA.S_mo_337233

local instance instMatLieRing (n : ℕ) :
    LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  LieRing.ofAssociativeRing

private abbrev Idx := Fin 2 ⊕ Fin 2
private abbrev Mat4 := Matrix Idx Idx ℂ
private abbrev Vec4 := Idx → ℂ

private noncomputable def matH : Mat4 :=
  Matrix.fromBlocks
    !![(1 : ℂ), 0; 0, -1]
    !![(0 : ℂ), (1 : ℂ) / 3; (1 : ℂ) / 3, 0]
    !![(0 : ℂ), 12; 12, 0]
    !![(-1 : ℂ), 0; 0, 1]

private noncomputable def matE : Mat4 :=
  Matrix.fromBlocks
    !![(0 : ℂ), 0; 1, 0]
    !![(1 : ℂ) / 2, 0; 0, -(1 : ℂ) / 6]
    !![(6 : ℂ), 0; 0, 18]
    !![(0 : ℂ), -1; 0, 0]

private noncomputable def matF : Mat4 :=
  Matrix.fromBlocks
    !![(0 : ℂ), 1; 0, 0]
    !![(1 : ℂ) / 6, 0; 0, (1 : ℂ) / 6]
    !![(6 : ℂ), 0; 0, -6]
    !![(0 : ℂ), 0; -1, 0]

private lemma bracket_HE : ⁅matH, matE⁆ = (2 : ℂ) • matE := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, matH, matE, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma bracket_HF : ⁅matH, matF⁆ = (-2 : ℂ) • matF := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, matH, matF, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma bracket_EF : ⁅matE, matF⁆ = matH := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, matE, matF, matH, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matH_mem_sp : matH ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matE_mem_sp : matE ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matE, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matF_mem_sp : matF ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matF, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma trace_centerGen_matH : Matrix.trace (centerGen 2 * matH) = 0 := by
  simp [Matrix.trace, Matrix.diag, centerGen, matH, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma trace_centerGen_matE : Matrix.trace (centerGen 2 * matE) = 0 := by
  simp [Matrix.trace, Matrix.diag, centerGen, matE, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma trace_centerGen_matF : Matrix.trace (centerGen 2 * matF) = 0 := by
  simp [Matrix.trace, Matrix.diag, centerGen, matF, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private noncomputable def sl2Subalgebra : LieSubalgebra ℂ Mat4 where
  carrier := {X | ∃ a b c : ℂ, X = a • matH + b • matE + c • matF}
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
    module
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := by
    rintro r _ ⟨a, b, c, rfl⟩
    refine ⟨r * a, r * b, r * c, ?_⟩
    module
  lie_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    refine ⟨b₁ * c₂ - c₁ * b₂, 2 * (a₁ * b₂ - b₁ * a₂), -2 * (a₁ * c₂ - c₁ * a₂), ?_⟩
    have hEH : ⁅matE, matH⁆ = (-2 : ℂ) • matE := by
      rw [← lie_skew, bracket_HE]; module
    have hFH : ⁅matF, matH⁆ = (2 : ℂ) • matF := by
      rw [← lie_skew, bracket_HF]; module
    have hFE : ⁅matF, matE⁆ = -matH := by
      rw [← lie_skew, bracket_EF]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, bracket_HE, bracket_HF, bracket_EF,
      hEH, hFH, hFE]
    module

private lemma sl2_le_sp : sl2Subalgebra ≤ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  rintro X ⟨a, b, c, rfl⟩
  exact add_mem (add_mem (SMulMemClass.smul_mem a matH_mem_sp) (SMulMemClass.smul_mem b matE_mem_sp))
    (SMulMemClass.smul_mem c matF_mem_sp)

private lemma sl2_orth_center :
    ∀ X ∈ sl2Subalgebra, Matrix.trace (centerGen 2 * X) = 0 := by
  rintro X ⟨a, b, c, rfl⟩
  simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, trace_centerGen_matH,
    trace_centerGen_matE, trace_centerGen_matF, smul_zero, add_zero]

private noncomputable def v0 : Vec4 := Sum.elim ![(1 : ℂ) / 2, 0] ![0, 3]
private noncomputable def v1 : Vec4 := Sum.elim ![(0 : ℂ), (1 : ℂ) / 2] ![3, 0]
private noncomputable def v2 : Vec4 := Sum.elim ![(1 : ℂ) / 2, 0] ![0, -3]
private noncomputable def v3 : Vec4 := Sum.elim ![(0 : ℂ), -(1 : ℂ) / 6] ![1, 0]

private lemma matH_v0 : matH.mulVec v0 = (3 : ℂ) • v0 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matH, v0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matH_v1 : matH.mulVec v1 = (1 : ℂ) • v1 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matH, v1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matH_v2 : matH.mulVec v2 = (-1 : ℂ) • v2 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matH, v2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matH_v3 : matH.mulVec v3 = (-3 : ℂ) • v3 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matH, v3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matE_v1 : matE.mulVec v1 = (3 : ℂ) • v0 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matE, v1, v0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matE_v2 : matE.mulVec v2 = (2 : ℂ) • v1 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matE, v2, v1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matE_v3 : matE.mulVec v3 = v2 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matE, v3, v2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matF_v0 : matF.mulVec v0 = v1 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matF, v0, v1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matF_v1 : matF.mulVec v1 = (2 : ℂ) • v2 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matF, v1, v2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma matF_v2 : matF.mulVec v2 = (3 : ℂ) • v3 := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [matF, v2, v3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private noncomputable def shiftH (lam : ℂ) (x : Vec4) : Vec4 :=
  matH.mulVec x - lam • x

private lemma shiftH_add (lam : ℂ) (x y : Vec4) :
    shiftH lam (x + y) = shiftH lam x + shiftH lam y := by
  simp only [shiftH, Matrix.mulVec_add, smul_add]
  abel

private lemma shiftH_smul (lam r : ℂ) (x : Vec4) :
    shiftH lam (r • x) = r • shiftH lam x := by
  simp only [shiftH, Matrix.mulVec_smul, smul_sub]; rw [smul_comm]

private lemma shiftH_v0 (lam : ℂ) : shiftH lam v0 = (3 - lam) • v0 := by
  simp only [shiftH, matH_v0, sub_smul]

private lemma shiftH_v1 (lam : ℂ) : shiftH lam v1 = (1 - lam) • v1 := by
  simp only [shiftH, matH_v1, sub_smul]

private lemma shiftH_v2 (lam : ℂ) : shiftH lam v2 = (-1 - lam) • v2 := by
  simp only [shiftH, matH_v2, sub_smul]

private lemma shiftH_v3 (lam : ℂ) : shiftH lam v3 = (-3 - lam) • v3 := by
  simp only [shiftH, matH_v3, sub_smul]

private lemma vec_decomp (x : Vec4) :
    x = (x (Sum.inl 0) + (1 / 6 : ℂ) * x (Sum.inr 1)) • v0 +
        (x (Sum.inl 1) + (1 / 6 : ℂ) * x (Sum.inr 0)) • v1 +
        (x (Sum.inl 0) - (1 / 6 : ℂ) * x (Sum.inr 1)) • v2 +
        (-3 * x (Sum.inl 1) + (1 / 2 : ℂ) * x (Sum.inr 0)) • v3 := by
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [v0, v1, v2, v3] <;> ring

private lemma sl2_irreducible : IsIrreducibleAction sl2Subalgebra := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hHmem : matH ∈ sl2Subalgebra := ⟨1, 0, 0, by simp⟩
    have hEmem : matE ∈ sl2Subalgebra := ⟨0, 1, 0, by simp⟩
    have hFmem : matF ∈ sl2Subalgebra := ⟨0, 0, 1, by simp⟩
    have hshift : ∀ lam : ℂ, ∀ u ∈ W, shiftH lam u ∈ W := by
      intro lam u hu
      exact W.sub_mem (hW matH hHmem u hu) (W.smul_mem lam hu)
    have hE_closed : ∀ u ∈ W, matE.mulVec u ∈ W := fun u hu => hW matE hEmem u hu
    have hF_closed : ∀ u ∈ W, matF.mulVec u ∈ W := fun u hu => hW matF hFmem u hu
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have h3ne : (3 : ℂ) ≠ 0 := by norm_num
    have hne : ∃ x ∈ W, x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hbot
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ W.zero_mem⟩
    rcases hne with ⟨x, hxW, hx0⟩
    set c0 : ℂ := x (Sum.inl 0) + (1 / 6 : ℂ) * x (Sum.inr 1)
    set c1 : ℂ := x (Sum.inl 1) + (1 / 6 : ℂ) * x (Sum.inr 0)
    set c2 : ℂ := x (Sum.inl 0) - (1 / 6 : ℂ) * x (Sum.inr 1)
    set c3 : ℂ := -3 * x (Sum.inl 1) + (1 / 2 : ℂ) * x (Sum.inr 0)
    have hx_eq : x = c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3 := vec_decomp x
    have hv0_mem : v0 ∈ W := by
      by_cases hc0 : c0 ≠ 0
      · have hproj : shiftH (-3) (shiftH (-1) (shiftH 1 x)) = ((48 : ℂ) * c0) • v0 := by
          rw [hx_eq]
          simp only [shiftH_add, shiftH_smul, shiftH_v0, shiftH_v1, shiftH_v2, shiftH_v3]
          module
        have hmem : ((48 : ℂ) * c0) • v0 ∈ W := by
          rw [← hproj]
          exact hshift (-3) _ (hshift (-1) _ (hshift 1 x hxW))
        have hne48 : (48 : ℂ) * c0 ≠ 0 := mul_ne_zero (by norm_num) hc0
        simpa only [smul_smul, inv_mul_cancel₀ hne48, one_smul] using W.smul_mem ((48 : ℂ) * c0)⁻¹ hmem
      · push_neg at hc0
        by_cases hc1 : c1 ≠ 0
        · have hproj : shiftH (-3) (shiftH (-1) (shiftH 3 x)) = ((-16 : ℂ) * c1) • v1 := by
            rw [hx_eq]
            simp only [shiftH_add, shiftH_smul, shiftH_v0, shiftH_v1, shiftH_v2, shiftH_v3]
            module
          have hmem : ((-16 : ℂ) * c1) • v1 ∈ W := by
            rw [← hproj]
            exact hshift (-3) _ (hshift (-1) _ (hshift 3 x hxW))
          have hne16 : (-16 : ℂ) * c1 ≠ 0 := mul_ne_zero (by norm_num) hc1
          have hv1 : v1 ∈ W := by
            simpa only [smul_smul, inv_mul_cancel₀ hne16, one_smul] using W.smul_mem ((-16 : ℂ) * c1)⁻¹ hmem
          have h3v0 : (3 : ℂ) • v0 ∈ W := matE_v1 ▸ hE_closed v1 hv1
          simpa [smul_smul, inv_mul_cancel₀ h3ne] using W.smul_mem ((3 : ℂ)⁻¹) h3v0
        · push_neg at hc1
          by_cases hc2 : c2 ≠ 0
          · have hproj : shiftH (-3) (shiftH 1 (shiftH 3 x)) = ((16 : ℂ) * c2) • v2 := by
              rw [hx_eq]
              simp only [shiftH_add, shiftH_smul, shiftH_v0, shiftH_v1, shiftH_v2, shiftH_v3]
              module
            have hmem : ((16 : ℂ) * c2) • v2 ∈ W := by
              rw [← hproj]
              exact hshift (-3) _ (hshift 1 _ (hshift 3 x hxW))
            have hne16 : (16 : ℂ) * c2 ≠ 0 := mul_ne_zero (by norm_num) hc2
            have hv2 : v2 ∈ W := by
              simpa only [smul_smul, inv_mul_cancel₀ hne16, one_smul] using W.smul_mem ((16 : ℂ) * c2)⁻¹ hmem
            have h2v1 : (2 : ℂ) • v1 ∈ W := matE_v2 ▸ hE_closed v2 hv2
            have hv1 : v1 ∈ W := by
              simpa [smul_smul, inv_mul_cancel₀ h2ne] using W.smul_mem ((2 : ℂ)⁻¹) h2v1
            have h3v0 : (3 : ℂ) • v0 ∈ W := matE_v1 ▸ hE_closed v1 hv1
            simpa [smul_smul, inv_mul_cancel₀ h3ne] using W.smul_mem ((3 : ℂ)⁻¹) h3v0
          · push_neg at hc2
            have hc3 : c3 ≠ 0 := by
              intro hc30
              apply hx0
              rw [hx_eq, hc0, hc1, hc2, hc30]
              simp
            have hproj : shiftH (-1) (shiftH 1 (shiftH 3 x)) = ((-48 : ℂ) * c3) • v3 := by
              rw [hx_eq]
              simp only [shiftH_add, shiftH_smul, shiftH_v0, shiftH_v1, shiftH_v2, shiftH_v3]
              module
            have hmem : ((-48 : ℂ) * c3) • v3 ∈ W := by
              rw [← hproj]
              exact hshift (-1) _ (hshift 1 _ (hshift 3 x hxW))
            have hne48 : (-48 : ℂ) * c3 ≠ 0 := mul_ne_zero (by norm_num) hc3
            have hv3 : v3 ∈ W := by
              simpa only [smul_smul, inv_mul_cancel₀ hne48, one_smul] using W.smul_mem ((-48 : ℂ) * c3)⁻¹ hmem
            have hv2 : v2 ∈ W := matE_v3 ▸ hE_closed v3 hv3
            have h2v1 : (2 : ℂ) • v1 ∈ W := matE_v2 ▸ hE_closed v2 hv2
            have hv1 : v1 ∈ W := by
              simpa [smul_smul, inv_mul_cancel₀ h2ne] using W.smul_mem ((2 : ℂ)⁻¹) h2v1
            have h3v0 : (3 : ℂ) • v0 ∈ W := matE_v1 ▸ hE_closed v1 hv1
            simpa [smul_smul, inv_mul_cancel₀ h3ne] using W.smul_mem ((3 : ℂ)⁻¹) h3v0
    have hv1_mem : v1 ∈ W := matF_v0 ▸ hF_closed v0 hv0_mem
    have hv2_mem : v2 ∈ W := by
      have h2v2 : (2 : ℂ) • v2 ∈ W := matF_v1 ▸ hF_closed v1 hv1_mem
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using W.smul_mem ((2 : ℂ)⁻¹) h2v2
    have hv3_mem : v3 ∈ W := by
      have h3v3 : (3 : ℂ) • v3 ∈ W := matF_v2 ▸ hF_closed v2 hv2_mem
      simpa [smul_smul, inv_mul_cancel₀ h3ne] using W.smul_mem ((3 : ℂ)⁻¹) h3v3
    rw [eq_top_iff]
    intro y _
    rw [vec_decomp y]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ hv0_mem) (W.smul_mem _ hv1_mem))
      (W.smul_mem _ hv2_mem)) (W.smul_mem _ hv3_mem)

end OMA.P_mo_337233

theorem OMA.solution : type_of% @OMA.S_mo_337233.main :=
  ⟨2, OMA.P_mo_337233.sl2Subalgebra, by omega, OMA.P_mo_337233.sl2_le_sp,
    OMA.P_mo_337233.sl2_orth_center, OMA.P_mo_337233.sl2_irreducible⟩
