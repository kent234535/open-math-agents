import OMAStatements.S_mo_151904
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_151904

namespace OMA.P_mo_151904

/-! ### Part 1: General 3-graded Lie algebras (cominuscule parabolics) -/

private lemma ad_cube_zero_of_mem_gPos {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (G : CominusculeThreeGrading K L) {e : L} (he : e ∈ G.gPos) (z : L) :
    ⁅e, ⁅e, ⁅e, z⁆⁆⁆ = 0 := by
  have hz_top : z ∈ G.gNeg ⊔ G.gZero ⊔ G.gPos := by
    rw [G.span_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hz_top with ⟨w, hw, zPos, hzPos, rfl⟩
  rcases Submodule.mem_sup.mp hw with ⟨zNeg, hzNeg, zZero, hzZero, rfl⟩
  have h1 : ⁅e, ⁅e, ⁅e, zPos⁆⁆⁆ = 0 := by
    rw [G.bracket_pos_pos e he zPos hzPos, lie_zero, lie_zero]
  have h2 : ⁅e, ⁅e, ⁅e, zZero⁆⁆⁆ = 0 := by
    have hze : ⁅zZero, e⁆ ∈ G.gPos := G.bracket_zero_pos zZero hzZero e he
    have hez : ⁅e, zZero⁆ ∈ G.gPos := by
      rw [← lie_skew]
      exact G.gPos.neg_mem hze
    rw [G.bracket_pos_pos e he _ hez, lie_zero]
  have h3 : ⁅e, ⁅e, ⁅e, zNeg⁆⁆⁆ = 0 := by
    have hen : ⁅e, zNeg⁆ ∈ G.gZero := G.bracket_pos_neg e he zNeg hzNeg
    have h2e : ⁅⁅e, zNeg⁆, e⁆ ∈ G.gPos := G.bracket_zero_pos _ hen e he
    have he2 : ⁅e, ⁅e, zNeg⁆⁆ ∈ G.gPos := by
      rw [← lie_skew]
      exact G.gPos.neg_mem h2e
    exact G.bracket_pos_pos e he _ he2
  simp only [lie_add, h1, h2, h3, add_zero]

private lemma part1_three_grading
    (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L]
    (G : CominusculeThreeGrading K L) :
    (∀ (α : L ≃ₗ⁅K⁆ L) (e : L), e ∈ G.gPos → ∀ z : L,
      ⁅α e, ⁅α e, ⁅α e, z⁆⁆⁆ = 0) ∧
    (∀ x ∈ G.gPos, ∀ z ∈ G.gPos, ∀ y ∈ G.gNeg,
      ⁅⁅x, y⁆, z⁆ = ⁅⁅z, y⁆, x⁆) := by
  constructor
  · intro α e he z
    have hsym : α (α.symm z) = z := α.apply_symm_apply z
    rw [← hsym, ← α.map_lie, ← α.map_lie, ← α.map_lie,
      ad_cube_zero_of_mem_gPos G he (α.symm z), map_zero]
  · intro x hx z hz y _
    have hjac := leibniz_lie x y z
    rw [G.bracket_pos_pos x hx z hz, lie_zero, add_zero] at hjac
    have hskew : ⁅y, z⁆ = -⁅z, y⁆ := by rw [← lie_skew y z]
    rw [← hjac, hskew, lie_neg, ← lie_skew]
    simp

/-! ### Part 2: Type A_{n-1} cominuscule nilradicals and exact orbit classification -/

private lemma typeA_nilradical_mul_zero {K : Type*} [CommRing K] {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : IsTypeACominusculeNilradical n k A) (hB : IsTypeACominusculeNilradical n k B) :
    A * B = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l.val < k
  · have hAl : A i l = 0 := hA i l (by omega)
    rw [hAl, zero_mul]
  · have hBl : B l j = 0 := hB l j (by omega)
    rw [hBl, mul_zero]

private def prefixSubmodule (K : Type*) [Field K] (n k : ℕ) : Submodule K (Fin n → K) where
  carrier := { v | ∀ i : Fin n, k ≤ i.val → v i = 0 }
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha i hi => by simp [ha i hi]

private lemma finrank_prefixSubmodule (K : Type*) [Field K] {n k : ℕ} (hk : k ≤ n) :
    Module.finrank K (prefixSubmodule K n k) = k := by
  let V : Submodule K (Fin n → K) := prefixSubmodule K n k
  let e : V ≃ₗ[K] (Fin k → K) :=
    { toFun := fun v j => v.1 (Fin.castLE hk j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun i => if h : i.val < k then w ⟨i.val, h⟩ else 0,
         fun i hi => dif_neg (by omega)⟩
      left_inv := fun v => by
        ext i
        by_cases h : i.val < k
        · simp [h]
        · simp [h, v.2 i (by omega)]
      right_inv := fun w => by
        ext j
        simp [j.isLt] }
  change Module.finrank K V = k
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma typeA_forward {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    {X : Matrix (Fin n) (Fin n) K}
    (hconj : ∃ g : Matrix.GeneralLinearGroup (Fin n) K,
      IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) :
    X * X = 0 ∧ Module.finrank K (LinearMap.range X.mulVecLin) ≤ min k (n - k) := by
  rcases hconj with ⟨g, hY⟩
  let G : Matrix (Fin n) (Fin n) K := g
  let Ginv : Matrix (Fin n) (Fin n) K := (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K)
  let Y : Matrix (Fin n) (Fin n) K := G * X * Ginv
  have hGGinv : G * Ginv = 1 := by
    change ((g * g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    simp
  have hGinvG : Ginv * G = 1 := by
    change ((g⁻¹ * g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    simp
  have hXeq : X = Ginv * Y * G := by
    dsimp only [Y]
    calc X = 1 * X * 1 := by simp
      _ = (Ginv * G) * X * (Ginv * G) := by rw [hGinvG]
      _ = Ginv * (G * X * Ginv) * G := by simp [Matrix.mul_assoc]
  have hY2 : Y * Y = 0 := typeA_nilradical_mul_zero hY hY
  have hX2 : X * X = 0 := by
    rw [hXeq]
    calc (Ginv * Y * G) * (Ginv * Y * G)
        = Ginv * Y * (G * Ginv) * Y * G := by simp [Matrix.mul_assoc]
      _ = Ginv * (Y * Y) * G := by rw [hGGinv]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hY2]; simp
  refine ⟨hX2, ?_⟩
  have hrank_le : Module.finrank K (LinearMap.range X.mulVecLin) ≤
      Module.finrank K (LinearMap.range Y.mulVecLin) := by
    rw [hXeq, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    have h1 : Module.finrank K (LinearMap.range ((Ginv.mulVecLin.comp Y.mulVecLin).comp G.mulVecLin)) ≤
        Module.finrank K (LinearMap.range (Ginv.mulVecLin.comp Y.mulVecLin)) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have h2 : Module.finrank K (LinearMap.range (Ginv.mulVecLin.comp Y.mulVecLin)) ≤
        Module.finrank K (LinearMap.range Y.mulVecLin) := by
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le _ _
    exact le_trans h1 h2
  let Vk : Submodule K (Fin n → K) := prefixSubmodule K n k
  have hVk_dim : Module.finrank K Vk = k := finrank_prefixSubmodule K hk
  have hrange_le_Vk : LinearMap.range Y.mulVecLin ≤ Vk := by
    rintro _ ⟨v, rfl⟩ i hi
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show Y i j = 0 from hY i j (by omega), zero_mul]
  have hVk_le_ker : Vk ≤ LinearMap.ker Y.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < k
    · rw [show Y i j = 0 from hY i j (by omega), zero_mul]
    · rw [hv j (by omega), mul_zero]
  have hrk_k : Module.finrank K (LinearMap.range Y.mulVecLin) ≤ k := by
    rw [← hVk_dim]
    exact Submodule.finrank_mono hrange_le_Vk
  have hker_ge : k ≤ Module.finrank K (LinearMap.ker Y.mulVecLin) := by
    rw [← hVk_dim]
    exact Submodule.finrank_mono hVk_le_ker
  have hrn : Module.finrank K (LinearMap.range Y.mulVecLin) +
      Module.finrank K (LinearMap.ker Y.mulVecLin) = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  have hrk_nk : Module.finrank K (LinearMap.range Y.mulVecLin) ≤ n - k := by omega
  exact le_trans hrank_le (le_min hrk_k hrk_nk)

private lemma exists_intermediate_submodule {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    {R N : Submodule K V} (hRN : R ≤ N) {k : ℕ}
    (hk1 : Module.finrank K R ≤ k) (hk2 : k ≤ Module.finrank K N) :
    ∃ W : Submodule K V, R ≤ W ∧ W ≤ N ∧ Module.finrank K W = k := by
  let R' : Submodule K N := R.comap N.subtype
  have hR'_dim : Module.finrank K R' = Module.finrank K R := by
    have hmap : R'.map N.subtype = R := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hRN]
    rw [← hmap]
    exact (Submodule.finrank_map_subtype_eq N R').symm
  rcases Submodule.exists_isCompl R' with ⟨C, hRC⟩
  have hsum : Module.finrank K R' + Module.finrank K C = Module.finrank K N := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq R' C
    rw [hRC.sup_eq_top, hRC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  let d : ℕ := k - Module.finrank K R
  have hd_le : d ≤ Module.finrank K C := by omega
  let bC : Module.Basis (Fin (Module.finrank K C)) K C := Module.finBasis K C
  let f : Fin d → N := fun j => (bC (Fin.castLE hd_le j) : N)
  have hf_li : LinearIndependent K f := by
    have h1 : LinearIndependent K (fun j : Fin d => bC (Fin.castLE hd_le j)) :=
      bC.linearIndependent.comp (Fin.castLE hd_le) (Fin.castLE_injective hd_le)
    exact h1.map' C.subtype C.ker_subtype
  let C₀ : Submodule K N := Submodule.span K (Set.range f)
  have hC₀_le : C₀ ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (bC (Fin.castLE hd_le j)).2
  have hC₀_dim : Module.finrank K C₀ = d := by
    rw [finrank_span_eq_card hf_li, Fintype.card_fin]
  have hdisj : Disjoint R' C₀ := hRC.disjoint.mono_right hC₀_le
  let W' : Submodule K N := R' ⊔ C₀
  have hW'_dim : Module.finrank K W' = k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq R' C₀
    rw [hdisj.eq_bot, finrank_bot, add_zero, hR'_dim, hC₀_dim] at h
    dsimp only [W', d] at *
    omega
  refine ⟨W'.map N.subtype, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hRN hx⟩, Submodule.mem_sup_left hx, rfl⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · rw [Submodule.finrank_map_subtype_eq]
    exact hW'_dim

private lemma typeA_backward {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    {X : Matrix (Fin n) (Fin n) K}
    (hX2 : X * X = 0)
    (hrk : Module.finrank K (LinearMap.range X.mulVecLin) ≤ min k (n - k)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) K,
      IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  let R : Submodule K (Fin n → K) := LinearMap.range X.mulVecLin
  let N : Submodule K (Fin n → K) := LinearMap.ker X.mulVecLin
  have hRN : R ≤ N := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change (X.mulVecLin.comp X.mulVecLin) v = 0
    rw [← Matrix.mulVecLin_mul, hX2]
    simp
  have hrn : Module.finrank K R + Module.finrank K N = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hk1 : Module.finrank K R ≤ k := le_trans hrk (min_le_left _ _)
  have hk2 : k ≤ Module.finrank K N := by
    have h1 : Module.finrank K R ≤ n - k := le_trans hrk (min_le_right _ _)
    omega
  rcases exists_intermediate_submodule hRN hk1 hk2 with ⟨W, hRW, hWN, hW_dim⟩
  rcases Submodule.exists_isCompl W with ⟨C, hWC⟩
  have hC_dim : Module.finrank K C = n - k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W C
    rw [hWC.sup_eq_top, hWC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hW_dim] at h
    omega
  let bW : Module.Basis (Fin k) K W := Module.finBasisOfFinrankEq K W hW_dim
  let bC : Module.Basis (Fin (n - k)) K C := Module.finBasisOfFinrankEq K C hC_dim
  let eSum : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let b : Module.Basis (Fin n) K (Fin n → K) :=
    ((bW.prod bC).map (Submodule.prodEquivOfIsCompl W C hWC)).reindex eSum
  let e₀ : Module.Basis (Fin n) K (Fin n → K) := Pi.basisFun K (Fin n)
  let Q : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix e₀ e₀ b.equivFun.toLinearMap
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix e₀ e₀ b.equivFun.symm.toLinearMap
  have hQP : Q * P = 1 := by
    dsimp only [Q, P]
    rw [← LinearMap.toMatrix_comp e₀ e₀ e₀]
    have hcomp : b.equivFun.toLinearMap.comp b.equivFun.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hPQ : P * Q = 1 := by
    dsimp only [Q, P]
    rw [← LinearMap.toMatrix_comp e₀ e₀ e₀]
    have hcomp : b.equivFun.symm.toLinearMap.comp b.equivFun.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix_id]
  let g : Matrix.GeneralLinearGroup (Fin n) K :=
    { val := Q
      inv := P
      val_inv := hQP
      inv_val := hPQ }
  refine ⟨g, ?_⟩
  have hX : X = LinearMap.toMatrix e₀ e₀ X.mulVecLin := by
    ext i j
    simp [e₀, Matrix.mulVec_single]
  have hconj_eq : (g : Matrix (Fin n) (Fin n) K) * X *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      LinearMap.toMatrix e₀ e₀
        (b.equivFun.toLinearMap.comp (X.mulVecLin.comp b.equivFun.symm.toLinearMap)) := by
    change Q * X * P = _
    conv_lhs => rw [hX]
    dsimp only [Q, P]
    rw [Matrix.mul_assoc, ← LinearMap.toMatrix_comp e₀ e₀ e₀, ← LinearMap.toMatrix_comp e₀ e₀ e₀]
  rw [hconj_eq]
  intro i j hij
  have hentry :
      LinearMap.toMatrix e₀ e₀
        (b.equivFun.toLinearMap.comp (X.mulVecLin.comp b.equivFun.symm.toLinearMap)) i j =
      b.repr (X.mulVecLin (b j)) i := by
    rw [LinearMap.toMatrix_apply]
    simp [e₀]
  rw [hentry]
  by_cases hj : j.val < k
  · have hbj : b j ∈ W := by
      have hj_eq : eSum.symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply eSum.injective
        simp [eSum]
      simp [b, hj_eq]
    have hzero : X.mulVecLin (b j) = 0 := LinearMap.mem_ker.mp (hWN hbj)
    rw [hzero, map_zero, Finsupp.zero_apply]
  · have hi : k ≤ i.val := by omega
    have hmem : X.mulVecLin (b j) ∈ W := hRW ⟨b j, rfl⟩
    have hi_eq : eSum.symm i = Sum.inr ⟨i.val - k, by omega⟩ := by
      apply eSum.injective
      simp [eSum, Fin.ext_iff]
      omega
    have hrepr : (Submodule.prodEquivOfIsCompl W C hWC).symm (X.mulVecLin (b j)) =
        (⟨X.mulVecLin (b j), hmem⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl W C hWC).injective
      rw [LinearEquiv.apply_symm_apply]
      simp
    change ((bW.prod bC).repr
      ((Submodule.prodEquivOfIsCompl W C hWC).symm (X.mulVecLin (b j)))) (eSum.symm i) = 0
    rw [hrepr, hi_eq]
    simp

private lemma part2_typeA_classification
    (K : Type) [Field K] (n k : ℕ) (hk : k ≤ n) :
    (∀ A B : Matrix (Fin n) (Fin n) K,
      IsTypeACominusculeNilradical n k A → IsTypeACominusculeNilradical n k B →
      A * B = 0) ∧
    (∀ X : Matrix (Fin n) (Fin n) K,
      (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
        IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) ↔
      X * X = 0 ∧ Module.finrank K (LinearMap.range X.mulVecLin) ≤ min k (n - k)) ∧
    (∀ X : Matrix (Fin n) (Fin n) K,
      (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
        IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) ↔
      (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
        IsTypeACominusculeNilradical n (n - k) ((g : Matrix (Fin n) (Fin n) K) * X *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)))) := by
  refine ⟨fun A B hA hB => typeA_nilradical_mul_zero hA hB, ?_, ?_⟩
  · intro X
    exact ⟨typeA_forward hk, fun ⟨hX2, hrk⟩ => typeA_backward hk hX2 hrk⟩
  · intro X
    have hnk : n - k ≤ n := Nat.sub_le n k
    have hmin : min k (n - k) = min (n - k) (n - (n - k)) := by omega
    constructor
    · intro h
      rcases typeA_forward hk h with ⟨hX2, hrk⟩
      exact typeA_backward hnk hX2 (hmin ▸ hrk)
    · intro h
      rcases typeA_forward hnk h with ⟨hX2, hrk⟩
      exact typeA_backward hk hX2 (hmin.symm ▸ hrk)

/-! ### Part 3: Jordan block J_3 sparsity witness for n ≥ 3 -/

private lemma jordan3_sq (K : Type*) [Field K] {n : ℕ} (hn : 3 ≤ n) :
    ∀ i j : Fin n, (jordan3Matrix K n * jordan3Matrix K n) i j =
      if i.val = 0 ∧ j.val = 2 then 1 else 0 := by
  intro i j
  simp only [Matrix.mul_apply, jordan3Matrix]
  by_cases hij : i.val = 0 ∧ j.val = 2
  · rcases hij with ⟨hi0, hj2⟩
    have h1lt : 1 < n := by omega
    rw [if_pos ⟨hi0, hj2⟩, Finset.sum_eq_single ⟨1, h1lt⟩]
    · simp [hi0, hj2]
    · intro l _ hl
      have hl1 : l.val ≠ 1 := fun h => hl (Fin.ext h)
      simp [hi0, hj2, hl1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : (i.val = 0 ∧ l.val = 1) ∨ (i.val = 1 ∧ l.val = 2)
    · rcases h1 with ⟨hi0, hl1⟩ | ⟨hi1, hl2⟩
      · have h2 : ¬ ((l.val = 0 ∧ j.val = 1) ∨ (l.val = 1 ∧ j.val = 2)) := by omega
        simp [h2]
      · have h2 : ¬ ((l.val = 0 ∧ j.val = 1) ∨ (l.val = 1 ∧ j.val = 2)) := by omega
        simp [h2]
    · simp [h1]

private lemma part3_jordan3_sparsity
    (K : Type) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    (jordan3Matrix K n) ^ 3 = 0 ∧
    Matrix.trace (jordan3Matrix K n) = 0 ∧
    (jordan3Matrix K n) * (jordan3Matrix K n) ≠ 0 ∧
    ∀ k : ℕ, k ≤ n →
      ¬ ∃ g : Matrix.GeneralLinearGroup (Fin n) K,
        IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * jordan3Matrix K n *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  have hJ2ne : jordan3Matrix K n * jordan3Matrix K n ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ⟨0, by omega⟩ ⟨2, by omega⟩) h0
    rw [jordan3_sq K hn] at hval
    simp at hval
  have hJ3 : (jordan3Matrix K n) ^ 3 = 0 := by
    rw [pow_succ, pow_two]
    ext i j
    simp only [Matrix.mul_apply, jordan3_sq K hn, jordan3Matrix, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : i.val = 0 ∧ l.val = 2
    · simp [h]
    · simp [h]
  have htr : Matrix.trace (jordan3Matrix K n) = 0 := by
    simp only [Matrix.trace, Matrix.diag, jordan3Matrix]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : ¬ ((i.val = 0 ∧ i.val = 1) ∨ (i.val = 1 ∧ i.val = 2)) := by omega
    simp [h]
  refine ⟨hJ3, htr, hJ2ne, fun k hk hconj => hJ2ne (typeA_forward hk hconj).1⟩

/-! ### Part 4: Classical Types C_n and D_n cominuscule nilradicals -/

private lemma ad_cube_zero_of_sq_zero {R : Type*} [Ring R] {X : R} (hX2 : X * X = 0) (Z : R) :
    X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
      (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0 := by
  have h1 : X * (X * Z - Z * X) = -(X * Z * X) := by
    rw [mul_sub, ← mul_assoc, hX2, zero_mul, zero_sub, mul_assoc]
  have h2 : (X * Z - Z * X) * X = X * Z * X := by
    rw [sub_mul, mul_assoc Z X X, hX2, mul_zero, sub_zero]
  rw [h1, h2]
  have h3 : X * (-(X * Z * X) - X * Z * X) = 0 := by
    rw [mul_sub, mul_neg, ← mul_assoc, ← mul_assoc, hX2, zero_mul, zero_mul, neg_zero, sub_self]
  have h4 : (-(X * Z * X) - X * Z * X) * X = 0 := by
    rw [sub_mul, neg_mul, mul_assoc (X * Z) X X, hX2, mul_zero, neg_zero, sub_self]
  rw [h3, h4, sub_zero]

private lemma part4_types_CD
    (K : Type) [CommRing K] (n : ℕ) (S₁ S₂ A₁ A₂ : Matrix (Fin n) (Fin n) K)
    (hS₁ : S₁.transpose = S₁) (_hS₂ : S₂.transpose = S₂)
    (hA₁ : A₁.transpose = -A₁) (_hA₂ : A₂.transpose = -A₂) :
    ((blockUpperMatrix S₁).transpose * symplecticFormMatrix K n +
      symplecticFormMatrix K n * blockUpperMatrix S₁ = 0 ∧
     blockUpperMatrix S₁ * blockUpperMatrix S₂ = 0 ∧
     ∀ Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K,
       let X := blockUpperMatrix S₁
       X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
         (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0) ∧
    ((blockUpperMatrix A₁).transpose * splitOrthogonalFormMatrix K n +
      splitOrthogonalFormMatrix K n * blockUpperMatrix A₁ = 0 ∧
     blockUpperMatrix A₁ * blockUpperMatrix A₂ = 0 ∧
     ∀ Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K,
       let X := blockUpperMatrix A₁
       X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
         (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0) := by
  have hmul : ∀ B₁ B₂ : Matrix (Fin n) (Fin n) K,
      blockUpperMatrix B₁ * blockUpperMatrix B₂ = 0 := fun B₁ B₂ => by
    simp [blockUpperMatrix, Matrix.fromBlocks_multiply]
  refine ⟨⟨?_, hmul S₁ S₂, fun Z => ad_cube_zero_of_sq_zero (hmul S₁ S₁) Z⟩,
          ⟨?_, hmul A₁ A₂, fun Z => ad_cube_zero_of_sq_zero (hmul A₁ A₁) Z⟩⟩
  · simp [blockUpperMatrix, symplecticFormMatrix, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, hS₁]
  · simp [blockUpperMatrix, splitOrthogonalFormMatrix, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, hA₁]

end OMA.P_mo_151904

theorem OMA.solution : type_of% @OMA.S_mo_151904.main :=
  ⟨fun K L _ _ _ G => OMA.P_mo_151904.part1_three_grading K L G,
   fun K _ n k hk => OMA.P_mo_151904.part2_typeA_classification K n k hk,
   fun K _ n hn => OMA.P_mo_151904.part3_jordan3_sparsity K n hn,
   fun K _ n S₁ S₂ A₁ A₂ hS₁ hS₂ hA₁ hA₂ =>
     OMA.P_mo_151904.part4_types_CD K n S₁ S₂ A₁ A₂ hS₁ hS₂ hA₁ hA₂⟩
