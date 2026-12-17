import OMAStatements.S_mo_427812
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_mo_427812

/-! ### Section 1: Weighted monomial finsets and the universal power series product identity -/

private noncomputable def monomFinset {r : ℕ} (w : Fin r → ℕ) (n : ℕ) : Finset (Fin r →₀ ℕ) :=
  ((Finset.univ : Finset (Fin r → Fin (n + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).1))).filter
    (fun α => Finsupp.weight w α = n)

private lemma mem_monomFinset {r : ℕ} {w : Fin r → ℕ} (hw : ∀ i, 0 < w i)
    {n : ℕ} {α : Fin r →₀ ℕ} :
    α ∈ monomFinset w n ↔ Finsupp.weight w α = n := by
  simp only [monomFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
             and_iff_right_iff_imp]
  intro hwt
  have hle : ∀ i : Fin r, α i < n + 1 := by
    intro i
    have h1 : α i ≤ α i * w i := Nat.le_mul_of_pos_right (α i) (hw i)
    have h2 : α i * w i ≤ ∑ j : Fin r, α j * w j :=
      Finset.single_le_sum (f := fun j => α j * w j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 : ∑ j : Fin r, α j * w j = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hwt
    omega
  refine ⟨fun i => ⟨α i, hle i⟩, ?_⟩
  ext i
  simp

private noncomputable def weightedEigSum {K : Type*} [CommRing K] {r : ℕ}
    (w : Fin r → ℕ) (lam : Fin r → K) (n : ℕ) : K :=
  ∑ α ∈ monomFinset w n, ∏ i : Fin r, (lam i) ^ (α i)

private lemma weightedEigSum_succ_rec {K : Type*} [CommRing K] {r : ℕ}
    (w : Fin (r + 1) → ℕ) (hw : ∀ i, 0 < w i) (lam : Fin (r + 1) → K) (n : ℕ) :
    weightedEigSum w lam n =
      weightedEigSum (w ∘ Fin.succ) (lam ∘ Fin.succ) n +
      if w 0 ≤ n then lam 0 * weightedEigSum w lam (n - w 0) else 0 := by
  classical
  have hw' : ∀ i : Fin r, 0 < (w ∘ Fin.succ) i := fun i => hw i.succ
  let S := monomFinset w n
  have hsplit : weightedEigSum w lam n =
      (∑ α ∈ S.filter (fun α => α 0 = 0), ∏ i : Fin (r + 1), (lam i) ^ (α i)) +
      (∑ α ∈ S.filter (fun α => ¬ α 0 = 0), ∏ i : Fin (r + 1), (lam i) ^ (α i)) := by
    simpa [weightedEigSum, S] using (Finset.sum_filter_add_sum_filter_not S (fun α => α 0 = 0)
      (fun α => ∏ i : Fin (r + 1), (lam i) ^ (α i))).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij'
      (fun α => Finsupp.equivFunOnFinite.symm (fun i : Fin r => α i.succ))
      (fun β => Finsupp.equivFunOnFinite.symm (Fin.cons 0 (fun i : Fin r => β i)))
      ?_ ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, S, mem_monomFinset hw] at hα
      rw [mem_monomFinset hw']
      have hwt : ∑ j : Fin (r + 1), α j * w j = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hα.1
      rw [Fin.sum_univ_succ, hα.2, zero_mul, zero_add] at hwt
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, Function.comp] using hwt
    · intro β hβ
      rw [mem_monomFinset hw'] at hβ
      simp only [Finset.mem_filter, S, mem_monomFinset hw]
      constructor
      · have hwt : ∑ j : Fin r, β j * w j.succ = n := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, Function.comp] using hβ
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, Fin.sum_univ_succ] using hwt
      · simp
    · intro α hα
      simp only [Finset.mem_filter] at hα
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hα.2]
      · intro i; simp
    · intro β _
      ext i
      simp
    · intro α hα
      simp only [Finset.mem_filter] at hα
      rw [Fin.prod_univ_succ, hα.2, pow_zero, one_mul]
      simp [Function.comp]
  · by_cases hle : w 0 ≤ n
    · rw [if_pos hle, weightedEigSum, Finset.mul_sum]
      let e0 : Fin (r + 1) →₀ ℕ := Finsupp.single 0 1
      have he0_0 : e0 0 = 1 := by simp [e0]
      have he0_s : ∀ i : Fin r, e0 i.succ = 0 := fun i => by simp [e0, Fin.succ_ne_zero]
      refine Finset.sum_nbij'
        (fun α => α - e0)
        (fun β => β + e0)
        ?_ ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, S, mem_monomFinset hw] at hα
        rw [mem_monomFinset hw]
        have hpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
        have hwt : ∑ j : Fin (r + 1), α j * w j = n := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hα.1
        have hwt' : ∑ j : Fin (r + 1), (α - e0) j * w j = n - w 0 := by
          rw [Fin.sum_univ_succ] at hwt ⊢
          simp only [Finsupp.tsub_apply, he0_0, he0_s, Nat.sub_zero]
          rw [Nat.sub_mul, one_mul]
          have : w 0 ≤ α 0 * w 0 := Nat.le_mul_of_pos_left (w 0) hpos
          omega
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hwt'
      · intro β hβ
        rw [mem_monomFinset hw] at hβ
        simp only [Finset.mem_filter, S, mem_monomFinset hw]
        constructor
        · have hwt : ∑ j : Fin (r + 1), β j * w j = n - w 0 := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hβ
          have hwt' : ∑ j : Fin (r + 1), (β + e0) j * w j = n := by
            rw [Fin.sum_univ_succ] at hwt ⊢
            simp only [Finsupp.add_apply, he0_0, he0_s, add_zero]
            rw [Nat.add_mul, one_mul]
            omega
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hwt'
        · simp [he0_0]
      · intro α hα
        simp only [Finset.mem_filter] at hα
        have hpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
        ext j
        refine Fin.cases ?_ ?_ j
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, he0_0]; omega
        · intro i; simp [he0_s]
      · intro β _
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i; simp
      · intro α hα
        simp only [Finset.mem_filter] at hα
        have hpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
        simp only [Finsupp.tsub_apply, he0_0, he0_s, Nat.sub_zero]
        congr 1
        rw [← pow_succ', Nat.sub_add_cancel hpos]
    · rw [if_neg hle]
      apply Finset.sum_eq_zero
      intro α hα
      simp only [Finset.mem_filter, S, mem_monomFinset hw] at hα
      have hpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
      have hwt : ∑ j : Fin (r + 1), α j * w j = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hα.1
      have hge : w 0 ≤ n := by
        rw [Fin.sum_univ_succ] at hwt
        have : w 0 ≤ α 0 * w 0 := Nat.le_mul_of_pos_left (w 0) hpos
        omega
      exact absurd hge hle

private lemma coeff_one_sub_C_mul_X_pow_mul {K : Type*} [CommRing K]
    (c : K) (d : ℕ) (S : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.C c * PowerSeries.X ^ d) * S) =
      PowerSeries.coeff n S - if d ≤ n then c * PowerSeries.coeff (n - d) S else 0 := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  congr 1
  by_cases h : d ≤ n
  · rw [if_pos h, PowerSeries.coeff_X_pow_mul']
    simp [h]
  · rw [if_neg h, PowerSeries.coeff_X_pow_mul']
    simp [h]

private lemma weightedEigSum_mul_prod_eq_one {K : Type*} [CommRing K] :
    ∀ (r : ℕ) (w : Fin r → ℕ), (∀ i, 0 < w i) → ∀ (lam : Fin r → K),
      (∏ i : Fin r, (1 - PowerSeries.C (lam i) * (PowerSeries.X : PowerSeries K) ^ w i)) *
        PowerSeries.mk (weightedEigSum w lam) = 1 := by
  intro r
  induction r with
  | zero =>
      intro w hw lam
      ext n
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, PowerSeries.coeff_mk,
                 PowerSeries.coeff_one]
      cases n with
      | zero =>
          simp only [↓reduceIte, weightedEigSum]
          have h0 : monomFinset w 0 = {0} := by
            ext α
            rw [mem_monomFinset hw, Finset.mem_singleton]
            constructor
            · intro _; ext i; exact i.elim0
            · rintro rfl; simp
          rw [h0]
          simp
      | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, weightedEigSum]
          have hempty : monomFinset w (n + 1) = ∅ := by
            ext α
            rw [mem_monomFinset hw]
            have h0 : Finsupp.weight w α = 0 := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype]
            simp [h0]
          rw [hempty, Finset.sum_empty]
  | succ r ih =>
      intro w hw lam
      have hw' : ∀ i : Fin r, 0 < (w ∘ Fin.succ) i := fun i => hw i.succ
      have hstep :
          (1 - PowerSeries.C (lam 0) * (PowerSeries.X : PowerSeries K) ^ w 0) *
            PowerSeries.mk (weightedEigSum w lam) =
          PowerSeries.mk (weightedEigSum (w ∘ Fin.succ) (lam ∘ Fin.succ)) := by
        ext n
        rw [coeff_one_sub_C_mul_X_pow_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hrec := weightedEigSum_succ_rec w hw lam n
        by_cases hle : w 0 ≤ n
        · rw [if_pos hle] at hrec ⊢
          rw [PowerSeries.coeff_mk, hrec, add_sub_cancel_right]
        · rw [if_neg hle] at hrec ⊢
          rw [PowerSeries.coeff_mk, hrec, add_zero, sub_zero]
      rw [Fin.prod_univ_succ, mul_comm (1 - _), mul_assoc, hstep]
      exact ih (w ∘ Fin.succ) hw' (lam ∘ Fin.succ)

/-! ### Section 2: Monomial basis of `weightedHomogeneousSubmodule` and Part 1 -/

private noncomputable def weightedHomogBasis (K : Type*) [Field K] {r : ℕ}
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    Module.Basis (monomFinset w n) K (MvPolynomial.weightedHomogeneousSubmodule K w n) := by
  have hmem : ∀ α : monomFinset w n,
      (MvPolynomial.monomial α.1 (1 : K)) ∈ MvPolynomial.weightedHomogeneousSubmodule K w n := by
    intro α
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_monomial w α.1 (1 : K) ((mem_monomFinset hw).mp α.2)
  refine Module.Basis.mk (v := fun α : monomFinset w n => ⟨MvPolynomial.monomial α.1 1, hmem α⟩) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc α hα
    have hval : (∑ β ∈ s, c β • (MvPolynomial.monomial β.1 (1 : K))) = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    have hcoeff := congrArg (MvPolynomial.coeff α.1) hval
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite,
               mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single α] at hcoeff
    · simpa using hcoeff
    · intro β _ hβα
      have hne : β.1 ≠ α.1 := fun h => hβα (Subtype.ext h)
      simp [hne]
    · intro hnot; exact absurd hα hnot
  · intro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
    have hdecomp : p = ∑ α ∈ p.support, MvPolynomial.coeff α p • MvPolynomial.monomial α (1 : K) := by
      conv_lhs => rw [p.as_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hsub : p.support ⊆ monomFinset w n := by
      intro α hα
      rw [mem_monomFinset hw]
      exact hp (MvPolynomial.mem_support_iff.mp hα)
    have hsum : (⟨p, hp⟩ : MvPolynomial.weightedHomogeneousSubmodule K w n) =
        ∑ α ∈ (monomFinset w n).attach,
          MvPolynomial.coeff α.1 p • ⟨MvPolynomial.monomial α.1 1, hmem α⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      conv_lhs => rw [hdecomp]
      have hattach : ∑ α ∈ (monomFinset w n).attach,
          MvPolynomial.coeff α.1 p • MvPolynomial.monomial α.1 (1 : K) =
          ∑ α ∈ monomFinset w n, MvPolynomial.coeff α p • MvPolynomial.monomial α (1 : K) :=
        Finset.sum_attach (monomFinset w n)
          (fun α => MvPolynomial.coeff α p • MvPolynomial.monomial α (1 : K))
      rw [hattach]
      exact Finset.sum_subset hsub (fun α _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul])
    rw [hsum]
    exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

private lemma finrank_weightedHomog (K : Type*) [Field K] {r : ℕ}
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    Module.finrank K (MvPolynomial.weightedHomogeneousSubmodule K w n) = (monomFinset w n).card := by
  rw [Module.finrank_eq_card_basis (weightedHomogBasis K w hw n), Fintype.card_coe]

private lemma prod_one_sub_X_pow_ne_zero {r : ℕ} (f : Fin r → ℕ) (hf : ∀ i, 0 < f i) :
    (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ f i) : Polynomial ℚ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
  have h1 : (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ f i)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    apply Finset.prod_eq_one
    intro i _
    simp [Polynomial.eval_sub, Polynomial.eval_pow, zero_pow (hf i).ne']
  rw [h1, Polynomial.coeff_zero] at hc
  norm_num at hc

private lemma part1_weighted_poly (r : ℕ) (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) :
    ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
        poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) = 1 ∧
    IsRationalSeries (poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w)) := by
  have hpoinc : poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) =
      PowerSeries.mk (weightedEigSum w (fun _ => (1 : ℚ))) := by
    ext n
    simp [poincareSeries, weightedEigSum, finrank_weightedHomog ℚ w hw n]
  have hQ : ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ i : Fin r, (1 - PowerSeries.C (1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ w i) := by
    change Polynomial.coeToPowerSeries.ringHom (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i)) = _
    simp [map_prod, map_sub, map_pow]
  have hmul :
      ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
          poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) = 1 := by
    rw [hQ, hpoinc]
    exact weightedEigSum_mul_prod_eq_one r w hw (fun _ => 1)
  refine ⟨hmul, ?_⟩
  exact ⟨1, ∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i),
    prod_one_sub_X_pow_ne_zero w hw, by simpa using hmul⟩

/-! ### Section 3: Trace of an idempotent and Reynolds averaging -/

private lemma trace_idempotent_eq_finrank {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (e : V →ₗ[ℚ] V) (he : e.comp e = e) :
    LinearMap.trace ℚ V e = (Module.finrank ℚ (LinearMap.range e) : ℚ) := by
  have he_app : ∀ x : V, e (e x) = e x := fun x => LinearMap.congr_fun he x
  have hcompl : IsCompl (LinearMap.range e) (LinearMap.ker e) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxR hxK
      rcases hxR with ⟨y, rfl⟩
      rw [LinearMap.mem_ker] at hxK
      rw [← he_app y, hxK]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hmem1 : e x ∈ LinearMap.range e := ⟨x, rfl⟩
      have hmem2 : x - e x ∈ LinearMap.ker e := by
        rw [LinearMap.mem_ker, map_sub, he_app x, sub_self]
      have hsum : x = e x + (x - e x) := by abel
      rw [hsum]
      exact Submodule.add_mem_sup hmem1 hmem2
  let eqv : (LinearMap.range e × LinearMap.ker e) ≃ₗ[ℚ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range e) (LinearMap.ker e) hcompl
  have hconj : eqv.symm.conj e =
      LinearMap.prodMap LinearMap.id (0 : LinearMap.ker e →ₗ[ℚ] LinearMap.ker e) := by
    apply LinearMap.ext
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply eqv.injective
    simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
               LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply,
               LinearMap.id_apply, LinearMap.zero_apply]
    change e (x + y) = x + 0
    rcases hx with ⟨z, rfl⟩
    rw [map_add, he_app z, LinearMap.mem_ker.mp hy, add_zero]
  have htr := LinearMap.trace_conj' e eqv.symm
  rw [hconj] at htr
  rw [← htr]
  let b1 := Module.finBasis ℚ (LinearMap.range e)
  let b2 := Module.finBasis ℚ (LinearMap.ker e)
  let b := b1.prod b2
  rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type, b,
             Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
             Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
             LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.zero_apply,
             Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply,
             Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
             mul_one, mul_zero, add_zero]

/-! ### Section 4: `G`-action on `weightedHomogeneousSubmodule` and complexification -/

private noncomputable def linearPolyActionK (K : Type*) [CommRing K] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) :
    MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin r) K :=
  MvPolynomial.aeval fun i => ∑ j : Fin r, M i j • MvPolynomial.X j

private lemma linearPolyActionK_homog {K : Type*} [CommRing K] {r : ℕ}
    (w : Fin r → ℕ) (M : Matrix (Fin r) (Fin r) K)
    (hpres : ∀ i j : Fin r, w j ≠ w i → M i j = 0)
    {n : ℕ} {p : MvPolynomial (Fin r) K}
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule K w n) :
    linearPolyActionK K M p ∈ MvPolynomial.weightedHomogeneousSubmodule K w n := by
  have hX : ∀ i : Fin r, (∑ j : Fin r, M i j • (MvPolynomial.X j : MvPolynomial (Fin r) K)) ∈
      MvPolynomial.weightedHomogeneousSubmodule K w (w i) := by
    intro i
    apply Submodule.sum_mem
    intro j _
    by_cases hji : w j = w i
    · rw [← hji]
      exact Submodule.smul_mem _ _ (MvPolynomial.isWeightedHomogeneous_X K w j)
    · rw [hpres i j hji, zero_smul]
      exact Submodule.zero_mem _
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
  have hdecomp : p = ∑ α ∈ p.support, MvPolynomial.coeff α p • MvPolynomial.monomial α (1 : K) := by
    conv_lhs => rw [p.as_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hdecomp, map_sum]
  apply Submodule.sum_mem
  intro α hα
  rw [map_smul]
  apply Submodule.smul_mem
  have hwt : Finsupp.weight w α = n := hp (MvPolynomial.mem_support_iff.mp hα)
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ => pow_zero _), map_prod]
  have hprod_mem : ∀ s : Finset (Fin r),
      (∏ i ∈ s, linearPolyActionK K M (MvPolynomial.X i) ^ α i) ∈
        MvPolynomial.weightedHomogeneousSubmodule K w (∑ i ∈ s, α i * w i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact MvPolynomial.isWeightedHomogeneous_one K w
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_mem : (linearPolyActionK K M (MvPolynomial.X a)) ^ α a ∈
            MvPolynomial.weightedHomogeneousSubmodule K w (α a * w a) := by
          have hXa : linearPolyActionK K M (MvPolynomial.X a) ∈
              MvPolynomial.weightedHomogeneousSubmodule K w (w a) := by
            simpa [linearPolyActionK] using hX a
          simpa [nsmul_eq_mul] using
            (MvPolynomial.mem_weightedHomogeneousSubmodule K w _ _).mpr
              (MvPolynomial.IsWeightedHomogeneous.pow hXa (α a))
        exact (MvPolynomial.mem_weightedHomogeneousSubmodule K w _ _).mpr
          (MvPolynomial.IsWeightedHomogeneous.mul ha_mem ih)
  have hsum_eq : ∑ i : Fin r, α i * w i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hwt
  rw [← hsum_eq]
  simpa [map_pow] using hprod_mem Finset.univ

private lemma linearPolyActionK_one {K : Type*} [CommRing K] {r : ℕ} :
    linearPolyActionK K (1 : Matrix (Fin r) (Fin r) K) = AlgHom.id K (MvPolynomial (Fin r) K) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linearPolyActionK, Matrix.one_apply]

private lemma linearPolyActionK_mul {K : Type*} [CommRing K] {r : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin r) K) :
    linearPolyActionK K (M₂ * M₁) =
      (linearPolyActionK K M₁).comp (linearPolyActionK K M₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [linearPolyActionK, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul,
             Matrix.mul_apply, Finset.sum_smul, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

private noncomputable def repMat {r : ℕ} (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) :
    Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => g (Pi.single i 1) j

private lemma repMat_one {r : ℕ} :
    repMat (1 : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) = 1 := by
  ext i j
  simp [repMat, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma repMat_mul {r : ℕ} (g₁ g₂ : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) :
    repMat (g₁ * g₂) = repMat g₂ * repMat g₁ := by
  ext i j
  simp only [repMat, Matrix.of_apply, Matrix.mul_apply, LinearEquiv.mul_apply]
  have hdecomp : g₂ (Pi.single i 1) = ∑ k : Fin r, (g₂ (Pi.single i 1) k) • Pi.single k 1 := by
    ext l
    simp [Pi.single_apply]
  conv_lhs => rw [hdecomp, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

private noncomputable def actOnHomog (K : Type*) [CommRing K] {r : ℕ}
    (w : Fin r → ℕ) (M : Matrix (Fin r) (Fin r) K)
    (hpres : ∀ i j : Fin r, w j ≠ w i → M i j = 0) (n : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule K w n →ₗ[K]
      MvPolynomial.weightedHomogeneousSubmodule K w n :=
  LinearMap.restrict (linearPolyActionK K M).toLinearMap
    (fun _ hp => linearPolyActionK_homog w M hpres hp)

private lemma coeff_map_linearPolyActionK {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ)
    (p : MvPolynomial (Fin r) ℚ) (α : Fin r →₀ ℕ) :
    ((MvPolynomial.coeff α (linearPolyActionK ℚ M p) : ℚ) : ℂ) =
      MvPolynomial.coeff α (linearPolyActionK ℂ (M.map (algebraMap ℚ ℂ))
        (MvPolynomial.map (algebraMap ℚ ℂ) p)) := by
  have hcomm : (MvPolynomial.map (algebraMap ℚ ℂ)).comp (linearPolyActionK ℚ M).toRingHom =
      (linearPolyActionK ℂ (M.map (algebraMap ℚ ℂ))).toRingHom.comp
        (MvPolynomial.map (algebraMap ℚ ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [linearPolyActionK]
    · intro i
      simp [linearPolyActionK, MvPolynomial.smul_eq_C_mul, map_sum, map_mul]
  have heq := RingHom.congr_fun hcomm p
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at heq
  rw [← heq, MvPolynomial.coeff_map]; rfl

private lemma trace_actOnHomog_cast {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (M : Matrix (Fin r) (Fin r) ℚ) (hpres : ∀ i j : Fin r, w j ≠ w i → M i j = 0) (n : ℕ) :
    ((LinearMap.trace ℚ _ (actOnHomog ℚ w M hpres n) : ℚ) : ℂ) =
      LinearMap.trace ℂ _ (actOnHomog ℂ w (M.map (algebraMap ℚ ℂ))
        (fun i j h => by simp [hpres i j h]) n) := by
  let bQ := weightedHomogBasis ℚ w hw n
  let bC := weightedHomogBasis ℂ w hw n
  rw [LinearMap.trace_eq_matrix_trace ℚ bQ, LinearMap.trace_eq_matrix_trace ℂ bC,
      Matrix.trace, Matrix.trace, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro α _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hreprQ : ∀ v : MvPolynomial.weightedHomogeneousSubmodule ℚ w n,
      bQ.repr v α = MvPolynomial.coeff α.1 v.1 := by
    intro v
    have hsum := bQ.sum_repr v
    have hval := congrArg (fun x => MvPolynomial.coeff α.1 x.1) hsum
    rw [AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum] at hval
    rw [Finset.sum_eq_single α] at hval
    · simpa [bQ, weightedHomogBasis] using hval
    · intro β _ hβα
      have hne : β.1 ≠ α.1 := fun h => hβα (Subtype.ext h)
      simp [bQ, weightedHomogBasis, hne]
    · intro hnot; exact absurd (Finset.mem_univ α) hnot
  have hreprC : ∀ v : MvPolynomial.weightedHomogeneousSubmodule ℂ w n,
      bC.repr v α = MvPolynomial.coeff α.1 v.1 := by
    intro v
    have hsum := bC.sum_repr v
    have hval := congrArg (fun x => MvPolynomial.coeff α.1 x.1) hsum
    rw [AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum] at hval
    rw [Finset.sum_eq_single α] at hval
    · simpa [bC, weightedHomogBasis] using hval
    · intro β _ hβα
      have hne : β.1 ≠ α.1 := fun h => hβα (Subtype.ext h)
      simp [bC, weightedHomogBasis, hne]
    · intro hnot; exact absurd (Finset.mem_univ α) hnot
  rw [hreprQ, hreprC]
  have hmap : MvPolynomial.map (algebraMap ℚ ℂ) (MvPolynomial.monomial α.1 (1 : ℚ)) =
      MvPolynomial.monomial α.1 (1 : ℂ) := by
    simp
  simp only [bQ, bC, weightedHomogBasis, Module.Basis.mk_apply]
  change ((MvPolynomial.coeff α.1 (linearPolyActionK ℚ M (MvPolynomial.monomial α.1 (1 : ℚ))) : ℚ) : ℂ) =
    MvPolynomial.coeff α.1 (linearPolyActionK ℂ (M.map (algebraMap ℚ ℂ)) (MvPolynomial.monomial α.1 (1 : ℂ)))
  simpa [hmap] using coeff_map_linearPolyActionK M (MvPolynomial.monomial α.1 (1 : ℚ)) α.1

/-! ### Section 5: Spectral diagonalization of finite-order operators over `ℂ` -/

private lemma exp_two_pi_I_div_ne_one {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) ≠ 1 := by
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_trans hk0 hkm)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hm]
    have hkm' : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I]
  intro h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
             sub_zero, add_zero, Complex.one_re, Complex.add_im, Complex.mul_im,
             zero_add, Complex.one_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
             Complex.cos_ofReal_im, Complex.sin_ofReal_im] at hre him
  rcases lt_trichotomy θ Real.pi with hlt | heq | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt).ne' him
  · rw [heq, Real.cos_pi] at hre
    norm_num at hre
  · have hpos : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin θ = -Real.sin (θ - Real.pi) := by
      have := Real.sin_add_pi (θ - Real.pi)
      have hsub : θ - Real.pi + Real.pi = θ := sub_add_cancel θ Real.pi
      rw [hsub] at this
      exact this
    linarith

private lemma geom_sum_root_of_unity {m : ℕ} (hm : 0 < m) (k : ℕ) (hkm : k < m) :
    ∑ j : Fin m, (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) ^ j.1 =
      if k = 0 then (m : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hzm : z ^ m = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have hne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [if_neg hk0]
    have hzne : z ≠ 1 := exp_two_pi_I_div_ne_one (Nat.pos_of_ne_zero hk0) hkm
    have hsum : (z - 1) * ∑ j : Fin m, z ^ j.1 = z ^ m - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j) m, mul_comm, geom_sum_mul]
    rw [hzm, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hzne)

private lemma exists_eigenbasis_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (T : V →ₗ[ℂ] V) {m : ℕ} (hm : 0 < m) (hTm : T ^ m = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (B : Module.Basis ι ℂ V) (lam : ι → ℂ),
      (∀ i, T (B i) = lam i • B i) ∧ (∀ i, (lam i) ^ m = 1) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζm : ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_pow : ∀ a : ℕ, ζ ^ a = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) := by
    intro a
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let P : Fin m → (V →ₗ[ℂ] V) := fun k =>
    (m : ℂ)⁻¹ • ∑ j : Fin m, (ζ ^ ((m - k.1) % m)) ^ j.1 • (T ^ j.1)
  have hsumP : ∑ k : Fin m, P k = 1 := by
    dsimp [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ j : Fin m,
        ∑ k : Fin m, (ζ ^ ((m - k.1) % m)) ^ j.1 • (T ^ j.1) =
          (if j.1 = 0 then (m : ℂ) else 0) • (T ^ j.1) := by
      intro j
      rw [← Finset.sum_smul]
      congr 1
      have hreidx : ∑ k : Fin m, (ζ ^ ((m - k.1) % m)) ^ j.1 =
          ∑ k : Fin m, (ζ ^ j.1) ^ k.1 := by
        refine Finset.sum_nbij'
          (fun k : Fin m => ⟨(m - k.1) % m, Nat.mod_lt _ hm⟩)
          (fun k : Fin m => ⟨(m - k.1) % m, Nat.mod_lt _ hm⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro k _
          ext
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
          · simp [hk0]
          · have hlt : m - k.1 < m := by omega
            have hlt2 : m - (m - k.1) = k.1 := by omega
            simp [Nat.mod_eq_of_lt hlt, hlt2, Nat.mod_eq_of_lt k.2]
        · intro k _
          ext
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
          · simp [hk0]
          · have hlt : m - k.1 < m := by omega
            have hlt2 : m - (m - k.1) = k.1 := by omega
            simp [Nat.mod_eq_of_lt hlt, hlt2, Nat.mod_eq_of_lt k.2]
        · intro k _
          rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hreidx]
      have hζj : ζ ^ j.1 = Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (m : ℂ)) :=
        hζ_pow j.1
      rw [hζj]
      exact geom_sum_root_of_unity hm j.1 j.2
    simp_rw [hinner]
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp [hmne]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hTP : ∀ k : Fin m, T * P k = (ζ ^ k.1) • P k := by
    intro k
    dsimp [P]
    rw [mul_smul_comm, smul_smul, mul_comm (ζ ^ k.1), ← smul_smul]
    congr 1
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_nbij'
      (fun j : Fin m => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)
      (fun j : Fin m => ⟨(j.1 + m - 1) % m, Nat.mod_lt _ hm⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j _
      ext
      by_cases hlast : j.1 + 1 = m
      · simp [hlast, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        omega
      · have hlt : j.1 + 1 < m := by omega
        have hval : ((j.1 + 1) % m + m - 1) % m = j.1 := by
          rw [Nat.mod_eq_of_lt hlt]
          have h1 : j.1 + 1 + m - 1 = j.1 + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        exact hval
    · intro j _
      ext
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp [hj0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self]
      · have hval : ((j.1 + m - 1) % m + 1) % m = j.1 := by
          have h1 : j.1 + m - 1 = (j.1 - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < m)]
          have h2 : j.1 - 1 + 1 = j.1 := by omega
          rw [h2, Nat.mod_eq_of_lt j.2]
        exact hval
    · intro j _
      rw [mul_smul_comm, ← pow_succ', smul_smul]
      have hTpow : T ^ (j.1 + 1) = T ^ ((j.1 + 1) % m) := by
        by_cases hlast : j.1 + 1 = m
        · rw [hlast, Nat.mod_self, pow_zero, hTm]
        · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < m)]
      rw [hTpow]
      congr 1
      have hζmod : ∀ a : ℕ, ζ ^ (a % m) = ζ ^ a := by
        intro a
        conv_rhs => rw [← Nat.div_add_mod a m]
        rw [pow_add, pow_mul, hζm, one_pow, one_mul]
      rw [← pow_mul, ← pow_mul, ← pow_add]
      have hkey : ζ ^ (k.1 + (m - k.1) % m * ((j.1 + 1) % m)) =
          ζ ^ ((m - k.1) % m * j.1) := by
        have h1 : ζ ^ (k.1 + (m - k.1) % m * ((j.1 + 1) % m)) =
            ζ ^ (k.1 + (m - k.1) * (j.1 + 1)) := by
          rw [← hζmod (k.1 + (m - k.1) % m * ((j.1 + 1) % m)),
              ← hζmod (k.1 + (m - k.1) * (j.1 + 1))]
          congr 1
          simp [Nat.add_mod, Nat.mul_mod]
        have h2 : ζ ^ ((m - k.1) % m * j.1) = ζ ^ ((m - k.1) * j.1) := by
          rw [← hζmod ((m - k.1) % m * j.1), ← hζmod ((m - k.1) * j.1)]
          congr 1
          simp [Nat.mul_mod]
        rw [h1, h2]
        have hadd : k.1 + (m - k.1) * (j.1 + 1) = m + (m - k.1) * j.1 := by
          have hk : k.1 ≤ m := k.2.le
          have : (m - k.1) * (j.1 + 1) = (m - k.1) * j.1 + (m - k.1) := Nat.mul_succ _ _
          omega
        rw [hadd, pow_add, hζm, one_mul]
      exact hkey.symm
  have hTpowP : ∀ (k : Fin m) (j : ℕ), T ^ j * P k = (ζ ^ k.1) ^ j • P k := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ', mul_assoc, ih, mul_smul_comm, hTP k, smul_smul, ← pow_succ]
  have hPP : ∀ k l : Fin m, P k * P l = if k = l then P k else 0 := by
    intro k l
    have hlhs : P k * P l =
        ((m : ℂ)⁻¹ * ∑ j : Fin m, (ζ ^ ((m - k.1) % m)) ^ j.1 * (ζ ^ l.1) ^ j.1) • P l := by
      conv_lhs => dsimp [P]
      rw [smul_mul_assoc, Finset.sum_mul, ← smul_smul, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc, hTpowP l j.1, smul_smul]
    rw [hlhs]
    have hcoeff : ∑ j : Fin m, (ζ ^ ((m - k.1) % m)) ^ j.1 * (ζ ^ l.1) ^ j.1 =
        if k = l then (m : ℂ) else 0 := by
      have hterm : ∀ j : Fin m,
          (ζ ^ ((m - k.1) % m)) ^ j.1 * (ζ ^ l.1) ^ j.1 =
            (ζ ^ (((m - k.1) + l.1) % m)) ^ j.1 := by
        intro j
        rw [← mul_pow, ← pow_add]
        congr 1
        have hζmod : ∀ a : ℕ, ζ ^ (a % m) = ζ ^ a := by
          intro a
          conv_rhs => rw [← Nat.div_add_mod a m]
          rw [pow_add, pow_mul, hζm, one_pow, one_mul]
        rw [← hζmod ((m - k.1) % m + l.1)]
        congr 1
        simp [Nat.add_mod]
      simp_rw [hterm, hζ_pow]
      have hsum := geom_sum_root_of_unity hm (((m - k.1) + l.1) % m) (Nat.mod_lt _ hm)
      rw [hsum]
      have hiff : ((m - k.1) + l.1) % m = 0 ↔ k = l := by
        constructor
        · intro h0
          have hdvd : m ∣ (m - k.1) + l.1 := Nat.dvd_of_mod_eq_zero h0
          rcases hdvd with ⟨q, hq⟩
          have hlt : (m - k.1) + l.1 < 2 * m := by omega
          have hpos : 0 < (m - k.1) + l.1 := by omega
          have hq1 : q = 1 := by nlinarith [k.2, l.2]
          rw [hq1, mul_one] at hq
          ext; omega
        · rintro rfl
          have : (m - k.1) + k.1 = m := Nat.sub_add_cancel k.2.le
          rw [this, Nat.mod_self]
      by_cases hkl : k = l
      · rw [if_pos hkl, if_pos (hiff.mpr hkl)]
      · rw [if_neg hkl, if_neg (mt hiff.mp hkl)]
    rw [hcoeff]
    by_cases hkl : k = l
    · subst hkl
      simp [hmne]
    · simp [hkl]
  -- Pick a basis on each `LinearMap.range (P k)` and combine via sigma type
  let bk : ∀ k : Fin m, Module.Basis (Fin (Module.finrank ℂ (LinearMap.range (P k)))) ℂ
      (LinearMap.range (P k)) := fun k => Module.finBasis ℂ (LinearMap.range (P k))
  let ι := Σ k : Fin m, Fin (Module.finrank ℂ (LinearMap.range (P k)))
  let v : ι → V := fun p => (bk p.1 p.2).1
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hP : P p.1 (∑ q : ι, c q • v q) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hP
    have hact : ∀ q : ι, P p.1 (c q • v q) = if q.1 = p.1 then c q • v q else 0 := by
      intro q
      rw [map_smul]
      rcases (bk q.1 q.2).2 with ⟨y, hy⟩
      have hPP' := LinearMap.congr_fun (hPP p.1 q.1) y
      simp only [Module.End.mul_apply] at hPP'
      by_cases hqp : q.1 = p.1
      · rw [if_pos hqp.symm] at hPP'
        rw [if_pos hqp]
        change c q • P p.1 (bk q.1 q.2).1 = c q • (bk q.1 q.2).1
        rw [← hy, hPP', ← hqp]
      · rw [if_neg (Ne.symm hqp)] at hPP'
        rw [if_neg hqp]
        change c q • P p.1 (bk q.1 q.2).1 = 0
        rw [← hy, hPP', LinearMap.zero_apply, smul_zero]
    simp_rw [hact] at hP
    rw [Fintype.sum_sigma] at hP
    have hsingle : (∑ k : Fin m, ∑ j : Fin (Module.finrank ℂ (LinearMap.range (P k))),
        if k = p.1 then c ⟨k, j⟩ • v ⟨k, j⟩ else 0) =
        ∑ j : Fin (Module.finrank ℂ (LinearMap.range (P p.1))), c ⟨p.1, j⟩ • v ⟨p.1, j⟩ := by
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro k _ hkp; simp [hkp]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsingle] at hP
    have hsub : ∑ j : Fin (Module.finrank ℂ (LinearMap.range (P p.1))),
        c ⟨p.1, j⟩ • bk p.1 j = 0 := by
      apply Subtype.ext
      simpa [v] using hP
    exact (Fintype.linearIndependent_iff.mp (bk p.1).linearIndependent
      (fun j => c ⟨p.1, j⟩) hsub) p.2
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hx : x = ∑ k : Fin m, P k x := by
      have := LinearMap.congr_fun hsumP x
      simpa using this.symm
    rw [hx]
    apply Submodule.sum_mem
    intro k _
    have hmem : P k x ∈ LinearMap.range (P k) := ⟨x, rfl⟩
    have hdecomp := (bk k).sum_repr ⟨P k x, hmem⟩
    have hval := congrArg Subtype.val hdecomp
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    rw [← hval]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩)
  refine ⟨ι, inferInstance, Module.Basis.mk hli hsp, fun p => ζ ^ p.1.1, ?_, ?_⟩
  · intro p
    simp only [Module.Basis.mk_apply, v]
    rcases (bk p.1 p.2).2 with ⟨y, hy⟩
    have h := LinearMap.congr_fun (hTP p.1) y
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
    rw [← hy]
    exact h
  · intro p
    rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]

/-! ### Section 6: Blockwise diagonalization, trace of `actOnHomog`, and Part 2 -/

private lemma exists_weight_eigenbasis {r m : ℕ} (hm : 0 < m)
    (w : Fin r → ℕ) (M : Matrix (Fin r) (Fin r) ℂ)
    (hMm : M ^ m = 1) (hpres : ∀ i j : Fin r, w j ≠ w i → M i j = 0) :
    ∃ (B : Matrix (Fin r) (Fin r) ℂ) (Binv : Matrix (Fin r) (Fin r) ℂ) (lam : Fin r → ℂ),
      B * Binv = 1 ∧ Binv * B = 1 ∧
      (∀ i j : Fin r, w j ≠ w i → B i j = 0) ∧
      (∀ i j : Fin r, w j ≠ w i → Binv i j = 0) ∧
      B * M * Binv = Matrix.diagonal lam ∧
      (∀ i : Fin r, (lam i) ^ m = 1) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, 1, fun i => i.elim0, by simp, by simp,
      fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    ext i; exact i.elim0
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  -- For each weight d in the image of w, diagonalize the restriction of M (right action: v ↦ v ᵥ* M)
  -- on the weight-d subspace W d = {v : Fin r → ℂ | ∀ j, w j ≠ d → v j = 0}.
  let T : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) := Matrix.vecMulLinear M
  have hT_pow : ∀ k : ℕ, T ^ k = Matrix.vecMulLinear (M ^ k) := by
    intro k
    induction k with
    | zero =>
        apply LinearMap.ext; intro v; ext j
        simp [T]
    | succ k ih =>
        rw [pow_succ, ih]
        apply LinearMap.ext; intro v; ext j
        simp [T, Module.End.mul_apply, Matrix.vecMul_vecMul, pow_succ']
  have hTm : T ^ m = 1 := by
    rw [hT_pow m, hMm]
    apply LinearMap.ext; intro v; ext j
    simp
  let W : ℕ → Submodule ℂ (Fin r → ℂ) := fun d =>
    { carrier := { v | ∀ j : Fin r, w j ≠ d → v j = 0 }
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha j hj => by simp [ha j hj] }
  have hTW : ∀ d : ℕ, ∀ v ∈ W d, T v ∈ W d := by
    intro d v hv j hj
    change Matrix.vecMul v M j = 0
    rw [Matrix.vecMul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i = d
    · dsimp only
      rw [hpres i j (by omega), mul_zero]
    · rw [hv i hi, zero_mul]
  let Td : ∀ d : ℕ, W d →ₗ[ℂ] W d := fun d => LinearMap.restrict T (hTW d)
  have hTdm : ∀ d : ℕ, Td d ^ m = 1 := by
    intro d
    have hpow : ∀ k : ℕ, ∀ v : W d, ((Td d ^ k) v).1 = (T ^ k) v.1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro v
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg T (ih v)
    apply LinearMap.ext; intro v; apply Subtype.ext
    have hv := hpow m v
    rw [hTm] at hv
    exact hv
  -- Apply eigenbasis lemma on each W d
  have hdiag : ∀ d : ℕ, ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ (W d)) (lam : ι → ℂ),
      (∀ i, Td d (b i) = lam i • b i) ∧ (∀ i, (lam i) ^ m = 1) :=
    fun d => exists_eigenbasis_of_pow_eq_one (Td d) hm (hTdm d)
  choose ι instι bd lamd hTd_eig hlamd using hdiag
  let D : Finset ℕ := Finset.univ.image w
  have hcard_W : ∀ d : ℕ, Module.finrank ℂ (W d) = (Finset.univ.filter (fun i : Fin r => w i = d)).card := by
    intro d
    let S := Finset.univ.filter (fun i : Fin r => w i = d)
    let e : (S → ℂ) ≃ₗ[ℂ] W d :=
      { toFun := fun f => ⟨fun j => if hj : j ∈ S then f ⟨j, hj⟩ else 0, by
          intro j hj
          have hnot : j ∉ S := by simp [S, hj]
          simp [hnot]⟩
        map_add' := fun f g => by ext j; by_cases hj : j ∈ S <;> simp [hj]
        map_smul' := fun c f => by ext j; by_cases hj : j ∈ S <;> simp [hj]
        invFun := fun v j => v.1 j.1
        left_inv := fun f => by ext ⟨j, hj⟩; simp [hj]
        right_inv := fun v => by
          ext j
          by_cases hj : j ∈ S
          · simp [hj]
          · have hne : w j ≠ d := by simpa [S] using hj
            simp [hj, v.2 j hne] }
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hcard_eq : ∀ d : ℕ,
      Fintype.card (ι d) = (Finset.univ.filter (fun i : Fin r => w i = d)).card := by
    intro d
    rw [← Module.finrank_eq_card_basis (bd d), hcard_W d]
  let eqv_d : ∀ d : ℕ, { i : Fin r // w i = d } ≃ ι d := fun d =>
    Fintype.equivOfCardEq (by
      rw [hcard_eq d]
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp)))
  -- Assemble the global basis indexed by Fin r via i ↦ bd (w i) (eqv_d (w i) ⟨i, rfl⟩)
  let Bvec : Fin r → (Fin r → ℂ) := fun i => (bd (w i) (eqv_d (w i) ⟨i, rfl⟩)).1
  let lam : Fin r → ℂ := fun i => lamd (w i) (eqv_d (w i) ⟨i, rfl⟩)
  have hBvec_W : ∀ i j : Fin r, w j ≠ w i → Bvec i j = 0 :=
    fun i j hj => (bd (w i) (eqv_d (w i) ⟨i, rfl⟩)).2 j hj
  have hBvec_eig : ∀ i : Fin r, T (Bvec i) = lam i • Bvec i := by
    intro i
    have h := congrArg Subtype.val (hTd_eig (w i) (eqv_d (w i) ⟨i, rfl⟩))
    exact h
  have hlam_pow : ∀ i : Fin r, (lam i) ^ m = 1 :=
    fun i => hlamd (w i) (eqv_d (w i) ⟨i, rfl⟩)
  -- Show Bvec is linearly independent (hence a basis of Fin r → ℂ)
  have hli : LinearIndependent ℂ Bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let d := w i
    have hproj : ∑ k ∈ Finset.univ.filter (fun k : Fin r => w k = d), c k • Bvec k = 0 := by
      ext j
      by_cases hj : w j = d
      · have hcj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hcj ⊢
        rw [← hcj]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hnot
        have hwk : w k ≠ d := by simpa using hnot
        rw [hBvec_W k j (by omega), smul_zero]
      · simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro k hk
        have hwk : w k = d := (Finset.mem_filter.mp hk).2
        rw [hBvec_W k j (by omega), smul_zero]
    have hsub : ∑ x : ι d,
        c ((eqv_d d).symm x).1 • bd d x = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [← hproj]
      refine Finset.sum_nbij'
        (fun x : ι d => ((eqv_d d).symm x).1)
        (fun k : Fin r => if hk : w k = d then eqv_d d ⟨k, hk⟩ else eqv_d d ⟨i, rfl⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((eqv_d d).symm x).2⟩
      · intro _ _; exact Finset.mem_univ _
      · intro x _
        have h2 : w ((eqv_d d).symm x).1 = d := ((eqv_d d).symm x).2
        simp [h2]
      · intro k hk
        have h2 : w k = d := (Finset.mem_filter.mp hk).2
        simp [h2]
      · intro x _
        have h2 : w ((eqv_d d).symm x).1 = d := ((eqv_d d).symm x).2
        have hBvec_eq : ∀ (k : Fin r) (d' : ℕ) (hd : w k = d'),
            (bd d' (eqv_d d' ⟨k, hd⟩)).1 = Bvec k := by
          rintro k _ rfl; rfl
        have h3 := hBvec_eq ((eqv_d d).symm x).1 d h2
        rw [show (⟨((eqv_d d).symm x).1, h2⟩ : { i : Fin r // w i = d }) = (eqv_d d).symm x from
              Subtype.ext rfl, Equiv.apply_symm_apply] at h3
        rw [h3]
    have hzero := Fintype.linearIndependent_iff.mp (bd d).linearIndependent
      (fun x => c ((eqv_d d).symm x).1) hsub (eqv_d d ⟨i, rfl⟩)
    simpa using hzero
  let Bbas : Module.Basis (Fin r) ℂ (Fin r → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hBbas_apply : ∀ k : Fin r, Bbas k = Bvec k := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) k
  let B : Matrix (Fin r) (Fin r) ℂ := Matrix.of Bvec
  -- Construct Binv from Bbas.repr: row i of Binv is the coordinates of Pi.single i 1 in Bbas
  let Binv : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => Bbas.repr (Pi.single i 1) j
  have hBinv_B : Binv * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := Bbas.sum_repr (Pi.single i (1 : ℂ))
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hBbas_apply] at hj
    simpa [Binv, B, Pi.single_apply, eq_comm] using hj
  have hB_Binv : B * Binv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdecomp : Bbas i = ∑ k : Fin r, (Bbas i k) • Pi.single k (1 : ℂ) := by
      ext l; simp [Pi.single_apply]
    have hrepr := congrArg (fun x => Bbas.repr x j) hdecomp
    simp only [Module.Basis.repr_self, Finsupp.single_apply, map_sum, map_smul,
               Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
               smul_eq_mul] at hrepr
    simpa [B, Binv, hBbas_apply, eq_comm] using hrepr.symm
  have hBinv_W : ∀ i j : Fin r, w j ≠ w i → Binv i j = 0 := by
    intro i j hij
    have hpiW : Pi.single i (1 : ℂ) ∈ W (w i) := by
      intro k hk
      have hki : k ≠ i := fun h => hk (by rw [h])
      simp [hki]
    have hdecomp := (bd (w i)).sum_repr ⟨Pi.single i 1, hpiW⟩
    have hval := congrArg Subtype.val hdecomp
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    have hspan : Pi.single i (1 : ℂ) = ∑ k : Fin r,
        (if hk : w k = w i then (bd (w i)).repr ⟨Pi.single i 1, hpiW⟩ (eqv_d (w i) ⟨k, hk⟩) else 0) •
          Bbas k := by
      conv_lhs => rw [← hval]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => w k = w i)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ w k = w i),
          (if hk : w k = w i then (bd (w i)).repr ⟨Pi.single i 1, hpiW⟩ (eqv_d (w i) ⟨k, hk⟩) else 0) •
            Bbas k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hne : w k ≠ w i := (Finset.mem_filter.mp hk).2
        simp [hne]
      rw [h0, add_zero]
      refine Finset.sum_nbij'
        (fun k : Fin r => if hk : w k = w i then eqv_d (w i) ⟨k, hk⟩ else eqv_d (w i) ⟨i, rfl⟩)
        (fun x : ι (w i) => ((eqv_d (w i)).symm x).1)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((eqv_d (w i)).symm x).2⟩)
        ?_ ?_ ?_
      · intro k hk
        have h2 : w k = w i := (Finset.mem_filter.mp hk).2
        simp [h2]
      · intro x _
        have h2 : w ((eqv_d (w i)).symm x).1 = w i := ((eqv_d (w i)).symm x).2
        simp [h2]
      · intro k hk
        have h2 : w k = w i := (Finset.mem_filter.mp hk).2
        simp only [h2, ↓reduceDIte, hBbas_apply]
        have hBvec_eq : ∀ (d : ℕ) (hd : w k = d), (bd d (eqv_d d ⟨k, hd⟩)).1 = Bvec k := by
          rintro _ rfl; rfl
        rw [hBvec_eq (w i) h2]
    have hrepr_eq := congrArg (fun x => Bbas.repr x j) hspan
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
               Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
               Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
               Finset.mem_univ, ↓reduceIte] at hrepr_eq
    simpa [Binv, hij] using hrepr_eq
  have hconj : B * M * Binv = Matrix.diagonal lam := by
    have hBM : B * M = Matrix.diagonal lam * B := by
      ext i j
      rw [Matrix.mul_apply, Matrix.diagonal_mul]
      have heig := congrFun (hBvec_eig i) j
      simpa [T, Matrix.vecMul, dotProduct, B] using heig
    rw [hBM, Matrix.mul_assoc, hB_Binv, Matrix.mul_one]
  exact ⟨B, Binv, lam, hB_Binv, hBinv_B, hBvec_W, hBinv_W, hconj, hlam_pow⟩

private lemma trace_actOnHomog_diag {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (lam : Fin r → ℂ) (n : ℕ) :
    LinearMap.trace ℂ _ (actOnHomog ℂ w (Matrix.diagonal lam)
      (fun i j h => Matrix.diagonal_apply_ne lam (fun heq => h (by rw [heq]))) n) =
      weightedEigSum w lam n := by
  let b := weightedHomogBasis ℂ w hw n
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, weightedEigSum]
  rw [← Finset.sum_attach (monomFinset w n) (fun α => ∏ i : Fin r, (lam i) ^ (α i))]
  apply Finset.sum_congr rfl
  intro α _
  have hact : (actOnHomog ℂ w (Matrix.diagonal lam)
      (fun i j h => Matrix.diagonal_apply_ne lam (fun heq => h (by rw [heq]))) n) (b α) =
      (∏ i : Fin r, (lam i) ^ (α.1 i)) • b α := by
    apply Subtype.ext
    simp only [actOnHomog, b, weightedHomogBasis, Module.Basis.mk_apply, SetLike.val_smul]
    change linearPolyActionK ℂ (Matrix.diagonal lam) (MvPolynomial.monomial α.1 (1 : ℂ)) =
      (∏ i : Fin r, lam i ^ α.1 i) • MvPolynomial.monomial α.1 (1 : ℂ)
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        map_prod]
    have hX : ∀ i : Fin r,
        linearPolyActionK ℂ (Matrix.diagonal lam) (MvPolynomial.X i) =
          lam i • (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) := by
      intro i
      simp [linearPolyActionK, Matrix.diagonal_apply]
    simp_rw [map_pow, hX, smul_pow, MvPolynomial.smul_eq_C_mul]
    rw [Finset.prod_mul_distrib, ← map_prod, ← MvPolynomial.smul_eq_C_mul]
  rw [hact, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]

private lemma trace_actOnHomog_eq_weightedEigSum {r m : ℕ} (hm : 0 < m)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (M : Matrix (Fin r) (Fin r) ℂ)
    (hMm : M ^ m = 1) (hpres : ∀ i j : Fin r, w j ≠ w i → M i j = 0) :
    ∃ lam : Fin r → ℂ, (∀ i, (lam i) ^ m = 1) ∧
      ∀ n : ℕ, LinearMap.trace ℂ _ (actOnHomog ℂ w M hpres n) = weightedEigSum w lam n := by
  obtain ⟨B, Binv, lam, hBBinv, hBinvB, hBW, hBinvW, hconj, hlam⟩ :=
    exists_weight_eigenbasis hm w M hMm hpres
  refine ⟨lam, hlam, fun n => ?_⟩
  let fB := actOnHomog ℂ w B hBW n
  let fBinv := actOnHomog ℂ w Binv hBinvW n
  have hf_left : ∀ v, fB (fBinv v) = v := by
    intro v
    apply Subtype.ext
    change linearPolyActionK ℂ B (linearPolyActionK ℂ Binv v.1) = v.1
    rw [← AlgHom.comp_apply, ← linearPolyActionK_mul, hBinvB, linearPolyActionK_one, AlgHom.id_apply]
  have hf_right : ∀ v, fBinv (fB v) = v := by
    intro v
    apply Subtype.ext
    change linearPolyActionK ℂ Binv (linearPolyActionK ℂ B v.1) = v.1
    rw [← AlgHom.comp_apply, ← linearPolyActionK_mul, hBBinv, linearPolyActionK_one, AlgHom.id_apply]
  let eqv : MvPolynomial.weightedHomogeneousSubmodule ℂ w n ≃ₗ[ℂ]
      MvPolynomial.weightedHomogeneousSubmodule ℂ w n :=
    LinearEquiv.ofLinearMap fBinv fB (LinearMap.ext hf_right) (LinearMap.ext hf_left)
  have htr := LinearMap.trace_conj' (actOnHomog ℂ w M hpres n) eqv
  have hconj_map : eqv.conj (actOnHomog ℂ w M hpres n) =
      actOnHomog ℂ w (Matrix.diagonal lam)
        (fun i j h => Matrix.diagonal_apply_ne lam (fun heq => h (by rw [heq]))) n := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change linearPolyActionK ℂ Binv (linearPolyActionK ℂ M (linearPolyActionK ℂ B v.1)) =
      linearPolyActionK ℂ (Matrix.diagonal lam) v.1
    rw [← AlgHom.comp_apply, ← linearPolyActionK_mul,
        ← AlgHom.comp_apply, ← linearPolyActionK_mul, ← Matrix.mul_assoc, hconj]
  rw [hconj_map, trace_actOnHomog_diag w hw lam n] at htr
  exact htr.symm

private lemma coeff_common_denom_mul_weightedEigSum_eq_zero {r m : ℕ} (hm : 0 < m)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (lam : Fin r → ℂ) (hlam : ∀ i, (lam i) ^ m = 1)
    {n : ℕ} (hn : m * (∑ i : Fin r, w i) + 1 ≤ n) :
    PowerSeries.coeff n
      ((∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (m * w i))) *
        PowerSeries.mk (weightedEigSum w lam)) = 0 := by
  let P_fac : Fin r → Polynomial ℂ := fun i =>
    ∑ j ∈ Finset.range m, Polynomial.C (lam i ^ j) * Polynomial.X ^ (j * w i)
  have hfac : ∀ i : Fin r,
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ (m * w i)) =
        (P_fac i : PowerSeries ℂ) *
          (1 - PowerSeries.C (lam i) * (PowerSeries.X : PowerSeries ℂ) ^ w i) := by
    intro i
    have hpoly : (1 - (Polynomial.X : Polynomial ℂ) ^ (m * w i)) =
        P_fac i * (1 - Polynomial.C (lam i) * Polynomial.X ^ w i) := by
      let u : Polynomial ℂ := Polynomial.C (lam i) * Polynomial.X ^ w i
      have hP : P_fac i = ∑ j ∈ Finset.range m, u ^ j := by
        dsimp [P_fac, u]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (w i) j]
      have hum : u ^ m = Polynomial.X ^ (m * w i) := by
        dsimp [u]
        rw [mul_pow, ← map_pow, hlam i, map_one, one_mul, ← pow_mul, mul_comm (w i) m]
      rw [hP, ← hum]
      have hgeom := geom_sum_mul_neg u m
      exact hgeom.symm
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
    simpa [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_mul] using hcoe
  have hprod_eq :
      (∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (m * w i))) *
        PowerSeries.mk (weightedEigSum w lam) =
      ((∏ i : Fin r, P_fac i : Polynomial ℂ) : PowerSeries ℂ) := by
    calc
      (∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (m * w i))) *
          PowerSeries.mk (weightedEigSum w lam)
          = (∏ i : Fin r, ((P_fac i : PowerSeries ℂ) *
              (1 - PowerSeries.C (lam i) * (PowerSeries.X : PowerSeries ℂ) ^ w i))) *
            PowerSeries.mk (weightedEigSum w lam) := by
              congr 1; exact Finset.prod_congr rfl fun i _ => hfac i
      _ = (∏ i : Fin r, (P_fac i : PowerSeries ℂ)) *
            ((∏ i : Fin r, (1 - PowerSeries.C (lam i) * (PowerSeries.X : PowerSeries ℂ) ^ w i)) *
              PowerSeries.mk (weightedEigSum w lam)) := by
              rw [Finset.prod_mul_distrib, mul_assoc]
      _ = (∏ i : Fin r, (P_fac i : PowerSeries ℂ)) * 1 := by
              rw [weightedEigSum_mul_prod_eq_one r w hw lam]
      _ = ((∏ i : Fin r, P_fac i : Polynomial ℂ) : PowerSeries ℂ) := by
              rw [mul_one]
              change _ = Polynomial.coeToPowerSeries.ringHom (∏ i : Fin r, P_fac i)
              rw [map_prod]
              rfl
  rw [hprod_eq, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg_fac : ∀ i : Fin r, (P_fac i).natDegree < m * w i := by
    intro i
    have hle : (P_fac i).natDegree ≤ (m - 1) * w i := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      simp only [P_fac, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt : j < m := Finset.mem_range.mp hj
      have hne : d ≠ j * w i := by
        have h1 : j * w i ≤ (m - 1) * w i := Nat.mul_le_mul_right (w i) (by omega)
        omega
      simp [hne]
    have hlt : (m - 1) * w i < m * w i := Nat.mul_lt_mul_of_pos_right (by omega) (hw i)
    exact lt_of_le_of_lt hle hlt
  have hdeg_prod : (∏ i : Fin r, P_fac i).natDegree ≤ ∑ i : Fin r, (P_fac i).natDegree :=
    Polynomial.natDegree_prod_le Finset.univ P_fac
  have hsum_le : ∑ i : Fin r, (P_fac i).natDegree ≤ m * (∑ i : Fin r, w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hdeg_fac i).le
  omega

private lemma part2_invariant_rational (r : ℕ) (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (G : Type*) [Group G] [Fintype G]
    (ρ : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)))
    (hpres : ∀ (g : G) (i j : Fin r), w j ≠ w i → ρ g (Pi.single i 1) j = 0) :
    IsRationalSeries (poincareSeries (invariantHomog w ρ)) := by
  let m : ℕ := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  let Q : Polynomial ℚ := ∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ (m * w i))
  have hQne : Q ≠ 0 := prod_one_sub_X_pow_ne_zero (fun i => m * w i) (fun i => Nat.mul_pos hm (hw i))
  let N : ℕ := m * (∑ i : Fin r, w i) + 1
  -- Show every coefficient of Q * poincareSeries (invariantHomog w ρ) at n ≥ N vanishes
  have hvanish : ∀ n : ℕ, N ≤ n →
      PowerSeries.coeff n ((Q : PowerSeries ℚ) * poincareSeries (invariantHomog w ρ)) = 0 := by
    intro n hn
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero]
    -- Relate each degree-k Betti number to the average of traces over G
    have hfinrank_eq : ∀ k : ℕ,
        ((Module.finrank ℚ (invariantHomog w ρ k) : ℚ) : ℂ) =
          (m : ℂ)⁻¹ * ∑ g : G,
            LinearMap.trace ℂ _ (actOnHomog ℂ w ((repMat (ρ g)).map (algebraMap ℚ ℂ))
              (fun i j h => by simp [repMat, hpres g i j h]) k) := by
      intro k
      let V := MvPolynomial.weightedHomogeneousSubmodule ℚ w k
      have : Module.Finite ℚ V := Module.Finite.of_basis (weightedHomogBasis ℚ w hw k)
      let act : G → (V →ₗ[ℚ] V) := fun g =>
        actOnHomog ℚ w (repMat (ρ g)) (fun i j h => hpres g i j h) k
      have hact_mul : ∀ g₁ g₂ : G, (act g₁).comp (act g₂) = act (g₁ * g₂) := by
        intro g₁ g₂
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change linearPolyActionK ℚ (repMat (ρ g₁)) (linearPolyActionK ℚ (repMat (ρ g₂)) v.1) =
          linearPolyActionK ℚ (repMat (ρ (g₁ * g₂))) v.1
        rw [← AlgHom.comp_apply, ← linearPolyActionK_mul, map_mul, repMat_mul]
      let R : V →ₗ[ℚ] V := (m : ℚ)⁻¹ • ∑ g : G, act g
      have hcompR : ∀ g : G, (act g).comp R = R := by
        intro g
        apply LinearMap.ext
        intro v
        simp only [R, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
                   map_sum]
        congr 1
        have hmul_v : ∀ h : G, act g (act h v) = act (g * h) v :=
          fun h => LinearMap.congr_fun (hact_mul g h) v
        simp_rw [hmul_v]
        exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
      have hR_idem : R.comp R = R := by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.comp_apply]
        change ((m : ℚ)⁻¹ • ∑ g : G, act g) (R v) = R v
        rw [LinearMap.smul_apply, LinearMap.sum_apply]
        have hstep : ∀ g : G, act g (R v) = R v := fun g => LinearMap.congr_fun (hcompR g) v
        simp_rw [hstep, Finset.sum_const, Finset.card_univ]
        have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
        rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_smul, inv_mul_cancel₀ hmQ, one_smul]
      have hrange_finrank : Module.finrank ℚ (invariantHomog w ρ k) =
          Module.finrank ℚ (LinearMap.range R) := by
        let eqv : LinearMap.range R ≃ₗ[ℚ] invariantHomog w ρ k :=
          { toFun := fun x => ⟨x.1.1, x.1.2, by
              change x.1.1 ∈ ⨅ g : G, LinearMap.ker ((linearPolyAction (ρ g)).toLinearMap - LinearMap.id)
              rw [Submodule.mem_iInf]
              intro g
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
              rcases x.2 with ⟨y, hy⟩
              have hact_eq : act g x.1 = x.1 := by
                have h := LinearMap.congr_fun (hcompR g) y
                simp only [LinearMap.comp_apply, hy] at h
                exact h
              exact congrArg Subtype.val hact_eq⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun p => ⟨⟨p.1, p.2.1⟩, ⟨⟨p.1, p.2.1⟩, by
              apply Subtype.ext
              have hfix : ∀ g : G, act g ⟨p.1, p.2.1⟩ = ⟨p.1, p.2.1⟩ := by
                intro g
                apply Subtype.ext
                have hp2 : p.1 ∈ ⨅ g : G, LinearMap.ker ((linearPolyAction (ρ g)).toLinearMap - LinearMap.id) := p.2.2
                have hg := (Submodule.mem_iInf _).mp hp2 g
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hg
                exact hg
              have hRfix : R ⟨p.1, p.2.1⟩ = ⟨p.1, p.2.1⟩ := by
                change ((m : ℚ)⁻¹ • ∑ g : G, act g) ⟨p.1, p.2.1⟩ = ⟨p.1, p.2.1⟩
                rw [LinearMap.smul_apply, LinearMap.sum_apply]
                simp only [hfix, Finset.sum_const, Finset.card_univ]
                have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
                rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_smul, inv_mul_cancel₀ hmQ, one_smul]
              exact congrArg Subtype.val hRfix⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact eqv.finrank_eq.symm
      have htrQ : (Module.finrank ℚ (invariantHomog w ρ k) : ℚ) =
          (m : ℚ)⁻¹ * ∑ g : G, LinearMap.trace ℚ V (act g) := by
        rw [hrange_finrank, ← trace_idempotent_eq_finrank R hR_idem]
        simp [R, map_smul, map_sum]
      rw [htrQ]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      exact trace_actOnHomog_cast w hw (repMat (ρ g)) (fun i j h => hpres g i j h) k
    -- Map the power series product from ℚ to ℂ
    let S_C : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) (poincareSeries (invariantHomog w ρ))
    let Q_C : PowerSeries ℂ := ∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (m * w i))
    have hQC : PowerSeries.map (algebraMap ℚ ℂ) (Q : PowerSeries ℚ) = Q_C := by
      have hQ1 : (Q : PowerSeries ℚ) = ∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m * w i)) := by
        change Polynomial.coeToPowerSeries.ringHom (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ (m * w i))) = _
        simp [map_prod, map_sub, map_pow]
      rw [hQ1]
      simp [Q_C, map_prod, map_sub, map_pow]
    have hcoeff_map :
        (algebraMap ℚ ℂ) (PowerSeries.coeff n ((Q : PowerSeries ℚ) * poincareSeries (invariantHomog w ρ))) =
          PowerSeries.coeff n (Q_C * S_C) := by
      rw [← hQC, ← map_mul, PowerSeries.coeff_map]
    rw [hcoeff_map]
    -- Write S_C as the average over g : G of trace series
    have hSC : S_C = (m : ℂ)⁻¹ • ∑ g : G,
        PowerSeries.mk (fun k => LinearMap.trace ℂ _
          (actOnHomog ℂ w ((repMat (ρ g)).map (algebraMap ℚ ℂ))
            (fun i j h => by simp [repMat, hpres g i j h]) k)) := by
      ext k
      simp only [S_C, PowerSeries.coeff_map, poincareSeries, PowerSeries.coeff_mk, map_smul,
                 map_sum, smul_eq_mul]
      exact hfinrank_eq k
    rw [hSC, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
    have hsum0 : ∑ g : G, PowerSeries.coeff n
        (Q_C * PowerSeries.mk (fun k => LinearMap.trace ℂ _
          (actOnHomog ℂ w ((repMat (ρ g)).map (algebraMap ℚ ℂ))
            (fun i j h => by simp [repMat, hpres g i j h]) k))) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      let Mg : Matrix (Fin r) (Fin r) ℂ := (repMat (ρ g)).map (algebraMap ℚ ℂ)
      have hMg_pow : Mg ^ m = 1 := by
        have hpowQ : ∀ t : ℕ, repMat (ρ g) ^ t = repMat (ρ (g ^ t)) := by
          intro t
          induction t with
          | zero => simp [repMat_one]
          | succ t ih =>
              rw [pow_succ, ih, pow_succ', map_mul, repMat_mul]
        have hmQ : repMat (ρ g) ^ m = 1 := by
          rw [hpowQ m, pow_card_eq_one, map_one, repMat_one]
        have hmap_pow : Mg ^ m = (repMat (ρ g) ^ m).map (algebraMap ℚ ℂ) := by
          clear hmQ
          induction m with
          | zero => simp
          | succ t ih =>
              rw [pow_succ, pow_succ, ih, Matrix.map_mul]
        rw [hmap_pow, hmQ]
        ext i j
        simp [Matrix.one_apply]
      obtain ⟨lam, hlam, htr_eq⟩ := trace_actOnHomog_eq_weightedEigSum hm w hw Mg hMg_pow
        (fun i j h => by simp [Mg, repMat, hpres g i j h])
      have hseries_eq : PowerSeries.mk (fun k => LinearMap.trace ℂ _
          (actOnHomog ℂ w ((repMat (ρ g)).map (algebraMap ℚ ℂ))
            (fun i j h => by simp [repMat, hpres g i j h]) k)) =
          PowerSeries.mk (weightedEigSum w lam) := by
        ext k
        simpa [PowerSeries.coeff_mk] using htr_eq k
      rw [hseries_eq]
      exact coeff_common_denom_mul_weightedEigSum_eq_zero hm w hw lam hlam (by omega)
    rw [hsum0, mul_zero]
  -- Truncate Q * poincareSeries to a polynomial P of degree < N
  let P : Polynomial ℚ := ∑ k ∈ Finset.range N,
    Polynomial.C (PowerSeries.coeff k ((Q : PowerSeries ℚ) * poincareSeries (invariantHomog w ρ))) *
      Polynomial.X ^ k
  refine ⟨P, Q, hQne, ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [hvanish n (Nat.le_of_not_lt hn)]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≠ n := by
      have := Finset.mem_range.mp hk
      omega
    simp [Ne.symm hkn]

end OMA.S_mo_427812

theorem OMA.solution : type_of% @OMA.S_mo_427812.main :=
  ⟨OMA.S_mo_427812.part1_weighted_poly, OMA.S_mo_427812.part2_invariant_rational⟩
