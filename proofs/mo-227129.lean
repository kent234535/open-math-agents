import OMAStatements.S_mo_227129
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Proof of MathOverflow 227129

We prove all three parts of `OMA.S_mo_227129.main`:
1. **Local Cohomology & Base Change Contracting Homotopy**: Over any local commutative
   ring `(A, m, k)`, lifting a `k`-basis of `im(D₁ ⊗ k)` and a complement `W` to an
   invertible `r₂ × r₂` matrix `M` over `A` yields a splitting projection `P = 1 - S * D₁`
   whose image `K'` satisfies `K' ≤ im(D₀) ⊔ m • K'`. By Nakayama's lemma, `K' ≤ im(D₀)`,
   giving an explicit matrix `Z` with `D₀ * Z + S * D₁ = 1`, which implies `MiddleExact`
   after arbitrary base change `φ : A →+* B`.
2. **Zariski Open Neighborhood Vanishing**: Applying Part 1 over `Localization.AtPrime p`
   and clearing the finitely many denominators of `Z`, `S`, and the matrix equality yields
   `g ∉ p` with `D₀ * Z' + S' * D₁ = g • 1` over `R`, giving annihilation of `H^n` by `g`
   and vanishing of cohomology after any base change inverting `g`.
3. **Strictness of the Converse**: Explicit verification on `0 → ℤ →[2] ℤ` at `ZMod 2`.
-/

namespace OMA.P_mo_227129

open OMA.S_mo_227129

/-! ### Section 1: Matrix Helpers & Part 1 (Local Contracting Homotopy) -/

private lemma mulVec_map_comp {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) (x : Fin n → A) :
    Matrix.mulVec (M.map φ) (φ ∘ x) = φ ∘ (Matrix.mulVec M x) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

private lemma middleExact_of_homotopy {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) {r₀ r₁ r₂ : ℕ}
    (D₀ : Matrix (Fin r₁) (Fin r₀) A) (D₁ : Matrix (Fin r₂) (Fin r₁) A)
    (Z : Matrix (Fin r₀) (Fin r₁) A) (S : Matrix (Fin r₁) (Fin r₂) A)
    (hhom : D₀ * Z + S * D₁ = 1) :
    MiddleExact (D₀.map φ) (D₁.map φ) := by
  intro x hx
  refine ⟨Matrix.mulVec (Z.map φ) x, ?_⟩
  have hmap : (D₀.map φ) * (Z.map φ) + (S.map φ) * (D₁.map φ) = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add (hf := map_add φ), hhom, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have h1 : Matrix.mulVec ((D₀.map φ) * (Z.map φ) + (S.map φ) * (D₁.map φ)) x = x := by
    rw [hmap, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, add_zero] at h1
  exact h1

private theorem part1_local_homotopy :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (r₀ r₁ r₂ : ℕ)
      (D₀ : Matrix (Fin r₁) (Fin r₀) A) (D₁ : Matrix (Fin r₂) (Fin r₁) A),
    D₁ * D₀ = 0 →
    MiddleExact (D₀.map (IsLocalRing.residue A)) (D₁.map (IsLocalRing.residue A)) →
    (∃ (Z : Matrix (Fin r₀) (Fin r₁) A) (S : Matrix (Fin r₁) (Fin r₂) A),
      D₀ * Z + S * D₁ = 1) ∧
    (∀ (B : Type) [CommRing B] (φ : A →+* B),
      MiddleExact (D₀.map φ) (D₁.map φ)) := by
  intro A _ _ r₀ r₁ r₂ D₀ D₁ hcomp hMid
  suffices hEx : ∃ (Z : Matrix (Fin r₀) (Fin r₁) A) (S : Matrix (Fin r₁) (Fin r₂) A),
      D₀ * Z + S * D₁ = 1 by
    rcases hEx with ⟨Z, S, hhom⟩
    exact ⟨⟨Z, S, hhom⟩, fun B _ φ => middleExact_of_homotopy φ D₀ D₁ Z S hhom⟩
  let k := IsLocalRing.ResidueField A
  let π : A →+* k := IsLocalRing.residue A
  let D₀k : Matrix (Fin r₁) (Fin r₀) k := D₀.map π
  let D₁k : Matrix (Fin r₂) (Fin r₁) k := D₁.map π
  let Q : Submodule k (Fin r₂ → k) := LinearMap.range (Matrix.mulVecLin D₁k)
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl Q
  let r : ℕ := Module.finrank k Q
  let s : ℕ := Module.finrank k W
  have hrs : r + s = r₂ := by
    have h1 := (Submodule.prodEquivOfIsCompl Q W hcompl).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
    exact h1
  let e : Fin r ⊕ Fin s ≃ Fin r₂ := finSumFinEquiv.trans (finCongr hrs)
  let bQ : Module.Basis (Fin r) k Q := Module.finBasis k Q
  let bW : Module.Basis (Fin s) k W := Module.finBasis k W
  -- Lift basis vectors of `Q` (via `D₁`) and `W` from `k` to `A`.
  have hliftQ : ∀ i : Fin r, ∃ v : Fin r₁ → A, Matrix.mulVec D₁k (π ∘ v) = (bQ i).1 := by
    intro i
    rcases (bQ i).2 with ⟨vk, hvk⟩
    have hsurj : ∀ j : Fin r₁, ∃ a : A, π a = vk j := fun j => IsLocalRing.residue_surjective (vk j)
    choose v hv using hsurj
    refine ⟨v, ?_⟩
    have hcompv : π ∘ v = vk := funext hv
    rw [hcompv]
    exact hvk
  choose v hv using hliftQ
  have hliftW : ∀ j : Fin s, ∃ w : Fin r₂ → A, π ∘ w = (bW j).1 := by
    intro j
    have hsurj : ∀ a : Fin r₂, ∃ c : A, π c = (bW j).1 a :=
      fun a => IsLocalRing.residue_surjective ((bW j).1 a)
    choose w hw using hsurj
    exact ⟨w, funext hw⟩
  choose w hw using hliftW
  -- Assemble the square `r₂ × r₂` matrix `M` over `A`.
  let M : Matrix (Fin r₂) (Fin r₂) A := fun a b =>
    match e.symm b with
    | Sum.inl i => Matrix.mulVec D₁ (v i) a
    | Sum.inr j => w j a
  -- Express `(M.map π) *ᵥ c` in terms of `bQ` and `bW`.
  have hMk_mulVec : ∀ c : Fin r₂ → k,
      Matrix.mulVec (M.map π) c =
        (∑ i : Fin r, c (e (Sum.inl i)) • (bQ i).1) +
        (∑ j : Fin s, c (e (Sum.inr j)) • (bW j).1) := by
    intro c
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [M, Equiv.symm_apply_apply]
      have h1 : π (Matrix.mulVec D₁ (v i) a) = (bQ i).1 a := by
        have h := congr_fun (mulVec_map_comp π D₁ (v i)) a
        simpa [D₁k, hv i] using h.symm
      rw [h1, mul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M, Equiv.symm_apply_apply]
      have h1 : π (w j a) = (bW j).1 a := congr_fun (hw j) a
      rw [h1, mul_comm]
  -- `M.map π` is injective on `Fin r₂ → k`, hence has nonzero determinant, so `M.det` is a unit in `A`.
  have hMk_inj : Function.Injective (Matrix.mulVecLin (M.map π)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change Matrix.mulVec (M.map π) c = 0 at hc
    rw [hMk_mulVec] at hc
    let qSum : Fin r₂ → k := ∑ i : Fin r, c (e (Sum.inl i)) • (bQ i).1
    let wSum : Fin r₂ → k := ∑ j : Fin s, c (e (Sum.inr j)) • (bW j).1
    have hqMem : qSum ∈ Q := Submodule.sum_mem Q fun i _ => Q.smul_mem _ (bQ i).2
    have hwMem : wSum ∈ W := Submodule.sum_mem W fun j _ => W.smul_mem _ (bW j).2
    have hq0 : qSum = 0 := by
      have hmem : qSum ∈ Q ⊓ W := by
        refine ⟨hqMem, ?_⟩
        have heq : qSum = -wSum := eq_neg_of_add_eq_zero_left hc
        rw [heq]
        exact W.neg_mem hwMem
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hw0 : wSum = 0 := by
      have heq : qSum + wSum = 0 := hc
      rw [hq0, zero_add] at heq
      exact heq
    have hcQ : ∀ i : Fin r, c (e (Sum.inl i)) = 0 := by
      have hlin : (∑ i : Fin r, c (e (Sum.inl i)) • bQ i) = 0 := by
        apply Subtype.ext
        simpa [qSum] using hq0
      have hzero := (Fintype.linearIndependent_iff.mp bQ.linearIndependent)
        (fun i => c (e (Sum.inl i))) hlin
      exact hzero
    have hcW : ∀ j : Fin s, c (e (Sum.inr j)) = 0 := by
      have hlin : (∑ j : Fin s, c (e (Sum.inr j)) • bW j) = 0 := by
        apply Subtype.ext
        simpa [wSum] using hw0
      have hzero := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
        (fun j => c (e (Sum.inr j))) hlin
      exact hzero
    ext b
    obtain ⟨t, rfl⟩ := e.surjective b
    cases t with
    | inl i => exact hcQ i
    | inr j => exact hcW j
  have hdet_ne : (M.map π).det ≠ 0 := by
    let eMk : (Fin r₂ → k) ≃ₗ[k] (Fin r₂ → k) :=
      LinearEquiv.ofInjectiveEndo (Matrix.mulVecLin (M.map π)) hMk_inj
    let N : Matrix (Fin r₂) (Fin r₂) k := LinearMap.toMatrix' eMk.symm.toLinearMap
    have hMN : (M.map π) * N = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        Matrix.toLin'_toMatrix']
      exact eMk.apply_symm_apply x
    have hdet1 : (M.map π).det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hdet_unit : IsUnit M.det := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : π M.det = 0 := (IsLocalRing.residue_eq_zero_iff M.det).mpr hmem
    rw [RingHom.map_det] at h0
    exact hdet_ne h0
  -- Construct `S := U * (T * M⁻¹)` and idempotent projection `P := 1 - S * D₁`.
  let Minv : Matrix (Fin r₂) (Fin r₂) A := M⁻¹
  have hMinvM : Minv * M = 1 := Matrix.nonsing_inv_mul M hdet_unit
  have hMMinv : M * Minv = 1 := Matrix.mul_nonsing_inv M hdet_unit
  let U : Matrix (Fin r₁) (Fin r) A := fun a i => v i a
  let T : Matrix (Fin r) (Fin r₂) A := fun i b => if e (Sum.inl i) = b then 1 else 0
  let S : Matrix (Fin r₁) (Fin r₂) A := U * (T * Minv)
  let P : Matrix (Fin r₁) (Fin r₁) A := 1 - S * D₁
  -- Key identity 1: `T * Minv * (D₁ * U) = 1`.
  have hD₁U : ∀ i : Fin r, Matrix.mulVec (D₁ * U) (Pi.single i 1) =
      Matrix.mulVec M (Pi.single (e (Sum.inl i)) 1) := by
    intro i
    ext a
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change ∑ k : Fin r₁, D₁ a k * v i k = M a (e (Sum.inl i))
    simp only [M, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
  have hTMDU : T * (Minv * (D₁ * U)) = 1 := by
    ext i j
    have hcol : Matrix.mulVec (Minv * (D₁ * U)) (Pi.single j 1) =
        Pi.single (e (Sum.inl j)) 1 := by
      rw [← Matrix.mulVec_mulVec, hD₁U j, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
    have hval : (Minv * (D₁ * U)) (e (Sum.inl i)) j = if i = j then 1 else 0 := by
      have h1 := congr_fun hcol (e (Sum.inl i))
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h1
      rw [h1, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e (Sum.inl i) ≠ e (Sum.inl j) := fun h => hij (Sum.inl.inj (e.injective h))
        simp [hij, hne]
    change (∑ b : Fin r₂, (if e (Sum.inl i) = b then (1 : A) else 0) *
      (Minv * (D₁ * U)) b j) = if i = j then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hval
  -- Key identity 2: `P * D₀ = D₀` and `P * P = P`.
  have hPD₀ : P * D₀ = D₀ := by
    change (1 - S * D₁) * D₀ = D₀
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hcomp, Matrix.mul_zero, sub_zero]
  have hSD₁_idem : (S * D₁) * (S * D₁) = S * D₁ := by
    calc (S * D₁) * (S * D₁)
        = U * ((T * (Minv * (D₁ * U))) * (T * Minv * D₁)) := by
            simp only [S, Matrix.mul_assoc]
      _ = U * ((1 : Matrix (Fin r) (Fin r) A) * (T * Minv * D₁)) := by rw [hTMDU]
      _ = S * D₁ := by rw [Matrix.one_mul]; simp only [S, Matrix.mul_assoc]
  have hPP : P * P = P := by
    change (1 - S * D₁) * (1 - S * D₁) = 1 - S * D₁
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hSD₁_idem, sub_self, sub_zero]
  -- Key identity 3: `D₁k *ᵥ (π ∘ (P *ᵥ x)) = 0` for all `x : Fin r₁ → A`.
  have hD₁k_P : ∀ x : Fin r₁ → A, Matrix.mulVec D₁k (π ∘ Matrix.mulVec P x) = 0 := by
    intro x
    let y : Fin r₁ → A := Matrix.mulVec P x
    let c : Fin r₂ → A := Matrix.mulVec Minv (Matrix.mulVec D₁ y)
    have hTc : Matrix.mulVec T c = 0 := by
      have h1 : Matrix.mulVec T c = Matrix.mulVec (T * (Minv * D₁) * P) x := by
        simp only [c, y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
      have h2 : T * (Minv * D₁) * P = 0 := by
        calc T * (Minv * D₁) * P
            = T * (Minv * D₁) * (1 - U * (T * Minv) * D₁) := by
                simp only [P, S, Matrix.mul_assoc]
          _ = T * (Minv * D₁) - (T * (Minv * (D₁ * U))) * (T * Minv * D₁) := by
                rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = T * (Minv * D₁) - (1 : Matrix (Fin r) (Fin r) A) * (T * Minv * D₁) := by rw [hTMDU]
          _ = 0 := by rw [Matrix.one_mul, Matrix.mul_assoc, sub_self]
      rw [h2, Matrix.zero_mulVec]
    have hcinl : ∀ i : Fin r, c (e (Sum.inl i)) = 0 := by
      intro i
      have hi := congr_fun hTc i
      simp only [Matrix.mulVec, dotProduct, T, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
      exact hi
    have hD₁y : Matrix.mulVec D₁ y = Matrix.mulVec M c := by
      calc Matrix.mulVec D₁ y
          = Matrix.mulVec (1 : Matrix (Fin r₂) (Fin r₂) A) (Matrix.mulVec D₁ y) :=
              (Matrix.one_mulVec _).symm
        _ = Matrix.mulVec (M * Minv) (Matrix.mulVec D₁ y) := by rw [hMMinv]
        _ = Matrix.mulVec M c := (Matrix.mulVec_mulVec _ _ _).symm
    have hD₁ky_eq : Matrix.mulVec D₁k (π ∘ y) =
        ∑ j : Fin s, π (c (e (Sum.inr j))) • (bW j).1 := by
      rw [mulVec_map_comp, hD₁y, ← mulVec_map_comp, hMk_mulVec]
      have hq0 : (∑ i : Fin r, (π ∘ c) (e (Sum.inl i)) • (bQ i).1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hcinl i]
      rw [hq0, zero_add]
      rfl
    have hmemQ : Matrix.mulVec D₁k (π ∘ y) ∈ Q := ⟨π ∘ y, rfl⟩
    have hmemW : Matrix.mulVec D₁k (π ∘ y) ∈ W := by
      rw [hD₁ky_eq]
      exact Submodule.sum_mem W fun j _ => W.smul_mem _ (bW j).2
    have hbot : Matrix.mulVec D₁k (π ∘ y) ∈ Q ⊓ W := ⟨hmemQ, hmemW⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  -- Nakayama's lemma on `K' = range (mulVecLin P)` inside `Fin r₁ → A`.
  let N : Submodule A (Fin r₁ → A) := LinearMap.range (Matrix.mulVecLin D₀)
  let K' : Submodule A (Fin r₁ → A) := LinearMap.range (Matrix.mulVecLin P)
  have hK'fg : K'.FG := by
    classical
    refine ⟨Finset.univ.image (fun j : Fin r₁ => Matrix.mulVec P (Pi.single j 1)), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨j, rfl⟩
      exact ⟨Pi.single j 1, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x = ∑ j : Fin r₁, x j • Pi.single j 1 := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hPx : Matrix.mulVec P x = ∑ j : Fin r₁, x j • Matrix.mulVec P (Pi.single j 1) := by
        conv_lhs => rw [hx]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul]
      rw [show Matrix.mulVecLin P x = Matrix.mulVec P x from rfl, hPx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hK'le : K' ≤ N ⊔ (IsLocalRing.maximalIdeal A) • K' := by
    rintro y ⟨x, rfl⟩
    have hy0 : Matrix.mulVec D₁k (π ∘ Matrix.mulVec P x) = 0 := hD₁k_P x
    obtain ⟨zk, hzk⟩ := hMid (π ∘ Matrix.mulVec P x) hy0
    have hliftz : ∀ i : Fin r₀, ∃ a : A, π a = zk i :=
      fun i => IsLocalRing.residue_surjective (zk i)
    choose z hz using hliftz
    have hπz : π ∘ z = zk := funext hz
    let u : Fin r₁ → A := Matrix.mulVec P x - Matrix.mulVec D₀ z
    have hu_mem : ∀ i : Fin r₁, u i ∈ IsLocalRing.maximalIdeal A := by
      intro i
      rw [← IsLocalRing.residue_eq_zero_iff]
      have h1 : π (Matrix.mulVec D₀ z i) = π (Matrix.mulVec P x i) := by
        have h := congr_fun (mulVec_map_comp π D₀ z) i
        rw [hπz, hzk] at h
        exact h.symm
      change π (Matrix.mulVec P x i - Matrix.mulVec D₀ z i) = 0
      rw [map_sub, h1, sub_self]
    have hPu : Matrix.mulVec P u = u := by
      simp only [u, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPP, hPD₀]
    have hu_decomp : u = ∑ i : Fin r₁, u i • Matrix.mulVec P (Pi.single i 1) := by
      have hu_std : u = ∑ i : Fin r₁, u i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc u = Matrix.mulVec P u := hPu.symm
        _ = Matrix.mulVec P (∑ i : Fin r₁, u i • Pi.single i 1) := by rw [← hu_std]
        _ = ∑ i : Fin r₁, u i • Matrix.mulVec P (Pi.single i 1) := by
              rw [Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul P (u i) _
    have hu_smul : u ∈ (IsLocalRing.maximalIdeal A) • K' := by
      rw [hu_decomp]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem_smul (hu_mem i) ⟨Pi.single i 1, rfl⟩
    have hy_eq : Matrix.mulVecLin P x = Matrix.mulVec D₀ z + u := by
      change Matrix.mulVec P x = Matrix.mulVec D₀ z + (Matrix.mulVec P x - Matrix.mulVec D₀ z)
      abel
    rw [hy_eq]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ hu_smul
  have hK'subN : K' ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hK'fg
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) hK'le
  -- Extract `Z` column-by-column from `K' ≤ N`.
  have hcolZ : ∀ j : Fin r₁, ∃ z : Fin r₀ → A, Matrix.mulVec D₀ z = Matrix.mulVec P (Pi.single j 1) :=
    fun j => hK'subN ⟨Pi.single j 1, rfl⟩
  choose zcol hzcol using hcolZ
  let Z : Matrix (Fin r₀) (Fin r₁) A := fun i j => zcol j i
  refine ⟨Z, S, ?_⟩
  have hD₀Z : D₀ * Z = P := by
    ext i j
    have h1 := congr_fun (hzcol j) i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at h1
    change ∑ k : Fin r₀, D₀ i k * zcol j k = P i j
    simpa [Matrix.mulVec, dotProduct] using h1
  rw [hD₀Z]
  simp [P]

/-! ### Section 2: Part 2 — Zariski Open Neighborhood Vanishing over `Spec R` -/

private theorem part2_zariski_open :
    ∀ (R : Type) [CommRing R] (p : Ideal R) [p.IsPrime] (r₀ r₁ r₂ : ℕ)
      (D₀ : Matrix (Fin r₁) (Fin r₀) R) (D₁ : Matrix (Fin r₂) (Fin r₁) R),
    D₁ * D₀ = 0 →
    MiddleExact (D₀.map (primeResidue p)) (D₁.map (primeResidue p)) →
    ∃ g : R, g ∉ p ∧
      (∀ x : Fin r₁ → R, Matrix.mulVec D₁ x = 0 →
        ∃ y : Fin r₀ → R, Matrix.mulVec D₀ y = g • x) ∧
      (∀ (B : Type) [CommRing B] (ψ : R →+* B), IsUnit (ψ g) →
        MiddleExact (D₀.map ψ) (D₁.map ψ)) := by
  intro R _ p _ r₀ r₁ r₂ D₀ D₁ hcomp hMid
  let A := Localization.AtPrime p
  let ι : R →+* A := algebraMap R A
  have hcompA : (D₁.map ι) * (D₀.map ι) = 0 := by
    rw [← Matrix.map_mul, hcomp, Matrix.map_zero _ (map_zero ι)]
  have hMidA : MiddleExact ((D₀.map ι).map (IsLocalRing.residue A))
      ((D₁.map ι).map (IsLocalRing.residue A)) := by
    simpa [Matrix.map_map, primeResidue, A, ι] using hMid
  obtain ⟨⟨Z, S, hhomA⟩, _⟩ := part1_local_homotopy A r₀ r₁ r₂ (D₀.map ι) (D₁.map ι) hcompA hMidA
  -- Clear denominators of all entries of `Z` and `S`.
  have hZden : ∀ ij : Fin r₀ × Fin r₁, ∃ (a : R) (s : p.primeCompl),
      ι s * Z ij.1 ij.2 = ι a := by
    intro ij
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl (Z ij.1 ij.2)
    exact ⟨a, s, by simpa [mul_comm, ι] using hs⟩
  choose aZ sZ hsZ using hZden
  have hSden : ∀ ij : Fin r₁ × Fin r₂, ∃ (a : R) (s : p.primeCompl),
      ι s * S ij.1 ij.2 = ι a := by
    intro ij
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl (S ij.1 ij.2)
    exact ⟨a, s, by simpa [mul_comm, ι] using hs⟩
  choose aS sS hsS using hSden
  let gZ : p.primeCompl := ∏ ij : Fin r₀ × Fin r₁, sZ ij
  let gS : p.primeCompl := ∏ ij : Fin r₁ × Fin r₂, sS ij
  let g₁ : p.primeCompl := gZ * gS
  -- Build lifted matrices `Z'` and `S'` over `R` such that `Z'.map ι = ι g₁ • Z` and `S'.map ι = ι g₁ • S`.
  have hZlift : ∀ ij : Fin r₀ × Fin r₁, ∃ b : R, ι b = ι g₁ * Z ij.1 ij.2 := by
    intro ij
    have hdvd : (sZ ij : R) ∣ (g₁ : R) := by
      change (sZ ij : R) ∣ (gZ : R) * (gS : R)
      rw [show (gZ : R) = ∏ x, (sZ x : R) from Submonoid.coe_finsetProd _ sZ Finset.univ]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun x => (sZ x : R)) (Finset.mem_univ ij)) _
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * aZ ij, ?_⟩
    rw [map_mul, ← hsZ ij, ← mul_assoc, ← map_mul, mul_comm q, ← hq]
  choose bZ hbZ using hZlift
  have hSlift : ∀ ij : Fin r₁ × Fin r₂, ∃ b : R, ι b = ι g₁ * S ij.1 ij.2 := by
    intro ij
    have hdvd : (sS ij : R) ∣ (g₁ : R) := by
      change (sS ij : R) ∣ (gZ : R) * (gS : R)
      rw [show (gS : R) = ∏ x, (sS x : R) from Submonoid.coe_finsetProd _ sS Finset.univ]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => (sS x : R)) (Finset.mem_univ ij)) _
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * aS ij, ?_⟩
    rw [map_mul, ← hsS ij, ← mul_assoc, ← map_mul, mul_comm q, ← hq]
  choose bS hbS using hSlift
  let Z' : Matrix (Fin r₀) (Fin r₁) R := fun i j => bZ (i, j)
  let S' : Matrix (Fin r₁) (Fin r₂) R := fun i j => bS (i, j)
  have hZ'map : Z'.map ι = ι g₁ • Z := by
    ext i j; exact hbZ (i, j)
  have hS'map : S'.map ι = ι g₁ • S := by
    ext i j; exact hbS (i, j)
  have heqA : (D₀ * Z' + S' * D₁).map ι = ((g₁ : R) • (1 : Matrix (Fin r₁) (Fin r₁) R)).map ι := by
    rw [Matrix.map_add (hf := map_add ι), Matrix.map_mul, Matrix.map_mul, hZ'map, hS'map,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hhomA]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  -- Clear the finitely many annihilators for the matrix equality in `R`.
  have hann : ∀ ij : Fin r₁ × Fin r₁, ∃ c : p.primeCompl,
      (c : R) * (D₀ * Z' + S' * D₁) ij.1 ij.2 =
      (c : R) * ((g₁ : R) • (1 : Matrix (Fin r₁) (Fin r₁) R)) ij.1 ij.2 := by
    intro ij
    have h1 : ι ((D₀ * Z' + S' * D₁) ij.1 ij.2) =
        ι (((g₁ : R) • (1 : Matrix (Fin r₁) (Fin r₁) R)) ij.1 ij.2) :=
      congr_fun (congr_fun heqA ij.1) ij.2
    exact (IsLocalization.eq_iff_exists p.primeCompl A).mp h1
  choose cAnn hcAnn using hann
  let h : p.primeCompl := ∏ ij : Fin r₁ × Fin r₁, cAnn ij
  let g : p.primeCompl := h * g₁
  have hhomR : D₀ * ((h : R) • Z') + ((h : R) • S') * D₁ =
      (g : R) • (1 : Matrix (Fin r₁) (Fin r₁) R) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    ext i j
    have hdvd : (cAnn (i, j) : R) ∣ (h : R) := by
      rw [show (h : R) = ∏ x, (cAnn x : R) from Submonoid.coe_finsetProd _ cAnn Finset.univ]
      exact Finset.dvd_prod_of_mem (fun x => (cAnn x : R)) (Finset.mem_univ (i, j))
    rcases hdvd with ⟨q, hq⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hq, mul_comm (cAnn (i, j) : R) q, mul_assoc, hcAnn (i, j), ← mul_assoc,
      mul_comm q (cAnn (i, j) : R), ← hq]
    simp [g, mul_assoc]
  refine ⟨(g : R), g.2, ?_, ?_⟩
  · intro x hx
    refine ⟨Matrix.mulVec ((h : R) • Z') x, ?_⟩
    have h1 := congr_arg (fun M => Matrix.mulVec M x) hhomR
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero, add_zero] at h1
    rw [h1]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · intro B _ ψ hu x hx
    rcases hu with ⟨u, hu⟩
    let ZB : Matrix (Fin r₀) (Fin r₁) B := ((h : R) • Z').map ψ
    let SB : Matrix (Fin r₁) (Fin r₂) B := ((h : R) • S').map ψ
    have hhomB : (D₀.map ψ) * ZB + SB * (D₁.map ψ) = (ψ g) • 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add (hf := map_add ψ), hhomR]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨((u⁻¹ : Bˣ) : B) • Matrix.mulVec ZB x, ?_⟩
    rw [Matrix.mulVec_smul]
    have h1 := congr_arg (fun M => Matrix.mulVec M x) hhomB
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero, add_zero] at h1
    have h2 : Matrix.mulVec ((ψ g) • (1 : Matrix (Fin r₁) (Fin r₁) B)) x = (ψ g) • x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h1, h2, smul_smul, ← hu, Units.inv_mul, one_smul]

/-! ### Section 3: Part 3 — Strictness of the Converse (`0 → ℤ →[2] ℤ`) -/

private theorem part3_converse_fails :
    ∃ (D₀ : Matrix (Fin 1) (Fin 0) ℤ) (D₁ : Matrix (Fin 1) (Fin 1) ℤ),
      D₁ * D₀ = 0 ∧
      MiddleExact D₀ D₁ ∧
      ¬ MiddleExact (D₀.map (Int.castRingHom (ZMod 2)))
          (D₁.map (Int.castRingHom (ZMod 2))) := by
  let D₀ : Matrix (Fin 1) (Fin 0) ℤ := 0
  let D₁ : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of ![![(2 : ℤ)]]
  refine ⟨D₀, D₁, ?_, ?_, ?_⟩
  · ext i j
    exact Fin.elim0 j
  · intro x hx
    refine ⟨0, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0 := congr_fun hx 0
    simp only [Matrix.mulVec, dotProduct, D₁, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.zero_apply] at h0
    have hx0 : x 0 = 0 := by omega
    simp [D₀, hx0]
  · intro hMid
    let x : Fin 1 → ZMod 2 := fun _ => 1
    have hx : Matrix.mulVec (D₁.map (Int.castRingHom (ZMod 2))) x = 0 := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [Matrix.mulVec, dotProduct, D₁, x]
      decide
    obtain ⟨y, hy⟩ := hMid x hx
    have h0 := congr_fun hy 0
    simp [Matrix.mulVec, dotProduct, D₀, x] at h0

end OMA.P_mo_227129

theorem OMA.solution : type_of% @OMA.S_mo_227129.main :=
  ⟨OMA.P_mo_227129.part1_local_homotopy,
   OMA.P_mo_227129.part2_zariski_open,
   OMA.P_mo_227129.part3_converse_fails⟩
