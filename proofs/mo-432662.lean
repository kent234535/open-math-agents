import OMAStatements.S_mo_432662
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Cast.CharZero

open OMA.S_mo_432662

/-!
### Section 1: Minor Characterization of Matrix Rank over an Arbitrary Field
-/

private lemma det_map_eq {R S α : Type*} [CommRing R] [CommRing S]
    [Fintype α] [DecidableEq α] (f : R →+* S) (M : Matrix α α R) :
    (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

private lemma det_ne_zero_of_bijective {K α : Type*} [Field K]
    [Fintype α] [DecidableEq α] (A : Matrix α α K)
    (hbij : Function.Bijective (Matrix.toLin' A)) : A.det ≠ 0 := by
  let e : (α → K) ≃ₗ[K] (α → K) := LinearEquiv.ofBijective (Matrix.toLin' A) hbij
  let B : Matrix α α K := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp [B, e, Matrix.toLin'_mul, LinearMap.comp_apply]
  intro h0
  have hdet1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at hdet1
  exact zero_ne_one hdet1

private lemma le_finrank_range_of_det_ne_zero {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K) {r : ℕ} (row : Fin r → α) (col : Fin r → β)
    (hdet : (A.submatrix row col).det ≠ 0) :
    r ≤ Module.finrank K (LinearMap.range (Matrix.toLin' A)) := by
  let v : Fin r → LinearMap.range (Matrix.toLin' A) :=
    fun j => ⟨Matrix.toLin' A (Pi.single (col j) 1), ⟨Pi.single (col j) 1, rfl⟩⟩
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ j : Fin r, c j • (Matrix.toLin' A (Pi.single (col j) 1)) = 0 := by
      simpa [v] using congrArg Subtype.val hc
    have hsub : (A.submatrix row col).mulVec c = 0 := by
      ext i
      have hi := congrFun hval (row i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at hi ⊢
      have hsingle : ∀ j : Fin r, ∑ x : β, A (row i) x * (Pi.single (col j) (1 : K) : β → K) x =
          A (row i) (col j) := by
        intro j
        rw [Finset.sum_eq_single (col j)]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp_rw [hsingle] at hi
      simpa [mul_comm] using hi
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hsub
    intro j
    exact congrFun hc0 j
  have hle := hv_lin.fintype_card_le_finrank
  simpa using hle

private lemma exists_nonzero_minor_of_finrank_range {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β K) :
    ∃ (row : Fin (Module.finrank K (LinearMap.range (Matrix.toLin' A))) → α)
      (col : Fin (Module.finrank K (LinearMap.range (Matrix.toLin' A))) → β),
      (A.submatrix row col).det ≠ 0 := by
  set r := Module.finrank K (LinearMap.range (Matrix.toLin' A)) with hr_def
  let cols : β → α → K := fun j => Matrix.toLin' A (Pi.single j 1)
  have hspan_cols : Submodule.span K (Set.range cols) = LinearMap.range (Matrix.toLin' A) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have hv : v = ∑ j : β, v j • Pi.single j (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent K (Set.range cols)
  have hs_span_range : Submodule.span K s = LinearMap.range (Matrix.toLin' A) := by
    rw [hs_span, hspan_cols]
  have hs_fin : s.Finite := (Set.finite_range cols).subset hs_sub
  let : Fintype s := hs_fin.fintype
  let b_range : Module.Basis s K (LinearMap.range (Matrix.toLin' A)) :=
    Module.Basis.mk
      (v := fun x : s => ⟨x.1, hs_span_range ▸ Submodule.subset_span x.2⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hval : ∑ x : s, c x • (x.1 : α → K) = 0 := by
          simpa using congrArg Subtype.val hc
        exact Fintype.linearIndependent_iff.mp hs_lin c hval)
      (by
        intro y _
        have hy : y.1 ∈ Submodule.span K s := by rw [hs_span_range]; exact y.2
        have hmap : Submodule.map (LinearMap.range (Matrix.toLin' A)).subtype
            (Submodule.span K (Set.range (fun x : s =>
              (⟨x.1, hs_span_range ▸ Submodule.subset_span x.2⟩ :
                LinearMap.range (Matrix.toLin' A))))) = Submodule.span K s := by
          rw [Submodule.map_span, ← Set.range_comp]
          congr 1
          ext z
          simp
        have hmem : y.1 ∈ Submodule.map (LinearMap.range (Matrix.toLin' A)).subtype
            (Submodule.span K (Set.range (fun x : s =>
              (⟨x.1, hs_span_range ▸ Submodule.subset_span x.2⟩ :
                LinearMap.range (Matrix.toLin' A))))) := by
          rw [hmap]
          exact hy
        rcases hmem with ⟨y', hy', hy'eq⟩
        have : y' = y := Subtype.ext hy'eq
        rwa [← this])
  have hcard_s : Fintype.card s = r := by
    rw [hr_def, Module.finrank_eq_card_basis b_range]
  let e_s : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hcol_ex : ∀ j : Fin r, ∃ b : β, cols b = (e_s j).1 := fun j => hs_sub (e_s j).2
  choose col hcol using hcol_ex
  let B : Matrix α (Fin r) K := A.submatrix id col
  have hB_inj : Function.Injective (Matrix.toLin' B) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ j : Fin r, c j • (e_s j).1 = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hterm : ∀ j : Fin r, c j * (e_s j).1 i = A i (col j) * c j := by
        intro j
        rw [← hcol j]
        simp only [cols, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (col j)]
        · simp [mul_comm]
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp_rw [hterm]
      exact hi
    have hlin_e : LinearIndependent K (fun j : Fin r => (e_s j).1) := hs_lin.comp e_s e_s.injective
    have hc0 := Fintype.linearIndependent_iff.mp hlin_e c hsum
    ext j
    exact hc0 j
  let rows : α → Fin r → K := fun i => B i
  have hspan_rows : Submodule.span K (Set.range rows) = ⊤ := by
    by_contra hne
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range rows))
    have hW'ne : W' ≠ ⊥ := by
      intro hbot
      apply hne
      have h1 := hW'.sup_eq_top
      rw [hbot, sup_bot_eq] at h1
      exact h1
    obtain ⟨x, hxW', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'ne
    have hex_j : ∃ j : Fin r, x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let proj : (Fin r → K) →ₗ[K] (Fin r → K) :=
      W'.subtype.comp (Submodule.projectionOnto W' (Submodule.span K (Set.range rows)) hW'.symm)
    let φ : (Fin r → K) →ₗ[K] K := (LinearMap.proj j₀).comp proj
    have hφ0 : φ ≠ 0 := by
      intro h0
      have hx_proj : proj x = x := by
        have h1 : (Submodule.projectionOnto W' (Submodule.span K (Set.range rows)) hW'.symm) x =
            ⟨x, hxW'⟩ := Submodule.projectionOnto_apply_left hW'.symm ⟨x, hxW'⟩
        change ((Submodule.projectionOnto W' (Submodule.span K (Set.range rows)) hW'.symm) x : Fin r → K) = x
        rw [h1]
      have hφx : φ x = x j₀ := by simp [φ, hx_proj]
      rw [h0, LinearMap.zero_apply] at hφx
      exact hj₀ hφx.symm
    have hφker : ∀ y ∈ Submodule.span K (Set.range rows), φ y = 0 := by
      intro y hy
      have hy_proj : proj y = 0 := by
        have h0 : (Submodule.projectionOnto W' (Submodule.span K (Set.range rows)) hW'.symm) y = 0 :=
          Submodule.projectionOnto_apply_right hW'.symm ⟨y, hy⟩
        simp [proj, h0]
      simp [φ, hy_proj]
    let v : Fin r → K := fun j => φ (Pi.single j 1)
    have hv0 : v ≠ 0 := by
      intro hv
      apply hφ0
      apply LinearMap.ext
      intro u
      have hu : u = ∑ j : Fin r, u j • Pi.single j (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hu, map_sum]
      simp [map_smul, show ∀ j, φ (Pi.single j 1) = 0 from fun j => congrFun hv j]
    have hBv : Matrix.toLin' B v = 0 := by
      ext i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hrow_eq : B i = ∑ j : Fin r, B i j • Pi.single j (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hφi : φ (B i) = 0 := hφker (B i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hrow_eq, map_sum] at hφi
      simp only [map_smul, smul_eq_mul] at hφi
      exact hφi
    exact hv0 (hB_inj (by rw [hBv, map_zero]))
  obtain ⟨t, ht_sub, ht_span, ht_lin⟩ := exists_linearIndependent K (Set.range rows)
  have ht_span_top : Submodule.span K t = ⊤ := by
    rw [ht_span, hspan_rows]
  have ht_fin : t.Finite := (Set.finite_range rows).subset ht_sub
  let : Fintype t := ht_fin.fintype
  let b_top : Module.Basis t K (Fin r → K) :=
    Module.Basis.mk ht_lin (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span_top])
  have hcard_t : Fintype.card t = r := by
    have h1 := Module.finrank_eq_card_basis b_top
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e_t : Fin r ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  have hrow_ex : ∀ i : Fin r, ∃ a : α, rows a = (e_t i).1 := fun i => ht_sub (e_t i).2
  choose row hrow using hrow_ex
  refine ⟨row, col, ?_⟩
  have hsurj : Function.Surjective (Matrix.toLin' (A.submatrix row col).transpose) := by
    rw [← LinearMap.range_eq_top]
    have hspan_e : Submodule.span K (Set.range (fun i : Fin r => (A.submatrix row col) i)) = ⊤ := by
      have : Set.range (fun i : Fin r => (A.submatrix row col) i) = t := by
        ext z
        constructor
        · rintro ⟨i, rfl⟩
          have hz : (A.submatrix row col) i = (e_t i).1 := by rw [← hrow i]; rfl
          dsimp only
          rw [hz]
          exact (e_t i).2
        · intro hz
          refine ⟨e_t.symm ⟨z, hz⟩, ?_⟩
          have h1 : (A.submatrix row col) (e_t.symm ⟨z, hz⟩) = (e_t (e_t.symm ⟨z, hz⟩)).1 := by
            rw [← hrow]; rfl
          simpa using h1
      rw [this, ht_span_top]
    rw [eq_top_iff, ← hspan_e, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hinj : Function.Injective (Matrix.toLin' (A.submatrix row col).transpose) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hdet_t : (A.submatrix row col).transpose.det ≠ 0 :=
    det_ne_zero_of_bijective (A.submatrix row col).transpose ⟨hinj, hsurj⟩
  rwa [Matrix.det_transpose] at hdet_t

private lemma finrank_range_map_eq {F K α β : Type*} [Field F] [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : F →+* K) (A : Matrix α β F) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (A.map f))) =
      Module.finrank F (LinearMap.range (Matrix.toLin' A)) := by
  apply le_antisymm
  · obtain ⟨row, col, hdet⟩ := exists_nonzero_minor_of_finrank_range (A.map f)
    have hdet' : (A.submatrix row col).det ≠ 0 := by
      intro h0
      apply hdet
      have hsub : (A.map f).submatrix row col = (A.submatrix row col).map f := rfl
      rw [hsub, det_map_eq, h0, map_zero]
    exact le_finrank_range_of_det_ne_zero A row col hdet'
  · obtain ⟨row, col, hdet⟩ := exists_nonzero_minor_of_finrank_range A
    have hdet' : ((A.map f).submatrix row col).det ≠ 0 := by
      have hsub : (A.map f).submatrix row col = (A.submatrix row col).map f := rfl
      rw [hsub, det_map_eq]
      exact (map_ne_zero f).mpr hdet
    exact le_finrank_range_of_det_ne_zero (A.map f) row col hdet'

private lemma finrank_range_int_eq_of_ringChar_eq {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℤ) (k₁ k₂ : Type) [Field k₁] [Field k₂]
    (hchar : ringChar k₁ = ringChar k₂) :
    Module.finrank k₁ (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom k₁)))) =
      Module.finrank k₂ (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom k₂)))) := by
  by_cases hp : ringChar k₁ = 0
  · have hp₂ : ringChar k₂ = 0 := hchar ▸ hp
    have : CharP k₁ 0 := hp ▸ ⟨ringChar.spec k₁⟩
    have : CharP k₂ 0 := hp₂ ▸ ⟨ringChar.spec k₂⟩
    have : CharZero k₁ := CharP.charP_to_charZero k₁
    have : CharZero k₂ := CharP.charP_to_charZero k₂
    have h1 : A.map (Int.castRingHom k₁) = (A.map (Int.castRingHom ℚ)).map (Rat.castHom k₁) := by
      ext i j
      simp
    have h2 : A.map (Int.castRingHom k₂) = (A.map (Int.castRingHom ℚ)).map (Rat.castHom k₂) := by
      ext i j
      simp
    rw [h1, h2, finrank_range_map_eq, finrank_range_map_eq]
  · set p := ringChar k₁ with hp_def
    have : NeZero p := ⟨hp⟩
    have : CharP k₁ p := ⟨ringChar.spec k₁⟩
    have : CharP k₂ p := by rw [hchar]; exact ⟨ringChar.spec k₂⟩
    have : Fact p.Prime := CharP.char_is_prime_of_pos k₁ p
    let f₁ : ZMod p →+* k₁ := ZMod.castHom (dvd_refl p) k₁
    let f₂ : ZMod p →+* k₂ := ZMod.castHom (dvd_refl p) k₂
    have h1 : A.map (Int.castRingHom k₁) = (A.map (Int.castRingHom (ZMod p))).map f₁ := by
      ext i j
      simp [f₁]
    have h2 : A.map (Int.castRingHom k₂) = (A.map (Int.castRingHom (ZMod p))).map f₂ := by
      ext i j
      simp [f₂]
    rw [h1, h2]
    exact (finrank_range_map_eq f₁ (A.map (Int.castRingHom (ZMod p)))).trans
      (finrank_range_map_eq f₂ (A.map (Int.castRingHom (ZMod p)))).symm

private lemma finrank_range_int_le_rat {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℤ) (k : Type) [Field k] :
    Module.finrank k (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom k)))) ≤
      Module.finrank ℚ (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom ℚ)))) := by
  obtain ⟨row, col, hdet⟩ :=
    exists_nonzero_minor_of_finrank_range (A.map (Int.castRingHom k))
  have hdetZ : (A.submatrix row col).det ≠ 0 := by
    intro h0
    apply hdet
    have hsub : (A.map (Int.castRingHom k)).submatrix row col =
        (A.submatrix row col).map (Int.castRingHom k) := rfl
    rw [hsub, det_map_eq, h0, map_zero]
  have hdetQ : ((A.map (Int.castRingHom ℚ)).submatrix row col).det ≠ 0 := by
    have hsub : (A.map (Int.castRingHom ℚ)).submatrix row col =
        (A.submatrix row col).map (Int.castRingHom ℚ) := rfl
    rw [hsub, det_map_eq]
    simpa using hdetZ
  exact le_finrank_range_of_det_ne_zero (A.map (Int.castRingHom ℚ)) row col hdetQ

private lemma exists_threshold_finrank_range_int {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℤ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], ringChar k = 0 ∨ N < ringChar k →
      Module.finrank k (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom k)))) =
        Module.finrank ℚ (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom ℚ)))) := by
  obtain ⟨row, col, hdetQ⟩ :=
    exists_nonzero_minor_of_finrank_range (A.map (Int.castRingHom ℚ))
  let d : ℤ := (A.submatrix row col).det
  have hd0 : d ≠ 0 := by
    intro h0
    apply hdetQ
    have hsub : (A.map (Int.castRingHom ℚ)).submatrix row col =
        (A.submatrix row col).map (Int.castRingHom ℚ) := rfl
    rw [hsub, det_map_eq]
    simpa [d] using h0
  refine ⟨d.natAbs, fun k _ hk => ?_⟩
  apply le_antisymm (finrank_range_int_le_rat A k)
  have hdetk : ((A.map (Int.castRingHom k)).submatrix row col).det ≠ 0 := by
    have hsub : (A.map (Int.castRingHom k)).submatrix row col =
        (A.submatrix row col).map (Int.castRingHom k) := rfl
    rw [hsub, det_map_eq]
    change (d : k) ≠ 0
    rcases hk with h0 | hgt
    · have : CharP k 0 := h0 ▸ ⟨ringChar.spec k⟩
      have : CharZero k := CharP.charP_to_charZero k
      exact Int.cast_ne_zero.mpr hd0
    · intro hdk
      have : CharP k (ringChar k) := ⟨ringChar.spec k⟩
      have hdvd : (ringChar k : ℤ) ∣ d := (CharP.intCast_eq_zero_iff k (ringChar k) d).mp hdk
      have hdvd_nat : ringChar k ∣ d.natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
      have hle : ringChar k ≤ d.natAbs := Nat.le_of_dvd hpos hdvd_nat
      omega
  exact le_finrank_range_of_det_ne_zero (A.map (Int.castRingHom k)) row col hdetk

/-!
### Section 2: Cohomology Dimension Formula, Invariance, Euler Characteristic, and Semicontinuity
-/

private lemma coboundaries_le_cocycles (k : Type) [Field k] (C : IntegralCochainComplex) (i : ℕ) :
    coboundaries k C i ≤ cocycles k C i := by
  cases i with
  | zero => exact bot_le
  | succ j =>
    rintro _ ⟨v, rfl⟩
    change diffMap k C (j + 1) (diffMap k C j v) = 0
    simp only [diffMap, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    have hmul : (C.diff (j + 1)).map (Int.castRingHom k) * (C.diff j).map (Int.castRingHom k) = 0 := by
      rw [← Matrix.map_mul, C.diff_comp j]; simp
    rw [hmul, Matrix.zero_mulVec]

private lemma finrank_cohomology_add (k : Type) [Field k] (C : IntegralCochainComplex) (i : ℕ) :
    Module.finrank k (Cohomology k C i) + Module.finrank k (coboundaries k C i) +
      Module.finrank k (LinearMap.range (diffMap k C i)) = C.rank i := by
  have hle : coboundaries k C i ≤ cocycles k C i := coboundaries_le_cocycles k C i
  have hquot := Submodule.finrank_quotient_add_finrank
    ((coboundaries k C i).comap (cocycles k C i).subtype)
  have hcomap : Module.finrank k ((coboundaries k C i).comap (cocycles k C i).subtype) =
      Module.finrank k (coboundaries k C i) := by
    let φ := (cocycles k C i).subtype.comp
      ((coboundaries k C i).comap (cocycles k C i).subtype).subtype
    have hφ_inj : Function.Injective φ :=
      (cocycles k C i).injective_subtype.comp Subtype.val_injective
    have hrange : LinearMap.range φ = coboundaries k C i := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨⟨x, hle hx⟩, hx⟩, rfl⟩
    exact (LinearEquiv.ofInjective φ hφ_inj).finrank_eq.trans
      (congrArg (fun S : Submodule k (Fin (C.rank i) → k) => Module.finrank k S) hrange)
  have hrn := LinearMap.finrank_range_add_finrank_ker (diffMap k C i)
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank k (Cohomology k C i) +
    Module.finrank k ((coboundaries k C i).comap (cocycles k C i).subtype) =
    Module.finrank k (cocycles k C i) at hquot
  rw [hcomap] at hquot
  change Module.finrank k (LinearMap.range (diffMap k C i)) +
    Module.finrank k (cocycles k C i) = C.rank i at hrn
  omega

private lemma finrank_coboundaries_zero (k : Type) [Field k] (C : IntegralCochainComplex) :
    Module.finrank k (coboundaries k C 0) = 0 := by
  have : Subsingleton (coboundaries k C 0) :=
    ⟨fun a b => Subtype.ext (by
      have ha : a.1 = 0 := a.2
      have hb : b.1 = 0 := b.2
      rw [ha, hb])⟩
  exact Module.finrank_zero_of_subsingleton

private lemma cohom_eq_of_ringChar_eq (C : IntegralCochainComplex) (k₁ k₂ : Type)
    [Field k₁] [Field k₂] (hchar : ringChar k₁ = ringChar k₂) (i : ℕ) :
    Module.finrank k₁ (Cohomology k₁ C i) = Module.finrank k₂ (Cohomology k₂ C i) := by
  have ha₁ := finrank_cohomology_add k₁ C i
  have ha₂ := finrank_cohomology_add k₂ C i
  have h1 : Module.finrank k₁ (LinearMap.range (diffMap k₁ C i)) =
      Module.finrank k₂ (LinearMap.range (diffMap k₂ C i)) :=
    finrank_range_int_eq_of_ringChar_eq (C.diff i) k₁ k₂ hchar
  have h2 : Module.finrank k₁ (coboundaries k₁ C i) = Module.finrank k₂ (coboundaries k₂ C i) := by
    cases i with
    | zero => simp [finrank_coboundaries_zero]
    | succ j =>
      exact finrank_range_int_eq_of_ringChar_eq (C.diff j) k₁ k₂ hchar
  omega

private lemma euler_char_eq (C : IntegralCochainComplex) (k : Type) [Field k] :
    ∑ i ∈ Finset.range (C.bound + 1),
      (-1 : ℤ) ^ i * (Module.finrank k (Cohomology k C i) : ℤ) =
    ∑ i ∈ Finset.range (C.bound + 1),
      (-1 : ℤ) ^ i * (C.rank i : ℤ) := by
  let rk : ℕ → ℤ := fun i => (Module.finrank k (LinearMap.range (diffMap k C i)) : ℤ)
  have hstep : ∀ i : ℕ,
      (Module.finrank k (Cohomology k C i) : ℤ) =
        (C.rank i : ℤ) - rk i - (if i = 0 then 0 else rk (i - 1)) := by
    intro i
    have h := finrank_cohomology_add k C i
    cases i with
    | zero =>
      have hbot : Module.finrank k (coboundaries k C 0) = 0 := finrank_coboundaries_zero k C
      rw [hbot, add_zero] at h
      simp only [↓reduceIte, sub_zero, rk]
      omega
    | succ j =>
      have hcb : Module.finrank k (coboundaries k C (j + 1)) =
          Module.finrank k (LinearMap.range (diffMap k C j)) := rfl
      rw [hcb] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, rk]
      omega
  have hbound : rk C.bound = 0 := by
    have h0 : C.rank (C.bound + 1) = 0 := C.rank_eq_zero (C.bound + 1) (Nat.lt_succ_self _)
    have : Subsingleton (Fin (C.rank (C.bound + 1)) → k) := by
      rw [h0]; infer_instance
    have : Subsingleton (LinearMap.range (diffMap k C C.bound)) := inferInstance
    simp [rk, Module.finrank_zero_of_subsingleton]
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (rk i + (if i = 0 then 0 else rk (i - 1))) =
      (-1 : ℤ) ^ n * rk n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hsum : ∑ i ∈ Finset.range (C.bound + 1),
      (-1 : ℤ) ^ i * (Module.finrank k (Cohomology k C i) : ℤ) =
    (∑ i ∈ Finset.range (C.bound + 1), (-1 : ℤ) ^ i * (C.rank i : ℤ)) -
    (∑ i ∈ Finset.range (C.bound + 1),
      (-1 : ℤ) ^ i * (rk i + (if i = 0 then 0 else rk (i - 1)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hstep i]
    ring
  rw [hsum, htele C.bound, hbound, mul_zero, sub_zero]

private lemma cohom_semicontinuous (C : IntegralCochainComplex) (k : Type) [Field k] (i : ℕ) :
    Module.finrank ℚ (Cohomology ℚ C i) ≤ Module.finrank k (Cohomology k C i) := by
  have hk := finrank_cohomology_add k C i
  have hQ := finrank_cohomology_add ℚ C i
  have h1 : Module.finrank k (LinearMap.range (diffMap k C i)) ≤
      Module.finrank ℚ (LinearMap.range (diffMap ℚ C i)) :=
    finrank_range_int_le_rat (C.diff i) k
  have h2 : Module.finrank k (coboundaries k C i) ≤ Module.finrank ℚ (coboundaries ℚ C i) := by
    cases i with
    | zero => simp [finrank_coboundaries_zero]
    | succ j => exact finrank_range_int_le_rat (C.diff j) k
  omega

private lemma exists_generic_char0_stability (C : IntegralCochainComplex) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], ringChar k = 0 ∨ N < ringChar k →
      ∀ i, Module.finrank k (Cohomology k C i) = Module.finrank ℚ (Cohomology ℚ C i) := by
  have hex : ∀ i : ℕ, ∃ N : ℕ, ∀ (k : Type) [Field k], ringChar k = 0 ∨ N < ringChar k →
      Module.finrank k (LinearMap.range (diffMap k C i)) =
        Module.finrank ℚ (LinearMap.range (diffMap ℚ C i)) :=
    fun i => exists_threshold_finrank_range_int (C.diff i)
  choose Nf hNf using hex
  let N : ℕ := ∑ j ∈ Finset.range (C.bound + 1), Nf j
  refine ⟨N, fun k _ hk i => ?_⟩
  by_cases hi : i ≤ C.bound
  · have hrank_eq : ∀ j ≤ C.bound,
        Module.finrank k (LinearMap.range (diffMap k C j)) =
          Module.finrank ℚ (LinearMap.range (diffMap ℚ C j)) := by
      intro j hj
      apply hNf j k
      rcases hk with h0 | hgt
      · exact Or.inl h0
      · right
        have hle : Nf j ≤ N :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        omega
    have hk_add := finrank_cohomology_add k C i
    have hQ_add := finrank_cohomology_add ℚ C i
    have h1 := hrank_eq i hi
    have h2 : Module.finrank k (coboundaries k C i) = Module.finrank ℚ (coboundaries ℚ C i) := by
      cases i with
      | zero => simp [finrank_coboundaries_zero]
      | succ j => exact hrank_eq j (Nat.le_of_succ_le hi)
    omega
  · have h0 : C.rank i = 0 := C.rank_eq_zero i (Nat.lt_of_not_ge hi)
    have hk_add := finrank_cohomology_add k C i
    have hQ_add := finrank_cohomology_add ℚ C i
    omega

/-!
### Section 3: Explicit `SL_3/B` Flag-Variety Cohomology and Mumford Witnesses
-/

private lemma flag_finrank_add (k : Type) [Field k] (a m : ℕ) (w : ℕ × ℕ × ℕ) :
    (Module.finrank k (FlagH1 k a m w) +
      Module.finrank k (LinearMap.range (flagIncidenceMap k a m w)) =
        (weightBasis (a - 1) (m + 1) w).card) ∧
    (Module.finrank k (FlagH2 k a m w) +
      Module.finrank k (LinearMap.range (flagIncidenceMap k a m w)) =
        (weightBasis a m w).card) := by
  constructor
  · have hrn := LinearMap.finrank_range_add_finrank_ker (flagIncidenceMap k a m w)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    rw [add_comm]
    exact hrn
  · have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (flagIncidenceMap k a m w))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hq
    exact hq

private lemma flag_cohom_eq_of_ringChar_eq (a m : ℕ) (w : ℕ × ℕ × ℕ)
    (k₁ k₂ : Type) [Field k₁] [Field k₂] (hchar : ringChar k₁ = ringChar k₂) :
    Module.finrank k₁ (FlagH1 k₁ a m w) = Module.finrank k₂ (FlagH1 k₂ a m w) ∧
    Module.finrank k₁ (FlagH2 k₁ a m w) = Module.finrank k₂ (FlagH2 k₂ a m w) := by
  let M : Matrix (weightBasis a m w) (weightBasis (a - 1) (m + 1) w) ℤ :=
    fun t s => incidenceEntry s.1 t.1
  have h1 : flagIncidenceMap k₁ a m w = Matrix.toLin' (M.map (Int.castRingHom k₁)) := rfl
  have h2 : flagIncidenceMap k₂ a m w = Matrix.toLin' (M.map (Int.castRingHom k₂)) := rfl
  have hrk := finrank_range_int_eq_of_ringChar_eq M k₁ k₂ hchar
  rw [← h1, ← h2] at hrk
  rcases flag_finrank_add k₁ a m w with ⟨ha₁, hb₁⟩
  rcases flag_finrank_add k₂ a m w with ⟨ha₂, hb₂⟩
  omega

private lemma finrank_range_submatrix_equiv {K α β α' β' : Type*} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
    (A : Matrix α β K) (eα : α' ≃ α) (eβ : β' ≃ β) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (A.submatrix eα eβ))) =
      Module.finrank K (LinearMap.range (Matrix.toLin' A)) := by
  apply le_antisymm
  · obtain ⟨row, col, hdet⟩ := exists_nonzero_minor_of_finrank_range (A.submatrix eα eβ)
    exact le_finrank_range_of_det_ne_zero A (eα ∘ row) (eβ ∘ col) hdet
  · obtain ⟨row, col, hdet⟩ := exists_nonzero_minor_of_finrank_range A
    have hdet' : ((A.submatrix eα eβ).submatrix (eα.symm ∘ row) (eβ.symm ∘ col)).det ≠ 0 := by
      have heq : (A.submatrix eα eβ).submatrix (eα.symm ∘ row) (eβ.symm ∘ col) =
          A.submatrix row col := by
        ext i j
        simp
      rwa [heq]
    exact le_finrank_range_of_det_ne_zero (A.submatrix eα eβ) (eα.symm ∘ row) (eβ.symm ∘ col) hdet'

private lemma square_prime_jump {n : ℕ} {p : ℕ} (hp : Nat.Prime p)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hdet : A.det = p ∨ A.det = -(p : ℤ))
    (row col : Fin n → Fin (n + 1))
    (hminor : (A.submatrix row col).det = 1 ∨ (A.submatrix row col).det = -1)
    (k : Type) [Field k] :
    (ringChar k = p →
      Module.finrank k (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom k)))) = n) ∧
    (ringChar k ≠ p →
      Module.finrank k (LinearMap.range (Matrix.toLin' (A.map (Int.castRingHom k)))) = n + 1) := by
  let Ak : Matrix (Fin (n + 1)) (Fin (n + 1)) k := A.map (Int.castRingHom k)
  have hdet_k : Ak.det = (A.det : k) := det_map_eq (Int.castRingHom k) A
  have hminor_k : (Ak.submatrix row col).det ≠ 0 := by
    have hsub : Ak.submatrix row col = (A.submatrix row col).map (Int.castRingHom k) := rfl
    rw [hsub, det_map_eq]
    rcases hminor with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp
  have hge : n ≤ Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) :=
    le_finrank_range_of_det_ne_zero Ak row col hminor_k
  have hle : Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) ≤ n + 1 := by
    have h1 := Submodule.finrank_le (LinearMap.range (Matrix.toLin' Ak))
    simpa [Module.finrank_fin_fun] using h1
  constructor
  · intro hchar
    have hp0 : (p : k) = 0 := by
      have : CharP k p := by rw [← hchar]; exact ⟨ringChar.spec k⟩
      exact CharP.cast_eq_zero k p
    have hdet0 : Ak.det = 0 := by
      rw [hdet_k]
      rcases hdet with h | h
      · rw [h]; simpa using hp0
      · rw [h]; simp [hp0]
    have hlt : Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) < n + 1 := by
      by_contra hnot
      have heq : Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) = n + 1 := by omega
      have htop : LinearMap.range (Matrix.toLin' Ak) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using heq)
      have hsurj : Function.Surjective (Matrix.toLin' Ak) := LinearMap.range_eq_top.mp htop
      have hinj : Function.Injective (Matrix.toLin' Ak) :=
        LinearMap.injective_iff_surjective.mpr hsurj
      exact det_ne_zero_of_bijective Ak ⟨hinj, hsurj⟩ hdet0
    change Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) = n
    omega
  · intro hchar
    have hp_ne : (p : k) ≠ 0 := by
      intro hp0
      have hdvd : ringChar k ∣ p := (ringChar.spec k p).mp hp0
      rcases hp.eq_one_or_self_of_dvd (ringChar k) hdvd with h1 | hpeq
      · have h0 : (1 : k) = 0 := by
          have := (ringChar.spec k 1).mpr (by rw [h1])
          simp at this
        exact one_ne_zero h0
      · exact hchar hpeq
    have hdet_ne : Ak.det ≠ 0 := by
      rw [hdet_k]
      rcases hdet with h | h
      · rw [h]; simpa using hp_ne
      · rw [h]; simp [hp_ne]
    have hge' : n + 1 ≤ Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) :=
      le_finrank_range_of_det_ne_zero Ak id id (by simpa using hdet_ne)
    change Module.finrank k (LinearMap.range (Matrix.toLin' Ak)) = n + 1
    omega

/-!
#### Witness 1: Mumford's Characteristic-2 Jump on `SL_3/B` for `O(2, -4)` at weight `(2, 2, 2)`
-/

private def s2List : Fin 3 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0 => ((0, 0, 1), (2, 2, 1))
  | 1 => ((0, 1, 0), (2, 1, 2))
  | 2 => ((1, 0, 0), (1, 2, 2))

private def t2List : Fin 3 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0 => ((0, 1, 1), (2, 1, 1))
  | 1 => ((1, 0, 1), (1, 2, 1))
  | 2 => ((1, 1, 0), (1, 1, 2))

private lemma s2_mem : ∀ j : Fin 3, s2List j ∈ weightBasis 1 5 (2, 2, 2) := by decide
private lemma t2_mem : ∀ i : Fin 3, t2List i ∈ weightBasis 2 4 (2, 2, 2) := by decide
private lemma s2_card : (weightBasis 1 5 (2, 2, 2)).card = 3 := by decide
private lemma t2_card : (weightBasis 2 4 (2, 2, 2)).card = 3 := by decide
private lemma s2_inj :
    Function.Injective (fun j : Fin 3 => (⟨s2List j, s2_mem j⟩ : weightBasis 1 5 (2, 2, 2))) := by
  decide
private lemma t2_inj :
    Function.Injective (fun i : Fin 3 => (⟨t2List i, t2_mem i⟩ : weightBasis 2 4 (2, 2, 2))) := by
  decide

private def M2 : Matrix (Fin 3) (Fin 3) ℤ := fun i j => incidenceEntry (s2List j) (t2List i)

private lemma M2_det : M2.det = -2 := by
  simp [M2, Matrix.det_fin_three, s2List, t2List, incidenceEntry]

private lemma M2_minor_det :
    (M2.submatrix (fun i : Fin 2 => i.succ) (fun j : Fin 2 => j.succ)).det = -1 := by
  simp [M2, Matrix.det_fin_two, s2List, t2List, incidenceEntry]

private lemma mumford_char2_witness (k : Type) [Field k] :
    (ringChar k = 2 →
      Module.finrank k (FlagH1 k 2 4 (2, 2, 2)) = 1 ∧
      Module.finrank k (FlagH2 k 2 4 (2, 2, 2)) = 1) ∧
    (ringChar k ≠ 2 →
      Module.finrank k (FlagH1 k 2 4 (2, 2, 2)) = 0 ∧
      Module.finrank k (FlagH2 k 2 4 (2, 2, 2)) = 0) := by
  let eS : Fin 3 ≃ weightBasis 1 5 (2, 2, 2) :=
    Equiv.ofBijective (fun j => ⟨s2List j, s2_mem j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨s2_inj, by simp [s2_card]⟩)
  let eT : Fin 3 ≃ weightBasis 2 4 (2, 2, 2) :=
    Equiv.ofBijective (fun i => ⟨t2List i, t2_mem i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨t2_inj, by simp [t2_card]⟩)
  let Mfull : Matrix (weightBasis 2 4 (2, 2, 2)) (weightBasis 1 5 (2, 2, 2)) k :=
    fun t s => (incidenceEntry s.1 t.1 : k)
  have hsub : Mfull.submatrix eT eS = M2.map (Int.castRingHom k) := by
    ext i j
    rfl
  have hrk_eq : Module.finrank k (LinearMap.range (flagIncidenceMap k 2 4 (2, 2, 2))) =
      Module.finrank k (LinearMap.range (Matrix.toLin' (M2.map (Int.castRingHom k)))) := by
    rw [← hsub]
    exact (finrank_range_submatrix_equiv Mfull eT eS).symm
  have hjump := square_prime_jump Nat.prime_two M2 (Or.inr M2_det)
    (fun i : Fin 2 => i.succ) (fun j : Fin 2 => j.succ) (Or.inr M2_minor_det) k
  rcases flag_finrank_add k 2 4 (2, 2, 2) with ⟨ha, hb⟩
  rw [s2_card, hrk_eq] at ha
  rw [t2_card, hrk_eq] at hb
  constructor
  · intro h2
    have hr := hjump.1 h2
    rw [hr] at ha hb
    exact ⟨by omega, by omega⟩
  · intro hne2
    have hr := hjump.2 hne2
    rw [hr] at ha hb
    exact ⟨by omega, by omega⟩

/-!
#### Witness 2: Characteristic-3 Jump on `SL_3/B` for `O(3, -5)` at weight `(2, 3, 3)`
-/

private def s3List : Fin 5 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0 => ((0, 0, 2), (2, 3, 1))
  | 1 => ((0, 1, 1), (2, 2, 2))
  | 2 => ((0, 2, 0), (2, 1, 3))
  | 3 => ((1, 0, 1), (1, 3, 2))
  | 4 => ((1, 1, 0), (1, 2, 3))

private def t3List : Fin 5 → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0 => ((0, 1, 2), (2, 2, 1))
  | 1 => ((0, 2, 1), (2, 1, 2))
  | 2 => ((1, 0, 2), (1, 3, 1))
  | 3 => ((1, 1, 1), (1, 2, 2))
  | 4 => ((1, 2, 0), (1, 1, 3))

private lemma s3_mem : ∀ j : Fin 5, s3List j ∈ weightBasis 2 6 (2, 3, 3) := by decide
private lemma t3_mem : ∀ i : Fin 5, t3List i ∈ weightBasis 3 5 (2, 3, 3) := by decide
private lemma s3_card : (weightBasis 2 6 (2, 3, 3)).card = 5 := by decide
private lemma t3_card : (weightBasis 3 5 (2, 3, 3)).card = 5 := by decide
private lemma s3_inj :
    Function.Injective (fun j : Fin 5 => (⟨s3List j, s3_mem j⟩ : weightBasis 2 6 (2, 3, 3))) := by
  decide
private lemma t3_inj :
    Function.Injective (fun i : Fin 5 => (⟨t3List i, t3_mem i⟩ : weightBasis 3 5 (2, 3, 3))) := by
  decide

private def M3 : Matrix (Fin 5) (Fin 5) ℤ := fun i j => incidenceEntry (s3List j) (t3List i)

private def row3 : Fin 4 → Fin 5
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4

private def col3 : Fin 4 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4

private lemma M3_det : M3.det = 3 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  decide

private lemma M3_minor_det : (M3.submatrix row3 col3).det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  decide

private lemma char3_witness (k : Type) [Field k] :
    (ringChar k = 3 →
      Module.finrank k (FlagH1 k 3 5 (2, 3, 3)) = 1 ∧
      Module.finrank k (FlagH2 k 3 5 (2, 3, 3)) = 1) ∧
    (ringChar k ≠ 3 →
      Module.finrank k (FlagH1 k 3 5 (2, 3, 3)) = 0 ∧
      Module.finrank k (FlagH2 k 3 5 (2, 3, 3)) = 0) := by
  let eS : Fin 5 ≃ weightBasis 2 6 (2, 3, 3) :=
    Equiv.ofBijective (fun j => ⟨s3List j, s3_mem j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨s3_inj, by simp [s3_card]⟩)
  let eT : Fin 5 ≃ weightBasis 3 5 (2, 3, 3) :=
    Equiv.ofBijective (fun i => ⟨t3List i, t3_mem i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨t3_inj, by simp [t3_card]⟩)
  let Mfull : Matrix (weightBasis 3 5 (2, 3, 3)) (weightBasis 2 6 (2, 3, 3)) k :=
    fun t s => (incidenceEntry s.1 t.1 : k)
  have hsub : Mfull.submatrix eT eS = M3.map (Int.castRingHom k) := by
    ext i j
    rfl
  have hrk_eq : Module.finrank k (LinearMap.range (flagIncidenceMap k 3 5 (2, 3, 3))) =
      Module.finrank k (LinearMap.range (Matrix.toLin' (M3.map (Int.castRingHom k)))) := by
    rw [← hsub]
    exact (finrank_range_submatrix_equiv Mfull eT eS).symm
  have hjump := square_prime_jump Nat.prime_three M3 (Or.inl M3_det)
    row3 col3 (Or.inr M3_minor_det) k
  rcases flag_finrank_add k 3 5 (2, 3, 3) with ⟨ha, hb⟩
  rw [s3_card, hrk_eq] at ha
  rw [t3_card, hrk_eq] at hb
  constructor
  · intro h3
    have hr := hjump.1 h3
    rw [hr] at ha hb
    exact ⟨by omega, by omega⟩
  · intro hne3
    have hr := hjump.2 hne3
    rw [hr] at ha hb
    exact ⟨by omega, by omega⟩

/-!
### Section 4: Assembly of `OMA.solution`
-/

theorem OMA.solution : type_of% @OMA.S_mo_432662.main :=
  ⟨fun C k₁ k₂ _ _ hchar i => cohom_eq_of_ringChar_eq C k₁ k₂ hchar i,
   fun C k _ => euler_char_eq C k,
   fun C => ⟨fun k _ i => cohom_semicontinuous C k i, exists_generic_char0_stability C⟩,
   fun a m w k₁ k₂ _ _ hchar => flag_cohom_eq_of_ringChar_eq a m w k₁ k₂ hchar,
   fun k _ => mumford_char2_witness k,
   fun k _ => char3_witness k⟩
