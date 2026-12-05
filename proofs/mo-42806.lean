import OMAStatements.S_mo_42806

/-!
# Proof for MathOverflow 42806

Given any finite collection `C ⊂ ℝⁿ` spanning a `d`-dimensional subspace `V`,
chooses a `d`-tuple from `C` maximizing the determinant of coordinates in a basis of `V`.
By Cramer's rule, every `y ∈ C` lies in the `[-1, 1]`-cube spanned by those `d` vectors,
yielding the uniform error factor `d`.
-/

open Matrix

/-- Every finite set `C ⊂ ℝⁿ` admits a subset `I ⊆ C` of cardinality at most `dim(span C)`
controlling inner-product perturbations on all of `C` up to a factor of `dim(span C)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  classical
  intro n C
  let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (C : Set (Fin n → ℝ))
  let d : ℕ := Module.finrank ℝ V
  by_cases hd : d = 0
  · refine ⟨∅, Finset.empty_subset C, by simp, ?_⟩
    intro x x' α hα _ y hy
    have hyV : y ∈ V := Submodule.subset_span hy
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hd
    rw [hbot, Submodule.mem_bot] at hyV
    simp only [hyV, zero_dotProduct, sub_self, abs_zero]
    positivity
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
      exists_linearIndependent ℝ (C : Set (Fin n → ℝ))
    have ht_fin : t.Finite := C.finite_toSet.subset ht_sub
    let : Fintype t := ht_fin.fintype
    let tV : t → V := fun u => ⟨u.1, Submodule.subset_span (ht_sub u.2)⟩
    have htV_li : LinearIndependent ℝ tV := by
      have hcomp : ((Subtype.val : V → Fin n → ℝ) ∘ tV) = ((↑) : t → Fin n → ℝ) := rfl
      refine LinearIndependent.of_comp V.subtype ?_
      simpa [hcomp] using ht_li
    have htV_span : ⊤ ≤ Submodule.span ℝ (Set.range tV) := by
      rintro ⟨v, hv⟩ _
      have hv_t : v ∈ Submodule.span ℝ t := by rwa [ht_span]
      have himg : Submodule.map V.subtype (Submodule.span ℝ (Set.range tV)) = Submodule.span ℝ t := by
        rw [Submodule.map_span, ← Set.range_comp]
        congr 1
        ext z
        simp [tV]
      have hv_map : v ∈ Submodule.map V.subtype (Submodule.span ℝ (Set.range tV)) := by
        rwa [himg]
      obtain ⟨w, hw, hweq⟩ := hv_map
      have hw_eq : w = ⟨v, hv⟩ := Subtype.ext hweq
      rwa [hw_eq] at hw
    let b_t : Module.Basis t ℝ V := Module.Basis.mk htV_li htV_span
    have hcard_t : Fintype.card t = d := (Module.finrank_eq_card_basis b_t).symm
    let e_t : Fin d ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
    let b : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
    let coord : C → (Fin d → ℝ) := fun u => b.repr ⟨u.1, Submodule.subset_span u.2⟩
    let mat : (Fin d → C) → Matrix (Fin d) (Fin d) ℝ := fun f =>
      Matrix.of fun i j => coord (f j) i
    let vol : (Fin d → C) → ℝ := fun f => |(mat f).det|
    have hC_ne : C.Nonempty := by
      by_contra hC_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
      have hd0 : d = 0 := by simp [d, V, hC_empty]
      exact hd hd0
    have : Nonempty C := hC_ne.coe_sort
    obtain ⟨f₀, -, hf₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin d → C)) vol Finset.univ_nonempty
    let g : Fin d → C := fun j => ⟨(e_t j).1, ht_sub (e_t j).2⟩
    have hg_det : (mat g).det ≠ 0 := by
      intro hdet0
      obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hrepr : b.repr (∑ j : Fin d, c j • (⟨(g j).1, Submodule.subset_span (g j).2⟩ : V)) = 0 := by
        ext i
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        have hi := congrFun hc_mul i
        have hstep : ∀ j : Fin d,
            (b.repr (c j • (⟨(g j).1, Submodule.subset_span (g j).2⟩ : V))) i =
              mat g i j * c j := fun j => by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
        simp_rw [hstep]
        simpa [Matrix.mulVec, dotProduct] using hi
      have hsum0 : (∑ j : Fin d, c j • (⟨(g j).1, Submodule.subset_span (g j).2⟩ : V)) = 0 :=
        b.repr.injective (by simpa using hrepr)
      have hgV_li : LinearIndependent ℝ (fun j : Fin d =>
          (⟨(g j).1, Submodule.subset_span (g j).2⟩ : V)) := by
        have hcomp : (fun j : Fin d => (⟨(g j).1, Submodule.subset_span (g j).2⟩ : V)) =
            tV ∘ e_t := by
          ext j i
          rfl
        rw [hcomp]
        exact htV_li.comp e_t e_t.injective
      have hc0 := (Fintype.linearIndependent_iff.mp hgV_li) c hsum0
      apply hc_ne
      ext j
      exact hc0 j
    have hvol_pos : 0 < vol f₀ := by
      have hg_pos : 0 < vol g := abs_pos.mpr hg_det
      exact lt_of_lt_of_le hg_pos (hf₀_max g (Finset.mem_univ g))
    have hf₀_det : (mat f₀).det ≠ 0 := abs_pos.mp hvol_pos
    let I : Finset (Fin n → ℝ) := Finset.univ.image (fun j : Fin d => (f₀ j).1)
    refine ⟨I, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact (f₀ j).2
    · exact Finset.card_image_le.trans_eq (Fintype.card_fin d)
    · intro x x' α hα hI y hy
      let M₀ : Matrix (Fin d) (Fin d) ℝ := mat f₀
      let yV : V := ⟨y, Submodule.subset_span hy⟩
      let rhs : Fin d → ℝ := b.repr yV
      let c : Fin d → ℝ := (M₀.det)⁻¹ • Matrix.cramer M₀ rhs
      have hMc : M₀ *ᵥ c = rhs := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hf₀_det, one_smul]
      have hyV_eq : yV = ∑ j : Fin d, c j • (⟨(f₀ j).1, Submodule.subset_span (f₀ j).2⟩ : V) := by
        apply b.repr.injective
        ext i
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        have hi := congrFun hMc i
        have hstep : ∀ j : Fin d,
            (b.repr (c j • (⟨(f₀ j).1, Submodule.subset_span (f₀ j).2⟩ : V))) i =
              M₀ i j * c j := fun j => by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
        simp_rw [hstep]
        simpa [M₀, rhs, Matrix.mulVec, dotProduct] using hi.symm
      have hy_eq : y = ∑ j : Fin d, c j • (f₀ j).1 := by
        have := congrArg Subtype.val hyV_eq
        simpa [yV] using this
      have hc_le : ∀ j : Fin d, |c j| ≤ 1 := by
        intro j
        let f' : Fin d → C := Function.update f₀ j ⟨y, hy⟩
        have hupdate : M₀.updateCol j rhs = mat f' := by
          ext i k
          by_cases hk : k = j
          · subst hk
            simp [M₀, rhs, f', mat, coord, yV, Matrix.updateCol]
          · simp [M₀, f', mat, coord, Matrix.updateCol, hk]
        have hc_eq : M₀.det * c j = (mat f').det := by
          have h1 : M₀.det * c j = Matrix.cramer M₀ rhs j := by
            simp only [c, Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, mul_inv_cancel₀ hf₀_det, one_mul]
          rw [h1, Matrix.cramer_apply, hupdate]
        have hmul : |c j| * vol f₀ ≤ 1 * vol f₀ := by
          calc |c j| * vol f₀ = |M₀.det * c j| := by rw [abs_mul, mul_comm]
            _ = vol f' := by rw [hc_eq]
            _ ≤ vol f₀ := hf₀_max f' (Finset.mem_univ f')
            _ = 1 * vol f₀ := (one_mul _).symm
        exact le_of_mul_le_mul_right hmul hvol_pos
      have hdiff : y ⬝ᵥ x - y ⬝ᵥ x' =
          ∑ j : Fin d, c j * ((f₀ j).1 ⬝ᵥ x - (f₀ j).1 ⬝ᵥ x') := by
        rw [hy_eq]
        simp [sum_dotProduct, smul_dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [hdiff]
      calc |∑ j : Fin d, c j * ((f₀ j).1 ⬝ᵥ x - (f₀ j).1 ⬝ᵥ x')|
          ≤ ∑ j : Fin d, |c j * ((f₀ j).1 ⬝ᵥ x - (f₀ j).1 ⬝ᵥ x')| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |c j| * |(f₀ j).1 ⬝ᵥ x - (f₀ j).1 ⬝ᵥ x'| := by simp [abs_mul]
        _ ≤ ∑ j : Fin d, 1 * α := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul (hc_le j) (hI (f₀ j).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
              (abs_nonneg _) (by norm_num)
        _ = (d : ℝ) * α := by simp
