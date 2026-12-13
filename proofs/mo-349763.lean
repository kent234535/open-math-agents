import OMAStatements.S_mo_349763

theorem OMA.solution : type_of% @OMA.S_mo_349763.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- ========================================================================
    -- (1) Explicit projective embedding of X ∪_{i, D, i} X into ℙ^{M + r}
    -- ========================================================================
    intro K _ M r f hf_hom NonZero ProjEq ιPlus ιMinus
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Non-vanishing preservation
      intro x ⟨i, hi⟩
      refine ⟨⟨Fin.castAdd r i, ?_⟩, ⟨Fin.castAdd r i, ?_⟩⟩
      · simpa only [ιPlus, Fin.addCases_left] using hi
      · simpa only [ιMinus, Fin.addCases_left] using hi
    · -- Well-definedness on ℙ^M
      intro x y ⟨u, hxy⟩
      have hxy_fun : x = fun i => (u : K) * y i := funext hxy
      refine ⟨⟨u, fun k => ?_⟩, ⟨u, fun k => ?_⟩⟩
      · cases k using Fin.addCases with
        | left i => simp only [ιPlus, Fin.addCases_left]; exact hxy i
        | right j =>
          simp only [ιPlus, Fin.addCases_right]
          rw [hxy_fun, hf_hom j (u : K) y]
      · cases k using Fin.addCases with
        | left i => simp only [ιMinus, Fin.addCases_left]; exact hxy i
        | right j =>
          simp only [ιMinus, Fin.addCases_right, mul_zero]
    · -- Injectivity of ιPlus
      intro x y ⟨u, hxy⟩
      refine ⟨u, fun i => ?_⟩
      have hi := hxy (Fin.castAdd r i)
      simpa only [ιPlus, Fin.addCases_left] using hi
    · -- Injectivity of ιMinus
      intro x y ⟨u, hxy⟩
      refine ⟨u, fun i => ?_⟩
      have hi := hxy (Fin.castAdd r i)
      simpa only [ιMinus, Fin.addCases_left] using hi
    · -- Exact gluing locus: ιPlus x ~ ιMinus y ↔ x ~ y ∧ ∀ j, f j x = 0
      intro x y
      constructor
      · rintro ⟨u, hxy⟩
        refine ⟨⟨u, fun i => ?_⟩, fun j => ?_⟩
        · have hi := hxy (Fin.castAdd r i)
          simpa only [ιPlus, ιMinus, Fin.addCases_left] using hi
        · have hj := hxy (Fin.natAdd (M + 1) j)
          simp only [ιPlus, ιMinus, Fin.addCases_right, mul_zero] at hj
          exact hj
      · rintro ⟨⟨u, hxy⟩, hfx⟩
        refine ⟨u, fun k => ?_⟩
        cases k using Fin.addCases with
        | left i =>
          simp only [ιPlus, ιMinus, Fin.addCases_left]
          exact hxy i
        | right j =>
          simp only [ιPlus, ιMinus, Fin.addCases_right, mul_zero]
          exact hfx j
  · -- ========================================================================
    -- (2) Exact quotient-ring fiber product R ×_{R/J} R
    -- ========================================================================
    intro R _ J r f hf_gen FiberProd
    refine ⟨?_, ?_, ?_⟩
    · -- (2a) FiberProd = Subring.closure (diagonal R ∪ { (f j, 0) })
      apply le_antisymm
      · -- FiberProd ≤ Subring.closure ...
        intro p hp
        let Sgen : Subring (R × R) := Subring.closure
          (Set.range (fun a : R => (a, a)) ∪ Set.range (fun j : Fin r => (f j, (0 : R))))
        have hdiag : ∀ a : R, (a, a) ∈ Sgen := fun a =>
          Subring.subset_closure (Or.inl ⟨a, rfl⟩)
        have hfj : ∀ j : Fin r, (f j, (0 : R)) ∈ Sgen := fun j =>
          Subring.subset_closure (Or.inr ⟨j, rfl⟩)
        have hdiff : p.1 - p.2 ∈ J := Ideal.Quotient.eq.mp hp
        obtain ⟨c, hc⟩ := (hf_gen (p.1 - p.2)).mp hdiff
        have hfold_mem : ∀ (l : List (Fin r)) (init : R), (init, (0 : R)) ∈ Sgen →
            (l.foldl (fun acc j => acc + c j * f j) init, (0 : R)) ∈ Sgen := by
          intro l
          induction l with
          | nil => intro init hinit; exact hinit
          | cons j t ih =>
            intro init hinit
            simp only [List.foldl_cons]
            apply ih
            have hterm : (c j * f j, (0 : R)) ∈ Sgen := by
              have hmul := Sgen.mul_mem (hdiag (c j)) (hfj j)
              simpa only [Prod.mk_mul_mk, mul_zero] using hmul
            have hadd := Sgen.add_mem hinit hterm
            simpa only [Prod.mk_add_mk, add_zero] using hadd
        have hlin : (p.1 - p.2, (0 : R)) ∈ Sgen := by
          rw [← hc]
          exact hfold_mem (List.finRange r) 0 (Sgen.zero_mem)
        have hp_eq : p = (p.2, p.2) + (p.1 - p.2, (0 : R)) := by
          apply Prod.ext
          · simp only [Prod.fst_add, add_sub_cancel]
          · simp only [Prod.snd_add, add_zero]
        rw [hp_eq]
        exact Sgen.add_mem (hdiag p.2) hlin
      · -- Subring.closure ... ≤ FiberProd
        rw [Subring.closure_le]
        rintro p (⟨a, rfl⟩ | ⟨j, rfl⟩)
        · rfl
        · change Ideal.Quotient.mk J (f j) = Ideal.Quotient.mk J 0
          rw [Ideal.Quotient.eq, sub_zero]
          refine (hf_gen (f j)).mpr ⟨fun k => if k = j then 1 else 0, ?_⟩
          have hfold_single : ∀ (l : List (Fin r)), l.Nodup → j ∈ l →
              l.foldl (fun acc k => acc + (if k = j then (1 : R) else 0) * f k) 0 = f j := by
            intro l hnd hj
            have hfold_zero : ∀ (m : List (Fin r)) (init : R), j ∉ m →
                m.foldl (fun acc k => acc + (if k = j then (1 : R) else 0) * f k) init = init := by
              intro m
              induction m with
              | nil => intro init _; rfl
              | cons k t ih =>
                intro init hjm
                simp only [List.foldl_cons]
                have hne : k ≠ j := fun h => hjm (h ▸ List.mem_cons_self ..)
                rw [if_neg hne, zero_mul, add_zero]
                exact ih init (fun h => hjm (List.mem_cons_of_mem k h))
            induction l with
            | nil => cases hj
            | cons k t ih =>
              simp only [List.foldl_cons]
              rw [List.nodup_cons] at hnd
              rw [List.mem_cons] at hj
              rcases hj with rfl | hjt
              · rw [if_pos rfl, one_mul, zero_add]
                exact hfold_zero t (f j) hnd.1
              · have hne : k ≠ j := fun h => hnd.1 (h ▸ hjt)
                rw [if_neg hne, zero_mul, add_zero]
                exact ih hnd.2 hjt
          exact hfold_single (List.finRange r) (List.nodup_finRange r) (List.mem_finRange j)
    · -- (2b) Universal property of the categorical pullback of CommRings
      intro T _ α β hcomp
      let γ : T →+* FiberProd :=
        { toFun := fun t => ⟨(α t, β t), by
            change Ideal.Quotient.mk J (α t) = Ideal.Quotient.mk J (β t)
            exact congrFun (congrArg DFunLike.coe hcomp) t⟩
          map_one' := by
            apply Subtype.ext
            exact Prod.ext (map_one α) (map_one β)
          map_mul' := fun x y => by
            apply Subtype.ext
            exact Prod.ext (map_mul α x y) (map_mul β x y)
          map_zero' := by
            apply Subtype.ext
            exact Prod.ext (map_zero α) (map_zero β)
          map_add' := fun x y => by
            apply Subtype.ext
            exact Prod.ext (map_add α x y) (map_add β x y) }
      refine ⟨γ, fun _ => ⟨rfl, rfl⟩, fun γ' hγ' => ?_⟩
      ext t
      · exact (hγ' t).1
      · exact (hγ' t).2
    · -- (2c) Affine-chart localization / restriction bridge
      intro S _ I_D φ hφ_ideal
      refine ⟨fun p => ⟨(φ p.1.1, φ p.1.2), ?_⟩, fun _ => rfl⟩
      change Ideal.Quotient.mk J (φ p.1.1) = Ideal.Quotient.mk J (φ p.1.2)
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hφ_ideal (p.1.1 - p.1.2) (Ideal.Quotient.eq.mp p.2)
  · -- ========================================================================
    -- (3) Exact Ferrand Picard-group gluing criterion
    -- ========================================================================
    intro PicD _ deg L₁ L₂ d₁ d₂ hd₁ hd₂ hdeg₁ hdeg₂
    constructor
    · -- d₂ • L₁ - d₁ • L₂ ∈ ker(deg) = Pic^0(D)
      rw [map_sub, map_nsmul, map_nsmul, hdeg₁, hdeg₂]
      change (d₂ : Int) * (d₁ : Int) - (d₁ : Int) * (d₂ : Int) = 0
      rw [Int.mul_comm, Int.sub_self]
    · -- (∃ a b > 0, a • L₁ = b • L₂) ↔ (∃ m > 0, m • (d₂ • L₁ - d₁ • L₂) = 0)
      constructor
      · rintro ⟨a, b, ha, _, hab⟩
        have hdeg_eq : a * d₁ = b * d₂ := by
          have h := congrArg deg hab
          rw [map_nsmul, map_nsmul, hdeg₁, hdeg₂] at h
          exact Int.ofNat.inj h
        refine ⟨a, ha, ?_⟩
        rw [smul_sub, ← mul_smul, ← mul_smul, mul_comm a d₂, mul_smul, hab,
            ← mul_smul, hdeg_eq, mul_comm d₂ b, sub_self]
      · rintro ⟨m, hm, hm_zero⟩
        refine ⟨m * d₂, m * d₁, Nat.mul_pos hm hd₂, Nat.mul_pos hm hd₁, ?_⟩
        rw [smul_sub, ← mul_smul, ← mul_smul] at hm_zero
        exact sub_eq_zero.mp hm_zero
