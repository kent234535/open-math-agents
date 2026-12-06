import OMAStatements.S_mo_190931

open scoped TensorProduct

namespace Mo190931Proof

open OMA.S_mo_190931

private lemma ker_comp_field {A K L : Type*} [CommRing A] [Field K] [Field L]
    (f : A →+* K) (i : K →+* L) : RingHom.ker (i.comp f) = RingHom.ker f := by
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  exact map_eq_zero_iff i i.injective

private lemma factor_through_quot {A K : Type*} [CommRing A] [Field K] (f : A →+* K) :
    ∃ g : A ⧸ RingHom.ker f →+* K,
      Function.Injective g ∧ g.comp (Ideal.Quotient.mk (RingHom.ker f)) = f := by
  let g : A ⧸ RingHom.ker f →+* K :=
    Ideal.Quotient.lift (RingHom.ker f) f fun _ ha => ha
  refine ⟨g, ?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h a₁ =>
      induction q₂ using Quotient.inductionOn with
      | h a₂ =>
        apply Ideal.Quotient.eq.mpr
        change f (a₁ - a₂) = 0
        rw [map_sub, sub_eq_zero]
        exact h
  · ext a
    rfl

private lemma nontrivial_tensor_fields {L K₁ K₂ : Type*} [Field L] [Field K₁] [Field K₂]
    [Algebra L K₁] [Algebra L K₂] : Nontrivial (K₁ ⊗[L] K₂) := by
  have h1 : LinearMap.ker (Algebra.linearMap L K₁) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap L K₁).injective
  have h2 : LinearMap.ker (Algebra.linearMap L K₂) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap L K₂).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L K₁) h1
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L K₂) h2
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  have hψ1 : ψ 1 = 1 := by
    have := LinearMap.congr_fun hψ 1
    simpa using this
  let bil : K₁ →ₗ[L] K₂ →ₗ[L] L :=
    LinearMap.mk₂ L (fun a b => φ a * ψ b)
      (fun a₁ a₂ b => by rw [map_add, add_mul])
      (fun r a b => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun a b₁ b₂ => by rw [map_add, mul_add])
      (fun r a b => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
  let F : (K₁ ⊗[L] K₂) →ₗ[L] L := TensorProduct.lift bil
  have hF1 : F (1 : K₁ ⊗[L] K₂) = 1 := by
    change F ((1 : K₁) ⊗ₜ[L] (1 : K₂)) = 1
    simp [F, bil, hφ1, hψ1]
  have hne : (1 : K₁ ⊗[L] K₂) ≠ 0 := by
    intro h0
    have := congrArg F h0
    rw [hF1, map_zero] at this
    exact one_ne_zero this
  exact nontrivial_of_ne 1 0 hne

end Mo190931Proof

theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  open OMA.S_mo_190931 in
  constructor
  · intro x y
    have hsrc : commonSource x y ↔ RingHom.ker x.map = RingHom.ker y.map := by
      constructor
      · rintro ⟨z, i, j, hi, hj⟩
        rw [← hi, ← hj, Mo190931Proof.ker_comp_field, Mo190931Proof.ker_comp_field]
      · intro hker
        let P : Ideal A := RingHom.ker x.map
        have : P.IsPrime := RingHom.ker_isPrime x.map
        let L := FractionRing (A ⧸ P)
        let zmap : A →+* L := (algebraMap (A ⧸ P) L).comp (Ideal.Quotient.mk P)
        let z : Point A := ⟨L, zmap⟩
        obtain ⟨gx, hgx_inj, hgx_comp⟩ := Mo190931Proof.factor_through_quot x.map
        let i : L →+* x.K := IsFractionRing.lift hgx_inj
        have hi : i.comp zmap = x.map := by
          ext a
          change i (algebraMap (A ⧸ P) L (Ideal.Quotient.mk P a)) = x.map a
          rw [IsFractionRing.lift_algebraMap]
          exact RingHom.congr_fun hgx_comp a
        let gy : A ⧸ P →+* y.K :=
          Ideal.Quotient.lift P y.map fun a ha => by
            change a ∈ RingHom.ker y.map
            rw [← hker]
            exact ha
        have hgy_inj : Function.Injective gy := by
          intro q₁ q₂ h
          induction q₁ using Quotient.inductionOn with
          | h a₁ =>
            induction q₂ using Quotient.inductionOn with
            | h a₂ =>
              apply Ideal.Quotient.eq.mpr
              change a₁ - a₂ ∈ RingHom.ker x.map
              rw [hker]
              change y.map (a₁ - a₂) = 0
              rw [map_sub, sub_eq_zero]
              exact h
        let j : L →+* y.K := IsFractionRing.lift hgy_inj
        have hj : j.comp zmap = y.map := by
          ext a
          change j (algebraMap (A ⧸ P) L (Ideal.Quotient.mk P a)) = y.map a
          rw [IsFractionRing.lift_algebraMap]
          rfl
        exact ⟨z, i, j, hi, hj⟩
    refine ⟨hsrc, ?_⟩
    constructor
    · rintro ⟨z, i, j, hi, hj⟩
      rw [← Mo190931Proof.ker_comp_field x.map i, hi, ← hj, Mo190931Proof.ker_comp_field]
    · intro hker
      obtain ⟨z₀, i₀, j₀, hi₀, hj₀⟩ := hsrc.mpr hker
      letI : Algebra z₀.K x.K := i₀.toAlgebra
      letI : Algebra z₀.K y.K := j₀.toAlgebra
      haveI : Nontrivial (x.K ⊗[z₀.K] y.K) := Mo190931Proof.nontrivial_tensor_fields
      obtain ⟨M, hM⟩ := Ideal.exists_maximal (x.K ⊗[z₀.K] y.K)
      letI : Field ((x.K ⊗[z₀.K] y.K) ⧸ M) := Ideal.Quotient.field M
      let i : x.K →+* (x.K ⊗[z₀.K] y.K) ⧸ M :=
        (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
      let j : y.K →+* (x.K ⊗[z₀.K] y.K) ⧸ M :=
        (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom
      refine ⟨⟨(x.K ⊗[z₀.K] y.K) ⧸ M, i.comp x.map⟩, i, j, rfl, ?_⟩
      ext a
      change Ideal.Quotient.mk M ((1 : x.K) ⊗ₜ[z₀.K] y.map a) =
        Ideal.Quotient.mk M (x.map a ⊗ₜ[z₀.K] (1 : y.K))
      congr 1
      have hxa : x.map a = algebraMap z₀.K x.K (z₀.map a) := (RingHom.congr_fun hi₀ a).symm
      have hya : y.map a = algebraMap z₀.K y.K (z₀.map a) := (RingHom.congr_fun hj₀ a).symm
      rw [hxa, hya, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · let toSpec : Quotient (kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift (fun x : Point A => ⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩)
        (fun _ _ h => PrimeSpectrum.ext h)
    let fromSpec : PrimeSpectrum A → Quotient (kernelSetoid A) := fun p =>
      Quotient.mk (kernelSetoid A)
        ⟨FractionRing (A ⧸ p.asIdeal),
          (algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
            (Ideal.Quotient.mk p.asIdeal)⟩
    have hker_from : ∀ p : PrimeSpectrum A,
        RingHom.ker ((algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
          (Ideal.Quotient.mk p.asIdeal)) = p.asIdeal := by
      intro p
      ext a
      simp only [RingHom.mem_ker, RingHom.comp_apply]
      rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)))]
      exact Ideal.Quotient.eq_zero_iff_mem
    refine ⟨⟨toSpec, fromSpec, ?_, ?_⟩, fun _ => rfl⟩
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        apply Quotient.sound
        change RingHom.ker _ = RingHom.ker x.map
        exact hker_from ⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩
    · intro p
      apply PrimeSpectrum.ext
      exact hker_from p
