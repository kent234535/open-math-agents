import OMAStatements.S_mo_74097

/-!
# Proof of MO 74097: Alternative Approaches to the Universal Coefficient Theorem

We prove `OMA.S_mo_74097.main` directly from first principles over a PID `R`:
1. Establish injectivity of `FractionRing R` and `QModR R` via Baer's criterion over a PID.
2. Prove `coaugCohom A n` is bijective by lifting `QModR R`-valued cochains along `projQ R` using
   projectivity of the free modules `A.X m`.
3. Prove `evalMap A n` is surjective by extending maps from `cocycles A (n + 1)` into `FractionRing R`
   and factoring the boundary obstruction through `A.d (n + 1)` into the injective module `QModR R`.
4. Construct the torsion pairing isomorphism
   `ψ : ker (evalMap A n) ≃ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R)` using injectivity of
   `FractionRing R` and `QModR R` together with freeness of `Cohom A (n + 1) / TorsionCohom A (n + 1)`.
5. Split `evalMap A n` using projectivity of the dual `Cohom A n →ₗ[R] R` (which embeds into a finite
   free module `Fin k → R` over the Noetherian PID `R`), yielding the UCT isomorphism.
-/

open OMA.S_mo_74097

section Helpers

private lemma projQ_surjective (R : Type) [CommRing R] [IsDomain R] :
    Function.Surjective (projQ R) :=
  Submodule.mkQ_surjective (rSubQ R)

private lemma algebraMap_ne_zero {R : Type} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0) :
    algebraMap R (FractionRing R) a ≠ 0 := by
  intro h
  exact ha (IsFractionRing.injective R (FractionRing R) (by rwa [map_zero]))

private lemma baer_fractionRing (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Module.Baer R (FractionRing R) := by
  intro I g
  let a : R := Submodule.IsPrincipal.generator I
  have ha_mem : a ∈ I := Submodule.IsPrincipal.generator_mem I
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hmem : x ∈ Submodule.span R ({a} : Set R) := by
      rwa [Submodule.IsPrincipal.span_singleton_generator I]
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    have hx0 : c • a = 0 := by rw [ha, smul_zero]
    have hsub0 : (⟨c • a, hx⟩ : I) = 0 := Subtype.ext hx0
    rw [hsub0, map_zero, LinearMap.zero_apply]
  · let q : FractionRing R := (algebraMap R (FractionRing R) a)⁻¹ * g ⟨a, ha_mem⟩
    refine ⟨LinearMap.toSpanSingleton R (FractionRing R) q, fun x hx => ?_⟩
    have hmem : x ∈ Submodule.span R ({a} : Set R) := by
      rwa [Submodule.IsPrincipal.span_singleton_generator I]
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    have hmul : a • q = g ⟨a, ha_mem⟩ := by
      rw [Algebra.smul_def]
      change algebraMap R (FractionRing R) a * ((algebraMap R (FractionRing R) a)⁻¹ * g ⟨a, ha_mem⟩) = _
      rw [← mul_assoc, mul_inv_cancel₀ (algebraMap_ne_zero ha), one_mul]
    have hsub : (⟨c • a, hx⟩ : I) = c • (⟨a, ha_mem⟩ : I) := Subtype.ext rfl
    rw [hsub, map_smul, map_smul, LinearMap.toSpanSingleton_apply, hmul]

private lemma injective_fractionRing (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Module.Injective R (FractionRing R) :=
  (baer_fractionRing R).injective

private lemma baer_qModR (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Module.Baer R (QModR R) := by
  intro I g
  let a : R := Submodule.IsPrincipal.generator I
  have ha_mem : a ∈ I := Submodule.IsPrincipal.generator_mem I
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hmem : x ∈ Submodule.span R ({a} : Set R) := by
      rwa [Submodule.IsPrincipal.span_singleton_generator I]
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    have hx0 : c • a = 0 := by rw [ha, smul_zero]
    have hsub0 : (⟨c • a, hx⟩ : I) = 0 := Subtype.ext hx0
    rw [hsub0, map_zero, LinearMap.zero_apply]
  · rcases projQ_surjective R (g ⟨a, ha_mem⟩) with ⟨u, hu⟩
    let q : FractionRing R := (algebraMap R (FractionRing R) a)⁻¹ * u
    refine ⟨(projQ R).comp (LinearMap.toSpanSingleton R (FractionRing R) q), fun x hx => ?_⟩
    have hmem : x ∈ Submodule.span R ({a} : Set R) := by
      rwa [Submodule.IsPrincipal.span_singleton_generator I]
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    have hmul : a • q = u := by
      rw [Algebra.smul_def]
      change algebraMap R (FractionRing R) a * ((algebraMap R (FractionRing R) a)⁻¹ * u) = u
      rw [← mul_assoc, mul_inv_cancel₀ (algebraMap_ne_zero ha), one_mul]
    have hsub : (⟨c • a, hx⟩ : I) = c • (⟨a, ha_mem⟩ : I) := Subtype.ext rfl
    rw [hsub, map_smul, map_smul, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hmul, hu]

private lemma injective_qModR (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Module.Injective R (QModR R) :=
  (baer_qModR R).injective

private lemma extend_from_submodule {R M E : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E] [Module.Injective R E]
    (S : Submodule R M) (φ : S →ₗ[R] E) :
    ∃ ψ : M →ₗ[R] E, ∀ s : S, ψ s.1 = φ s :=
  Module.Injective.out S.subtype S.injective_subtype φ

private lemma factor_through_injective {R M N E : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (T : M →ₗ[R] N) (φ : M →ₗ[R] E) (hker : ∀ x : M, T x = 0 → φ x = 0) :
    ∃ ψ : N →ₗ[R] E, ψ.comp T = φ := by
  let φbar : LinearMap.range T →ₗ[R] E :=
    { toFun := fun y => φ (Classical.choose y.2)
      map_add' := fun y₁ y₂ => by
        have h : T (Classical.choose (y₁ + y₂).2 - (Classical.choose y₁.2 + Classical.choose y₂.2)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (y₁ + y₂).2,
            Classical.choose_spec y₁.2, Classical.choose_spec y₂.2]
          exact sub_self _
        have h0 := hker _ h
        rw [map_sub, map_add, sub_eq_zero] at h0
        exact h0
      map_smul' := fun r y => by
        have h : T (Classical.choose (r • y).2 - r • Classical.choose y.2) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (r • y).2, Classical.choose_spec y.2]
          exact sub_self _
        have h0 := hker _ h
        rw [map_sub, map_smul, sub_eq_zero] at h0
        exact h0 }
  rcases extend_from_submodule (LinearMap.range T) φbar with ⟨ψ, hψ⟩
  refine ⟨ψ, LinearMap.ext fun x => ?_⟩
  change ψ (T x) = φ x
  have h1 := hψ ⟨T x, ⟨x, rfl⟩⟩
  rw [h1]
  have hdiff : T (Classical.choose (⟨x, rfl⟩ : T x ∈ LinearMap.range T) - x) = 0 := by
    rw [map_sub, Classical.choose_spec (⟨x, rfl⟩ : T x ∈ LinearMap.range T), sub_self]
  have h0 := hker _ hdiff
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma pullback_to_R {R M : Type} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (f : M →ₗ[R] FractionRing R)
    (hf : (projQ R).comp f = 0) :
    ∃ f₀ : M →ₗ[R] R, (inclR R).comp f₀ = f := by
  have hmem : ∀ x : M, ∃ r : R, inclR R r = f x := fun x => by
    have hx := LinearMap.congr_fun hf x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx
    exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mp hx
  refine ⟨{
    toFun := fun x => Classical.choose (hmem x)
    map_add' := fun x y => by
      apply IsFractionRing.injective R (FractionRing R)
      change inclR R (Classical.choose (hmem (x + y))) =
        inclR R (Classical.choose (hmem x) + Classical.choose (hmem y))
      rw [map_add (inclR R), Classical.choose_spec (hmem (x + y)),
        Classical.choose_spec (hmem x), Classical.choose_spec (hmem y), map_add]
    map_smul' := fun r x => by
      apply IsFractionRing.injective R (FractionRing R)
      change inclR R (Classical.choose (hmem (r • x))) =
        inclR R (r • Classical.choose (hmem x))
      rw [map_smul (inclR R), Classical.choose_spec (hmem (r • x)),
        Classical.choose_spec (hmem x), map_smul] },
    LinearMap.ext fun x => Classical.choose_spec (hmem x)⟩

private lemma coaugCohom_bijective {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (hfree : ∀ m : ℤ, Module.Free R (A.X m)) (n : ℤ) :
    Function.Bijective (coaugCohom A n) := by
  constructor
  · intro q₁ q₂ hq
    have hzero : coaugCohom A n (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    suffices h : q₁ - q₂ = 0 from sub_eq_zero.mp h
    refine Quotient.inductionOn' (q₁ - q₂) (fun c hc => ?_) hzero
    change (LinearMap.range (homICoboundaryMap A n)).mkQ _ = 0 at hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    rcases hc with ⟨⟨h, k⟩, hhk⟩
    have hfst : -(h.comp (A.d (n + 1))) = (inclR R).comp c.1 :=
      congrArg (fun u : HomICocycle A n => u.1.1) hhk
    have hsnd : (projQ R).comp h + k.comp (A.d (n + 1 + 1)) = 0 :=
      congrArg (fun u : HomICocycle A n => u.1.2) hhk
    have : Module.Free R (A.X (n + 1 + 1 + 1)) := hfree (n + 1 + 1 + 1)
    have : Module.Projective R (A.X (n + 1 + 1 + 1)) := Module.Projective.of_free
    rcases Module.projective_lifting_property (projQ R) k (projQ_surjective R) with ⟨kt, hkt⟩
    let h' : A.X (n + 1 + 1) →ₗ[R] FractionRing R := h + kt.comp (A.d (n + 1 + 1))
    have hh' : (projQ R).comp h' = 0 := by
      ext x
      have hx := LinearMap.congr_fun hsnd x
      have hkx := LinearMap.congr_fun hkt (A.d (n + 1 + 1) x)
      simp only [h', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] at hx hkx ⊢
      rw [map_add, hkx]
      exact hx
    rcases pullback_to_R h' hh' with ⟨h₀, hh₀⟩
    change (LinearMap.range (homRCoboundaryMap A n)).mkQ c = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨h₀, (HomRCocycle.mk.injEq _ _ _ _).mpr (LinearMap.ext fun x => ?_)⟩
    apply IsFractionRing.injective R (FractionRing R)
    change inclR R (-(h₀ (A.d (n + 1) x))) = inclR R (c.1 x)
    rw [map_neg, ← LinearMap.comp_apply (inclR R) h₀, hh₀]
    have hx := LinearMap.congr_fun hfst x
    simp only [h', LinearMap.add_apply, LinearMap.comp_apply, A.d_comp_d (n + 1) x, map_zero,
      add_zero]
    exact hx
  · intro q
    refine Quotient.inductionOn' q fun c => ?_
    rcases c with ⟨⟨f, g⟩, hfg⟩
    have : Module.Free R (A.X (n + 1 + 1)) := hfree (n + 1 + 1)
    have : Module.Projective R (A.X (n + 1 + 1)) := Module.Projective.of_free
    rcases Module.projective_lifting_property (projQ R) g (projQ_surjective R) with ⟨h, hh⟩
    let c' : HomICocycle A n := ⟨(f, g), hfg⟩ - homICoboundaryMap A n (h, 0)
    have hc'2 : c'.1.2 = 0 := by
      ext x
      have hx := LinearMap.congr_fun hh x
      change g x - (projQ R (h x) + (0 : A.X (n + 1 + 1 + 1) →ₗ[R] QModR R) (A.d (n + 1 + 1) x)) = 0
      simp only [LinearMap.comp_apply] at hx
      rw [LinearMap.zero_apply, add_zero, hx, sub_self]
    have hc'1 : (projQ R).comp c'.1.1 = 0 := by
      have hs := congrArg Prod.snd c'.2
      ext x
      have hx := LinearMap.congr_fun hs x
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, Prod.snd_zero, LinearMap.zero_apply, hc'2, add_zero] at hx ⊢
      exact hx
    rcases pullback_to_R c'.1.1 hc'1 with ⟨f₀, hf₀⟩
    have hf₀_cocycle : homRDiff A n f₀ = 0 := by
      ext x
      apply IsFractionRing.injective R (FractionRing R)
      change inclR R (-(f₀ (A.d n x))) = inclR R 0
      rw [map_neg, map_zero, ← LinearMap.comp_apply (inclR R) f₀, hf₀]
      have hs := LinearMap.congr_fun (congrArg Prod.fst c'.2) x
      exact hs
    refine ⟨(LinearMap.range (homRCoboundaryMap A n)).mkQ ⟨f₀, hf₀_cocycle⟩, ?_⟩
    change (LinearMap.range (homICoboundaryMap A n)).mkQ _ =
      (LinearMap.range (homICoboundaryMap A n)).mkQ ⟨(f, g), hfg⟩
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨(-h, 0), (HomICocycle.mk.injEq _ _ _ _).mpr ?_⟩
    apply Prod.ext
    · ext x
      have hx := LinearMap.congr_fun hf₀ x
      change -((-h) (A.d (n + 1) x)) = inclR R (f₀ x) - f x
      simp only [LinearMap.comp_apply] at hx
      rw [hx]
      change -(-(h (A.d (n + 1) x))) = (f x - -(h (A.d (n + 1) x))) - f x
      abel
    · ext x
      have hx := LinearMap.congr_fun hh x
      simp only [homIDiff, coaugCochain, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply, Prod.snd_add,
        Prod.snd_neg, add_zero, zero_add, map_neg] at hx ⊢
      rw [hx]

private lemma inclR_evalMap_apply {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n) (z : cocycles A (n + 1)) :
    inclR R (evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ c)
      ((coboundaries A n).mkQ z)) = c.1.1 z.1 := by
  rw [evalMap, Submodule.mkQ_apply, Submodule.liftQ_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hmem : ∃ r : R, inclR R r = c.1.1 z.1 := by
    have hc : homIDiff A n c.1 = 0 := c.2
    have h2 := LinearMap.congr_fun (congrArg Prod.snd hc) z.1
    simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Prod.snd_zero] at h2
    have hz : A.d (n + 1) z.1 = 0 := z.2
    rw [hz, map_zero, add_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mp h2
  exact Classical.choose_spec hmem

private lemma evalMap_surjective {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : CochainComplexR R) (n : ℤ) :
    Function.Surjective (evalMap A n) := by
  have : Module.Injective R (FractionRing R) := injective_fractionRing R
  have : Module.Injective R (QModR R) := injective_qModR R
  intro α
  let f₀ : cocycles A (n + 1) →ₗ[R] FractionRing R :=
    (inclR R).comp (α.comp (coboundaries A n).mkQ)
  rcases extend_from_submodule (cocycles A (n + 1)) f₀ with ⟨f, hf⟩
  have hf_d : -(f.comp (A.d n)) = 0 := by
    ext y
    change -(f (coboundaryIntoZ A n y).1) = 0
    rw [hf (coboundaryIntoZ A n y)]
    have h0 : (coboundaries A n).mkQ (coboundaryIntoZ A n y) = 0 :=
      (Submodule.Quotient.mk_eq_zero (coboundaries A n)).mpr ⟨y, rfl⟩
    simp only [f₀, LinearMap.comp_apply, h0, map_zero, neg_zero]
  have hf_ker : ∀ z : A.X (n + 1), A.d (n + 1) z = 0 → -((projQ R).comp f) z = 0 := by
    intro z hz
    have hfz := hf ⟨z, hz⟩
    simp only [LinearMap.comp_apply, neg_eq_zero]
    rw [hfz]
    exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mpr ⟨α ((coboundaries A n).mkQ ⟨z, hz⟩), rfl⟩
  rcases factor_through_injective (A.d (n + 1)) (-((projQ R).comp f)) hf_ker with ⟨g, hg⟩
  have hfg : homIDiff A n (f, g) = 0 := by
    apply Prod.ext
    · exact hf_d
    · change (projQ R).comp f + g.comp (A.d (n + 1)) = 0
      rw [hg, add_neg_cancel]
  refine ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ ⟨(f, g), hfg⟩, ?_⟩
  apply LinearMap.ext; intro q; refine Quotient.inductionOn' q fun z => ?_
  apply IsFractionRing.injective R (FractionRing R)
  change inclR R (evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ ⟨(f, g), hfg⟩)
    ((coboundaries A n).mkQ z)) = inclR R (α ((coboundaries A n).mkQ z))
  rw [inclR_evalMap_apply]
  exact hf z

private lemma ker_evalMap_vanishes {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n)
    (hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n)) :
    ∀ z : cocycles A (n + 1), c.1.1 z.1 = 0 := by
  intro z
  rw [← inclR_evalMap_apply A n c z]
  have h0 : evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ c) = 0 := hker
  rw [h0, LinearMap.zero_apply, map_zero]

private def satB {R : Type} [CommRing R] (A : CochainComplexR R) (n : ℤ) :
    Submodule R (cocycles A (n + 1 + 1)) :=
  (TorsionCohom A (n + 1)).comap (coboundaries A (n + 1)).mkQ

private lemma mem_satB_iff {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (w : cocycles A (n + 1 + 1)) :
    w ∈ satB A n ↔ ∃ r : R, r ≠ 0 ∧ ∃ x : A.X (n + 1), r • w.1 = A.d (n + 1) x := by
  constructor
  · intro hw
    rcases hw with ⟨⟨r, hr⟩, hrw⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hmem : r • w ∈ coboundaries A (n + 1) := by
      rw [← Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))]
      have h1 : (r : R) • (coboundaries A (n + 1)).mkQ w = 0 := hrw
      rwa [← map_smul] at h1
    rcases hmem with ⟨x, hx⟩
    exact ⟨r, hr0, x, (congrArg Subtype.val hx).symm⟩
  · rintro ⟨r, hr0, x, hx⟩
    refine ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, ?_⟩
    change r • (coboundaries A (n + 1)).mkQ w = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, Subtype.ext hx.symm⟩

private lemma torsion_term_well_defined {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (f : A.X (n + 1) →ₗ[R] FractionRing R)
    (hf0 : ∀ z : cocycles A (n + 1), f z.1 = 0)
    {w : A.X (n + 1 + 1)} {r₁ r₂ : R} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    {x₁ x₂ : A.X (n + 1)} (hx₁ : r₁ • w = A.d (n + 1) x₁) (hx₂ : r₂ • w = A.d (n + 1) x₂) :
    (algebraMap R (FractionRing R) r₁)⁻¹ * f x₁ =
      (algebraMap R (FractionRing R) r₂)⁻¹ * f x₂ := by
  have hz : A.d (n + 1) (r₂ • x₁ - r₁ • x₂) = 0 := by
    rw [map_sub, map_smul, map_smul, ← hx₁, ← hx₂, smul_comm, sub_self]
  have hfz := hf0 ⟨r₂ • x₁ - r₁ • x₂, hz⟩
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at hfz
  have hmul : algebraMap R (FractionRing R) r₂ * f x₁ =
      algebraMap R (FractionRing R) r₁ * f x₂ := by
    simpa [Algebra.smul_def] using hfz
  have hr₁' : algebraMap R (FractionRing R) r₁ ≠ 0 := algebraMap_ne_zero hr₁
  have hr₂' : algebraMap R (FractionRing R) r₂ ≠ 0 := algebraMap_ne_zero hr₂
  apply mul_left_cancel₀ (mul_ne_zero hr₁' hr₂')
  calc
    algebraMap R (FractionRing R) r₁ * algebraMap R (FractionRing R) r₂ *
        ((algebraMap R (FractionRing R) r₁)⁻¹ * f x₁)
        = (algebraMap R (FractionRing R) r₁ * (algebraMap R (FractionRing R) r₁)⁻¹) *
            (algebraMap R (FractionRing R) r₂ * f x₁) := by ring
    _ = algebraMap R (FractionRing R) r₂ * f x₁ := by rw [mul_inv_cancel₀ hr₁', one_mul]
    _ = algebraMap R (FractionRing R) r₁ * f x₂ := hmul
    _ = (algebraMap R (FractionRing R) r₂ * (algebraMap R (FractionRing R) r₂)⁻¹) *
            (algebraMap R (FractionRing R) r₁ * f x₂) := by rw [mul_inv_cancel₀ hr₂', one_mul]
    _ = algebraMap R (FractionRing R) r₁ * algebraMap R (FractionRing R) r₂ *
        ((algebraMap R (FractionRing R) r₂)⁻¹ * f x₂) := by ring

private noncomputable def torsionLiftQ {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (f : A.X (n + 1) →ₗ[R] FractionRing R)
    (hf0 : ∀ z : cocycles A (n + 1), f z.1 = 0) :
    satB A n →ₗ[R] FractionRing R where
  toFun w :=
    let h := (mem_satB_iff A n w.1).mp w.2
    (algebraMap R (FractionRing R) (Classical.choose h))⁻¹ *
      f (Classical.choose (Classical.choose_spec h).2)
  map_add' w₁ w₂ := by
    have h₁ := (mem_satB_iff A n w₁.1).mp w₁.2
    have h₂ := (mem_satB_iff A n w₂.1).mp w₂.2
    have h₁₂ := (mem_satB_iff A n (w₁ + w₂).1).mp (w₁ + w₂).2
    set r₁ := Classical.choose h₁
    have hr₁ : r₁ ≠ 0 := (Classical.choose_spec h₁).1
    set x₁ := Classical.choose (Classical.choose_spec h₁).2
    have hx₁ : r₁ • w₁.1.1 = A.d (n + 1) x₁ := Classical.choose_spec (Classical.choose_spec h₁).2
    set r₂ := Classical.choose h₂
    have hr₂ : r₂ ≠ 0 := (Classical.choose_spec h₂).1
    set x₂ := Classical.choose (Classical.choose_spec h₂).2
    have hx₂ : r₂ • w₂.1.1 = A.d (n + 1) x₂ := Classical.choose_spec (Classical.choose_spec h₂).2
    have hmul_ne : r₁ * r₂ ≠ 0 := mul_ne_zero hr₁ hr₂
    have hsum : (r₁ * r₂) • (w₁.1.1 + w₂.1.1) = A.d (n + 1) (r₂ • x₁ + r₁ • x₂) := by
      rw [map_add, map_smul, map_smul, ← hx₁, ← hx₂, smul_add, mul_smul, mul_smul, smul_comm r₂ r₁]
    have heq := torsion_term_well_defined A n f hf0
      (Classical.choose_spec h₁₂).1 hmul_ne
      (Classical.choose_spec (Classical.choose_spec h₁₂).2) hsum
    change (algebraMap R (FractionRing R) (Classical.choose h₁₂))⁻¹ *
        f (Classical.choose (Classical.choose_spec h₁₂).2) =
      (algebraMap R (FractionRing R) r₁)⁻¹ * f x₁ +
        (algebraMap R (FractionRing R) r₂)⁻¹ * f x₂
    rw [heq, map_add, map_smul, map_smul, map_mul]
    have hr₁' : algebraMap R (FractionRing R) r₁ ≠ 0 := algebraMap_ne_zero hr₁
    have hr₂' : algebraMap R (FractionRing R) r₂ ≠ 0 := algebraMap_ne_zero hr₂
    simp only [Algebra.smul_def]
    apply mul_left_cancel₀ (mul_ne_zero hr₁' hr₂')
    have hleft : algebraMap R (FractionRing R) r₁ * algebraMap R (FractionRing R) r₂ *
        ((algebraMap R (FractionRing R) r₁ * algebraMap R (FractionRing R) r₂)⁻¹ *
          (algebraMap R (FractionRing R) r₂ * f x₁ + algebraMap R (FractionRing R) r₁ * f x₂)) =
        algebraMap R (FractionRing R) r₂ * f x₁ + algebraMap R (FractionRing R) r₁ * f x₂ := by
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hr₁' hr₂'), one_mul]
    rw [hleft, mul_add]
    congr 1
    · calc
        algebraMap R (FractionRing R) r₂ * f x₁
            = (algebraMap R (FractionRing R) r₁ * (algebraMap R (FractionRing R) r₁)⁻¹) *
                (algebraMap R (FractionRing R) r₂ * f x₁) := by rw [mul_inv_cancel₀ hr₁', one_mul]
        _ = algebraMap R (FractionRing R) r₁ * algebraMap R (FractionRing R) r₂ *
              ((algebraMap R (FractionRing R) r₁)⁻¹ * f x₁) := by ring
    · calc
        algebraMap R (FractionRing R) r₁ * f x₂
            = (algebraMap R (FractionRing R) r₂ * (algebraMap R (FractionRing R) r₂)⁻¹) *
                (algebraMap R (FractionRing R) r₁ * f x₂) := by rw [mul_inv_cancel₀ hr₂', one_mul]
        _ = algebraMap R (FractionRing R) r₁ * algebraMap R (FractionRing R) r₂ *
              ((algebraMap R (FractionRing R) r₂)⁻¹ * f x₂) := by ring
  map_smul' s w := by
    have hw := (mem_satB_iff A n w.1).mp w.2
    have hsw := (mem_satB_iff A n (s • w).1).mp (s • w).2
    set r := Classical.choose hw
    have hr : r ≠ 0 := (Classical.choose_spec hw).1
    set x := Classical.choose (Classical.choose_spec hw).2
    have hx : r • w.1.1 = A.d (n + 1) x := Classical.choose_spec (Classical.choose_spec hw).2
    have hmul : r • (s • w.1.1) = A.d (n + 1) (s • x) := by
      rw [map_smul, ← hx, smul_comm]
    have heq := torsion_term_well_defined A n f hf0
      (Classical.choose_spec hsw).1 hr
      (Classical.choose_spec (Classical.choose_spec hsw).2) hmul
    change (algebraMap R (FractionRing R) (Classical.choose hsw))⁻¹ *
        f (Classical.choose (Classical.choose_spec hsw).2) =
      s • ((algebraMap R (FractionRing R) r)⁻¹ * f x)
    rw [heq, map_smul]
    simp only [Algebra.smul_def]
    ring

private lemma torsionLiftQ_eq {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (f : A.X (n + 1) →ₗ[R] FractionRing R)
    (hf0 : ∀ z : cocycles A (n + 1), f z.1 = 0)
    (w : cocycles A (n + 1 + 1)) (hw : w ∈ satB A n)
    (r : R) (hr : r ≠ 0) (x : A.X (n + 1)) (hx : r • w.1 = A.d (n + 1) x) :
    torsionLiftQ A n f hf0 ⟨w, hw⟩ = (algebraMap R (FractionRing R) r)⁻¹ * f x := by
  have h := (mem_satB_iff A n w).mp hw
  exact torsion_term_well_defined A n f hf0
    (Classical.choose_spec h).1 hr
    (Classical.choose_spec (Classical.choose_spec h).2) hx

private noncomputable def satBToTorsion {R : Type} [CommRing R]
    (A : CochainComplexR R) (n : ℤ) :
    satB A n →ₗ[R] TorsionCohom A (n + 1) :=
  ((coboundaries A (n + 1)).mkQ.comp (satB A n).subtype).codRestrict
    (TorsionCohom A (n + 1)) (fun w => w.2)

private lemma satBToTorsion_surjective {R : Type} [CommRing R]
    (A : CochainComplexR R) (n : ℤ) :
    Function.Surjective (satBToTorsion A n) := by
  rintro ⟨q, hq⟩
  refine Quotient.inductionOn' q (fun w hw => ⟨⟨w, hw⟩, rfl⟩) hq

private noncomputable def pairCocycle {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n)
    (hc0 : ∀ z : cocycles A (n + 1), c.1.1 z.1 = 0) :
    TorsionCohom A (n + 1) →ₗ[R] QModR R :=
  let onSat : satB A n →ₗ[R] QModR R :=
    (c.1.2.comp ((cocycles A (n + 1 + 1)).subtype.comp (satB A n).subtype)) +
      (projQ R).comp (torsionLiftQ A n c.1.1 hc0)
  have hker_vanish : ∀ w : satB A n, satBToTorsion A n w = 0 → onSat w = 0 := by
    intro w hw
    have hw0 : (coboundaries A (n + 1)).mkQ w.1 = 0 := congrArg Subtype.val hw
    rcases (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mp hw0 with ⟨x, hx⟩
    have hx1 : (1 : R) • w.1.1 = A.d (n + 1) x := by
      rw [one_smul]
      exact (congrArg Subtype.val hx).symm
    change c.1.2 w.1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 w) = 0
    rw [torsionLiftQ_eq A n c.1.1 hc0 w.1 w.2 1 one_ne_zero x hx1, map_one, inv_one, one_mul]
    have hx_eq : w.1.1 = A.d (n + 1) x := (congrArg Subtype.val hx).symm
    rw [hx_eq, add_comm]
    exact LinearMap.congr_fun (congrArg Prod.snd c.2) x
  { toFun := fun t => onSat (Classical.choose (satBToTorsion_surjective A n t))
    map_add' := fun t₁ t₂ => by
      have h : satBToTorsion A n (Classical.choose (satBToTorsion_surjective A n (t₁ + t₂)) -
          (Classical.choose (satBToTorsion_surjective A n t₁) +
            Classical.choose (satBToTorsion_surjective A n t₂))) = 0 := by
        rw [map_sub, map_add, Classical.choose_spec (satBToTorsion_surjective A n (t₁ + t₂)),
          Classical.choose_spec (satBToTorsion_surjective A n t₁),
          Classical.choose_spec (satBToTorsion_surjective A n t₂), sub_self]
      have h0 := hker_vanish _ h
      rw [map_sub, map_add, sub_eq_zero] at h0
      exact h0
    map_smul' := fun s t => by
      have h : satBToTorsion A n (Classical.choose (satBToTorsion_surjective A n (s • t)) -
          s • Classical.choose (satBToTorsion_surjective A n t)) = 0 := by
        rw [map_sub, map_smul, Classical.choose_spec (satBToTorsion_surjective A n (s • t)),
          Classical.choose_spec (satBToTorsion_surjective A n t), sub_self]
      have h0 := hker_vanish _ h
      rw [map_sub, map_smul, sub_eq_zero] at h0
      exact h0 }

private lemma pairCocycle_apply {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n)
    (hc0 : ∀ z : cocycles A (n + 1), c.1.1 z.1 = 0)
    (w : cocycles A (n + 1 + 1)) (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
    (r : R) (hr : r ≠ 0) (x : A.X (n + 1)) (hx : r • w.1 = A.d (n + 1) x) :
    pairCocycle A n c hc0 ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
      c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
  have hw_sat : w ∈ satB A n := htor
  let wS : satB A n := ⟨w, hw_sat⟩
  let u₀ : satB A n := Classical.choose (satBToTorsion_surjective A n ⟨(coboundaries A (n + 1)).mkQ w, htor⟩)
  have hu₀ : satBToTorsion A n u₀ = ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ :=
    Classical.choose_spec (satBToTorsion_surjective A n ⟨(coboundaries A (n + 1)).mkQ w, htor⟩)
  have hdiff0 : (coboundaries A (n + 1)).mkQ (u₀ - wS).1 = 0 := by
    change (coboundaries A (n + 1)).mkQ (u₀.1 - w) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hu₀
  rcases (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mp hdiff0 with ⟨y, hy⟩
  have hy1 : (1 : R) • (u₀ - wS).1.1 = A.d (n + 1) y := by
    rw [one_smul]
    exact (congrArg Subtype.val hy).symm
  have hon : c.1.2 (u₀ - wS).1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 (u₀ - wS)) = 0 := by
    rw [torsionLiftQ_eq A n c.1.1 hc0 (u₀ - wS).1 (u₀ - wS).2 1 one_ne_zero y hy1,
      map_one, inv_one, one_mul]
    have hy_eq : (u₀ - wS).1.1 = A.d (n + 1) y := (congrArg Subtype.val hy).symm
    rw [hy_eq, add_comm]
    exact LinearMap.congr_fun (congrArg Prod.snd c.2) y
  have hsub : c.1.2 u₀.1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 u₀) =
      c.1.2 wS.1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 wS) := by
    rw [← sub_eq_zero]
    have hsplit : (c.1.2 u₀.1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 u₀)) -
        (c.1.2 wS.1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 wS)) =
        c.1.2 (u₀ - wS).1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 (u₀ - wS)) := by
      have h1 : c.1.2 (u₀ - wS).1.1 = c.1.2 u₀.1.1 - c.1.2 wS.1.1 := map_sub c.1.2 u₀.1.1 wS.1.1
      have h2 : projQ R (torsionLiftQ A n c.1.1 hc0 (u₀ - wS)) =
          projQ R (torsionLiftQ A n c.1.1 hc0 u₀) - projQ R (torsionLiftQ A n c.1.1 hc0 wS) := by
        rw [map_sub, map_sub]
      rw [h1, h2]
      abel
    rw [hsplit, hon]
  change c.1.2 u₀.1.1 + projQ R (torsionLiftQ A n c.1.1 hc0 u₀) = _
  rw [hsub]
  exact congrArg (fun q => c.1.2 w.1 + projQ R q) (torsionLiftQ_eq A n c.1.1 hc0 w hw_sat r hr x hx)

private lemma pairCocycle_eq_of_mkQ_eq {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c₁ c₂ : HomICocycle A n)
    (hc₁ : ∀ z : cocycles A (n + 1), c₁.1.1 z.1 = 0)
    (hc₂ : ∀ z : cocycles A (n + 1), c₂.1.1 z.1 = 0)
    (heq : (LinearMap.range (homICoboundaryMap A n)).mkQ c₁ =
      (LinearMap.range (homICoboundaryMap A n)).mkQ c₂) :
    pairCocycle A n c₁ hc₁ = pairCocycle A n c₂ hc₂ := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at heq
  rcases heq with ⟨⟨h, k⟩, hhk⟩
  apply LinearMap.ext; rintro ⟨q, hq⟩
  refine Quotient.inductionOn' q (fun w htor => ?_) hq
  rcases (mem_satB_iff A n w).mp htor with ⟨r, hr, x, hx⟩
  change pairCocycle A n c₁ hc₁ ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
    pairCocycle A n c₂ hc₂ ⟨(coboundaries A (n + 1)).mkQ w, htor⟩
  rw [pairCocycle_apply A n c₁ hc₁ w htor r hr x hx,
    pairCocycle_apply A n c₂ hc₂ w htor r hr x hx, ← sub_eq_zero]
  have h1 : (c₁ - c₂).1.1 x = -(h (A.d (n + 1) x)) :=
    (LinearMap.congr_fun (congrArg (fun u : HomICocycle A n => u.1.1) hhk) x).symm
  have h2 : (c₁ - c₂).1.2 w.1 = projQ R (h w.1) + k (A.d (n + 1 + 1) w.1) :=
    (LinearMap.congr_fun (congrArg (fun u : HomICocycle A n => u.1.2) hhk) w.1).symm
  have hw0 : A.d (n + 1 + 1) w.1 = 0 := w.2
  rw [hw0, map_zero, add_zero] at h2
  have hdiff1 : c₁.1.1 x - c₂.1.1 x = -(h (r • w.1)) := by
    rw [hx, ← h1]; exact sub_eq_add_neg _ _
  have hdiff2 : c₁.1.2 w.1 - c₂.1.2 w.1 = projQ R (h w.1) := by
    rw [← h2]; exact sub_eq_add_neg _ _
  calc
    (c₁.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c₁.1.1 x)) -
        (c₂.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c₂.1.1 x))
        = (c₁.1.2 w.1 - c₂.1.2 w.1) +
          projQ R ((algebraMap R (FractionRing R) r)⁻¹ * (c₁.1.1 x - c₂.1.1 x)) := by
        rw [mul_sub, map_sub]; abel
    _ = projQ R (h w.1) +
          projQ R ((algebraMap R (FractionRing R) r)⁻¹ * -(r • h w.1)) := by
        rw [hdiff2, hdiff1, map_smul]
    _ = projQ R (h w.1) + projQ R (-(h w.1)) := by
        congr 2
        simp only [Algebra.smul_def, mul_neg]
        rw [← mul_assoc, inv_mul_cancel₀ (algebraMap_ne_zero hr), one_mul]
    _ = 0 := by rw [map_neg, add_neg_cancel]

private noncomputable def torsionPairingOnKer {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) :
    LinearMap.ker (evalMap A n) →ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R) :=
  have hrep : ∀ u : LinearMap.ker (evalMap A n),
      ∃ c : HomICocycle A n, (LinearMap.range (homICoboundaryMap A n)).mkQ c = u.1 :=
    fun u => Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) u.1
  { toFun := fun u =>
      pairCocycle A n (Classical.choose (hrep u))
        (ker_evalMap_vanishes A n (Classical.choose (hrep u))
          (by rw [Classical.choose_spec (hrep u)]; exact u.2))
    map_add' := fun u₁ u₂ => by
      let c₁ := Classical.choose (hrep u₁)
      let c₂ := Classical.choose (hrep u₂)
      let c₁₂ := Classical.choose (hrep (u₁ + u₂))
      have hc₁ : (LinearMap.range (homICoboundaryMap A n)).mkQ c₁ = u₁.1 :=
        Classical.choose_spec (hrep u₁)
      have hc₂ : (LinearMap.range (homICoboundaryMap A n)).mkQ c₂ = u₂.1 :=
        Classical.choose_spec (hrep u₂)
      have hc₁₂ : (LinearMap.range (homICoboundaryMap A n)).mkQ c₁₂ = (u₁ + u₂).1 :=
        Classical.choose_spec (hrep (u₁ + u₂))
      have h0₁ := ker_evalMap_vanishes A n c₁ (by rw [hc₁]; exact u₁.2)
      have h0₂ := ker_evalMap_vanishes A n c₂ (by rw [hc₂]; exact u₂.2)
      have h0₁₂ := ker_evalMap_vanishes A n c₁₂ (by rw [hc₁₂]; exact (u₁ + u₂).2)
      have h0s : ∀ z : cocycles A (n + 1), (c₁ + c₂).1.1 z.1 = 0 := fun z => by
        change c₁.1.1 z.1 + c₂.1.1 z.1 = 0; rw [h0₁ z, h0₂ z, add_zero]
      have heq : (LinearMap.range (homICoboundaryMap A n)).mkQ c₁₂ =
          (LinearMap.range (homICoboundaryMap A n)).mkQ (c₁ + c₂) := by
        rw [map_add, hc₁, hc₂, hc₁₂]; rfl
      rw [pairCocycle_eq_of_mkQ_eq A n c₁₂ (c₁ + c₂) h0₁₂ h0s heq]
      apply LinearMap.ext; rintro ⟨q, hq⟩
      rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
      rcases (mem_satB_iff A n w).mp hq with ⟨r, hr, x, hx⟩
      rw [LinearMap.add_apply,
        pairCocycle_apply A n (c₁ + c₂) h0s w hq r hr x hx,
        pairCocycle_apply A n c₁ h0₁ w hq r hr x hx,
        pairCocycle_apply A n c₂ h0₂ w hq r hr x hx]
      change (c₁.1.2 w.1 + c₂.1.2 w.1) +
          projQ R ((algebraMap R (FractionRing R) r)⁻¹ * (c₁.1.1 x + c₂.1.1 x)) = _
      rw [mul_add, map_add]
      abel
    map_smul' := fun s u => by
      let c := Classical.choose (hrep u)
      let cs := Classical.choose (hrep (s • u))
      have hc : (LinearMap.range (homICoboundaryMap A n)).mkQ c = u.1 :=
        Classical.choose_spec (hrep u)
      have hcs : (LinearMap.range (homICoboundaryMap A n)).mkQ cs = (s • u).1 :=
        Classical.choose_spec (hrep (s • u))
      have h0 := ker_evalMap_vanishes A n c (by rw [hc]; exact u.2)
      have h0s := ker_evalMap_vanishes A n cs (by rw [hcs]; exact (s • u).2)
      have h0sc : ∀ z : cocycles A (n + 1), (s • c).1.1 z.1 = 0 := fun z => by
        change s • c.1.1 z.1 = 0; rw [h0 z, smul_zero]
      have heq : (LinearMap.range (homICoboundaryMap A n)).mkQ cs =
          (LinearMap.range (homICoboundaryMap A n)).mkQ (s • c) := by
        rw [map_smul, hc, hcs]; rfl
      rw [pairCocycle_eq_of_mkQ_eq A n cs (s • c) h0s h0sc heq]
      apply LinearMap.ext; rintro ⟨q, hq⟩
      rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
      rcases (mem_satB_iff A n w).mp hq with ⟨r, hr, x, hx⟩
      rw [RingHom.id_apply, LinearMap.smul_apply,
        pairCocycle_apply A n (s • c) h0sc w hq r hr x hx,
        pairCocycle_apply A n c h0 w hq r hr x hx]
      change s • c.1.2 w.1 +
          projQ R ((algebraMap R (FractionRing R) r)⁻¹ * (s • c.1.1 x)) =
        s • (c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x))
      rw [smul_add]
      congr 1
      rw [mul_smul_comm, map_smul] }

private lemma torsionPairingOnKer_apply {R : Type} [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n)
    (hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n))
    (w : cocycles A (n + 1 + 1))
    (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
    (r : R) (hr : r ≠ 0) (x : A.X (n + 1)) (hx : r • w.1 = A.d (n + 1) x) :
    torsionPairingOnKer A n ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩
      ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
      c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
  dsimp only [torsionPairingOnKer, LinearMap.coe_mk, AddHom.coe_mk]
  set c₀ := Classical.choose
    (Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n))
      ((LinearMap.range (homICoboundaryMap A n)).mkQ c))
  have hc₀ : (LinearMap.range (homICoboundaryMap A n)).mkQ c₀ =
      (LinearMap.range (homICoboundaryMap A n)).mkQ c :=
    Classical.choose_spec
      (Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n))
        ((LinearMap.range (homICoboundaryMap A n)).mkQ c))
  have h0₀ : ∀ z : cocycles A (n + 1), c₀.1.1 z.1 = 0 :=
    ker_evalMap_vanishes A n c₀ (by rw [hc₀]; exact hker)
  have h0 : ∀ z : cocycles A (n + 1), c.1.1 z.1 = 0 :=
    ker_evalMap_vanishes A n c hker
  rw [pairCocycle_eq_of_mkQ_eq A n c₀ c h0₀ h0 hc₀]
  exact pairCocycle_apply A n c h0 w htor r hr x hx

private lemma torsionPairingOnKer_surjective {R : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (A : CochainComplexR R) (n : ℤ) :
    Function.Surjective (torsionPairingOnKer A n) := by
  have : Module.Injective R (QModR R) := injective_qModR R
  intro β
  let incSat : satB A n →ₗ[R] A.X (n + 1 + 1) :=
    (cocycles A (n + 1 + 1)).subtype.comp (satB A n).subtype
  have hincSat : Function.Injective incSat :=
    (cocycles A (n + 1 + 1)).injective_subtype.comp (satB A n).injective_subtype
  let eSat : satB A n ≃ₗ[R] LinearMap.range incSat :=
    LinearEquiv.ofInjective incSat hincSat
  let g₀ : LinearMap.range incSat →ₗ[R] QModR R :=
    (β.comp (satBToTorsion A n)).comp eSat.symm.toLinearMap
  rcases extend_from_submodule (LinearMap.range incSat) g₀ with ⟨g, hg⟩
  have hg_sat : ∀ w : satB A n, g w.1.1 = β (satBToTorsion A n w) := by
    intro w
    have h1 := hg (eSat w)
    have hval : (eSat w).1 = w.1.1 := rfl
    rw [hval] at h1
    rw [h1]
    simp only [g₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hg_d : g.comp (A.d (n + 1)) = 0 := by
    ext x
    let w : cocycles A (n + 1 + 1) := coboundaryIntoZ A (n + 1) x
    have hw : w ∈ satB A n := by
      change (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1)
      have h0 : (coboundaries A (n + 1)).mkQ w = 0 :=
        (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
      rw [h0]; exact Submodule.zero_mem _
    change g (⟨w, hw⟩ : satB A n).1.1 = 0
    rw [hg_sat ⟨w, hw⟩]
    have h0 : (coboundaries A (n + 1)).mkQ w = 0 :=
      (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
    have hsub0 : satBToTorsion A n ⟨w, hw⟩ = 0 := Subtype.ext h0
    rw [hsub0, map_zero]
  have h0g : homIDiff A n (0, g) = 0 := by
    apply Prod.ext
    · ext x; simp [homIDiff]
    · change (projQ R).comp 0 + g.comp (A.d (n + 1)) = 0
      rw [LinearMap.comp_zero, zero_add, hg_d]
  let c : HomICocycle A n := ⟨(0, g), h0g⟩
  have hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n) := by
    change evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ c) = 0
    apply LinearMap.ext; intro q; refine Quotient.inductionOn' q fun z => ?_
    apply IsFractionRing.injective R (FractionRing R)
    change inclR R (evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ c)
      ((coboundaries A n).mkQ z)) = inclR R 0
    rw [inclR_evalMap_apply, map_zero]
    rfl
  refine ⟨⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩, ?_⟩
  apply LinearMap.ext; rintro ⟨q, hq⟩
  rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
  rcases (mem_satB_iff A n w).mp hq with ⟨r, hr, x, hx⟩
  rw [torsionPairingOnKer_apply A n c hker w hq r hr x hx]
  have h0 : c.1.1 x = 0 := rfl
  rw [h0, mul_zero, map_zero, add_zero]
  exact hg_sat ⟨w, hq⟩

private lemma torsionPairingOnKer_injective {R : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (A : CochainComplexR R) (n : ℤ)
    (hfin : Module.Finite R (Cohom A (n + 1))) :
    Function.Injective (torsionPairingOnKer A n) := by
  have : Module.Injective R (FractionRing R) := injective_fractionRing R
  have : Module.Injective R (QModR R) := injective_qModR R
  intro u₁ u₂ hu
  have hzero : torsionPairingOnKer A n (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
  suffices h : u₁ - u₂ = 0 from sub_eq_zero.mp h
  rcases Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) (u₁ - u₂).1 with ⟨c, hc⟩
  have hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n) := by
    rw [hc]; exact (u₁ - u₂).2
  have hc0 : ∀ z : cocycles A (n + 1), c.1.1 z.1 = 0 := ker_evalMap_vanishes A n c hker
  have hpair0 : torsionPairingOnKer A n ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩ = 0 := by
    have : (⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩ : LinearMap.ker (evalMap A n)) =
        u₁ - u₂ := Subtype.ext hc
    rw [this]; exact hzero
  let h₀ : satB A n →ₗ[R] FractionRing R := -(torsionLiftQ A n c.1.1 hc0)
  have hh₀_proj : ∀ w : satB A n, projQ R (h₀ w) = c.1.2 w.1.1 := by
    intro w
    rcases (mem_satB_iff A n w.1).mp w.2 with ⟨r, hr, x, hx⟩
    have hp := LinearMap.congr_fun hpair0 ⟨(coboundaries A (n + 1)).mkQ w.1, w.2⟩
    rw [torsionPairingOnKer_apply A n c hker w.1 w.2 r hr x hx, LinearMap.zero_apply] at hp
    change projQ R (-(torsionLiftQ A n c.1.1 hc0 w)) = c.1.2 w.1.1
    rw [torsionLiftQ_eq A n c.1.1 hc0 w.1 w.2 r hr x hx, map_neg]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm, ← neg_add_eq_zero]; simpa [add_comm] using hp)
  have hh₀_d : ∀ x : A.X (n + 1),
      h₀ ⟨coboundaryIntoZ A (n + 1) x, by
        change (coboundaries A (n + 1)).mkQ (coboundaryIntoZ A (n + 1) x) ∈ TorsionCohom A (n + 1)
        have h0 : (coboundaries A (n + 1)).mkQ (coboundaryIntoZ A (n + 1) x) = 0 :=
          (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
        rw [h0]; exact Submodule.zero_mem _⟩ = -(c.1.1 x) := by
    intro x
    change -(torsionLiftQ A n c.1.1 hc0 ⟨coboundaryIntoZ A (n + 1) x, _⟩) = -(c.1.1 x)
    rw [torsionLiftQ_eq A n c.1.1 hc0 (coboundaryIntoZ A (n + 1) x) _ 1 one_ne_zero x (one_smul _ _),
      map_one, inv_one, one_mul]
  let Qtf := Cohom A (n + 1) ⧸ TorsionCohom A (n + 1)
  have : Module.Finite R Qtf :=
    Module.Finite.of_surjective (TorsionCohom A (n + 1)).mkQ (Submodule.mkQ_surjective _)
  have : Module.IsTorsionFree R Qtf := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free R Qtf := Module.free_of_finite_type_torsion_free'
  have : Module.Projective R Qtf := Module.Projective.of_free
  let qMap : cocycles A (n + 1 + 1) →ₗ[R] Qtf :=
    (TorsionCohom A (n + 1)).mkQ.comp (coboundaries A (n + 1)).mkQ
  have hqSurj : Function.Surjective qMap :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  rcases Module.projective_lifting_property qMap LinearMap.id hqSurj with ⟨sec, hsec⟩
  rcases Module.projective_lifting_property (projQ R)
      (c.1.2.comp ((cocycles A (n + 1 + 1)).subtype.comp sec)) (projQ_surjective R) with ⟨hQ, hhQ⟩
  have hmem_sat : ∀ z : cocycles A (n + 1 + 1), z - sec (qMap z) ∈ satB A n := by
    intro z
    have h0 : qMap (z - sec (qMap z)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply qMap sec, hsec, LinearMap.id_apply, sub_self]
    exact (Submodule.Quotient.mk_eq_zero (TorsionCohom A (n + 1))).mp h0
  let hZ : cocycles A (n + 1 + 1) →ₗ[R] FractionRing R :=
    { toFun := fun z => h₀ ⟨z - sec (qMap z), hmem_sat z⟩ + hQ (qMap z)
      map_add' := fun z₁ z₂ => by
        have hsub : (⟨(z₁ + z₂) - sec (qMap (z₁ + z₂)), hmem_sat (z₁ + z₂)⟩ : satB A n) =
            ⟨z₁ - sec (qMap z₁), hmem_sat z₁⟩ + ⟨z₂ - sec (qMap z₂), hmem_sat z₂⟩ := by
          apply Subtype.ext
          change (z₁ + z₂) - sec (qMap (z₁ + z₂)) = (z₁ - sec (qMap z₁)) + (z₂ - sec (qMap z₂))
          rw [map_add, map_add]; abel
        rw [hsub, map_add, map_add, map_add]; abel
      map_smul' := fun s z => by
        have hsub : (⟨(s • z) - sec (qMap (s • z)), hmem_sat (s • z)⟩ : satB A n) =
            s • ⟨z - sec (qMap z), hmem_sat z⟩ := by
          apply Subtype.ext
          change s • z - sec (qMap (s • z)) = s • (z - sec (qMap z))
          rw [map_smul, map_smul, smul_sub]
        rw [hsub, map_smul, map_smul, map_smul, RingHom.id_apply, smul_add] }
  rcases extend_from_submodule (cocycles A (n + 1 + 1)) hZ with ⟨h, hh⟩
  have hh_d : -(h.comp (A.d (n + 1))) = c.1.1 := by
    ext x
    change -(h (coboundaryIntoZ A (n + 1) x).1) = c.1.1 x
    rw [hh (coboundaryIntoZ A (n + 1) x)]
    have hq0 : qMap (coboundaryIntoZ A (n + 1) x) = 0 := by
      have hb0 : (coboundaries A (n + 1)).mkQ (coboundaryIntoZ A (n + 1) x) = 0 :=
        (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
      simp only [qMap, LinearMap.comp_apply, hb0, map_zero]
    change -(h₀ ⟨coboundaryIntoZ A (n + 1) x - sec (qMap (coboundaryIntoZ A (n + 1) x)), _⟩ +
        hQ (qMap (coboundaryIntoZ A (n + 1) x))) = c.1.1 x
    have hsub : (⟨coboundaryIntoZ A (n + 1) x - sec (qMap (coboundaryIntoZ A (n + 1) x)),
        hmem_sat (coboundaryIntoZ A (n + 1) x)⟩ : satB A n) =
        ⟨coboundaryIntoZ A (n + 1) x, by
          change (coboundaries A (n + 1)).mkQ (coboundaryIntoZ A (n + 1) x) ∈ TorsionCohom A (n + 1)
          have hb0 : (coboundaries A (n + 1)).mkQ (coboundaryIntoZ A (n + 1) x) = 0 :=
            (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
          rw [hb0]; exact Submodule.zero_mem _⟩ := by
      apply Subtype.ext
      change coboundaryIntoZ A (n + 1) x - sec (qMap (coboundaryIntoZ A (n + 1) x)) =
        coboundaryIntoZ A (n + 1) x
      rw [hq0, map_zero, sub_zero]
    rw [hsub, hq0, map_zero, add_zero, hh₀_d x, neg_neg]
  have hker_g : ∀ z : A.X (n + 1 + 1), A.d (n + 1 + 1) z = 0 →
      (c.1.2 - (projQ R).comp h) z = 0 := by
    intro z hz
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    have hhz : h z = hZ ⟨z, hz⟩ := hh ⟨z, hz⟩
    rw [hhz]
    change c.1.2 z = projQ R (h₀ ⟨⟨z, hz⟩ - sec (qMap ⟨z, hz⟩), hmem_sat ⟨z, hz⟩⟩ + hQ (qMap ⟨z, hz⟩))
    rw [map_add, hh₀_proj ⟨⟨z, hz⟩ - sec (qMap ⟨z, hz⟩), hmem_sat ⟨z, hz⟩⟩]
    have hhq := LinearMap.congr_fun hhQ (qMap ⟨z, hz⟩)
    simp only [LinearMap.comp_apply] at hhq
    rw [hhq]
    change c.1.2 z = c.1.2 (z - (sec (qMap ⟨z, hz⟩)).1) + c.1.2 (sec (qMap ⟨z, hz⟩)).1
    rw [map_sub, sub_add_cancel]
  rcases factor_through_injective (A.d (n + 1 + 1)) (c.1.2 - (projQ R).comp h) hker_g with ⟨k, hk⟩
  have hcb : homICoboundaryMap A n (h, k) = c := by
    apply (HomICocycle.mk.injEq _ _ _ _).mpr
    apply Prod.ext
    · exact hh_d
    · change (projQ R).comp h + k.comp (A.d (n + 1 + 1)) = c.1.2
      rw [hk, add_sub_cancel]
  apply Subtype.ext
  rw [← hc]
  change (LinearMap.range (homICoboundaryMap A n)).mkQ c = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨(h, k), hcb⟩

private lemma projective_dual_of_finite {R M : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Projective R (M →ₗ[R] R) := by
  rcases Module.Finite.exists_fin (R := R) (M := M) with ⟨k, f, hf⟩
  let emb : (M →ₗ[R] R) →ₗ[R] (Fin k → R) :=
    { toFun := fun φ i => φ (f i)
      map_add' := fun φ₁ φ₂ => by ext i; rfl
      map_smul' := fun r φ => by ext i; rfl }
  have hemb : Function.Injective emb := by
    intro φ₁ φ₂ h
    apply LinearMap.ext; intro m
    have hm : m ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      exact congrFun h i
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro r x _ hx
      rw [map_smul, map_smul, hx]
  have : Module.Finite R (LinearMap.range emb) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range emb))
  have : Module.Free R (LinearMap.range emb) := Module.free_of_finite_type_torsion_free'
  have : Module.Free R (M →ₗ[R] R) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective emb hemb).symm
  exact Module.Projective.of_free

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_74097.main := by
  intro R _ _ _ A hfree n
  have h1 : Function.Bijective (coaugCohom A n) := coaugCohom_bijective A hfree n
  have h2 : Function.Surjective (evalMap A n) := evalMap_surjective A n
  have h3 : Module.Finite R (Cohom A (n + 1)) →
      ∃ ψ : LinearMap.ker (evalMap A n) ≃ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R),
        ∀ (c : HomICocycle A n)
          (hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n))
          (w : cocycles A (n + 1 + 1))
          (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
          (r : R) (_ : r ≠ 0) (x : A.X (n + 1)),
          r • w.1 = A.d (n + 1) x →
          ψ ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩
            ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
            c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
    intro hfin1
    let ψ : LinearMap.ker (evalMap A n) ≃ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R) :=
      LinearEquiv.ofBijective (torsionPairingOnKer A n)
        ⟨torsionPairingOnKer_injective A n hfin1, torsionPairingOnKer_surjective A n⟩
    refine ⟨ψ, fun c hker w htor r hr x hx => ?_⟩
    exact torsionPairingOnKer_apply A n c hker w htor r hr x hx
  refine ⟨h1, h2, h3, fun hfin0 hfin1 => ?_⟩
  rcases h3 hfin1 with ⟨ψ, _⟩
  have : Module.Finite R (Cohom A n) := hfin0
  have : Module.Projective R (Cohom A n →ₗ[R] R) := projective_dual_of_finite
  rcases Module.projective_lifting_property (evalMap A n) LinearMap.id h2 with ⟨s, hs⟩
  let splitEquiv : HomICohom A n ≃ₗ[R] (Cohom A n →ₗ[R] R) × LinearMap.ker (evalMap A n) :=
    { toFun := fun x =>
        (evalMap A n x, ⟨x - s (evalMap A n x), by
          change evalMap A n (x - s (evalMap A n x)) = 0
          rw [map_sub, ← LinearMap.comp_apply (evalMap A n) s, hs, LinearMap.id_apply, sub_self]⟩)
      invFun := fun p => s p.1 + p.2.1
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add (evalMap A n) x y
        · apply Subtype.ext
          change (x + y) - s (evalMap A n (x + y)) =
            (x - s (evalMap A n x)) + (y - s (evalMap A n y))
          rw [map_add, map_add]; abel
      map_smul' := fun r x => by
        apply Prod.ext
        · exact map_smul (evalMap A n) r x
        · apply Subtype.ext
          change r • x - s (evalMap A n (r • x)) = r • (x - s (evalMap A n x))
          rw [map_smul, map_smul, smul_sub]
      left_inv := fun x => by
        change s (evalMap A n x) + (x - s (evalMap A n x)) = x
        exact add_sub_cancel _ _
      right_inv := fun p => by
        have hp2 : evalMap A n p.2.1 = 0 := p.2.2
        have hp1 : evalMap A n (s p.1 + p.2.1) = p.1 := by
          rw [map_add, ← LinearMap.comp_apply (evalMap A n) s, hs, LinearMap.id_apply, hp2, add_zero]
        apply Prod.ext
        · exact hp1
        · apply Subtype.ext
          change (s p.1 + p.2.1) - s (evalMap A n (s p.1 + p.2.1)) = p.2.1
          rw [hp1, add_sub_cancel_left] }
  exact ⟨(LinearEquiv.ofBijective (coaugCohom A n) h1).trans
    (splitEquiv.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) ψ))⟩
