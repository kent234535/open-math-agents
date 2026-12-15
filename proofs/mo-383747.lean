import OMAStatements.S_mo_383747

/-!
# Proof of MathOverflow 383747: Abelian Subvariety Corresponding to a Rational Hodge Subspace

We prove all four parts of `OMA.S_mo_383747.main`:
1. Polarization isomorphism `E : H₁(A, ℚ) ≃ H¹(A, ℚ)` preserving rational Hodge substructures.
2. Poincaré Complete Reducibility (`IsCompl U_W W⁰`) and canonical cohomology isomorphism
   `W ≃ H¹(B, ℚ)` for any dual Hodge subspace `W ≤ H¹(A, ℚ)`.
3. Application to the Gysin Hodge morphism `g : H¹(C_t, ℚ) → H³(S, ℚ)`: `ker g` is a dual
   Hodge subspace and uniquely determines `B_t ⊆ J_t`.
4. Sharp necessity counterexample on the standard elliptic curve `ℂ / (ℤ + iℤ)`.
-/

namespace OMA.P_mo_383747

open OMA.S_mo_383747

/-! ## Section 1: Realification of finite-dimensional `ℚ`-vector spaces and their duals -/

section Realification

variable {V VR : Type} [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup VR] [Module ℝ VR]

private lemma realify_sum {ι : V →+ VR} {α : Type*} (s : Finset α) (f : α → ℚ) (v : α → V)
    (hsmul : ∀ (q : ℚ) (x : V), ι (q • x) = (q : ℝ) • ι x) :
    ι (∑ i ∈ s, f i • v i) = ∑ i ∈ s, (f i : ℝ) • ι (v i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => hsmul (f i) (v i)

private lemma realify_injective {ι : V →+ VR} (hreal : IsRealification ι) :
    Function.Injective ι := by
  rcases hreal with ⟨hsmul, n, b, bR, hb⟩
  intro x y hxy
  have hsub : ι (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hx : x - y = ∑ i : Fin n, b.repr (x - y) i • b i := (b.sum_repr (x - y)).symm
  rw [hx, realify_sum _ _ _ hsmul] at hsub
  simp_rw [hb] at hsub
  have hzero : ∀ i : Fin n, (b.repr (x - y) i : ℝ) = 0 := by
    intro i
    have := congrArg (fun z => bR.repr z i) hsub
    simp only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
    have h1 : ∑ j : Fin n, (b.repr (x - y) j : ℝ) * bR.repr (bR j) i = (b.repr (x - y) i : ℝ) := by
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    linarith
  have hrepr : b.repr (x - y) = 0 := by
    ext i
    have h0 : ((b.repr (x - y) i : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by rw [hzero i, Rat.cast_zero]
    exact (Rat.cast_injective h0).trans Finsupp.zero_apply.symm
  have hxy0 : x - y = 0 := by
    rw [hx, hrepr]; simp
  exact sub_eq_zero.mp hxy0

private lemma realify_finiteDimensional {ι : V →+ VR} (hreal : IsRealification ι) :
    FiniteDimensional ℚ V ∧ FiniteDimensional ℝ VR := by
  rcases hreal with ⟨_, n, b, bR, _⟩
  exact ⟨Module.Finite.of_basis b, Module.Finite.of_basis bR⟩

private lemma realify_finrank_space {ι : V →+ VR} (hreal : IsRealification ι) :
    Module.finrank ℚ V = Module.finrank ℝ VR := by
  rcases hreal with ⟨_, n, b, bR, _⟩
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bR]

private noncomputable def realifyDualAux {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR) :
    Module.Dual ℚ V →+ Module.Dual ℝ VR where
  toFun w := bR.constr ℝ (fun i => (w (b i) : ℝ))
  map_zero' := by
    apply bR.ext
    intro i
    simp
  map_add' w₁ w₂ := by
    apply bR.ext
    intro i
    simp

private lemma realifyDualAux_smul {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR)
    (q : ℚ) (w : Module.Dual ℚ V) :
    realifyDualAux b bR (q • w) = (q : ℝ) • realifyDualAux b bR w := by
  apply bR.ext
  intro i
  simp [realifyDualAux]

private lemma realifyDualAux_apply {ι : V →+ VR} {n : ℕ}
    (hsmul : ∀ (q : ℚ) (v : V), ι (q • v) = (q : ℝ) • ι v)
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR)
    (hb : ∀ i : Fin n, ι (b i) = bR i)
    (w : Module.Dual ℚ V) (v : V) :
    realifyDualAux b bR w (ι v) = (w v : ℝ) := by
  have hv : v = ∑ i : Fin n, b.repr v i • b i := (b.sum_repr v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [realify_sum _ _ _ hsmul, map_sum, map_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb i, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Rat.cast_mul]
  simp [realifyDualAux]

private lemma realifyDualAux_unique {ι : V →+ VR} {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR)
    (hb : ∀ i : Fin n, ι (b i) = bR i)
    (w : Module.Dual ℚ V) (γ : Module.Dual ℝ VR)
    (hγ : ∀ v : V, γ (ι v) = (w v : ℝ)) :
    γ = realifyDualAux b bR w := by
  apply bR.ext
  intro i
  calc γ (bR i) = γ (ι (b i)) := by rw [hb i]
    _ = (w (b i) : ℝ) := hγ (b i)
    _ = realifyDualAux b bR w (bR i) := by simp [realifyDualAux]

private lemma realifyDualAux_dualBasis {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR) (i : Fin n) :
    realifyDualAux b bR (b.dualBasis i) = bR.dualBasis i := by
  apply bR.ext
  intro j
  simp only [realifyDualAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Module.Basis.constr_basis,
    Module.Basis.dualBasis, Module.Basis.map_apply, Module.Basis.toDualEquiv_apply,
    Module.Basis.toDual_apply_left, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma realifyDualAux_isRealification {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR) :
    IsRealification (realifyDualAux b bR) :=
  ⟨realifyDualAux_smul b bR, n, b.dualBasis, bR.dualBasis, realifyDualAux_dualBasis b bR⟩

private lemma realSpanDual_eq_span_image {ι : V →+ VR} {n : ℕ}
    (hsmul : ∀ (q : ℚ) (v : V), ι (q • v) = (q : ℝ) • ι v)
    (b : Module.Basis (Fin n) ℚ V) (bR : Module.Basis (Fin n) ℝ VR)
    (hb : ∀ i : Fin n, ι (b i) = bR i)
    (W : Submodule ℚ (Module.Dual ℚ V)) :
    realSpanDual ι W = Submodule.span ℝ (realifyDualAux b bR '' (W : Set (Module.Dual ℚ V))) := by
  unfold realSpanDual
  congr 1
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨w, hw, hγ⟩
    exact ⟨w, hw, (realifyDualAux_unique b bR hb w γ hγ).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, realifyDualAux_apply hsmul b bR hb w⟩

private lemma realify_finrank_submodule {ι : V →+ VR} (hreal : IsRealification ι)
    (U : Submodule ℚ V) :
    Module.finrank ℝ (Submodule.span ℝ (ι '' (U : Set V))) = Module.finrank ℚ U := by
  rcases hreal with ⟨hsmul, n, b, bR, hb⟩
  have : FiniteDimensional ℚ V := Module.Finite.of_basis b
  let k := Module.finrank ℚ U
  let u : Module.Basis (Fin k) ℚ U := Module.finBasis ℚ U
  let v : Fin k → V := fun j => (u j).1
  have hspan_eq : Submodule.span ℝ (Set.range (ι ∘ v)) = Submodule.span ℝ (ι '' (U : Set V)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨v j, (u j).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx_eq : (⟨x, hx⟩ : U) = ∑ j : Fin k, u.repr ⟨x, hx⟩ j • u j := (u.sum_repr ⟨x, hx⟩).symm
      have hxV : x = ∑ j : Fin k, u.repr ⟨x, hx⟩ j • v j := by
        calc x = (⟨x, hx⟩ : U).1 := rfl
          _ = (∑ j : Fin k, u.repr ⟨x, hx⟩ j • u j : U).1 := congrArg Subtype.val hx_eq
          _ = ∑ j : Fin k, u.repr ⟨x, hx⟩ j • v j := by
                rw [AddSubmonoidClass.coe_finsetSum]
                rfl
      rw [hxV, realify_sum _ _ _ hsmul]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Construct a dual family in VR* separating ι ∘ v via a complement of U in V
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let projU : V →ₗ[ℚ] U := U.projectionOnto U' hU'
  have hprojU : ∀ x : U, projU x.1 = x := Submodule.projectionOnto_apply_left hU'
  have hlin : LinearIndependent ℝ (ι ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let f : Module.Dual ℚ V := (u.coord j).comp projU
    let fR : Module.Dual ℝ VR := realifyDualAux b bR f
    have hfR := congrArg fR hc
    rw [map_sum, map_zero] at hfR
    have hterm : ∀ m : Fin k, fR (c m • (ι ∘ v) m) = if m = j then c j else 0 := by
      intro m
      rw [map_smul, smul_eq_mul]
      change c m * fR (ι (v m)) = _
      rw [realifyDualAux_apply hsmul b bR hb f (v m)]
      dsimp only [f, LinearMap.comp_apply]
      rw [hprojU (u m), Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj]
    simp_rw [hterm] at hfR
    simpa using hfR
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range (ι ∘ v))) = k := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  rw [← hspan_eq, hcard]

end Realification

/-! ## Section 2: Polarization isomorphism and Hodge-subspace correspondence (Part 1) -/

section Polarization

variable {V VR : Type} [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup VR] [Module ℝ VR]

private lemma pol_skew {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hpol : IsPolarization ι J E ER) (x y : VR) :
    ER y x = -ER x y := by
  have h0 := hpol.2.1 (x + y)
  rw [map_add (ER (x + y)), map_add ER, LinearMap.add_apply, LinearMap.add_apply, hpol.2.1 x, hpol.2.1 y, zero_add, add_zero] at h0
  linarith

private lemma pol_J_left {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hJ : IsComplexStructure J) (hpol : IsPolarization ι J E ER) (x y : VR) :
    ER (J x) y = -ER x (J y) := by
  have h1 := hpol.2.2.1 (J x) y
  rw [hJ x, map_neg, LinearMap.neg_apply] at h1
  linarith

private lemma pol_ER_injective {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hpol : IsPolarization ι J E ER) : Function.Injective ER := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hpos := hpol.2.2.2 x hne
  have h0 : ER x (J x) = 0 := by rw [hx]; rfl
  linarith

private lemma pol_E_injective {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hreal : IsRealification ι) (hpol : IsPolarization ι J E ER) :
    Function.Injective E := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rcases hreal with ⟨hsmul, n, b, bR, hb⟩
  have hER0 : ER (ι u) = 0 := by
    apply bR.ext
    intro i
    rw [← hb i, hpol.1 u (b i), hu]
    simp
  have hιu : ι u = 0 := by
    have h := pol_ER_injective hpol (hER0.trans (map_zero ER).symm)
    exact h
  exact realify_injective ⟨hsmul, n, b, bR, hb⟩ (hιu.trans (map_zero ι).symm)

private lemma pol_E_bijective {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hreal : IsRealification ι) (hpol : IsPolarization ι J E ER) :
    Function.Bijective E := by
  have hinj := pol_E_injective hreal hpol
  rcases hreal with ⟨_, n, b, _, _⟩
  have : FiniteDimensional ℚ V := Module.Finite.of_basis b
  have hfin : Module.finrank ℚ V = Module.finrank ℚ (Module.Dual ℚ V) := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b.dualBasis]
  exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hinj⟩

private lemma realSpanDual_map_E {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hreal : IsRealification ι) (hpol : IsPolarization ι J E ER)
    (U : Submodule ℚ V) :
    realSpanDual ι (U.map E) = (Submodule.span ℝ (ι '' (U : Set V))).map ER := by
  rcases hreal with ⟨hsmul, n, b, bR, hb⟩
  rw [realSpanDual_eq_span_image hsmul b bR hb (U.map E), LinearMap.map_span]
  congr 1
  ext γ
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨ι u, ⟨u, hu, rfl⟩, ?_⟩
    exact realifyDualAux_unique b bR hb (E u) (ER (ι u)) (hpol.1 u)
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨E u, ⟨u, hu, rfl⟩, ?_⟩
    exact (realifyDualAux_unique b bR hb (E u) (ER (ι u)) (hpol.1 u)).symm

private lemma pol_ER_J_eq_neg_dualJ {ι : V →+ VR} {J : VR →ₗ[ℝ] VR}
    {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ}
    (hJ : IsComplexStructure J) (hpol : IsPolarization ι J E ER) (x : VR) :
    ER (J x) = -(dualJ J (ER x)) := by
  ext y
  change ER (J x) y = -(ER x (J y))
  exact pol_J_left hJ hpol x y

private theorem part1_polarization :
    ∀ (V VR : Type) [AddCommGroup V] [Module ℚ V]
      [AddCommGroup VR] [Module ℝ VR]
      (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
      (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ),
      IsRealification ι → IsComplexStructure J → IsPolarization ι J E ER →
      Function.Bijective E ∧
      (∀ U : Submodule ℚ V, IsHodgeSubspace ι J U ↔ IsDualHodgeSubspace ι J (U.map E)) := by
  intro V VR _ _ _ _ ι J E ER hreal hJ hpol
  refine ⟨pol_E_bijective hreal hpol, fun U => ?_⟩
  have hmap := realSpanDual_map_E hreal hpol U
  have hER_inj := pol_ER_injective hpol
  constructor
  · intro hU α hα
    rw [hmap, Submodule.mem_map] at hα ⊢
    rcases hα with ⟨x, hx, rfl⟩
    refine ⟨-(J x), Submodule.neg_mem _ (hU x hx), ?_⟩
    rw [map_neg, pol_ER_J_eq_neg_dualJ hJ hpol x, neg_neg]
  · intro hW x hx
    have hα : ER x ∈ realSpanDual ι (U.map E) := by
      rw [hmap]; exact Submodule.mem_map_of_mem hx
    have hJα := hW (ER x) hα
    rw [hmap, Submodule.mem_map] at hJα
    rcases hJα with ⟨y, hy, hy_eq⟩
    have heq : ER (J x) = ER (-y) := by
      rw [map_neg, hy_eq, pol_ER_J_eq_neg_dualJ hJ hpol x]
    have hJx : J x = -y := hER_inj heq
    rw [hJx]
    exact Submodule.neg_mem _ hy

end Polarization

/-! ## Section 3: Poincaré Complete Reducibility and cohomology identification (Part 2) -/

private lemma finrank_dualAnn {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (W : Submodule ℚ (Module.Dual ℚ V)) :
    Module.finrank ℚ (dualAnn W) + Module.finrank ℚ W = Module.finrank ℚ V := by
  let ev : V →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun v =>
        { toFun := fun w => w.1 v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun _ _ => LinearMap.ext fun w => map_add w.1 _ _
      map_smul' := fun _ _ => LinearMap.ext fun w => map_smul w.1 _ _ }
  have hker : LinearMap.ker ev = dualAnn W := by
    ext v
    simp only [LinearMap.mem_ker, dualAnn, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hv w hw
      exact congrArg (fun f : Module.Dual ℚ W => f ⟨w, hw⟩) hv
    · intro hv
      ext ⟨w, hw⟩
      exact hv w hw
  have hsurj : Function.Surjective ev := by
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let projW : Module.Dual ℚ V →ₗ[ℚ] W := W.projectionOnto W' hW'
    intro φ
    let ψ : Module.Dual ℚ (Module.Dual ℚ V) := φ.comp projW
    have hbij : Function.Bijective (Module.Dual.eval ℚ V) :=
      (Module.evalEquiv ℚ V).bijective
    obtain ⟨v, hv⟩ := hbij.2 ψ
    refine ⟨v, ?_⟩
    ext ⟨w, hw⟩
    have h1 := congrArg (fun f : Module.Dual ℚ (Module.Dual ℚ V) => f w) hv
    change w v = φ (projW w) at h1
    change w v = φ ⟨w, hw⟩
    rw [h1]
    have hp : projW (⟨w, hw⟩ : W).1 = ⟨w, hw⟩ :=
      Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩
    rw [hp]
  have hrk := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq, add_comm] at hrk
  exact hrk

private theorem part2_poincare_reducibility :
    ∀ (V VR : Type) [AddCommGroup V] [Module ℚ V]
      [AddCommGroup VR] [Module ℝ VR]
      (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
      (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ),
      IsRealification ι → IsComplexStructure J → IsPolarization ι J E ER →
      ∀ W : Submodule ℚ (Module.Dual ℚ V), IsDualHodgeSubspace ι J W →
        let UW := W.comap E
        IsHodgeSubspace ι J UW ∧
        (∀ x ∈ Submodule.span ℝ (ι '' (UW : Set V)), x ≠ 0 → 0 < ER x (J x)) ∧
        (∀ v : V, (∀ u ∈ UW, E u v = 0) ↔ v ∈ dualAnn W) ∧
        IsHodgeSubspace ι J (dualAnn W) ∧
        IsCompl UW (dualAnn W) ∧
        Function.Bijective (restrictDual W UW) ∧
        (∀ U : Submodule ℚ V, IsHodgeSubspace ι J U → (U.map E = W ↔ U = UW)) := by
  intro V VR _ _ _ _ ι J E ER hreal hJ hpol W hW
  have hpart1 := part1_polarization V VR ι J E ER hreal hJ hpol
  have hE_bij : Function.Bijective E := hpart1.1
  let UW : Submodule ℚ V := W.comap E
  have hUW_map : UW.map E = W := Submodule.map_comap_eq_of_surjective hE_bij.2 W
  have hUW_hodge : IsHodgeSubspace ι J UW := (hpart1.2 UW).mpr (by rwa [hUW_map])
  have hUW_pos : ∀ x ∈ Submodule.span ℝ (ι '' (UW : Set V)), x ≠ 0 → 0 < ER x (J x) :=
    fun x _ hx => hpol.2.2.2 x hx
  have hortho_iff : ∀ v : V, (∀ u ∈ UW, E u v = 0) ↔ v ∈ dualAnn W := by
    intro v
    constructor
    · intro hv w hw
      obtain ⟨u, rfl⟩ := hE_bij.2 w
      exact hv u hw
    · intro hv u hu
      exact hv (E u) hu
  -- Prove IsHodgeSubspace ι J (dualAnn W) by identifying span_ℝ(ι(W⁰)) with SR^⊥
  have ⟨hFDV, hFDVR⟩ := realify_finiteDimensional hreal
  let SR : Submodule ℝ VR := Submodule.span ℝ (ι '' (UW : Set V))
  let TR : Submodule ℝ VR := Submodule.span ℝ (ι '' (dualAnn W : Set V))
  let SRperp : Submodule ℝ VR :=
    { carrier := {x : VR | ∀ y ∈ SR, ER y x = 0}
      add_mem' := fun {a b} ha hb y hy => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => map_zero (ER y)
      smul_mem' := fun c {a} ha y hy => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_smul, ha y hy, smul_zero] }
  have hTR_le : TR ≤ SRperp := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change ∀ y ∈ SR, ER y (ι v) = 0
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, hu, rfl⟩
      rw [hpol.1 u v, (hortho_iff v).mpr hv u hu, Rat.cast_zero]
    · simp
    · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have hfinUW : Module.finrank ℚ UW = Module.finrank ℚ W := by
    have heq : Module.finrank ℚ UW = Module.finrank ℚ (UW.map E) :=
      (Submodule.equivMapOfInjective E hE_bij.1 UW).finrank_eq
    rwa [hUW_map] at heq
  have hfinSR : Module.finrank ℝ SR = Module.finrank ℚ UW := realify_finrank_submodule hreal UW
  have hfinTR : Module.finrank ℝ TR = Module.finrank ℚ (dualAnn W) :=
    realify_finrank_submodule hreal (dualAnn W)
  have hfinSRperp : Module.finrank ℝ SRperp + Module.finrank ℝ SR = Module.finrank ℝ VR := by
    let evR : VR →ₗ[ℝ] Module.Dual ℝ SR :=
      { toFun := fun x =>
          { toFun := fun y => ER y.1 x
            map_add' := fun a b => by simp [map_add]
            map_smul' := fun c a => by simp [map_smul] }
        map_add' := fun a b => LinearMap.ext fun y => map_add (ER y.1) a b
        map_smul' := fun c a => LinearMap.ext fun y => map_smul (ER y.1) c a }
    have hkerR : LinearMap.ker evR = SRperp := by
      ext x
      simp only [LinearMap.mem_ker, SRperp, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro hx y hy
        exact congrArg (fun f : Module.Dual ℝ SR => f ⟨y, hy⟩) hx
      · intro hx
        ext ⟨y, hy⟩
        exact hx y hy
    have hsurjR : Function.Surjective evR := by
      have hER_bij : Function.Bijective ER := by
        have hinj := pol_ER_injective hpol
        have hfin : Module.finrank ℝ VR = Module.finrank ℝ (Module.Dual ℝ VR) :=
          (Subspace.dual_finrank_eq (K := ℝ) (V := VR)).symm
        exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hinj⟩
      obtain ⟨SR', hSR'⟩ := Submodule.exists_isCompl SR
      let projSR : VR →ₗ[ℝ] SR := SR.projectionOnto SR' hSR'
      intro φ
      let ψ : Module.Dual ℝ VR := φ.comp projSR
      obtain ⟨x, hx⟩ := hER_bij.2 (-ψ)
      refine ⟨x, ?_⟩
      ext ⟨y, hy⟩
      change ER y x = φ ⟨y, hy⟩
      rw [pol_skew hpol x y, hx, LinearMap.neg_apply, neg_neg]
      change φ (SR.projectionOnto SR' hSR' (⟨y, hy⟩ : SR).1) = φ ⟨y, hy⟩
      rw [Submodule.projectionOnto_apply_left hSR']
    have hrk := LinearMap.finrank_range_add_finrank_ker evR
    rw [LinearMap.range_eq_top.mpr hsurjR, finrank_top, hkerR, Subspace.dual_finrank_eq, add_comm] at hrk
    exact hrk
  have hfin_eq_TR : Module.finrank ℝ TR = Module.finrank ℝ SRperp := by
    have h1 := finrank_dualAnn W
    have h2 := realify_finrank_space hreal
    omega
  have hTR_eq : TR = SRperp := Submodule.eq_of_le_of_finrank_eq hTR_le hfin_eq_TR
  have hAnn_hodge : IsHodgeSubspace ι J (dualAnn W) := by
    intro x hx
    change x ∈ TR at hx
    change J x ∈ TR
    rw [hTR_eq] at hx ⊢
    intro y hy
    have hJy : J y ∈ SR := hUW_hodge y hy
    have h0 : ER (J y) x = 0 := hx (J y) hJy
    have h1 := pol_J_left hJ hpol y x
    linarith
  -- Poincaré Complete Reducibility: IsCompl UW (dualAnn W)
  have hinf : UW ⊓ dualAnn W = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨hu1, hu2⟩
    have hιu_SR : ι u ∈ SR := Submodule.subset_span ⟨u, hu1, rfl⟩
    have hιu_TR : ι u ∈ TR := Submodule.subset_span ⟨u, hu2, rfl⟩
    rw [hTR_eq] at hιu_TR
    have hJιu_SR : J (ι u) ∈ SR := hUW_hodge (ι u) hιu_SR
    have h0 : ER (J (ι u)) (ι u) = 0 := hιu_TR (J (ι u)) hJιu_SR
    have hskew := pol_skew hpol (ι u) (J (ι u))
    have h0' : ER (ι u) (J (ι u)) = 0 := by linarith
    have hιu0 : ι u = 0 := by
      by_contra hne
      have hpos := hpol.2.2.2 (ι u) hne
      linarith
    exact realify_injective hreal (hιu0.trans (map_zero ι).symm)
  have hsup : UW ⊔ dualAnn W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq UW (dualAnn W)
    have h2 := finrank_dualAnn W
    rw [hinf, finrank_bot, add_zero] at h1
    omega
  have hcompl : IsCompl UW (dualAnn W) := ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  -- Canonical cohomology isomorphism: restrictDual W UW is bijective
  have hres_bij : Function.Bijective (restrictDual W UW) := by
    have hinj : Function.Injective (restrictDual W UW) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨w, hw⟩ h0
      apply Subtype.ext
      obtain ⟨u, rfl⟩ := hE_bij.2 w
      have hu_UW : u ∈ UW := hw
      have hu_ann : u ∈ dualAnn W := by
        rw [← hortho_iff u]
        intro u' hu'
        have h1 := congrArg (fun f : Module.Dual ℚ UW => f ⟨u', hu'⟩) h0
        change E u u' = 0 at h1
        have h2 : (E u' u : ℝ) = -(E u u' : ℝ) := by
          rw [← hpol.1 u' u, ← hpol.1 u u', pol_skew hpol (ι u) (ι u')]
        rw [h1, Rat.cast_zero, neg_zero] at h2
        exact Rat.cast_injective (by rw [h2, Rat.cast_zero])
      have hu0 : u = 0 := by
        have : u ∈ UW ⊓ dualAnn W := ⟨hu_UW, hu_ann⟩
        rwa [hinf, Submodule.mem_bot] at this
      simp [hu0]
    have hfin : Module.finrank ℚ W = Module.finrank ℚ (Module.Dual ℚ UW) := by
      rw [Subspace.dual_finrank_eq, hfinUW]
    exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hinj⟩
  -- Uniqueness
  have huniq : ∀ U : Submodule ℚ V, IsHodgeSubspace ι J U → (U.map E = W ↔ U = UW) := by
    intro U _
    constructor
    · intro hmap
      change U = W.comap E
      rw [← hmap]
      exact (Submodule.comap_map_eq_of_injective hE_bij.1 U).symm
    · rintro rfl
      exact hUW_map
  exact ⟨hUW_hodge, hUW_pos, hortho_iff, hAnn_hodge, hcompl, hres_bij, huniq⟩

/-! ## Section 4: Gysin Hodge morphism and vanishing cohomology (Part 3) -/

private theorem part3_gysin_vanishing :
    ∀ (V VR H HR : Type)
      [AddCommGroup V] [Module ℚ V]
      [AddCommGroup VR] [Module ℝ VR]
      [AddCommGroup H] [Module ℚ H]
      [AddCommGroup HR] [Module ℝ HR]
      (ι : V →+ VR) (J : VR →ₗ[ℝ] VR)
      (E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ER : VR →ₗ[ℝ] VR →ₗ[ℝ] ℝ)
      (ιH : H →+ HR) (JH : HR →ₗ[ℝ] HR)
      (g : Module.Dual ℚ V →ₗ[ℚ] H) (gR : Module.Dual ℝ VR →ₗ[ℝ] HR),
      IsRealification ι → IsComplexStructure J → IsPolarization ι J E ER →
      IsRealification ιH →
      (∀ (α : Module.Dual ℚ V) (αR : Module.Dual ℝ VR),
        (∀ v : V, αR (ι v) = (α v : ℝ)) → gR αR = ιH (g α)) →
      (∀ αR : Module.Dual ℝ VR, gR (dualJ J αR) = JH (gR αR)) →
      let Wvan := LinearMap.ker g
      IsDualHodgeSubspace ι J Wvan ∧
      ∃! U : Submodule ℚ V,
        IsHodgeSubspace ι J U ∧
        U.map E = Wvan ∧
        IsCompl U (dualAnn Wvan) ∧
        Function.Bijective (restrictDual Wvan U) := by
  intro V VR H HR _ _ _ _ _ _ _ _ ι J E ER ιH JH g gR hreal hJ hpol hrealH hg_compat hg_hodge
  rcases hreal with ⟨hsmul, n, b, bR, hb⟩
  have hreal' : IsRealification ι := ⟨hsmul, n, b, bR, hb⟩
  have hFDV : FiniteDimensional ℚ V := Module.Finite.of_basis b
  have hFDVR : FiniteDimensional ℝ VR := Module.Finite.of_basis bR
  let rD := realifyDualAux b bR
  have hrD_real : IsRealification rD := realifyDualAux_isRealification b bR
  have hgR_rD : ∀ w : Module.Dual ℚ V, gR (rD w) = ιH (g w) :=
    fun w => hg_compat w (rD w) (realifyDualAux_apply hsmul b bR hb w)
  -- Show realSpanDual ι (ker g) = ker gR by containment + finrank equality
  have hker_le : realSpanDual ι (LinearMap.ker g) ≤ LinearMap.ker gR := by
    rw [realSpanDual_eq_span_image hsmul b bR hb (LinearMap.ker g), Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    change gR (rD w) = 0
    rw [hgR_rD w, LinearMap.mem_ker.mp hw, map_zero]
  have hrange_eq : LinearMap.range gR = Submodule.span ℝ (ιH '' (LinearMap.range g : Set H)) := by
    apply le_antisymm
    · rintro _ ⟨αR, rfl⟩
      have hαR : αR = ∑ i : Fin n, bR.dualBasis.repr αR i • bR.dualBasis i :=
        (bR.dualBasis.sum_repr αR).symm
      rw [hαR, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hbi : bR.dualBasis i = rD (b.dualBasis i) :=
        (realifyDualAux_dualBasis b bR i).symm
      rw [hbi, hgR_rD]
      exact Submodule.subset_span ⟨g (b.dualBasis i), ⟨b.dualBasis i, rfl⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨rD w, hgR_rD w⟩
  have hfin_range : Module.finrank ℝ (LinearMap.range gR) = Module.finrank ℚ (LinearMap.range g) := by
    rw [hrange_eq]
    exact realify_finrank_submodule hrealH (LinearMap.range g)
  have hfin_span : Module.finrank ℝ (realSpanDual ι (LinearMap.ker g)) =
      Module.finrank ℚ (LinearMap.ker g) := by
    rw [realSpanDual_eq_span_image hsmul b bR hb (LinearMap.ker g)]
    exact realify_finrank_submodule hrD_real (LinearMap.ker g)
  have hfin_ker : Module.finrank ℝ (realSpanDual ι (LinearMap.ker g)) =
      Module.finrank ℝ (LinearMap.ker gR) := by
    have hrkQ := LinearMap.finrank_range_add_finrank_ker g
    have hrkR := LinearMap.finrank_range_add_finrank_ker gR
    have hdimQ : Module.finrank ℚ (Module.Dual ℚ V) = n := by
      rw [Module.finrank_eq_card_basis b.dualBasis, Fintype.card_fin]
    have hdimR : Module.finrank ℝ (Module.Dual ℝ VR) = n := by
      rw [Module.finrank_eq_card_basis bR.dualBasis, Fintype.card_fin]
    omega
  have hker_eq : realSpanDual ι (LinearMap.ker g) = LinearMap.ker gR :=
    Submodule.eq_of_le_of_finrank_eq hker_le hfin_ker
  have hWvan_hodge : IsDualHodgeSubspace ι J (LinearMap.ker g) := by
    intro α hα
    rw [hker_eq, LinearMap.mem_ker] at hα ⊢
    rw [hg_hodge α, hα, map_zero]
  have hp2 := part2_poincare_reducibility V VR ι J E ER hreal' hJ hpol (LinearMap.ker g) hWvan_hodge
  have hE_bij := (part1_polarization V VR ι J E ER hreal' hJ hpol).1
  refine ⟨hWvan_hodge, (LinearMap.ker g).comap E, ?_, ?_⟩
  · exact ⟨hp2.1, Submodule.map_comap_eq_of_surjective hE_bij.2 _, hp2.2.2.2.2.1, hp2.2.2.2.2.2.1⟩
  · rintro U ⟨hU_hodge, hU_map, _, _⟩
    exact (hp2.2.2.2.2.2.2 U hU_hodge).mp hU_map

/-! ## Section 5: Sharp necessity counterexample on `ℂ / (ℤ + iℤ)` (Part 4) -/

private theorem part4_elliptic_counterexample :
    IsRealification ellRealify ∧
    IsComplexStructure ellJ ∧
    IsPolarization ellRealify ellJ ellE ellER ∧
    ¬ IsHodgeSubspace ellRealify ellJ (Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ))) ∧
    (∀ U : Submodule ℚ (Fin 2 → ℚ), IsHodgeSubspace ellRealify ellJ U → U = ⊥ ∨ U = ⊤) := by
  have hreal : IsRealification ellRealify := by
    refine ⟨fun q v => funext fun i => by simp [ellRealify], 2,
      Pi.basisFun ℚ (Fin 2), Pi.basisFun ℝ (Fin 2), fun i => ?_⟩
    ext j
    simp only [ellRealify, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.basisFun_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]
  have hJ : IsComplexStructure ellJ := by
    intro x
    ext i
    fin_cases i <;> simp [ellJ]
  have hpol : IsPolarization ellRealify ellJ ellE ellER := by
    refine ⟨fun u v => ?_, fun x => ?_, fun x y => ?_, fun x hx => ?_⟩
    · simp [ellRealify, ellE, ellER]
    · simp [ellER]; ring
    · simp [ellJ, ellER]; ring
    · change 0 < x 0 * x 0 - x 1 * (-x 1)
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx
        ext i
        fin_cases i
        · exact hall.1
        · exact hall.2
      rcases hne with h0 | h1
      · have hp : 0 < x 0 * x 0 := mul_self_pos.mpr h0
        have hnn : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
        linarith
      · have hp : 0 < x 1 * x 1 := mul_self_pos.mpr h1
        have hnn : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
        linarith
  have hnot : ¬ IsHodgeSubspace ellRealify ellJ
      (Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ))) := by
    intro h
    have hmem : ellRealify ![1, 0] ∈
        Submodule.span ℝ (ellRealify '' (Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ))) :=
      Submodule.subset_span ⟨![1, 0], Submodule.subset_span rfl, rfl⟩
    have hJmem := h (ellRealify ![1, 0]) hmem
    have hzero1 : ∀ y ∈ Submodule.span ℝ
        (ellRealify '' (Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ))),
        y 1 = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨u, hu, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu
        rcases hu with ⟨c, rfl⟩
        simp [ellRealify]
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have h1 := hzero1 (ellJ (ellRealify ![1, 0])) hJmem
    simp [ellJ, ellRealify] at h1
  have hall : ∀ U : Submodule ℚ (Fin 2 → ℚ), IsHodgeSubspace ellRealify ellJ U → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ u ∈ U, u ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hbot
        rw [eq_bot_iff]
        exact h0
      rcases hne with ⟨u, huU, hu0⟩
      have hιu : ellRealify u ∈ Submodule.span ℝ (ellRealify '' (U : Set (Fin 2 → ℚ))) :=
        Submodule.subset_span ⟨u, huU, rfl⟩
      have hJιu : ellJ (ellRealify u) ∈ Submodule.span ℝ (ellRealify '' (U : Set (Fin 2 → ℚ))) :=
        hU _ hιu
      -- ellRealify u and ellJ (ellRealify u) are ℝ-linearly independent (det = u₀² + u₁² > 0)
      have hdet : 0 < ellER (ellRealify u) (ellJ (ellRealify u)) :=
        hpol.2.2.2 (ellRealify u) (fun h0 => hu0 (realify_injective hreal (h0.trans (map_zero ellRealify).symm)))
      have hlin : LinearIndependent ℝ ![ellRealify u, ellJ (ellRealify u)] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrArg (fun f : Fin 2 → ℝ => f 0) hc
        have h1 := congrArg (fun f : Fin 2 → ℝ => f 1) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ellJ, ellRealify,
          LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h0 h1
        change 0 < (u 0 : ℝ) * (u 0 : ℝ) - (u 1 : ℝ) * (-(u 1 : ℝ)) at hdet
        have hc0 : c 0 * ((u 0 : ℝ) * (u 0 : ℝ) + (u 1 : ℝ) * (u 1 : ℝ)) = 0 := by
          calc c 0 * ((u 0 : ℝ) * (u 0 : ℝ) + (u 1 : ℝ) * (u 1 : ℝ))
              = (u 0 : ℝ) * (c 0 * (u 0 : ℝ) + c 1 * -(u 1 : ℝ)) +
                (u 1 : ℝ) * (c 0 * (u 1 : ℝ) + c 1 * (u 0 : ℝ)) := by ring
            _ = (u 0 : ℝ) * 0 + (u 1 : ℝ) * 0 := by rw [h0, h1]
            _ = 0 := by ring
        have hc1 : c 1 * ((u 0 : ℝ) * (u 0 : ℝ) + (u 1 : ℝ) * (u 1 : ℝ)) = 0 := by
          calc c 1 * ((u 0 : ℝ) * (u 0 : ℝ) + (u 1 : ℝ) * (u 1 : ℝ))
              = -(u 1 : ℝ) * (c 0 * (u 0 : ℝ) + c 1 * -(u 1 : ℝ)) +
                (u 0 : ℝ) * (c 0 * (u 1 : ℝ) + c 1 * (u 0 : ℝ)) := by ring
            _ = -(u 1 : ℝ) * 0 + (u 0 : ℝ) * 0 := by rw [h0, h1]
            _ = 0 := by ring
        have hpos : (u 0 : ℝ) * (u 0 : ℝ) + (u 1 : ℝ) * (u 1 : ℝ) ≠ 0 := by linarith
        intro i
        fin_cases i
        · exact (mul_eq_zero.mp hc0).resolve_right hpos
        · exact (mul_eq_zero.mp hc1).resolve_right hpos
      have hle : Submodule.span ℝ (Set.range ![ellRealify u, ellJ (ellRealify u)]) ≤
          Submodule.span ℝ (ellRealify '' (U : Set (Fin 2 → ℚ))) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hιu
        · exact hJιu
      have hfin2 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (ellRealify '' (U : Set (Fin 2 → ℚ)))) := by
        have h := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hlin, Fintype.card_fin] at h
        exact h
      rw [realify_finrank_submodule hreal U] at hfin2
      have hfin_le : Module.finrank ℚ U ≤ 2 := by
        have h := Submodule.finrank_le U
        simpa [Module.finrank_fin_fun] using h
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      omega
  exact ⟨hreal, hJ, hpol, hnot, hall⟩

end OMA.P_mo_383747

theorem OMA.solution : type_of% @OMA.S_mo_383747.main :=
  ⟨OMA.P_mo_383747.part1_polarization,
   OMA.P_mo_383747.part2_poincare_reducibility,
   OMA.P_mo_383747.part3_gysin_vanishing,
   OMA.P_mo_383747.part4_elliptic_counterexample⟩
