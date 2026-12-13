import OMAStatements.S_mo_358098
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.CStarAlgebra.Spectrum

open OMA.S_mo_358098

namespace OMA.P_mo_358098

private lemma isOpenMap_conjQuotient (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] :
    IsOpenMap (Quotient.mk (conjSetoid G)) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : (Quotient.mk (conjSetoid G)) ⁻¹' (Quotient.mk (conjSetoid G) '' U) =
      ⋃ g : G, (fun x : G => g⁻¹ * x * g) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, rfl⟩ := Quotient.exact hxy
      refine ⟨g, ?_⟩
      have hmul : g⁻¹ * (g * y * g⁻¹) * g = y := by group
      simpa only [hmul] using hy
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹ * x * g, hg, Quotient.sound ⟨g, ?_⟩⟩
      group
  change IsOpen ((Quotient.mk (conjSetoid G)) ⁻¹' (Quotient.mk (conjSetoid G) '' U))
  rw [hpre]
  refine isOpen_iUnion (fun g => hU.preimage ?_)
  exact (continuous_const.mul continuous_id).mul continuous_const

private lemma t2Space_conjQuotient (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    T2Space (Quotient (conjSetoid G)) := by
  have hOpen := isOpenMap_conjQuotient G
  let Φ : G × G → G × G := fun p => (p.2, p.1 * p.2 * p.1⁻¹)
  have hΦ : Continuous Φ :=
    continuous_snd.prodMk
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv))
  have hR_closed : IsClosed (Set.range Φ) := (isCompact_range hΦ).isClosed
  refine ⟨fun a b hab => ?_⟩
  refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
  have hnot : (x, y) ∉ Set.range Φ := by
    rintro ⟨⟨g, z⟩, hgz⟩
    simp only [Φ, Prod.mk.injEq] at hgz
    rcases hgz with ⟨rfl, hgy⟩
    exact hxy (Quotient.sound ⟨g, hgy⟩)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hR_closed.isOpen_compl x y hnot
  refine ⟨Quotient.mk (conjSetoid G) '' U, Quotient.mk (conjSetoid G) '' V,
    hOpen U hUo, hOpen V hVo, ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  obtain ⟨g, hgu⟩ := Quotient.exact hvu.symm
  have hmem : (u, v) ∈ Set.range Φ := ⟨(g, u), Prod.ext rfl hgu⟩
  exact hUV ⟨hu, hv⟩ hmem

private noncomputable def classFunctionEquiv (G : Type*) [TopologicalSpace G] [Group G] :
    C(Quotient (conjSetoid G), ℂ) ≃⋆ₐ[ℂ] classFunctionSubalgebra G where
  toFun f :=
    ⟨f.comp ⟨Quotient.mk (conjSetoid G), continuous_quotient_mk'⟩,
      fun x y => by
        show f (Quotient.mk (conjSetoid G) (x * y)) = f (Quotient.mk (conjSetoid G) (y * x))
        exact congrArg f (Quotient.sound ⟨y, by group⟩)⟩
  invFun g :=
    ⟨Quotient.lift g.1 (fun x y ⟨c, h⟩ => by
        rw [← h]
        have hcomm := g.2 (c * x) c⁻¹
        have hsimp : c⁻¹ * (c * x) = x := by group
        rw [hsimp] at hcomm
        exact hcomm.symm),
      continuous_quot_lift _ g.1.continuous⟩
  left_inv f := by
    ext q
    exact Quotient.inductionOn q (fun _ => rfl)
  right_inv g := by
    ext x
    rfl
  map_mul' _ _ := by
    ext x
    rfl
  map_add' _ _ := by
    ext x
    rfl
  map_smul' _ _ := by
    ext x
    rfl
  map_star' _ := by
    ext x
    rfl

private lemma classFunctionEquiv_norm (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSpace G] (f : C(Quotient (conjSetoid G), ℂ)) :
    ‖(classFunctionEquiv G f : C(G, ℂ))‖ = ‖f‖ := by
  have : CompactSpace (Quotient (conjSetoid G)) := Quotient.compactSpace
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    exact ContinuousMap.norm_coe_le_norm f (Quotient.mk (conjSetoid G) x)
  · rw [ContinuousMap.norm_le _ (norm_nonneg (classFunctionEquiv G f : C(G, ℂ)))]
    intro q
    exact Quotient.inductionOn q (fun x =>
      ContinuousMap.norm_coe_le_norm (classFunctionEquiv G f : C(G, ℂ)) x)

private lemma exists_pullback_iff_isConjPreserving
    (G H : Type*) [TopologicalSpace G] [Group G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (φ : C(G, H)) :
    (∃ ψ : C(Quotient (conjSetoid H), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ),
      ∀ f : C(Quotient (conjSetoid H), ℂ), ∀ x : G,
        ψ f (Quotient.mk (conjSetoid G) x) = f (Quotient.mk (conjSetoid H) (φ x))) ↔
    IsConjPreserving φ := by
  constructor
  · rintro ⟨ψ, hψ⟩ g x
    have : CompactSpace (Quotient (conjSetoid H)) := Quotient.compactSpace
    have : T2Space (Quotient (conjSetoid H)) := t2Space_conjQuotient H
    have hEq : Quotient.mk (conjSetoid H) (φ x) =
        Quotient.mk (conjSetoid H) (φ (g * x * g⁻¹)) := by
      by_contra hne
      have hdisj : Disjoint ({Quotient.mk (conjSetoid H) (φ x)} : Set (Quotient (conjSetoid H)))
          {Quotient.mk (conjSetoid H) (φ (g * x * g⁻¹))} :=
        Set.disjoint_singleton.mpr hne
      obtain ⟨fR, hf0, hf1, _⟩ :=
        exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
      let f : C(Quotient (conjSetoid H), ℂ) :=
        ⟨fun q => (fR q : ℂ), Complex.continuous_ofReal.comp fR.continuous⟩
      have h0 : f (Quotient.mk (conjSetoid H) (φ x)) = 0 := by
        change (fR (Quotient.mk (conjSetoid H) (φ x)) : ℂ) = 0
        rw [hf0 rfl, Pi.zero_apply, Complex.ofReal_zero]
      have h1 : f (Quotient.mk (conjSetoid H) (φ (g * x * g⁻¹))) = 1 := by
        change (fR (Quotient.mk (conjSetoid H) (φ (g * x * g⁻¹))) : ℂ) = 1
        rw [hf1 rfl, Pi.one_apply, Complex.ofReal_one]
      have hgx : Quotient.mk (conjSetoid G) x = Quotient.mk (conjSetoid G) (g * x * g⁻¹) :=
        Quotient.sound ⟨g, rfl⟩
      have hcontra : (0 : ℂ) = 1 := by
        calc
          (0 : ℂ) = f (Quotient.mk (conjSetoid H) (φ x)) := h0.symm
          _ = ψ f (Quotient.mk (conjSetoid G) x) := (hψ f x).symm
          _ = ψ f (Quotient.mk (conjSetoid G) (g * x * g⁻¹)) := congrArg (ψ f) hgx
          _ = f (Quotient.mk (conjSetoid H) (φ (g * x * g⁻¹))) := hψ f (g * x * g⁻¹)
          _ = 1 := h1
      exact zero_ne_one hcontra
    exact Quotient.exact hEq
  · intro hφ
    let φq : C(Quotient (conjSetoid G), Quotient (conjSetoid H)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (conjSetoid H) (φ x))
        (fun x y ⟨g, h⟩ => by
          rw [← h]
          exact Quotient.sound (hφ g x)),
        continuous_quot_lift _ (continuous_quotient_mk'.comp φ.continuous)⟩
    refine ⟨ContinuousMap.compStarAlgHom' ℂ ℂ φq, fun f x => rfl⟩

private lemma hom_or_antihom_isConjPreserving
    {G H : Type*} [Group G] [Group H] (φ : G → H)
    (h : (∀ x y : G, φ (x * y) = φ x * φ y) ∨ (∀ x y : G, φ (x * y) = φ y * φ x)) :
    IsConjPreserving φ := by
  rcases h with hmul | hanti
  · have h1 : φ 1 = 1 := by
      have hsq : φ 1 * φ 1 = φ 1 * 1 := by
        rw [← hmul 1 1, mul_one, mul_one]
      exact mul_left_cancel hsq
    have hinv : ∀ g : G, φ g⁻¹ = (φ g)⁻¹ := fun g => by
      have hprod : φ g * φ g⁻¹ = 1 := by rw [← hmul g g⁻¹, mul_inv_cancel, h1]
      exact eq_inv_of_mul_eq_one_right hprod
    intro g x
    refine ⟨φ g, ?_⟩
    rw [hmul (g * x) g⁻¹, hmul g x, hinv g]
  · have h1 : φ 1 = 1 := by
      have hsq : φ 1 * φ 1 = φ 1 * 1 := by
        rw [← hanti 1 1, mul_one, mul_one]
      exact mul_left_cancel hsq
    have hinv : ∀ g : G, φ g⁻¹ = (φ g)⁻¹ := fun g => by
      have hprod : φ g⁻¹ * φ g = 1 := by rw [← hanti g g⁻¹, mul_inv_cancel, h1]
      exact eq_inv_of_mul_eq_one_left hprod
    intro g x
    refine ⟨(φ g)⁻¹, ?_⟩
    rw [hanti (g * x) g⁻¹, hanti g x, hinv g, inv_inv, mul_assoc]

private lemma cocommSubalgebra_classical_eq (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] :
    cocommSubalgebra (classicalCoprod G) (classicalFlip G) = classFunctionSubalgebra G := by
  ext f
  change classicalCoprod G f = classicalFlip G (classicalCoprod G f) ↔
    ∀ x y : G, f (x * y) = f (y * x)
  constructor
  · intro h x y
    have hxy := congrArg (fun F : C(G × G, ℂ) => F (x, y)) h
    exact hxy
  · intro h
    ext ⟨x, y⟩
    exact h x y

end OMA.P_mo_358098

theorem OMA.solution : type_of% @OMA.S_mo_358098.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro G _ _ _ _ _
    refine ⟨Quotient.compactSpace, OMA.P_mo_358098.t2Space_conjQuotient G,
      OMA.P_mo_358098.isOpenMap_conjQuotient G, OMA.P_mo_358098.classFunctionEquiv G,
      fun _ _ => rfl, OMA.P_mo_358098.classFunctionEquiv_norm G⟩
  · -- Part 2
    intro G H _ _ _ _ _ _ _
    refine ⟨fun φ => OMA.P_mo_358098.exists_pullback_iff_isConjPreserving G H φ,
      fun φ h => OMA.P_mo_358098.hom_or_antihom_isConjPreserving φ h, ?_⟩
    intro K _ _ φ₁ φ₂ hφ₁ hφ₂
    refine ⟨fun g x => ?_, ?_⟩
    · obtain ⟨h, hh⟩ := hφ₁ g x
      obtain ⟨k, hk⟩ := hφ₂ h (φ₁ x)
      refine ⟨k, ?_⟩
      change k * φ₂ (φ₁ x) * k⁻¹ = φ₂ (φ₁ (g * x * g⁻¹))
      rw [← hh]
      exact hk
    · intro ψ₁ ψ₂ ψ₁₂ hψ₁ hψ₂ hψ₁₂
      ext f q
      refine Quotient.inductionOn q (fun x => ?_)
      rw [hψ₁₂ f x, StarAlgHom.comp_apply, hψ₁ (ψ₂ f) x, hψ₂ f (φ₁ x)]
  · -- Part 3(a)
    intro A A₂ _ _ Δ σ
    have hΔ : Continuous Δ :=
      AddMonoidHomClass.continuous_of_bound Δ 1 (fun a => by
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le Δ a)
    have hσΔ : Continuous (σ.comp Δ) :=
      AddMonoidHomClass.continuous_of_bound (σ.comp Δ) 1 (fun a => by
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le (σ.comp Δ) a)
    exact isClosed_eq hΔ hσΔ
  · -- Part 3(b)
    intro A A₂ B B₂ _ _ _ _ ΔA σA ΔB σB Φ
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨Ψ, hΨ⟩ a ha
        rw [← hΨ ⟨a, ha⟩]
        exact (Ψ ⟨a, ha⟩).2
      · intro hΦ
        refine ⟨{
          toFun := fun a => ⟨Φ a.1, hΦ a.1 a.2⟩
          map_one' := Subtype.ext (map_one Φ)
          map_mul' := fun a b => Subtype.ext (map_mul Φ a.1 b.1)
          map_zero' := Subtype.ext (map_zero Φ)
          map_add' := fun a b => Subtype.ext (map_add Φ a.1 b.1)
          commutes' := fun c => Subtype.ext (AlgHomClass.commutes Φ c)
          map_star' := fun a => Subtype.ext (map_star Φ a.1)
        }, fun _ => rfl⟩
    · rintro ⟨Φ₂, hσ, hmor | hanti⟩ a ha
      · change ΔB (Φ a) = σB (ΔB (Φ a))
        calc
          ΔB (Φ a) = Φ₂ (ΔA a) := hmor a
          _ = Φ₂ (σA (ΔA a)) := congrArg Φ₂ ha
          _ = σB (Φ₂ (ΔA a)) := hσ (ΔA a)
          _ = σB (ΔB (Φ a)) := congrArg σB (hmor a).symm
      · change ΔB (Φ a) = σB (ΔB (Φ a))
        calc
          ΔB (Φ a) = σB (Φ₂ (ΔA a)) := hanti a
          _ = σB (Φ₂ (σA (ΔA a))) := congrArg (fun x => σB (Φ₂ x)) ha
          _ = σB (σB (Φ₂ (ΔA a))) := congrArg σB (hσ (ΔA a))
          _ = σB (ΔB (Φ a)) := congrArg σB (hanti a).symm
  · -- Part 4
    intro G H _ _ _ _ _ _ _ _ _
    refine ⟨OMA.P_mo_358098.cocommSubalgebra_classical_eq G, fun φ => ?_⟩
    rw [OMA.P_mo_358098.cocommSubalgebra_classical_eq H,
        OMA.P_mo_358098.cocommSubalgebra_classical_eq G,
        ← OMA.P_mo_358098.exists_pullback_iff_isConjPreserving G H φ]
    constructor
    · intro hφ
      let eH := OMA.P_mo_358098.classFunctionEquiv H
      let eG := OMA.P_mo_358098.classFunctionEquiv G
      let restr : classFunctionSubalgebra H →⋆ₐ[ℂ] classFunctionSubalgebra G := {
        toFun := fun g => ⟨ContinuousMap.compStarAlgHom' ℂ ℂ φ g.1, hφ g.1 g.2⟩
        map_one' := Subtype.ext (map_one (ContinuousMap.compStarAlgHom' ℂ ℂ φ))
        map_mul' := fun a b => Subtype.ext (map_mul (ContinuousMap.compStarAlgHom' ℂ ℂ φ) a.1 b.1)
        map_zero' := Subtype.ext (map_zero (ContinuousMap.compStarAlgHom' ℂ ℂ φ))
        map_add' := fun a b => Subtype.ext (map_add (ContinuousMap.compStarAlgHom' ℂ ℂ φ) a.1 b.1)
        commutes' := fun c => Subtype.ext (AlgHomClass.commutes (ContinuousMap.compStarAlgHom' ℂ ℂ φ) c)
        map_star' := fun a => Subtype.ext (map_star (ContinuousMap.compStarAlgHom' ℂ ℂ φ) a.1)
      }
      refine ⟨(eG.symm.toStarAlgHom.comp restr).comp eH.toStarAlgHom, fun f x => rfl⟩
    · rintro ⟨ψ, hψ⟩ f hf x y
      let eH := OMA.P_mo_358098.classFunctionEquiv H
      let fq : C(Quotient (conjSetoid H), ℂ) := eH.symm ⟨f, hf⟩
      have hf_eq : ∀ z : H, fq (Quotient.mk (conjSetoid H) z) = f z := fun _ => rfl
      have hxy : Quotient.mk (conjSetoid G) (x * y) = Quotient.mk (conjSetoid G) (y * x) :=
        Quotient.sound ⟨y, by group⟩
      change f (φ (x * y)) = f (φ (y * x))
      rw [← hf_eq (φ (x * y)), ← hf_eq (φ (y * x)), ← hψ fq (x * y), ← hψ fq (y * x), hxy]
