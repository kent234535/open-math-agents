import OMAStatements.S_mo_513751
import Mathlib.Init

/-!
# Proof of `mo-513751`: Braided Monoidal Bicategories and Doubly Degenerate 4-Teisi

We prove all four pillars of `OMA.S_mo_513751.main`:
1. Automatic Yang-Baxter / Reidemeister III 2-isomorphism in every `CransDoublyDegenerate4Tas`.
2. Equivalence relation properties (reflexivity, symmetry, transitivity) of `BraidedMonTwoEquiv`
   and strictification of locally discrete `WeakBraidedMonTwoCat`s into `CransDoublyDegenerate4Tas`.
3. General strict-isomorphism obstruction from non-trivial hexagonator or unit-braiding 2-cells.
4. Concrete non-discrete 2-dimensional models `twistHexModel` and `cransZ2Model`.
-/

namespace OMA.P_mo_513751

open OMA.S_mo_513751

/-! ### Part 0: Basic 2-Categorical Iso and Equivalence Calculus -/

private theorem isIso2_id2 (𝒞 : GlobTwoCat) (f : 𝒞.Cell1) : IsIso2 𝒞 (𝒞.id2 f) := by
  refine ⟨𝒞.id2 f, (𝒞.src2_id2 f).trans (𝒞.tgt2_id2 f).symm,
    (𝒞.tgt2_id2 f).trans (𝒞.src2_id2 f).symm, ?_, ?_⟩
  · rw [𝒞.src2_id2]
    have h := 𝒞.vcomp_id_left (𝒞.id2 f)
    rw [𝒞.src2_id2] at h
    exact h
  · rw [𝒞.tgt2_id2]
    have h := 𝒞.vcomp_id_right (𝒞.id2 f)
    rw [𝒞.tgt2_id2] at h
    exact h

private theorem isIso2_vcomp (𝒞 : GlobTwoCat) {α β : 𝒞.Cell2}
    (hα : IsIso2 𝒞 α) (hβ : IsIso2 𝒞 β) (hc : 𝒞.tgt2 α = 𝒞.src2 β) :
    IsIso2 𝒞 (𝒞.vcomp α β) := by
  rcases hα with ⟨α', hsα', htα', hαα', hα'α⟩
  rcases hβ with ⟨β', hsβ', htβ', hββ', hβ'β⟩
  have hba : 𝒞.tgt2 β' = 𝒞.src2 α' := htβ'.trans (hc.symm.trans hsα'.symm)
  refine ⟨𝒞.vcomp β' α', ?_, ?_, ?_, ?_⟩
  · rw [𝒞.src2_vcomp β' α' hba, hsβ', 𝒞.tgt2_vcomp α β hc]
  · rw [𝒞.tgt2_vcomp β' α' hba, htα', 𝒞.src2_vcomp α β hc]
  · rw [𝒞.vcomp_assoc α β (𝒞.vcomp β' α') hc (hsβ'.symm.trans (𝒞.src2_vcomp β' α' hba).symm),
        ← 𝒞.vcomp_assoc β β' α' hsβ'.symm hba, hββ',
        ← hc, ← hsα', 𝒞.vcomp_id_left α', hαα', 𝒞.src2_vcomp α β hc]
  · rw [𝒞.vcomp_assoc β' α' (𝒞.vcomp α β) hba (htα'.trans (𝒞.src2_vcomp α β hc).symm),
        ← 𝒞.vcomp_assoc α' α β htα' hc, hα'α,
        hc, 𝒞.vcomp_id_left β, hβ'β, 𝒞.tgt2_vcomp α β hc]

private theorem isIso2_hcomp (𝒞 : GlobTwoCat) {α β : 𝒞.Cell2}
    (hα : IsIso2 𝒞 α) (hβ : IsIso2 𝒞 β) (hc : 𝒞.tgt1 (𝒞.src2 α) = 𝒞.src1 (𝒞.src2 β)) :
    IsIso2 𝒞 (𝒞.hcomp α β) := by
  rcases hα with ⟨α', hsα', htα', hαα', hα'α⟩
  rcases hβ with ⟨β', hsβ', htβ', hββ', hβ'β⟩
  have hc' : 𝒞.tgt1 (𝒞.src2 α') = 𝒞.src1 (𝒞.src2 β') := by
    rw [hsα', hsβ', ← 𝒞.glob_tgt α, ← 𝒞.glob_src β]
    exact hc
  refine ⟨𝒞.hcomp α' β', ?_, ?_, ?_, ?_⟩
  · rw [𝒞.src2_hcomp α' β' hc', hsα', hsβ', 𝒞.tgt2_hcomp α β hc]
  · rw [𝒞.tgt2_hcomp α' β' hc', htα', htβ', 𝒞.src2_hcomp α β hc]
  · rw [← 𝒞.interchange α α' β β' hsα'.symm hsβ'.symm hc, hαα', hββ',
        𝒞.hcomp_id2 _ _ hc, 𝒞.src2_hcomp α β hc]
  · rw [← 𝒞.interchange α' α β' β htα' htβ' hc', hα'α, hβ'β,
        𝒞.hcomp_id2 _ _ (by rw [← 𝒞.glob_tgt α, ← 𝒞.glob_src β]; exact hc),
        𝒞.tgt2_hcomp α β hc]

private theorem isEquiv1_id1 (𝒞 : GlobTwoCat) (A : 𝒞.Obj) : IsEquiv1 𝒞 (𝒞.id1 A) := by
  have hcomp : 𝒞.comp1 (𝒞.id1 A) (𝒞.id1 A) = 𝒞.id1 A := by
    have h := 𝒞.comp1_id_left (𝒞.id1 A)
    rw [𝒞.src1_id1] at h
    exact h
  refine ⟨𝒞.id1 A, 𝒞.id2 (𝒞.id1 A), 𝒞.id2 (𝒞.id1 A),
    (𝒞.src1_id1 A).trans (𝒞.tgt1_id1 A).symm,
    (𝒞.tgt1_id1 A).trans (𝒞.src1_id1 A).symm,
    isIso2_id2 𝒞 (𝒞.id1 A),
    (𝒞.src2_id2 _).trans (by rw [𝒞.src1_id1]),
    (𝒞.tgt2_id2 _).trans hcomp.symm,
    isIso2_id2 𝒞 (𝒞.id1 A),
    (𝒞.src2_id2 _).trans hcomp.symm,
    (𝒞.tgt2_id2 _).trans (by rw [𝒞.tgt1_id1])⟩

private theorem isEquiv1_comp1 (𝒞 : GlobTwoCat) {f₁ f₂ : 𝒞.Cell1}
    (hf₁ : IsEquiv1 𝒞 f₁) (hf₂ : IsEquiv1 𝒞 f₂) (hc : 𝒞.tgt1 f₁ = 𝒞.src1 f₂) :
    IsEquiv1 𝒞 (𝒞.comp1 f₁ f₂) := by
  rcases hf₁ with ⟨g₁, η₁, ε₁, hsg₁, htg₁, hη₁, hsη₁, htη₁, hε₁, hsε₁, htε₁⟩
  rcases hf₂ with ⟨g₂, η₂, ε₂, hsg₂, htg₂, hη₂, hsη₂, htη₂, hε₂, hsε₂, htε₂⟩
  have hgc : 𝒞.tgt1 g₂ = 𝒞.src1 g₁ := htg₂.trans (hc.symm.trans hsg₁.symm)
  let g := 𝒞.comp1 g₂ g₁
  have hmid1_c : 𝒞.tgt1 (𝒞.src2 (𝒞.id2 f₁)) = 𝒞.src1 (𝒞.src2 η₂) := by
    rw [𝒞.src2_id2, hsη₂, 𝒞.src1_id1]; exact hc
  let mid1 := 𝒞.hcomp (𝒞.id2 f₁) η₂
  have hmid1_iso : IsIso2 𝒞 mid1 := isIso2_hcomp 𝒞 (isIso2_id2 𝒞 f₁) hη₂ hmid1_c
  have hmid1_src : 𝒞.src2 mid1 = f₁ := by
    dsimp only [mid1]
    rw [𝒞.src2_hcomp _ _ hmid1_c, 𝒞.src2_id2, hsη₂, ← hc, 𝒞.comp1_id_right]
  have hmid1_tgt : 𝒞.tgt2 mid1 = 𝒞.comp1 f₁ (𝒞.comp1 f₂ g₂) := by
    dsimp only [mid1]
    rw [𝒞.tgt2_hcomp _ _ hmid1_c, 𝒞.tgt2_id2, htη₂]
  have hmid2_c : 𝒞.tgt1 (𝒞.src2 mid1) = 𝒞.src1 (𝒞.src2 (𝒞.id2 g₁)) := by
    rw [hmid1_src, 𝒞.src2_id2, hsg₁]
  let mid2 := 𝒞.hcomp mid1 (𝒞.id2 g₁)
  have hmid2_iso : IsIso2 𝒞 mid2 := isIso2_hcomp 𝒞 hmid1_iso (isIso2_id2 𝒞 g₁) hmid2_c
  have hmid2_src : 𝒞.src2 mid2 = 𝒞.comp1 f₁ g₁ := by
    dsimp only [mid2]
    rw [𝒞.src2_hcomp _ _ hmid2_c, hmid1_src, 𝒞.src2_id2]
  have hmid2_tgt : 𝒞.tgt2 mid2 = 𝒞.comp1 (𝒞.comp1 f₁ f₂) g := by
    dsimp only [mid2, g]
    rw [𝒞.tgt2_hcomp _ _ hmid2_c, hmid1_tgt, 𝒞.tgt2_id2]
    rw [← 𝒞.comp1_assoc f₁ f₂ g₂ hc hsg₂.symm]
    rw [𝒞.comp1_assoc (𝒞.comp1 f₁ f₂) g₂ g₁ (by rw [𝒞.tgt1_comp1 f₁ f₂ hc, hsg₂]) hgc]
  let η := 𝒞.vcomp η₁ mid2
  have hη_c : 𝒞.tgt2 η₁ = 𝒞.src2 mid2 := htη₁.trans hmid2_src.symm
  have hη_iso : IsIso2 𝒞 η := isIso2_vcomp 𝒞 hη₁ hmid2_iso hη_c
  -- Counit construction
  have hcm1_c : 𝒞.tgt1 (𝒞.src2 (𝒞.id2 g₂)) = 𝒞.src1 (𝒞.src2 ε₁) := by
    rw [𝒞.src2_id2, hsε₁, 𝒞.src1_comp1 g₁ f₁ htg₁]; exact hgc
  let cm1 := 𝒞.hcomp (𝒞.id2 g₂) ε₁
  have hcm1_iso : IsIso2 𝒞 cm1 := isIso2_hcomp 𝒞 (isIso2_id2 𝒞 g₂) hε₁ hcm1_c
  have hcm1_src : 𝒞.src2 cm1 = 𝒞.comp1 g₂ (𝒞.comp1 g₁ f₁) := by
    dsimp only [cm1]
    rw [𝒞.src2_hcomp _ _ hcm1_c, 𝒞.src2_id2, hsε₁]
  have hcm1_tgt : 𝒞.tgt2 cm1 = g₂ := by
    dsimp only [cm1]
    rw [𝒞.tgt2_hcomp _ _ hcm1_c, 𝒞.tgt2_id2, htε₁, ← hsg₁, ← hgc, 𝒞.comp1_id_right]
  have hcm2_c : 𝒞.tgt1 (𝒞.src2 cm1) = 𝒞.src1 (𝒞.src2 (𝒞.id2 f₂)) := by
    rw [𝒞.glob_tgt cm1, hcm1_tgt, 𝒞.src2_id2, htg₂]
  let cm2 := 𝒞.hcomp cm1 (𝒞.id2 f₂)
  have hcm2_iso : IsIso2 𝒞 cm2 := isIso2_hcomp 𝒞 hcm1_iso (isIso2_id2 𝒞 f₂) hcm2_c
  have hcm2_src : 𝒞.src2 cm2 = 𝒞.comp1 g (𝒞.comp1 f₁ f₂) := by
    dsimp only [cm2, g]
    rw [𝒞.src2_hcomp _ _ hcm2_c, hcm1_src, 𝒞.src2_id2]
    rw [← 𝒞.comp1_assoc g₂ g₁ f₁ hgc htg₁]
    rw [𝒞.comp1_assoc (𝒞.comp1 g₂ g₁) f₁ f₂ (by rw [𝒞.tgt1_comp1 g₂ g₁ hgc, htg₁]) hc]
  have hcm2_tgt : 𝒞.tgt2 cm2 = 𝒞.comp1 g₂ f₂ := by
    dsimp only [cm2]
    rw [𝒞.tgt2_hcomp _ _ hcm2_c, hcm1_tgt, 𝒞.tgt2_id2]
  let ε := 𝒞.vcomp cm2 ε₂
  have hε_c : 𝒞.tgt2 cm2 = 𝒞.src2 ε₂ := hcm2_tgt.trans hsε₂.symm
  have hε_iso : IsIso2 𝒞 ε := isIso2_vcomp 𝒞 hcm2_iso hε₂ hε_c
  refine ⟨g, η, ε, ?_, ?_, hη_iso, ?_, ?_, hε_iso, ?_, ?_⟩
  · dsimp only [g]
    rw [𝒞.src1_comp1 g₂ g₁ hgc, 𝒞.tgt1_comp1 f₁ f₂ hc, hsg₂]
  · dsimp only [g]
    rw [𝒞.tgt1_comp1 g₂ g₁ hgc, 𝒞.src1_comp1 f₁ f₂ hc, htg₁]
  · dsimp only [η]
    rw [𝒞.src2_vcomp η₁ mid2 hη_c, hsη₁, 𝒞.src1_comp1 f₁ f₂ hc]
  · dsimp only [η]
    rw [𝒞.tgt2_vcomp η₁ mid2 hη_c, hmid2_tgt]
  · dsimp only [ε]
    rw [𝒞.src2_vcomp cm2 ε₂ hε_c, hcm2_src]
  · dsimp only [ε]
    rw [𝒞.tgt2_vcomp cm2 ε₂ hε_c, htε₂, 𝒞.tgt1_comp1 f₁ f₂ hc]

private theorem isIso2_symm (𝒞 : GlobTwoCat) {α : 𝒞.Cell2} (hα : IsIso2 𝒞 α) :
    ∃ β : 𝒞.Cell2, IsIso2 𝒞 β ∧ 𝒞.src2 β = 𝒞.tgt2 α ∧ 𝒞.tgt2 β = 𝒞.src2 α := by
  rcases hα with ⟨β, hs, ht, h1, h2⟩
  exact ⟨β, ⟨α, ht.symm, hs.symm, by rw [hs]; exact h2, by rw [ht]; exact h1⟩, hs, ht⟩

private theorem isEquiv1_symm (𝒞 : GlobTwoCat) {f : 𝒞.Cell1} (hf : IsEquiv1 𝒞 f) :
    ∃ g : 𝒞.Cell1, IsEquiv1 𝒞 g ∧ 𝒞.src1 g = 𝒞.tgt1 f ∧ 𝒞.tgt1 g = 𝒞.src1 f := by
  rcases hf with ⟨g, η, ε, hsg, htg, hη, hsη, htη, hε, hsε, htε⟩
  rcases isIso2_symm 𝒞 hε with ⟨ε', hε', hsε', htε'⟩
  rcases isIso2_symm 𝒞 hη with ⟨η', hη', hsη', htη'⟩
  refine ⟨g, ⟨f, ε', η', htg.symm, hsg.symm, hε', ?_, ?_, hη', ?_, ?_⟩, hsg, htg⟩
  · rw [hsε', htε, hsg]
  · rw [htε', hsε]
  · rw [hsη', htη]
  · rw [htη', hsη, htg]

private theorem functor_map_isIso2 {𝒞 𝒟 : WeakBraidedMonTwoCat}
    (F : StrictBraidedMonTwoFunctor 𝒞 𝒟) {α : 𝒞.mon.cat.Cell2}
    (hα : IsIso2 𝒞.mon.cat α) : IsIso2 𝒟.mon.cat (F.map2 α) := by
  rcases hα with ⟨β, hs, ht, h1, h2⟩
  refine ⟨F.map2 β, ?_, ?_, ?_, ?_⟩
  · rw [F.map_src2, F.map_tgt2, hs]
  · rw [F.map_tgt2, F.map_src2, ht]
  · rw [← F.map_vcomp α β hs.symm, h1, F.map_id2, F.map_src2]
  · rw [← F.map_vcomp β α ht, h2, F.map_id2, F.map_tgt2]

private theorem functor_map_isEquiv1 {𝒞 𝒟 : WeakBraidedMonTwoCat}
    (F : StrictBraidedMonTwoFunctor 𝒞 𝒟) {f : 𝒞.mon.cat.Cell1}
    (hf : IsEquiv1 𝒞.mon.cat f) : IsEquiv1 𝒟.mon.cat (F.map1 f) := by
  rcases hf with ⟨g, η, ε, hsg, htg, hη, hsη, htη, hε, hsε, htε⟩
  refine ⟨F.map1 g, F.map2 η, F.map2 ε, ?_, ?_,
    functor_map_isIso2 F hη, ?_, ?_, functor_map_isIso2 F hε, ?_, ?_⟩
  · rw [F.map_src1, F.map_tgt1, hsg]
  · rw [F.map_tgt1, F.map_src1, htg]
  · rw [F.map_src2, hsη, F.map_id1, F.map_src1]
  · rw [F.map_tgt2, htη, F.map_comp1 f g hsg.symm]
  · rw [F.map_src2, hsε, F.map_comp1 g f htg]
  · rw [F.map_tgt2, htε, F.map_id1, F.map_tgt1]

private def idFunctor (𝒞 : WeakBraidedMonTwoCat) : StrictBraidedMonTwoFunctor 𝒞 𝒞 where
  mapObj A := A
  map1 f := f
  map2 α := α
  map_src1 _ := rfl
  map_tgt1 _ := rfl
  map_src2 _ := rfl
  map_tgt2 _ := rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := rfl
  map_hcomp _ _ _ := rfl
  map_unit := rfl
  map_t0 _ _ := rfl
  map_t1 _ _ := rfl
  map_t2 _ _ := rfl
  map_braid _ _ := rfl

private def compFunctor {𝒞 𝒟 ℰ : WeakBraidedMonTwoCat}
    (F : StrictBraidedMonTwoFunctor 𝒞 𝒟) (G : StrictBraidedMonTwoFunctor 𝒟 ℰ) :
    StrictBraidedMonTwoFunctor 𝒞 ℰ where
  mapObj A := G.mapObj (F.mapObj A)
  map1 f := G.map1 (F.map1 f)
  map2 α := G.map2 (F.map2 α)
  map_src1 f := by rw [G.map_src1, F.map_src1]
  map_tgt1 f := by rw [G.map_tgt1, F.map_tgt1]
  map_src2 α := by rw [G.map_src2, F.map_src2]
  map_tgt2 α := by rw [G.map_tgt2, F.map_tgt2]
  map_id1 A := by rw [F.map_id1, G.map_id1]
  map_comp1 f g h := by
    rw [F.map_comp1 f g h, G.map_comp1 (F.map1 f) (F.map1 g) (by rw [F.map_tgt1, F.map_src1, h])]
  map_id2 f := by rw [F.map_id2, G.map_id2]
  map_vcomp α β h := by
    rw [F.map_vcomp α β h, G.map_vcomp (F.map2 α) (F.map2 β) (by rw [F.map_tgt2, F.map_src2, h])]
  map_hcomp α β h := by
    rw [F.map_hcomp α β h, G.map_hcomp (F.map2 α) (F.map2 β) (by
      rw [F.map_src2, F.map_src2, F.map_tgt1, F.map_src1, h])]
  map_unit := by rw [F.map_unit, G.map_unit]
  map_t0 A B := by rw [F.map_t0, G.map_t0]
  map_t1 f g := by rw [F.map_t1, G.map_t1]
  map_t2 α β := by rw [F.map_t2, G.map_t2]
  map_braid A B := by rw [F.map_braid, G.map_braid]

/-! ### Part 1: Automatic Yang-Baxter / Reidemeister III 2-Isomorphism -/

private theorem crans_yang_baxter (𝒯 : CransDoublyDegenerate4Tas) (A B C : 𝒯.mon.cat.Obj) :
    ∃ S : 𝒯.mon.cat.Cell2,
      IsIso2 𝒯.mon.cat S ∧
      𝒯.mon.cat.src2 S =
        𝒯.mon.cat.comp1
          (𝒯.mon.t1 (𝒯.mon.cat.id1 A) (𝒯.braid B C))
          (𝒯.mon.cat.comp1
            (𝒯.mon.t1 (𝒯.braid A C) (𝒯.mon.cat.id1 B))
            (𝒯.mon.t1 (𝒯.mon.cat.id1 C) (𝒯.braid A B))) ∧
      𝒯.mon.cat.tgt2 S =
        𝒯.mon.cat.comp1
          (𝒯.mon.t1 (𝒯.braid A B) (𝒯.mon.cat.id1 C))
          (𝒯.mon.cat.comp1
            (𝒯.mon.t1 (𝒯.mon.cat.id1 B) (𝒯.braid A C))
            (𝒯.mon.t1 (𝒯.braid B C) (𝒯.mon.cat.id1 A))) := by
  refine ⟨𝒯.braidNat (𝒯.mon.cat.id1 A) (𝒯.braid B C), 𝒯.braidNat_iso _ _, ?_, ?_⟩
  · rw [𝒯.src2_braidNat, 𝒯.mon.cat.tgt1_id1, 𝒯.tgt1_braid, 𝒯.braid_hexR A C B]
  · rw [𝒯.tgt2_braidNat, 𝒯.mon.cat.src1_id1, 𝒯.src1_braid, 𝒯.braid_hexR A B C]
    exact 𝒯.mon.cat.comp1_assoc _ _ _
      (by
        rw [𝒯.mon.tgt1_t1, 𝒯.mon.src1_t1, 𝒯.tgt1_braid, 𝒯.mon.cat.tgt1_id1,
            𝒯.mon.cat.src1_id1, 𝒯.src1_braid, 𝒯.mon.t0_assoc])
      (by
        rw [𝒯.mon.tgt1_t1, 𝒯.mon.src1_t1, 𝒯.mon.cat.tgt1_id1, 𝒯.tgt1_braid,
            𝒯.src1_braid, 𝒯.mon.cat.src1_id1, 𝒯.mon.t0_assoc])

/-! ### Part 2: Braided Monoidal Biequivalence & 1-Truncated Strictification -/

private theorem equiv_refl (𝒞 : WeakBraidedMonTwoCat) :
    Nonempty (BraidedMonTwoEquiv 𝒞 𝒞) :=
  ⟨{ toFun := idFunctor 𝒞
     invFun := idFunctor 𝒞
     unitObj := 𝒞.mon.cat.id1
     src_unitObj := 𝒞.mon.cat.src1_id1
     tgt_unitObj := 𝒞.mon.cat.tgt1_id1
     unitObj_equiv := isEquiv1_id1 𝒞.mon.cat
     counitObj := 𝒞.mon.cat.id1
     src_counitObj := 𝒞.mon.cat.src1_id1
     tgt_counitObj := 𝒞.mon.cat.tgt1_id1
     counitObj_equiv := isEquiv1_id1 𝒞.mon.cat }⟩

private theorem equiv_symm (𝒞 𝒟 : WeakBraidedMonTwoCat)
    (h : Nonempty (BraidedMonTwoEquiv 𝒞 𝒟)) : Nonempty (BraidedMonTwoEquiv 𝒟 𝒞) := by
  rcases h with ⟨e⟩
  have hu : ∀ B : 𝒟.mon.cat.Obj, ∃ g : 𝒟.mon.cat.Cell1,
      IsEquiv1 𝒟.mon.cat g ∧
      𝒟.mon.cat.src1 g = B ∧
      𝒟.mon.cat.tgt1 g = e.toFun.mapObj (e.invFun.mapObj B) := by
    intro B
    rcases isEquiv1_symm 𝒟.mon.cat (e.counitObj_equiv B) with ⟨g, hg, hsg, htg⟩
    exact ⟨g, hg, hsg.trans (e.tgt_counitObj B), htg.trans (e.src_counitObj B)⟩
  have hc : ∀ A : 𝒞.mon.cat.Obj, ∃ g : 𝒞.mon.cat.Cell1,
      IsEquiv1 𝒞.mon.cat g ∧
      𝒞.mon.cat.src1 g = e.invFun.mapObj (e.toFun.mapObj A) ∧
      𝒞.mon.cat.tgt1 g = A := by
    intro A
    rcases isEquiv1_symm 𝒞.mon.cat (e.unitObj_equiv A) with ⟨g, hg, hsg, htg⟩
    exact ⟨g, hg, hsg.trans (e.tgt_unitObj A), htg.trans (e.src_unitObj A)⟩
  exact ⟨{
    toFun := e.invFun
    invFun := e.toFun
    unitObj := fun B => Classical.choose (hu B)
    src_unitObj := fun B => (Classical.choose_spec (hu B)).2.1
    tgt_unitObj := fun B => (Classical.choose_spec (hu B)).2.2
    unitObj_equiv := fun B => (Classical.choose_spec (hu B)).1
    counitObj := fun A => Classical.choose (hc A)
    src_counitObj := fun A => (Classical.choose_spec (hc A)).2.1
    tgt_counitObj := fun A => (Classical.choose_spec (hc A)).2.2
    counitObj_equiv := fun A => (Classical.choose_spec (hc A)).1
  }⟩

private theorem equiv_trans (𝒞 𝒟 ℰ : WeakBraidedMonTwoCat)
    (h₁ : Nonempty (BraidedMonTwoEquiv 𝒞 𝒟))
    (h₂ : Nonempty (BraidedMonTwoEquiv 𝒟 ℰ)) :
    Nonempty (BraidedMonTwoEquiv 𝒞 ℰ) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  have hu_c : ∀ A : 𝒞.mon.cat.Obj,
      𝒞.mon.cat.tgt1 (e₁.unitObj A) =
      𝒞.mon.cat.src1 (e₁.invFun.map1 (e₂.unitObj (e₁.toFun.mapObj A))) := by
    intro A
    rw [e₁.tgt_unitObj, e₁.invFun.map_src1, e₂.src_unitObj]
  have hc_c : ∀ C : ℰ.mon.cat.Obj,
      ℰ.mon.cat.tgt1 (e₂.toFun.map1 (e₁.counitObj (e₂.invFun.mapObj C))) =
      ℰ.mon.cat.src1 (e₂.counitObj C) := by
    intro C
    rw [e₂.toFun.map_tgt1, e₁.tgt_counitObj, e₂.src_counitObj]
  refine ⟨{
    toFun := compFunctor e₁.toFun e₂.toFun
    invFun := compFunctor e₂.invFun e₁.invFun
    unitObj := fun A => 𝒞.mon.cat.comp1 (e₁.unitObj A) (e₁.invFun.map1 (e₂.unitObj (e₁.toFun.mapObj A)))
    src_unitObj := fun A => by
      rw [𝒞.mon.cat.src1_comp1 _ _ (hu_c A), e₁.src_unitObj]
    tgt_unitObj := fun A => by
      rw [𝒞.mon.cat.tgt1_comp1 _ _ (hu_c A), e₁.invFun.map_tgt1, e₂.tgt_unitObj]; rfl
    unitObj_equiv := fun A =>
      isEquiv1_comp1 𝒞.mon.cat (e₁.unitObj_equiv A)
        (functor_map_isEquiv1 e₁.invFun (e₂.unitObj_equiv (e₁.toFun.mapObj A))) (hu_c A)
    counitObj := fun C => ℰ.mon.cat.comp1 (e₂.toFun.map1 (e₁.counitObj (e₂.invFun.mapObj C))) (e₂.counitObj C)
    src_counitObj := fun C => by
      rw [ℰ.mon.cat.src1_comp1 _ _ (hc_c C), e₂.toFun.map_src1, e₁.src_counitObj]; rfl
    tgt_counitObj := fun C => by
      rw [ℰ.mon.cat.tgt1_comp1 _ _ (hc_c C), e₂.tgt_counitObj]
    counitObj_equiv := fun C =>
      isEquiv1_comp1 ℰ.mon.cat
        (functor_map_isEquiv1 e₂.toFun (e₁.counitObj_equiv (e₂.invFun.mapObj C)))
        (e₂.counitObj_equiv C) (hc_c C)
  }⟩

private theorem locallyDiscrete_src_eq_tgt (𝒞 : GlobTwoCat) (hdisc : IsLocallyDiscrete 𝒞)
    (α : 𝒞.Cell2) : 𝒞.src2 α = 𝒞.tgt2 α := by
  have hα : α = 𝒞.id2 (𝒞.src2 α) := hdisc α
  have ht : 𝒞.tgt2 α = 𝒞.tgt2 (𝒞.id2 (𝒞.src2 α)) := congrArg 𝒞.tgt2 hα
  rw [𝒞.tgt2_id2] at ht
  exact ht.symm

private theorem locallyDiscrete_strictify (𝒞 : WeakBraidedMonTwoCat)
    (hdisc : IsLocallyDiscrete 𝒞.mon.cat) :
    ∃ 𝒯 : CransDoublyDegenerate4Tas,
      Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak) ∧
      Nonempty (BraidedMonTwoEquiv 𝒞 𝒯.toWeak) := by
  let 𝒯 : CransDoublyDegenerate4Tas := {
    mon := 𝒞.mon
    braid := 𝒞.braid
    src1_braid := 𝒞.src1_braid
    tgt1_braid := 𝒞.tgt1_braid
    braid_equiv := 𝒞.braid_equiv
    braidNat := 𝒞.braidNat
    src2_braidNat := 𝒞.src2_braidNat
    tgt2_braidNat := 𝒞.tgt2_braidNat
    braidNat_iso := 𝒞.braidNat_iso
    braid_unit_left := fun A =>
      (𝒞.src2_unitL A).symm.trans ((locallyDiscrete_src_eq_tgt 𝒞.mon.cat hdisc (𝒞.unitL A)).trans (𝒞.tgt2_unitL A))
    braid_unit_right := fun A =>
      (𝒞.src2_unitR A).symm.trans ((locallyDiscrete_src_eq_tgt 𝒞.mon.cat hdisc (𝒞.unitR A)).trans (𝒞.tgt2_unitR A))
    braid_hexL := fun A B C =>
      (𝒞.src2_hexL A B C).symm.trans ((locallyDiscrete_src_eq_tgt 𝒞.mon.cat hdisc (𝒞.hexL A B C)).trans (𝒞.tgt2_hexL A B C))
    braid_hexR := fun A B C =>
      (𝒞.src2_hexR A B C).symm.trans ((locallyDiscrete_src_eq_tgt 𝒞.mon.cat hdisc (𝒞.hexR A B C)).trans (𝒞.tgt2_hexR A B C))
  }
  let F : StrictBraidedMonTwoFunctor 𝒞 𝒯.toWeak := {
    mapObj := fun A => A
    map1 := fun f => f
    map2 := fun α => α
    map_src1 := fun _ => rfl
    map_tgt1 := fun _ => rfl
    map_src2 := fun _ => rfl
    map_tgt2 := fun _ => rfl
    map_id1 := fun _ => rfl
    map_comp1 := fun _ _ _ => rfl
    map_id2 := fun _ => rfl
    map_vcomp := fun _ _ _ => rfl
    map_hcomp := fun _ _ _ => rfl
    map_unit := rfl
    map_t0 := fun _ _ => rfl
    map_t1 := fun _ _ => rfl
    map_t2 := fun _ _ => rfl
    map_braid := fun _ _ => rfl
  }
  let G : StrictBraidedMonTwoFunctor 𝒯.toWeak 𝒞 := {
    mapObj := fun A => A
    map1 := fun f => f
    map2 := fun α => α
    map_src1 := fun _ => rfl
    map_tgt1 := fun _ => rfl
    map_src2 := fun _ => rfl
    map_tgt2 := fun _ => rfl
    map_id1 := fun _ => rfl
    map_comp1 := fun _ _ _ => rfl
    map_id2 := fun _ => rfl
    map_vcomp := fun _ _ _ => rfl
    map_hcomp := fun _ _ _ => rfl
    map_unit := rfl
    map_t0 := fun _ _ => rfl
    map_t1 := fun _ _ => rfl
    map_t2 := fun _ _ => rfl
    map_braid := fun _ _ => rfl
  }
  refine ⟨𝒯, ⟨{
    toFun := F
    invFun := G
    left_inv_obj := fun _ => rfl
    right_inv_obj := fun _ => rfl
    left_inv_1 := fun _ => rfl
    right_inv_1 := fun _ => rfl
    left_inv_2 := fun _ => rfl
    right_inv_2 := fun _ => rfl
    map_hexL := fun A B C => by
      dsimp only [F, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [← 𝒞.src2_hexL A B C]
      exact hdisc (𝒞.hexL A B C)
    map_hexR := fun A B C => by
      dsimp only [F, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [← 𝒞.src2_hexR A B C]
      exact hdisc (𝒞.hexR A B C)
    map_unitL := fun A => by
      dsimp only [F, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [← 𝒞.src2_unitL A]
      exact hdisc (𝒞.unitL A)
    map_unitR := fun A => by
      dsimp only [F, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [← 𝒞.src2_unitR A]
      exact hdisc (𝒞.unitR A)
  }⟩, ⟨{
    toFun := F
    invFun := G
    unitObj := 𝒞.mon.cat.id1
    src_unitObj := 𝒞.mon.cat.src1_id1
    tgt_unitObj := 𝒞.mon.cat.tgt1_id1
    unitObj_equiv := isEquiv1_id1 𝒞.mon.cat
    counitObj := 𝒞.mon.cat.id1
    src_counitObj := 𝒞.mon.cat.src1_id1
    tgt_counitObj := 𝒞.mon.cat.tgt1_id1
    counitObj_equiv := isEquiv1_id1 𝒞.mon.cat
  }⟩⟩

/-! ### Part 3: Strict-Isomorphism Obstruction -/

private theorem strict_iso_obstruction (𝒞 : WeakBraidedMonTwoCat)
    (hobs : (∃ A B C, 𝒞.hexL A B C ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.hexL A B C))) ∨
            (∃ A, 𝒞.unitL A ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.unitL A)))) :
    ¬ ∃ 𝒯 : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak) := by
  rintro ⟨𝒯, ⟨iso⟩⟩
  rcases hobs with ⟨A, B, C, hne⟩ | ⟨A, hne⟩
  · apply hne
    have hmap : iso.toFun.map2 (𝒞.hexL A B C) =
        iso.toFun.map2 (𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.hexL A B C))) := by
      rw [iso.map_hexL A B C]
      dsimp only [CransDoublyDegenerate4Tas.toWeak]
      rw [iso.toFun.map_id2, 𝒞.src2_hexL A B C, iso.toFun.map_braid, iso.toFun.map_t0]
      rfl
    have hinv := congrArg iso.invFun.map2 hmap
    rw [iso.left_inv_2, iso.left_inv_2] at hinv
    exact hinv
  · apply hne
    have hmap : iso.toFun.map2 (𝒞.unitL A) =
        iso.toFun.map2 (𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.unitL A))) := by
      rw [iso.map_unitL A]
      dsimp only [CransDoublyDegenerate4Tas.toWeak]
      rw [iso.toFun.map_id2, 𝒞.src2_unitL A, iso.toFun.map_braid, iso.toFun.map_unit]
      rfl
    have hinv := congrArg iso.invFun.map2 hmap
    rw [iso.left_inv_2, iso.left_inv_2] at hinv
    exact hinv

/-! ### Part 4: Concrete Non-Trivial 2-Dimensional Models -/

private def twistHexCat : GlobTwoCat where
  Obj := Bool
  Cell1 := Bool
  Cell2 := Bool × Bool
  src1 a := a
  tgt1 a := a
  src2 p := p.1
  tgt2 p := p.1
  glob_src _ := rfl
  glob_tgt _ := rfl
  id1 a := a
  src1_id1 _ := rfl
  tgt1_id1 _ := rfl
  comp1 a _ := a
  src1_comp1 _ _ _ := rfl
  tgt1_comp1 _ _ h := h
  comp1_id_left _ := rfl
  comp1_id_right _ := rfl
  comp1_assoc _ _ _ _ _ := rfl
  id2 a := (a, false)
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  vcomp p q := (p.1, Bool.xor p.2 q.2)
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ h := h
  vcomp_id_left := fun ⟨a, x⟩ => by cases x <;> rfl
  vcomp_id_right := fun ⟨a, x⟩ => by cases x <;> rfl
  vcomp_assoc := fun ⟨a, x⟩ ⟨_, y⟩ ⟨_, z⟩ _ _ => by cases x <;> cases y <;> cases z <;> rfl
  hcomp p q := (p.1, Bool.xor p.2 q.2)
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ := rfl
  interchange := fun ⟨a₁, x₁⟩ ⟨_, x₂⟩ ⟨_, y₁⟩ ⟨_, y₂⟩ _ _ _ => by
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl

private def twistHexMon : StrictMonTwoCat where
  cat := twistHexCat
  unit := false
  t0 := Bool.xor
  t0_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  t0_unit_left a := by cases a <;> rfl
  t0_unit_right a := by cases a <;> rfl
  t1 := Bool.xor
  src1_t1 _ _ := rfl
  tgt1_t1 _ _ := rfl
  t1_id1 _ _ := rfl
  t1_comp1 _ _ _ _ _ _ := rfl
  t1_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  t1_unit_left a := by cases a <;> rfl
  t1_unit_right a := by cases a <;> rfl
  t2 p q := (Bool.xor p.1 q.1, Bool.xor p.2 q.2)
  src2_t2 _ _ := rfl
  tgt2_t2 _ _ := rfl
  t2_id2 _ _ := rfl
  t2_vcomp := fun ⟨a₁, x₁⟩ ⟨_, x₂⟩ ⟨b₁, y₁⟩ ⟨_, y₂⟩ _ _ => by
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
  t2_hcomp := fun ⟨a₁, x₁⟩ ⟨_, x₂⟩ ⟨b₁, y₁⟩ ⟨_, y₂⟩ _ _ => by
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl

private theorem twistHex_iso2 (a b : Bool) : IsIso2 twistHexCat (a, b) :=
  ⟨(a, b), rfl, rfl, by cases b <;> rfl, by cases b <;> rfl⟩

private def twistHexModel : WeakBraidedMonTwoCat where
  mon := twistHexMon
  braid a b := Bool.xor a b
  src1_braid _ _ := rfl
  tgt1_braid a b := by cases a <;> cases b <;> rfl
  braid_equiv a b :=
    ⟨Bool.xor a b, (Bool.xor a b, false), (Bool.xor a b, false),
     by cases a <;> cases b <;> rfl, rfl,
     twistHex_iso2 _ _, rfl, rfl, twistHex_iso2 _ _, rfl, by cases a <;> cases b <;> rfl⟩
  braidNat f g := (Bool.xor f g, false)
  src2_braidNat _ _ := rfl
  tgt2_braidNat _ _ := rfl
  braidNat_iso f g := twistHex_iso2 (Bool.xor f g) false
  hexL a b c := (Bool.xor (Bool.xor a b) c, a && b && c)
  src2_hexL _ _ _ := rfl
  tgt2_hexL a b c := by cases a <;> cases b <;> cases c <;> rfl
  hexL_iso a b c := twistHex_iso2 _ _
  hexR a b c := (Bool.xor a (Bool.xor b c), false)
  src2_hexR _ _ _ := rfl
  tgt2_hexR a b c := by cases a <;> cases b <;> cases c <;> rfl
  hexR_iso a b c := twistHex_iso2 _ _
  unitL a := (Bool.xor false a, false)
  src2_unitL _ := rfl
  tgt2_unitL a := by cases a <;> rfl
  unitL_iso a := twistHex_iso2 _ _
  unitR a := (Bool.xor a false, false)
  src2_unitR _ := rfl
  tgt2_unitR a := by cases a <;> rfl
  unitR_iso a := twistHex_iso2 _ _

private theorem twistHexModel_witness :
    (∃ α : twistHexModel.mon.cat.Cell2, α ≠ twistHexModel.mon.cat.id2 (twistHexModel.mon.cat.src2 α)) ∧
    ¬ ∃ 𝒯 : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso twistHexModel 𝒯.toWeak) := by
  refine ⟨⟨(true, true), by intro h; cases h⟩, ?_⟩
  apply strict_iso_obstruction twistHexModel
  left
  exact ⟨true, true, true, by intro h; cases h⟩

private def cransZ2Cat : GlobTwoCat where
  Obj := Nat
  Cell1 := Nat × Bool
  Cell2 := (Nat × Bool) × Bool
  src1 f := f.1
  tgt1 f := f.1
  src2 α := α.1
  tgt2 α := α.1
  glob_src _ := rfl
  glob_tgt _ := rfl
  id1 n := (n, false)
  src1_id1 _ := rfl
  tgt1_id1 _ := rfl
  comp1 f g := (f.1, Bool.xor f.2 g.2)
  src1_comp1 _ _ _ := rfl
  tgt1_comp1 _ _ h := h
  comp1_id_left := fun ⟨n, b⟩ => by cases b <;> rfl
  comp1_id_right := fun ⟨n, b⟩ => by cases b <;> rfl
  comp1_assoc := fun ⟨n, b₁⟩ ⟨_, b₂⟩ ⟨_, b₃⟩ _ _ => by cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  id2 f := (f, false)
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  vcomp α β := (α.1, Bool.xor α.2 β.2)
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ h := h
  vcomp_id_left := fun ⟨f, c⟩ => by cases c <;> rfl
  vcomp_id_right := fun ⟨f, c⟩ => by cases c <;> rfl
  vcomp_assoc := fun ⟨f, c₁⟩ ⟨_, c₂⟩ ⟨_, c₃⟩ _ _ => by cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl
  hcomp α β := ((α.1.1, Bool.xor α.1.2 β.1.2), Bool.xor α.2 β.2)
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ := rfl
  interchange := fun ⟨⟨n, b₁⟩, c₁⟩ ⟨_, c₂⟩ ⟨⟨_, d₁⟩, e₁⟩ ⟨_, e₂⟩ _ _ _ => by
    cases c₁ <;> cases c₂ <;> cases e₁ <;> cases e₂ <;> rfl

private def cransZ2Mon : StrictMonTwoCat where
  cat := cransZ2Cat
  unit := (0 : Nat)
  t0 := Nat.add
  t0_assoc := Nat.add_assoc
  t0_unit_left := Nat.zero_add
  t0_unit_right := Nat.add_zero
  t1 f g := (f.1 + g.1, Bool.xor f.2 g.2)
  src1_t1 _ _ := rfl
  tgt1_t1 _ _ := rfl
  t1_id1 _ _ := rfl
  t1_comp1 := fun ⟨m, b₁⟩ ⟨_, b₂⟩ ⟨n, d₁⟩ ⟨_, d₂⟩ _ _ => by
    cases b₁ <;> cases b₂ <;> cases d₁ <;> cases d₂ <;> rfl
  t1_assoc := fun ⟨m, b₁⟩ ⟨n, b₂⟩ ⟨k, b₃⟩ => by
    have ha : (m + n) + k = m + (n + k) := Nat.add_assoc m n k
    have hb : Bool.xor (Bool.xor b₁ b₂) b₃ = Bool.xor b₁ (Bool.xor b₂ b₃) := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
    exact Prod.ext ha hb
  t1_unit_left := fun ⟨n, b⟩ => Prod.ext (Nat.zero_add n) (by cases b <;> rfl)
  t1_unit_right := fun ⟨n, b⟩ => Prod.ext (Nat.add_zero n) (by cases b <;> rfl)
  t2 α β := ((α.1.1 + β.1.1, Bool.xor α.1.2 β.1.2), Bool.xor α.2 β.2)
  src2_t2 _ _ := rfl
  tgt2_t2 _ _ := rfl
  t2_id2 _ _ := rfl
  t2_vcomp := fun ⟨⟨m, b₁⟩, c₁⟩ ⟨_, c₂⟩ ⟨⟨n, d₁⟩, e₁⟩ ⟨_, e₂⟩ _ _ => by
    cases c₁ <;> cases c₂ <;> cases e₁ <;> cases e₂ <;> rfl
  t2_hcomp := fun ⟨⟨m, b₁⟩, c₁⟩ ⟨⟨_, b₂⟩, c₂⟩ ⟨⟨n, d₁⟩, e₁⟩ ⟨⟨_, d₂⟩, e₂⟩ _ _ => by
    have hb : Bool.xor (Bool.xor b₁ b₂) (Bool.xor d₁ d₂) = Bool.xor (Bool.xor b₁ d₁) (Bool.xor b₂ d₂) := by
      cases b₁ <;> cases b₂ <;> cases d₁ <;> cases d₂ <;> rfl
    have hc : Bool.xor (Bool.xor c₁ c₂) (Bool.xor e₁ e₂) = Bool.xor (Bool.xor c₁ e₁) (Bool.xor c₂ e₂) := by
      cases c₁ <;> cases c₂ <;> cases e₁ <;> cases e₂ <;> rfl
    exact Prod.ext (Prod.ext rfl hb) hc

private theorem cransZ2_iso2 (f : Nat × Bool) (c : Bool) : IsIso2 cransZ2Cat (f, c) :=
  ⟨(f, c), rfl, rfl, by cases c <;> rfl, by cases c <;> rfl⟩

private def parityBraid (m n : Nat) : Bool :=
  (m % 2 == 1) && (n % 2 == 1)

private theorem parityBraid_add_left (m k n : Nat) :
    parityBraid (m + k) n = Bool.xor (parityBraid k n) (parityBraid m n) := by
  dsimp only [parityBraid]
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hk with hk | hk <;> rcases hn with hn | hn
  · have hmk : (m + k) % 2 = 0 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 0 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 1 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 1 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 1 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 1 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 0 := by omega
    rw [hm, hk, hn, hmk]; rfl
  · have hmk : (m + k) % 2 = 0 := by omega
    rw [hm, hk, hn, hmk]; rfl

private theorem parityBraid_add_right (m n k : Nat) :
    parityBraid m (n + k) = Bool.xor (parityBraid m n) (parityBraid m k) := by
  dsimp only [parityBraid]
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;> rcases hk with hk | hk
  · have hnk : (n + k) % 2 = 0 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 1 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 1 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 0 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 0 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 1 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 1 := by omega
    rw [hm, hn, hk, hnk]; rfl
  · have hnk : (n + k) % 2 = 0 := by omega
    rw [hm, hn, hk, hnk]; rfl

private def cransZ2Model : CransDoublyDegenerate4Tas where
  mon := cransZ2Mon
  braid (m n : Nat) := (m + n, parityBraid m n)
  src1_braid _ _ := rfl
  tgt1_braid m n := Nat.add_comm m n
  braid_equiv (m n : Nat) :=
    ⟨(m + n, parityBraid m n),
     ((m + n, false), false),
     ((m + n, false), false),
     rfl, rfl,
     cransZ2_iso2 _ _, rfl,
     by
       dsimp only [cransZ2Mon, cransZ2Cat]
       exact Prod.ext rfl (by cases parityBraid m n <;> rfl),
     cransZ2_iso2 _ _,
     by
       dsimp only [cransZ2Mon, cransZ2Cat]
       exact Prod.ext rfl (by cases parityBraid m n <;> rfl),
     rfl⟩
  braidNat f g := ((f.1 + g.1, Bool.xor (Bool.xor f.2 g.2) (parityBraid f.1 g.1)), (f.1 % 2 == 1) && g.2)
  src2_braidNat _ _ := rfl
  tgt2_braidNat := fun ⟨m, b₁⟩ ⟨n, b₂⟩ => by
    dsimp only [cransZ2Mon, cransZ2Cat]
    refine Prod.ext rfl ?_
    cases b₁ <;> cases b₂ <;> cases parityBraid m n <;> rfl
  braidNat_iso f g := cransZ2_iso2 _ _
  braid_unit_left n := Prod.ext (Nat.zero_add n) rfl
  braid_unit_right (m : Nat) := Prod.ext (Nat.add_zero m) (by
    dsimp only [parityBraid]
    cases (m % 2 == 1) <;> rfl)
  braid_hexL m k n := by
    dsimp only [cransZ2Mon, cransZ2Cat]
    refine Prod.ext (Nat.add_assoc m k n) ?_
    have h1 : Bool.xor false (parityBraid k n) = parityBraid k n := by cases parityBraid k n <;> rfl
    have h2 : Bool.xor (parityBraid m n) false = parityBraid m n := by cases parityBraid m n <;> rfl
    rw [h1, h2]
    exact parityBraid_add_left m k n
  braid_hexR m n k := by
    dsimp only [cransZ2Mon, cransZ2Cat]
    refine Prod.ext (Nat.add_assoc m n k).symm ?_
    have h1 : Bool.xor (parityBraid m n) false = parityBraid m n := by cases parityBraid m n <;> rfl
    have h2 : Bool.xor false (parityBraid m k) = parityBraid m k := by cases parityBraid m k <;> rfl
    rw [h1, h2]
    exact parityBraid_add_right m n k

private theorem cransZ2Model_witness :
    (∃ A B : cransZ2Model.mon.cat.Obj,
      cransZ2Model.braid A B ≠ cransZ2Model.mon.cat.id1 (cransZ2Model.mon.t0 A B)) ∧
    (∃ α : cransZ2Model.mon.cat.Cell2,
      α ≠ cransZ2Model.mon.cat.id2 (cransZ2Model.mon.cat.src2 α)) :=
  ⟨⟨(1 : Nat), (1 : Nat), by intro h; cases h⟩, ⟨(((0 : Nat), false), true), by intro h; cases h⟩⟩

end OMA.P_mo_513751

theorem OMA.solution : type_of% @OMA.S_mo_513751.main :=
  ⟨OMA.P_mo_513751.crans_yang_baxter,
   ⟨OMA.P_mo_513751.equiv_refl,
    OMA.P_mo_513751.equiv_symm,
    OMA.P_mo_513751.equiv_trans,
    OMA.P_mo_513751.locallyDiscrete_strictify⟩,
   OMA.P_mo_513751.strict_iso_obstruction,
   ⟨⟨OMA.P_mo_513751.twistHexModel, OMA.P_mo_513751.twistHexModel_witness⟩,
    ⟨OMA.P_mo_513751.cransZ2Model, OMA.P_mo_513751.cransZ2Model_witness⟩⟩⟩
