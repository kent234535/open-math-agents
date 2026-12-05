import OMAStatements.S_mo_329934
import Mathlib

/-!
# Proof for mo-329934: Continuity of maps between locally convex inductive limits

Proves that `VectorTopology` is closed under infima (`sInf S`) and linear preimages
(`TopologicalSpace.induced g`), and deduces continuity of `g` from
`limitTopology j ≤ TopologicalSpace.induced g (limitTopology k)`.
-/

namespace OMA.P_mo_329934

open OMA.S_mo_329934

private lemma continuous_iff_isOpen_aux {α β : Type*}
    [tα : TopologicalSpace α] [tβ : TopologicalSpace β] (f : α → β) :
    @Continuous α β tα tβ f ↔ ∀ s, tβ.IsOpen s → tα.IsOpen (f ⁻¹' s) :=
  continuous_def

private lemma prod_isOpen_elim {V : Type*} [tV : TopologicalSpace V] {s : Set (V × V)}
    (hs : IsOpen s) (a b : V) (hab : (a, b) ∈ s) :
    ∃ u v : Set V, tV.IsOpen u ∧ tV.IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ u ×ˢ v ⊆ s := by
  rw [isOpen_prod_iff] at hs
  exact hs a b hab

private lemma prod_isOpen_intro {V : Type*} [tV : TopologicalSpace V] {s : Set (V × V)}
    (h : ∀ a b : V, (a, b) ∈ s → ∃ u v : Set V, tV.IsOpen u ∧ tV.IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ u ×ˢ v ⊆ s) :
    IsOpen s := by
  rw [isOpen_prod_iff]
  exact h

private lemma continuousAdd_preimage_open {V : Type*} [AddCommGroup V]
    [tV : TopologicalSpace V] (hgrp : IsTopologicalAddGroup V) {s : Set V}
    (hs : tV.IsOpen s) :
    (@instTopologicalSpaceProd V V tV tV).IsOpen ((fun p : V × V => p.1 + p.2) ⁻¹' s) :=
  (@continuous_add V tV _ hgrp.toContinuousAdd).isOpen_preimage s hs

private lemma continuousNeg_preimage_open {V : Type*} [AddCommGroup V]
    [tV : TopologicalSpace V] (hgrp : IsTopologicalAddGroup V) {s : Set V}
    (hs : tV.IsOpen s) : tV.IsOpen ((fun a : V => -a) ⁻¹' s) :=
  (@continuous_neg V tV _ hgrp.toContinuousNeg).isOpen_preimage s hs

private lemma add_continuous_of_le {V : Type*} [AddCommGroup V]
    (τ₁ τ₂ : TopologicalSpace V) (hle : τ₁ ≤ τ₂) (h2 : @IsTopologicalAddGroup V τ₂ _) :
    @Continuous (V × V) V (@instTopologicalSpaceProd V V τ₁ τ₁) τ₂ (fun p => p.1 + p.2) := by
  rw [@continuous_iff_isOpen_aux (V × V) V (@instTopologicalSpaceProd V V τ₁ τ₁) τ₂ _]
  intro s hs
  have hs2 := @continuousAdd_preimage_open V _ τ₂ h2 s hs
  refine @prod_isOpen_intro V τ₁ _ fun a b hab => ?_
  rcases @prod_isOpen_elim V τ₂ _ hs2 a b hab with ⟨u, v, hu, hv, hau, hbv, huv⟩
  exact ⟨u, v, hle u hu, hle v hv, hau, hbv, huv⟩

private lemma neg_continuous_of_le {V : Type*} [AddCommGroup V]
    (τ₁ τ₂ : TopologicalSpace V) (hle : τ₁ ≤ τ₂) (h2 : @IsTopologicalAddGroup V τ₂ _) :
    @Continuous V V τ₁ τ₂ (fun a => -a) := by
  rw [@continuous_iff_isOpen_aux V V τ₁ τ₂ _]
  intro s hs
  exact hle _ (@continuousNeg_preimage_open V _ τ₂ h2 s hs)

private lemma exists_convex_nhds_zero_aux {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyConvexSpace ℝ V] {u : Set V}
    (hu : u ∈ nhds (0 : V)) : ∃ s ∈ nhds (0 : V), Convex ℝ s ∧ s ⊆ u := by
  have hbase := (locallyConvexSpace_iff_zero ℝ V).mp inferInstance
  rw [Filter.hasBasis_self] at hbase
  exact hbase u hu

private lemma vectorTopology_sInf {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set (TopologicalSpace V)) (hS : ∀ τ ∈ S, VectorTopology τ) :
    VectorTopology (sInf S) := by
  letI : TopologicalSpace V := sInf S
  have hle : ∀ τ ∈ S, sInf S ≤ τ := fun τ hτ => sInf_le hτ
  have hadd : IsTopologicalAddGroup V :=
    { toContinuousAdd := ⟨continuous_sInf_rng.mpr fun τ hτ =>
        add_continuous_of_le (sInf S) τ (hle τ hτ) (hS τ hτ).1⟩
      toContinuousNeg := ⟨continuous_sInf_rng.mpr fun τ hτ =>
        neg_continuous_of_le (sInf S) τ (hle τ hτ) (hS τ hτ).1⟩ }
  have hsmul : ContinuousSMul ℝ V :=
    continuousSMul_sInf fun τ hτ => (hS τ hτ).2.1
  have hlc : LocallyConvexSpace ℝ V := by
    rw [locallyConvexSpace_iff_zero, Filter.hasBasis_self]
    intro t ht
    rw [nhds_sInf, Filter.mem_iInf] at ht
    rcases ht with ⟨I, hIfin, U, hU_mem, rfl⟩
    have hC : ∀ τ : I, ∃ C ∈ @nhds V (sInf S) 0, Convex ℝ C ∧ C ⊆ U τ := by
      intro τ
      by_cases hmem : τ.1 ∈ S
      · have hUτ : U τ ∈ @nhds V τ.1 0 := by simpa [hmem] using hU_mem τ
        obtain ⟨C, hC_mem, hC_conv, hC_sub⟩ :=
          @exists_convex_nhds_zero_aux V _ _ τ.1 (hS τ.1 hmem).1 (hS τ.1 hmem).2.2 (U τ) hUτ
        exact ⟨C, (@nhds_mono V (sInf S) τ.1 0 (hle τ.1 hmem)) hC_mem, hC_conv, hC_sub⟩
      · have hUτ : U τ = Set.univ := by simpa [hmem] using hU_mem τ
        exact ⟨Set.univ, Filter.univ_mem, convex_univ, by simp [hUτ]⟩
    choose C hC_mem hC_conv hC_sub using hC
    have hfin : Finite I := hIfin
    exact ⟨⋂ τ : I, C τ, Filter.iInter_mem.mpr hC_mem, convex_iInter hC_conv, Set.iInter_mono hC_sub⟩
  exact ⟨hadd, hsmul, hlc⟩

private lemma vectorTopology_induced {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [τW : TopologicalSpace W]
    (hW : VectorTopology τW) (g : V →ₗ[ℝ] W) :
    VectorTopology (TopologicalSpace.induced g τW) := by
  letI : TopologicalSpace V := TopologicalSpace.induced g τW
  have haddW := hW.1
  have hsmulW := hW.2.1
  have hlcW := hW.2.2
  have hg : Continuous g := continuous_induced_dom
  have hadd : IsTopologicalAddGroup V :=
    { toContinuousAdd := ⟨by
        rw [continuous_induced_rng]
        have hcomp : (g ∘ fun p : V × V => p.1 + p.2) = fun p : V × V => g p.1 + g p.2 :=
          funext fun p => map_add g p.1 p.2
        rw [hcomp]
        exact (hg.comp continuous_fst).add (hg.comp continuous_snd)⟩
      toContinuousNeg := ⟨by
        rw [continuous_induced_rng]
        have hcomp : (g ∘ fun a : V => -a) = fun a : V => -(g a) := funext fun a => map_neg g a
        rw [hcomp]
        exact hg.neg⟩ }
  have hsmul : ContinuousSMul ℝ V :=
    ⟨by
      rw [continuous_induced_rng]
      have hcomp : (g ∘ fun p : ℝ × V => p.1 • p.2) = fun p : ℝ × V => p.1 • g p.2 :=
        funext fun p => map_smul g p.1 p.2
      rw [hcomp]
      exact continuous_fst.smul (hg.comp continuous_snd)⟩
  exact ⟨hadd, hsmul, LocallyConvexSpace.induced g⟩

private lemma continuous_to_sInf_aux {α β : Type*} [TopologicalSpace α]
    (T : Set (TopologicalSpace β)) (f : α → β)
    (h : ∀ τ ∈ T, @Continuous α β inferInstance τ f) :
    @Continuous α β inferInstance (sInf T) f := by
  letI : TopologicalSpace β := sInf T
  exact continuous_sInf_rng.mpr h

private lemma continuous_to_induced_aux {α V W : Type*} [TopologicalSpace α]
    [tW : TopologicalSpace W] (g : V → W) (j : α → V)
    (h : Continuous (g ∘ j)) :
    @Continuous α V inferInstance (TopologicalSpace.induced g tW) j := by
  letI : TopologicalSpace V := TopologicalSpace.induced g tW
  exact continuous_induced_rng.mpr h

private lemma continuous_of_le_induced_aux {V W : Type*}
    [tV : TopologicalSpace V] [tW : TopologicalSpace W] (g : V → W)
    (hle : tV ≤ TopologicalSpace.induced g tW) :
    Continuous g :=
  continuous_iff_le_induced.mpr hle

end OMA.P_mo_329934

/-- Proof of `OMA.S_mo_329934.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hcomm
  have hj : OMA.S_mo_329934.VectorTopology (OMA.S_mo_329934.limitTopology j) :=
    OMA.P_mo_329934.vectorTopology_sInf _ fun _ h => h.1
  have hk : OMA.S_mo_329934.VectorTopology (OMA.S_mo_329934.limitTopology k) :=
    OMA.P_mo_329934.vectorTopology_sInf _ fun _ h => h.1
  refine ⟨hj, hk, @OMA.P_mo_329934.continuous_of_le_induced_aux V W
      (OMA.S_mo_329934.limitTopology j) (OMA.S_mo_329934.limitTopology k) g ?_⟩
  refine sInf_le ⟨@OMA.P_mo_329934.vectorTopology_induced V W _ _ _ _
      (OMA.S_mo_329934.limitTopology k) hk g, fun i => ?_⟩
  refine @OMA.P_mo_329934.continuous_to_induced_aux (E i) V W _ (OMA.S_mo_329934.limitTopology k) g (j i) ?_
  have hcomp : g ∘ j i = k i ∘ f i := by
    funext x
    exact LinearMap.congr_fun (hcomm i) x
  rw [hcomp]
  have hk_cont : @Continuous (F i) W _ (OMA.S_mo_329934.limitTopology k) (k i) :=
    OMA.P_mo_329934.continuous_to_sInf_aux _ (k i) fun τ hτ => hτ.2 i
  letI : TopologicalSpace W := OMA.S_mo_329934.limitTopology k
  exact hk_cont.comp (f i).continuous
