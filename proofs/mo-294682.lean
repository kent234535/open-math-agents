import OMAStatements.S_mo_294682
import Mathlib

/-!
# Proof for MathOverflow 294682

Proves `OMA.S_mo_294682.main`: for a finite-dimensional real vector bundle `E` with a continuous
Riemannian metric over a compact Hausdorff base `B`, the squared fibre norm `z ↦ ‖z.2‖ ^ 2` is
continuous on `TotalSpace F E`, closed sublevel sets `{z | ‖z.2‖ ≤ R}` are compact over compact
subsets of each trivializing neighborhood (via positivity of the norm on the unit sphere `S(F)`),
and covering `B` by finitely many closed neighborhoods yields properness on `TotalSpace F E` and
hence on any closed subset `S`.
-/

namespace OMA.P_mo_294682

open Bundle Metric

private lemma continuous_inner_self {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] :
    Continuous (fun z : TotalSpace F E => inner ℝ z.2 z.2) := by
  obtain ⟨g, hg, hinner⟩ := IsContinuousRiemannianBundle.exists_continuous (F := F) (E := E)
  rw [continuous_iff_continuousAt]
  intro z₀
  let x₀ : B := z₀.1
  let e := trivializationAt F E x₀
  let eT := trivializationAt ℝ (Bundle.Trivial B ℝ) x₀
  let eDual := trivializationAt (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] ℝ) x₀
  let eHom := trivializationAt (F →L[ℝ] (F →L[ℝ] ℝ)) (fun x => E x →L[ℝ] (E x →L[ℝ] ℝ)) x₀
  have heDual : eDual = Trivialization.continuousLinearMap (RingHom.id ℝ) e eT := rfl
  have heHom : eHom = Trivialization.continuousLinearMap (RingHom.id ℝ) e eDual := rfl
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E x₀
  have hx₀_hom : x₀ ∈ eHom.baseSet :=
    mem_baseSet_trivializationAt (F →L[ℝ] (F →L[ℝ] ℝ)) (fun x => E x →L[ℝ] (E x →L[ℝ] ℝ)) x₀
  have hz₀_e : z₀ ∈ e.source := by rwa [e.source_eq]
  have hz₀_hom : (⟨x₀, g x₀⟩ :
      TotalSpace (F →L[ℝ] (F →L[ℝ] ℝ)) (fun x => E x →L[ℝ] (E x →L[ℝ] ℝ))) ∈ eHom.source := by
    rwa [eHom.source_eq]
  have hcont_e : ContinuousAt (fun z : TotalSpace F E => (e z).2) z₀ :=
    continuousAt_snd.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds hz₀_e))
  have hcont_g : ContinuousAt
      (fun z : TotalSpace F E => (eHom ⟨z.1, g z.1⟩).2) z₀ := by
    let f_eval : TotalSpace (F →L[ℝ] (F →L[ℝ] ℝ)) (fun x => E x →L[ℝ] (E x →L[ℝ] ℝ)) →
        (F →L[ℝ] (F →L[ℝ] ℝ)) := fun p => (eHom p).2
    let s_g : TotalSpace F E →
        TotalSpace (F →L[ℝ] (F →L[ℝ] ℝ)) (fun x => E x →L[ℝ] (E x →L[ℝ] ℝ)) :=
      fun z => ⟨z.1, g z.1⟩
    have h1 : ContinuousAt f_eval (s_g z₀) :=
      continuousAt_snd.comp (eHom.continuousOn.continuousAt (eHom.open_source.mem_nhds hz₀_hom))
    have h2 : ContinuousAt s_g z₀ :=
      (hg.comp (FiberBundle.continuous_proj F E)).continuousAt
    exact ContinuousAt.comp (g := f_eval) (f := s_g) h1 h2
  have hcont_eval : ContinuousAt
      (fun z : TotalSpace F E => ((eHom ⟨z.1, g z.1⟩).2 (e z).2) (e z).2) z₀ :=
    (hcont_g.clm_apply hcont_e).clm_apply hcont_e
  have hU_mem : TotalSpace.proj ⁻¹' (e.baseSet ∩ eHom.baseSet) ∈ nhds z₀ :=
    (e.open_baseSet.inter eHom.open_baseSet).preimage
      (FiberBundle.continuous_proj F E) |>.mem_nhds ⟨hx₀, hx₀_hom⟩
  refine hcont_eval.congr (Filter.eventually_of_mem hU_mem ?_)
  intro z hz
  dsimp only
  have hze : z.1 ∈ e.baseSet := hz.1
  have hsymm : e.symm z.1 (e z).2 = z.2 := by
    rw [← e.continuousLinearEquivAt_symm_apply ℝ z.1 hze]
    have hw_eq : (e z).2 = (e.continuousLinearEquivAt ℝ z.1 hze) z.2 := by
      rw [e.continuousLinearEquivAt_apply ℝ z.1 hze]
    rw [hw_eq, ContinuousLinearEquiv.symm_apply_apply]
  have hzg : ((eHom ⟨z.1, g z.1⟩).2 (e z).2) (e z).2 = ((g z.1) z.2) z.2 := by
    have hz_T : z.1 ∈ eT.baseSet := mem_baseSet_trivializationAt ℝ (Bundle.Trivial B ℝ) z.1
    have hz_dual : z.1 ∈ eDual.baseSet := by
      rw [heDual]
      exact ⟨hze, hz_T⟩
    rw [heHom, Trivialization.continuousLinearMap_apply]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [Trivialization.symmL_apply e hze, hsymm, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_mem eDual hz_dual]
    change (eDual ⟨z.1, (g z.1) z.2⟩).2 (e z).2 = ((g z.1) z.2) z.2
    rw [heDual, Trivialization.continuousLinearMap_apply]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [Trivialization.symmL_apply e hze, hsymm, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_mem eT hz_T]
    rfl
  rw [hzg, ← hinner]

private lemma continuous_norm_totalSpace {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] :
    Continuous (fun z : TotalSpace F E => ‖z.2‖) := by
  have h : (fun z : TotalSpace F E => ‖z.2‖) = fun z => Real.sqrt (inner ℝ z.2 z.2) := by
    ext z
    exact norm_eq_sqrt_real_inner z.2
  rw [h]
  exact (continuous_inner_self E).sqrt

private lemma isCompact_ball_over_compact {B F : Type*} [TopologicalSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] {b₀ : B} {K : Set B} (hK : IsCompact K)
    (hK_sub : K ⊆ (trivializationAt F E b₀).baseSet) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact ({z : TotalSpace F E | ‖z.2‖ ≤ R} ∩ TotalSpace.proj ⁻¹' K) := by
  let e := trivializationAt F E b₀
  have hnorm_cont : Continuous (fun z : TotalSpace F E => ‖z.2‖) := continuous_norm_totalSpace E
  have hclosed : IsClosed ({z : TotalSpace F E | ‖z.2‖ ≤ R} ∩ TotalSpace.proj ⁻¹' K) :=
    (isClosed_le hnorm_cont continuous_const).inter
      (hK.isClosed.preimage (FiberBundle.continuous_proj F E))
  by_cases hKne : K.Nonempty
  · have hbound : ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : TotalSpace F E, z.1 ∈ K → ‖z.2‖ ≤ R → ‖(e z).2‖ ≤ C := by
      by_cases hnt : Nontrivial F
      · have hS1_ne : (sphere (0 : F) 1).Nonempty := by
          obtain ⟨v, hv⟩ := exists_ne (0 : F)
          refine ⟨‖v‖⁻¹ • v, ?_⟩
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have hKS_compact : IsCompact (K ×ˢ sphere (0 : F) 1) :=
          hK.prod (isCompact_sphere (0 : F) 1)
        have hKS_ne : (K ×ˢ sphere (0 : F) 1).Nonempty := hKne.prod hS1_ne
        let φ : B × F → ℝ := fun p => ‖(e.symm p.1 p.2)‖
        have hφ_cont : ContinuousOn φ (K ×ˢ sphere (0 : F) 1) := by
          have hcont_symm : ContinuousOn (fun p : B × F => (⟨p.1, e.symm p.1 p.2⟩ : TotalSpace F E))
              (e.baseSet ×ˢ Set.univ) := e.continuousOn_symm
          have hsub : K ×ˢ sphere (0 : F) 1 ⊆ e.baseSet ×ˢ Set.univ :=
            Set.prod_mono hK_sub (Set.subset_univ _)
          exact (hnorm_cont.comp_continuousOn (hcont_symm.mono hsub))
        obtain ⟨⟨bmin, vmin⟩, hmin_mem, hmin⟩ := hKS_compact.exists_isMinOn hKS_ne hφ_cont
        let c : ℝ := φ (bmin, vmin)
        have hc_pos : 0 < c := by
          have hb_base : bmin ∈ e.baseSet := hK_sub hmin_mem.1
          have hv_ne : vmin ≠ 0 := by
            intro h0
            have := hmin_mem.2
            rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
            norm_num at this
          have hsymm_ne : e.symm bmin vmin ≠ 0 := by
            intro h0
            let L := (e.continuousLinearEquivAt ℝ bmin hb_base).symm
            have heq : L vmin = 0 := by
              change (e.continuousLinearEquivAt ℝ bmin hb_base).symm vmin = 0
              rw [e.continuousLinearEquivAt_symm_apply ℝ bmin hb_base]
              exact h0
            exact hv_ne (L.injective (heq.trans (map_zero L).symm))
          exact norm_pos_iff.mpr hsymm_ne
        refine ⟨R / c, div_nonneg hR hc_pos.le, fun z hzK hzR => ?_⟩
        set w : F := (e z).2
        by_cases hw0 : w = 0
        · rw [hw0, norm_zero]; exact div_nonneg hR hc_pos.le
        · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hu_mem : (z.1, ‖w‖⁻¹ • w) ∈ K ×ˢ sphere (0 : F) 1 := by
            refine ⟨hzK, ?_⟩
            simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']
          have hle_c : c ≤ ‖e.symm z.1 (‖w‖⁻¹ • w)‖ := hmin hu_mem
          have hzb : z.1 ∈ e.baseSet := hK_sub hzK
          have hsymm_smul : e.symm z.1 (‖w‖⁻¹ • w) = ‖w‖⁻¹ • e.symm z.1 w := by
            rw [← e.continuousLinearEquivAt_symm_apply ℝ z.1 hzb, map_smul]
          have hze : e.symm z.1 w = z.2 := by
            rw [← e.continuousLinearEquivAt_symm_apply ℝ z.1 hzb]
            have hw_eq : w = (e.continuousLinearEquivAt ℝ z.1 hzb) z.2 := by
              rw [e.continuousLinearEquivAt_apply ℝ z.1 hzb]
            rw [hw_eq, ContinuousLinearEquiv.symm_apply_apply]
          rw [hsymm_smul, hze, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)] at hle_c
          have hcw : c * ‖w‖ ≤ ‖z.2‖ := by
            calc c * ‖w‖ ≤ (‖w‖⁻¹ * ‖z.2‖) * ‖w‖ := mul_le_mul_of_nonneg_right hle_c hw_pos.le
              _ = ‖z.2‖ := by rw [mul_right_comm, inv_mul_cancel₀ hw_pos.ne', one_mul]
          exact (le_div_iff₀ hc_pos).mpr (by linarith)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        refine ⟨0, le_rfl, fun z _ _ => ?_⟩
        rw [Subsingleton.elim (e z).2 0, norm_zero]
    obtain ⟨C, _, hC⟩ := hbound
    let Mset : Set (TotalSpace F E) :=
      (fun p : B × F => (⟨p.1, e.symm p.1 p.2⟩ : TotalSpace F E)) '' (K ×ˢ closedBall (0 : F) C)
    have hM_compact : IsCompact Mset := by
      have hKS : IsCompact (K ×ˢ closedBall (0 : F) C) := hK.prod (isCompact_closedBall (0 : F) C)
      have hsub : K ×ˢ closedBall (0 : F) C ⊆ e.baseSet ×ˢ Set.univ :=
        Set.prod_mono hK_sub (Set.subset_univ _)
      exact hKS.image_of_continuousOn (e.continuousOn_symm.mono hsub)
    have hsub : {z : TotalSpace F E | ‖z.2‖ ≤ R} ∩ TotalSpace.proj ⁻¹' K ⊆ Mset := by
      rintro z ⟨hzR, hzK⟩
      refine ⟨(z.1, (e z).2), ⟨hzK, ?_⟩, ?_⟩
      · simpa [mem_closedBall_zero_iff] using hC z hzK hzR
      · have hzb : z.1 ∈ e.baseSet := hK_sub hzK
        have hze : e.symm z.1 (e z).2 = z.2 := by
          rw [← e.continuousLinearEquivAt_symm_apply ℝ z.1 hzb]
          have hw_eq : (e z).2 = (e.continuousLinearEquivAt ℝ z.1 hzb) z.2 := by
            rw [e.continuousLinearEquivAt_apply ℝ z.1 hzb]
          rw [hw_eq, ContinuousLinearEquiv.symm_apply_apply]
        dsimp only
        rw [hze]
    exact hM_compact.of_isClosed_subset hclosed hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    simp [hKne]

private lemma isCompact_ball_totalSpace {B F : Type*} [TopologicalSpace B] [CompactSpace B]
    [T2Space B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {z : TotalSpace F E | ‖z.2‖ ≤ R} := by
  have hnbhd : ∀ b : B, ∃ K : Set B, IsCompact K ∧ K ⊆ (trivializationAt F E b).baseSet ∧
      b ∈ interior K := by
    intro b
    have hopen : IsOpen (trivializationAt F E b).baseSet :=
      (trivializationAt F E b).open_baseSet
    have hdisj : Disjoint ({b} : Set B) ((trivializationAt F E b).baseSet)ᶜ :=
      Set.disjoint_left.mpr fun _ hx hnx =>
        hnx (hx ▸ mem_baseSet_trivializationAt F E b)
    obtain ⟨V, W, hVo, hWo, hbV, hUW, hVW⟩ :=
      normal_separation isClosed_singleton hopen.isClosed_compl hdisj
    refine ⟨Wᶜ, hWo.isClosed_compl.isCompact, fun x hx => ?_, ?_⟩
    · by_contra hnx
      exact hx (hUW hnx)
    · exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hVo.mem_nhds (hbV rfl)) hVW.subset_compl_right)
  choose K hKc hKsub hKint using hnbhd
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => interior (K b))
    (fun _ => isOpen_interior) (fun b _ => Set.mem_iUnion.mpr ⟨b, hKint b⟩)
  have hcov : {z : TotalSpace F E | ‖z.2‖ ≤ R} =
      ⋃ b ∈ t, ({z : TotalSpace F E | ‖z.2‖ ≤ R} ∩ TotalSpace.proj ⁻¹' K b) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro hz
      have hzu : z.1 ∈ ⋃ b ∈ t, interior (K b) := ht (Set.mem_univ z.1)
      simp only [Set.mem_iUnion] at hzu
      obtain ⟨b, hb, hzb⟩ := hzu
      exact ⟨b, hb, hz, interior_subset hzb⟩
    · rintro ⟨b, _, hz, _⟩
      exact hz
  rw [hcov]
  exact t.isCompact_biUnion fun b _ => isCompact_ball_over_compact E (hKc b) (hKsub b) hR

end OMA.P_mo_294682

open Bundle

/-- Proves `OMA.S_mo_294682.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  have hnorm_cont : Continuous (fun z : TotalSpace F E => ‖z.2‖) :=
    OMA.P_mo_294682.continuous_norm_totalSpace E
  have hsq_cont : Continuous (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := hnorm_cont.pow 2
  have hprop_amb : IsProperMap (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hsq_cont, fun K hKc => ?_⟩
    by_cases hKne : K.Nonempty
    · obtain ⟨M, hM⟩ := hKc.bddAbove
      let R : ℝ := Real.sqrt (max M 0)
      have hR : 0 ≤ R := Real.sqrt_nonneg _
      have hball : IsCompact {z : TotalSpace F E | ‖z.2‖ ≤ R} :=
        OMA.P_mo_294682.isCompact_ball_totalSpace E hR
      have hclosed : IsClosed ((fun z : TotalSpace F E => ‖z.2‖ ^ 2) ⁻¹' K) :=
        hKc.isClosed.preimage hsq_cont
      have hsub : (fun z : TotalSpace F E => ‖z.2‖ ^ 2) ⁻¹' K ⊆
          {z : TotalSpace F E | ‖z.2‖ ≤ R} := by
        intro z hz
        have hle : ‖z.2‖ ^ 2 ≤ max M 0 := le_trans (hM hz) (le_max_left M 0)
        calc ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z.2)).symm
          _ ≤ Real.sqrt (max M 0) := Real.sqrt_le_sqrt hle
      exact hball.of_isClosed_subset hclosed hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      simp [hKne]
  exact hprop_amb.comp hS.isProperMap_subtypeVal
