import OMAStatements.S_mo_375449

namespace OMA.P_mo_375449

open OMA.S_mo_375449

universe u

section General

variable {Obj Mor Y T : Type u}
  [TopologicalSpace Obj] [T2Space Obj] [TopologicalSpace Mor]
  {G : TopGroupoid Obj Mor}
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
  {n : ℕ} {K : TypedGSimplicialComplex G Y T n}

/-! ## Section 1: Basic properties of `GeomRealization`, `IsGAct`, and `patchWeight` -/

private lemma mem_supp_iff_pos (η : GeomRealization K) (y : Y) :
    y ∈ η.supp ↔ 0 < η.val y := by
  constructor
  · exact η.pos_of_mem y
  · intro hpos
    by_contra hnot
    have h0 := η.zero_of_not_mem y hnot
    linarith

private lemma geomRealization_ext {η₁ η₂ : GeomRealization K} (hval : η₁.val = η₂.val) :
    η₁ = η₂ := by
  have hsupp : η₁.supp = η₂.supp := by
    ext y
    rw [mem_supp_iff_pos, mem_supp_iff_pos, hval]
  have hbase : η₁.base = η₂.base := by
    obtain ⟨y, hy⟩ := K.simplex_nonempty η₁.supp η₁.supp_mem
    have hy₂ : y ∈ η₂.supp := hsupp ▸ hy
    rw [← η₁.supp_fiber y hy, η₂.supp_fiber y hy₂]
  cases η₁
  cases η₂
  simp only [GeomRealization.mk.injEq] at *
  exact ⟨hval, hsupp, hbase⟩

private lemma existsUnique_isGAct (g : Mor) (η : GeomRealization K) (hbase : η.base = G.src g) :
    ∃! η' : GeomRealization K, IsGAct K g η η' := by
  classical
  have hfib : ∀ y ∈ η.supp, K.p y = G.src g := fun y hy => (η.supp_fiber y hy).trans hbase
  obtain ⟨σ', hσ'_mem, hσ'_fib, hσ'_iff⟩ := K.simplex_act g η.supp η.supp_mem hfib
  -- Define `val' z = η.val (K.act (G.inv g) z _)` when `K.p z = G.rng g`, else `0`.
  let val' : Y → ℝ := fun z =>
    if hz : K.p z = G.rng g then
      η.val (K.act (G.inv g) z (hz.trans (G.src_inv g).symm))
    else 0
  have hact_inv_sym : ∀ (z : Y) (hz : K.p z = G.rng g),
      K.act g (K.act (G.inv g) z (hz.trans (G.src_inv g).symm))
        ((K.p_act (G.inv g) z (hz.trans (G.src_inv g).symm)).trans (G.rng_inv g)) = z := by
    intro z hz
    have h := K.act_inv (G.inv g) z (hz.trans (G.src_inv g).symm)
    have hinv : G.inv (G.inv g) = g := G.inv_inv g
    -- Transport along `G.inv (G.inv g) = g`:
    revert h
    generalize hpf : (K.p_act (G.inv g) z (hz.trans (G.src_inv g).symm)).trans
        (G.src_inv (G.inv g)).symm = hpf'
    intro h
    have heq : ∀ (g₁ g₂ : Mor) (hg : g₁ = g₂) (w : Y) (h1 : K.p w = G.src g₁) (h2 : K.p w = G.src g₂),
        K.act g₁ w h1 = K.act g₂ w h2 := by
      rintro g₁ _ rfl w h1 h2; rfl
    rw [heq (G.inv (G.inv g)) g hinv _ hpf' _] at h
    exact h
  have hval'_act : ∀ (y : Y) (hy : K.p y = G.src g), val' (K.act g y hy) = η.val y := by
    intro y hy
    dsimp only [val']
    rw [dif_pos (K.p_act g y hy), K.act_inv g y hy]
  have hmem_iff : ∀ z : Y, z ∈ σ' ↔
      ∃ (hz : K.p z = G.rng g), K.act (G.inv g) z (hz.trans (G.src_inv g).symm) ∈ η.supp := by
    intro z
    constructor
    · intro hzσ
      have hz : K.p z = G.rng g := hσ'_fib z hzσ
      refine ⟨hz, ?_⟩
      let w := K.act (G.inv g) z (hz.trans (G.src_inv g).symm)
      have hw : K.p w = G.src g :=
        (K.p_act (G.inv g) z (hz.trans (G.src_inv g).symm)).trans (G.rng_inv g)
      rw [hσ'_iff w hw, hact_inv_sym z hz]
      exact hzσ
    · rintro ⟨hz, hmem⟩
      let w := K.act (G.inv g) z (hz.trans (G.src_inv g).symm)
      have hw : K.p w = G.src g :=
        (K.p_act (G.inv g) z (hz.trans (G.src_inv g).symm)).trans (G.rng_inv g)
      have := (hσ'_iff w hw).mp hmem
      rwa [hact_inv_sym z hz] at this
  have hsum : ∑ z ∈ σ', val' z = 1 := by
    rw [← η.sum_eq_one]
    symm
    refine Finset.sum_bij (fun y hy => K.act g y (hfib y hy)) ?_ ?_ ?_ ?_
    · intro y hy
      exact (hσ'_iff y (hfib y hy)).mp hy
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := K.act_inv g y₁ (hfib y₁ hy₁)
      have h2 := K.act_inv g y₂ (hfib y₂ hy₂)
      have hcongr : K.act (G.inv g) (K.act g y₁ (hfib y₁ hy₁))
          ((K.p_act g y₁ (hfib y₁ hy₁)).trans (G.src_inv g).symm) =
        K.act (G.inv g) (K.act g y₂ (hfib y₂ hy₂))
          ((K.p_act g y₂ (hfib y₂ hy₂)).trans (G.src_inv g).symm) := by
        congr 1
      rw [← h1, ← h2]
      exact hcongr
    · intro z hz
      obtain ⟨hzp, hmem⟩ := (hmem_iff z).mp hz
      exact ⟨K.act (G.inv g) z (hzp.trans (G.src_inv g).symm), hmem, hact_inv_sym z hzp⟩
    · intro y hy
      exact (hval'_act y (hfib y hy)).symm
  let η' : GeomRealization K :=
    { val := val'
      supp := σ'
      base := G.rng g
      supp_mem := hσ'_mem
      supp_fiber := hσ'_fib
      pos_of_mem := fun z hz => by
        obtain ⟨hzp, hmem⟩ := (hmem_iff z).mp hz
        dsimp only [val']
        rw [dif_pos hzp]
        exact η.pos_of_mem _ hmem
      zero_of_not_mem := fun z hnot => by
        dsimp only [val']
        split_ifs with hzp
        · apply η.zero_of_not_mem
          intro hmem
          exact hnot ((hmem_iff z).mpr ⟨hzp, hmem⟩)
        · rfl
      sum_eq_one := hsum }
  refine ⟨η', ⟨hbase, rfl, hval'_act⟩, ?_⟩
  intro η₂ ⟨_, hbase₂, hact₂⟩
  apply geomRealization_ext
  funext z
  by_cases hzp : K.p z = G.rng g
  · let w := K.act (G.inv g) z (hzp.trans (G.src_inv g).symm)
    have hw : K.p w = G.src g :=
      (K.p_act (G.inv g) z (hzp.trans (G.src_inv g).symm)).trans (G.rng_inv g)
    have h1 := hact₂ w hw
    have h2 := hval'_act w hw
    rw [hact_inv_sym z hzp] at h1 h2
    exact h1.trans h2.symm
  · have hnot₂ : z ∉ η₂.supp := fun hm => hzp ((η₂.supp_fiber z hm).trans hbase₂)
    have hnot' : z ∉ η'.supp := fun hm => hzp (η'.supp_fiber z hm)
    rw [η₂.zero_of_not_mem z hnot₂, η'.zero_of_not_mem z hnot']

private lemma isGAct_supp_iff {g : Mor} {η η' : GeomRealization K} (h : IsGAct K g η η')
    (y : Y) (hy : K.p y = G.src g) :
    y ∈ η.supp ↔ K.act g y hy ∈ η'.supp := by
  rw [mem_supp_iff_pos, mem_supp_iff_pos, h.2.2 y hy]

private lemma card_supp_eq_of_isGAct {g : Mor} {η η' : GeomRealization K} (h : IsGAct K g η η') :
    η'.supp.card = η.supp.card := by
  have hfib : ∀ y ∈ η.supp, K.p y = G.src g := fun y hy => (η.supp_fiber y hy).trans h.1
  symm
  refine Finset.card_bij (fun y hy => K.act g y (hfib y hy)) ?_ ?_ ?_
  · intro y hy
    exact (isGAct_supp_iff h y (hfib y hy)).mp hy
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := K.act_inv g y₁ (hfib y₁ hy₁)
    have h2 := K.act_inv g y₂ (hfib y₂ hy₂)
    rw [← h1, ← h2]
    congr 1
  · intro z hz
    have hzp : K.p z = G.rng g := (η'.supp_fiber z hz).trans h.2.1
    let w := K.act (G.inv g) z (hzp.trans (G.src_inv g).symm)
    have hw : K.p w = G.src g :=
      (K.p_act (G.inv g) z (hzp.trans (G.src_inv g).symm)).trans (G.rng_inv g)
    have hact_w : K.act g w hw = z := by
      have hinv := K.act_inv (G.inv g) z (hzp.trans (G.src_inv g).symm)
      have heq : ∀ (g₁ g₂ : Mor) (hg : g₁ = g₂) (x : Y) (h1 : K.p x = G.src g₁) (h2 : K.p x = G.src g₂),
          K.act g₁ x h1 = K.act g₂ x h2 := by
        rintro g₁ _ rfl x h1 h2; rfl
      rw [heq (G.inv (G.inv g)) g (G.inv_inv g) w _ hw] at hinv
      exact hinv
    refine ⟨w, (isGAct_supp_iff h w hw).mpr (hact_w.symm ▸ hz), hact_w⟩

private lemma nhds_geom (η : GeomRealization K) :
    nhds η = Filter.comap GeomRealization.base (nhds η.base) ⊓
      ⨅ V : LocalPatch K.p, Filter.comap (patchWeight V) (nhds (patchWeight V η)) := by
  let t1 : TopologicalSpace (GeomRealization K) := TopologicalSpace.induced GeomRealization.base inferInstance
  let t2 : TopologicalSpace (GeomRealization K) := ⨅ V : LocalPatch K.p, TopologicalSpace.induced (patchWeight V) inferInstance
  change @nhds _ (t1 ⊓ t2) η = _
  rw [@nhds_inf _ t1 t2 η, @nhds_induced _ _ _ GeomRealization.base η,
    @nhds_iInf _ _ (fun V : LocalPatch K.p => TopologicalSpace.induced (patchWeight V) inferInstance) η]
  congr 1
  apply iInf_congr
  intro V
  exact @nhds_induced _ _ _ (patchWeight V) η

private lemma continuous_base : Continuous (GeomRealization.base (K := K)) := by
  rw [continuous_iff_continuousAt]
  intro η
  rw [ContinuousAt, nhds_geom]
  exact Filter.tendsto_comap.mono_left inf_le_left

private lemma continuous_patchWeight (U : LocalPatch K.p) :
    Continuous (patchWeight (K := K) U) := by
  rw [continuous_iff_continuousAt]
  intro η
  rw [ContinuousAt, nhds_geom]
  exact Filter.tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ U))

private lemma continuousAt_subtype_mk' {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {P : Z → Prop} {f : X → Z} {x₀ : X} (hf : ContinuousAt f x₀) (hP : ∀ x, P (f x)) :
    ContinuousAt (fun x => (⟨f x, hP x⟩ : {z // P z})) x₀ := by
  rw [ContinuousAt, nhds_subtype_eq_comap, Filter.tendsto_comap_iff]
  exact hf

private lemma patchWeight_eq_of_mem {U : LocalPatch K.p} {η : GeomRealization K} {y : Y}
    (hy_supp : y ∈ η.supp) (hy_U : y ∈ U.carrier) :
    patchWeight U η = η.val y := by
  classical
  unfold patchWeight
  rw [Finset.sum_eq_single y]
  · simp [hy_U]
  · intro z hz hzy
    split_ifs with hzU
    · exfalso
      have hp_eq : K.p z = K.p y := (η.supp_fiber z hz).trans (η.supp_fiber y hy_supp).symm
      exact hzy (U.injOn hzU hy_U hp_eq)
    · rfl
  · intro hnot
    exact absurd hy_supp hnot

private lemma patchWeight_eq_zero_of_disjoint {U : LocalPatch K.p} {η : GeomRealization K}
    (hdisj : ∀ y ∈ η.supp, y ∉ U.carrier) :
    patchWeight U η = 0 := by
  classical
  unfold patchWeight
  apply Finset.sum_eq_zero
  intro y hy
  simp [hdisj y hy]

private lemma exists_mem_supp_of_patchWeight_pos {U : LocalPatch K.p} {η : GeomRealization K}
    (hpos : 0 < patchWeight U η) :
    ∃ y ∈ η.supp, y ∈ U.carrier := by
  by_contra hall
  push Not at hall
  have h0 := patchWeight_eq_zero_of_disjoint hall
  linarith

/-! ## Section 2: Typed patches, clopen intersections, and closedness of skeleta -/

/-- Intersecting a local patch around `y` with the clopen fiber `typeMap⁻¹({typeMap y})`
yields a local patch on which `typeMap` is constant. -/
private noncomputable def typedPatch (K : TypedGSimplicialComplex G Y T n) (y : Y) :
    LocalPatch K.p := by
  let U := (K.local_patch y).choose
  let S : Set Y := K.typeMap ⁻¹' {K.typeMap y}
  have hS_open : IsOpen S := (isOpen_discrete {K.typeMap y}).preimage K.continuous_typeMap
  have hS_closed : IsClosed S := (isClosed_discrete {K.typeMap y}).preimage K.continuous_typeMap
  have hcomp_inter : IsCompact (U.carrier ∩ S) := U.isCompact_carrier.inter_right hS_closed
  have hopen_inter : IsOpen (U.carrier ∩ S) := U.isOpen_carrier.inter hS_open
  have hopen_img : IsOpen (K.p '' (U.carrier ∩ S)) := by
    have hcomp_diff : IsCompact (U.carrier \ S) := U.isCompact_carrier.diff hS_open
    have hclosed_img_diff : IsClosed (K.p '' (U.carrier \ S)) :=
      (hcomp_diff.image K.continuous_p).isClosed
    have himg_eq : K.p '' (U.carrier ∩ S) = (K.p '' U.carrier) \ (K.p '' (U.carrier \ S)) := by
      ext x
      constructor
      · rintro ⟨z, ⟨hzU, hzS⟩, rfl⟩
        refine ⟨⟨z, hzU, rfl⟩, ?_⟩
        rintro ⟨w, ⟨hwU, hwNotS⟩, hpw⟩
        have hwz : w = z := U.injOn hwU hzU hpw
        exact hwNotS (hwz ▸ hzS)
      · rintro ⟨⟨z, hzU, rfl⟩, hnot⟩
        refine ⟨z, ⟨hzU, ?_⟩, rfl⟩
        by_contra hzNotS
        exact hnot ⟨z, ⟨hzU, hzNotS⟩, rfl⟩
    rw [himg_eq]
    exact U.isOpen_image.sdiff hclosed_img_diff
  exact
    { carrier := U.carrier ∩ S
      isCompact_carrier := hcomp_inter
      isOpen_carrier := hopen_inter
      isOpen_image := hopen_img
      injOn := U.injOn.mono Set.inter_subset_left }

private lemma mem_typedPatch (K : TypedGSimplicialComplex G Y T n) (y : Y) :
    y ∈ (typedPatch K y).carrier :=
  ⟨(K.local_patch y).choose_spec, rfl⟩

private lemma typeMap_eq_of_mem_typedPatch {y z : Y} (hz : z ∈ (typedPatch K y).carrier) :
    K.typeMap z = K.typeMap y :=
  hz.2

private lemma isClopen_image_inter (U V : LocalPatch K.p) :
    IsClopen (K.p '' (U.carrier ∩ V.carrier)) := by
  have hcomp_inter : IsCompact (U.carrier ∩ V.carrier) :=
    U.isCompact_carrier.inter_right V.isCompact_carrier.isClosed
  have hclosed : IsClosed (K.p '' (U.carrier ∩ V.carrier)) :=
    (hcomp_inter.image K.continuous_p).isClosed
  have hopen : IsOpen (K.p '' (U.carrier ∩ V.carrier)) := by
    have hcomp_diff : IsCompact (U.carrier \ V.carrier) :=
      U.isCompact_carrier.diff V.isOpen_carrier
    have hclosed_diff : IsClosed (K.p '' (U.carrier \ V.carrier)) :=
      (hcomp_diff.image K.continuous_p).isClosed
    have himg_eq : K.p '' (U.carrier ∩ V.carrier) =
        (K.p '' U.carrier) \ (K.p '' (U.carrier \ V.carrier)) := by
      ext x
      constructor
      · rintro ⟨z, ⟨hzU, hzV⟩, rfl⟩
        refine ⟨⟨z, hzU, rfl⟩, ?_⟩
        rintro ⟨w, ⟨hwU, hwNotV⟩, hpw⟩
        have hwz : w = z := U.injOn hwU hzU hpw
        exact hwNotV (hwz ▸ hzV)
      · rintro ⟨⟨z, hzU, rfl⟩, hnot⟩
        refine ⟨z, ⟨hzU, ?_⟩, rfl⟩
        by_contra hzNotV
        exact hnot ⟨z, ⟨hzU, hzNotV⟩, rfl⟩
    rw [himg_eq]
    exact U.isOpen_image.sdiff hclosed_diff
  exact ⟨hclosed, hopen⟩

private lemma continuous_indicator_clopen {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) [DecidablePred (· ∈ S)] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => if x ∈ S then f x else 0) := by
  rw [continuous_def]
  intro U hU
  have hpre : (fun x => if x ∈ S then f x else 0) ⁻¹' U =
      (S ∩ f ⁻¹' U) ∪ (Sᶜ ∩ (fun _ : X => (0 : ℝ)) ⁻¹' U) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hpre]
  exact (hS.isOpen.inter (hU.preimage hf)).union
    (hS.isClosed.isOpen_compl.inter (hU.preimage continuous_const))

private lemma isClosed_skeleton (K : TypedGSimplicialComplex G Y T n) (j : ℕ) :
    IsClosed (skeleton K j) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro η hη
  have hgt : j + 1 < η.supp.card := Nat.lt_of_not_ge hη
  let W : Set (GeomRealization K) :=
    ⋂ y ∈ η.supp, { η' : GeomRealization K | 0 < patchWeight (typedPatch K y) η' }
  refine ⟨W, ?_, ?_, ?_⟩
  · intro η' hη'
    change ¬ η'.supp.card ≤ j + 1
    have hmemW : ∀ y ∈ η.supp, 0 < patchWeight (typedPatch K y) η' := by
      intro y hy
      have := Set.mem_iInter.mp hη' y
      exact Set.mem_iInter.mp this hy
    have hex : ∀ y ∈ η.supp, ∃ z ∈ η'.supp, z ∈ (typedPatch K y).carrier :=
      fun y hy => exists_mem_supp_of_patchWeight_pos (hmemW y hy)
    -- Map each `y ∈ η.supp` to a chosen `z ∈ η'.supp ∩ typedPatch K y`: this is injective by `typeMap_inj`.
    have hle : η.supp.card ≤ η'.supp.card := by
      let f : ∀ y, y ∈ η.supp → Y := fun y hy => (hex y hy).choose
      refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ η.supp then f y hy else y) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe] at hy ⊢
        rw [dif_pos hy]
        exact (hex y hy).choose_spec.1
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_coe] at hy₁ hy₂
        dsimp only at heq
        rw [dif_pos hy₁, dif_pos hy₂] at heq
        have ht1 : K.typeMap (f y₁ hy₁) = K.typeMap y₁ :=
          typeMap_eq_of_mem_typedPatch (hex y₁ hy₁).choose_spec.2
        have ht2 : K.typeMap (f y₂ hy₂) = K.typeMap y₂ :=
          typeMap_eq_of_mem_typedPatch (hex y₂ hy₂).choose_spec.2
        have htype_eq : K.typeMap y₁ = K.typeMap y₂ := by
          rw [← ht1, ← ht2, heq]
        exact K.typeMap_inj η.supp η.supp_mem hy₁ hy₂ htype_eq
    omega
  · apply isOpen_biInter_finset
    intro y _
    exact isOpen_Ioi.preimage (continuous_patchWeight (typedPatch K y))
  · simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    intro y hy
    rw [patchWeight_eq_of_mem hy (mem_typedPatch K y)]
    exact η.pos_of_mem y hy

private lemma card_supp_eq_of_mem_stratum {j : ℕ} {η : GeomRealization K} (hη : η ∈ stratum K j) :
    η.supp.card = j + 1 := by
  cases j with
  | zero =>
    have hle : η.supp.card ≤ 1 := hη
    have hpos : 0 < η.supp.card := (K.simplex_nonempty η.supp η.supp_mem).card_pos
    omega
  | succ m =>
    have hle : η.supp.card ≤ m + 2 := hη.1
    have hgt : ¬ η.supp.card ≤ m + 1 := hη.2
    omega

/-! ## Section 3: Type-induced ordering and the `G`-equivariant homeomorphism `Φ_j` -/

section WithOrder

variable [LinearOrder T]

private noncomputable def typeRank (K : TypedGSimplicialComplex G Y T n)
    (σ : Finset Y) (y : Y) : ℕ := by
  classical
  exact (σ.filter (fun z => K.typeMap z < K.typeMap y)).card

private lemma typeRank_lt {σ : Finset Y} {y : Y} (hy : y ∈ σ) :
    typeRank K σ y < σ.card := by
  classical
  unfold typeRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : y ∈ σ.filter (fun z => K.typeMap z < K.typeMap y) := by rw [heq]; exact hy
  exact lt_irrefl (K.typeMap y) (Finset.mem_filter.mp hmem).2

private lemma typeRank_strictMono {σ : Finset Y} {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ σ) (hlt : K.typeMap y₁ < K.typeMap y₂) :
    typeRank K σ y₁ < typeRank K σ y₂ := by
  classical
  unfold typeRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hlt⟩
  · intro heq
    have hmem : y₁ ∈ σ.filter (fun z => K.typeMap z < K.typeMap y₂) :=
      Finset.mem_filter.mpr ⟨hy₁, hlt⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl (K.typeMap y₁) hmem.2

private lemma typeRank_injOn {σ : Finset Y} (hσ : σ ∈ K.simplices) :
    Set.InjOn (typeRank K σ) (σ : Set Y) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rcases lt_trichotomy (K.typeMap y₁) (K.typeMap y₂) with hlt | hteq | hgt
  · exact absurd heq (ne_of_lt (typeRank_strictMono hy₁ hlt))
  · exact K.typeMap_inj σ hσ hy₁ hy₂ hteq
  · exact absurd heq.symm (ne_of_lt (typeRank_strictMono hy₂ hgt))

private lemma typeRank_surj {σ : Finset Y} (hσ : σ ∈ K.simplices) {k : ℕ} (hk : k < σ.card) :
    ∃ y ∈ σ, typeRank K σ y = k := by
  classical
  let img := σ.image (typeRank K σ)
  have hsub : img ⊆ Finset.range σ.card := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
    exact Finset.mem_range.mpr (typeRank_lt hy)
  have hcard : img.card = (Finset.range σ.card).card := by
    rw [Finset.card_image_of_injOn (typeRank_injOn hσ), Finset.card_range]
  have heq : img = Finset.range σ.card := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hk_mem : k ∈ img := heq ▸ Finset.mem_range.mpr hk
  exact Finset.mem_image.mp hk_mem

private lemma typeRank_isGAct {g : Mor} {η η' : GeomRealization K} (h : IsGAct K g η η')
    {y : Y} (hy : K.p y = G.src g) :
    typeRank K η'.supp (K.act g y hy) = typeRank K η.supp y := by
  classical
  unfold typeRank
  have hfib : ∀ z ∈ η.supp, K.p z = G.src g := fun z hz => (η.supp_fiber z hz).trans h.1
  symm
  refine Finset.card_bij (fun z hz => K.act g z (hfib z (Finset.mem_filter.mp hz).1)) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨(isGAct_supp_iff h z (hfib z hz.1)).mp hz.1, ?_⟩
    rw [K.typeMap_inv, K.typeMap_inv]
    exact hz.2
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := K.act_inv g z₁ (hfib z₁ (Finset.mem_filter.mp hz₁).1)
    have h2 := K.act_inv g z₂ (hfib z₂ (Finset.mem_filter.mp hz₂).1)
    rw [← h1, ← h2]
    congr 1
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hwp : K.p w = G.rng g := (η'.supp_fiber w hw.1).trans h.2.1
    let z := K.act (G.inv g) w (hwp.trans (G.src_inv g).symm)
    have hz : K.p z = G.src g :=
      (K.p_act (G.inv g) w (hwp.trans (G.src_inv g).symm)).trans (G.rng_inv g)
    have hact_z : K.act g z hz = w := by
      have hinv := K.act_inv (G.inv g) w (hwp.trans (G.src_inv g).symm)
      have heq : ∀ (g₁ g₂ : Mor) (hg : g₁ = g₂) (x : Y) (h1 : K.p x = G.src g₁) (h2 : K.p x = G.src g₂),
          K.act g₁ x h1 = K.act g₂ x h2 := by
        rintro g₁ _ rfl x h1 h2; rfl
      rw [heq (G.inv (G.inv g)) g (G.inv_inv g) z _ hz] at hinv
      exact hinv
    refine ⟨z, Finset.mem_filter.mpr ⟨(isGAct_supp_iff h z hz).mpr (hact_z.symm ▸ hw.1), ?_⟩, hact_z⟩
    have ht1 : K.typeMap z = K.typeMap w :=
      (K.typeMap_inv g z hz).symm.trans (congrArg K.typeMap hact_z)
    rw [ht1, ← K.typeMap_inv g y hy]
    exact hw.2

private noncomputable def toSimplex {j : ℕ} (η : stratum K j) : OpenSimplex j := by
  classical
  have hcard : η.1.supp.card = j + 1 := card_supp_eq_of_mem_stratum η.2
  refine ⟨fun i => ∑ y ∈ η.1.supp, if typeRank K η.1.supp y = i.1 then η.1.val y else 0, ?_, ?_⟩
  · intro i
    have hi : i.1 < η.1.supp.card := hcard.symm ▸ i.2
    obtain ⟨y, hy, hry⟩ := typeRank_surj η.1.supp_mem hi
    dsimp only
    rw [Finset.sum_eq_single y]
    · rw [if_pos hry]
      exact η.1.pos_of_mem y hy
    · intro z hz hzy
      split_ifs with hrz
      · exact absurd (typeRank_injOn η.1.supp_mem hz hy (hrz.trans hry.symm)) hzy
      · rfl
    · intro hnot; exact absurd hy hnot
  · rw [Finset.sum_comm]
    calc
      ∑ y ∈ η.1.supp, ∑ i : Fin (j + 1), (if typeRank K η.1.supp y = i.1 then η.1.val y else 0)
          = ∑ y ∈ η.1.supp, η.1.val y := by
            apply Finset.sum_congr rfl
            intro y hy
            let idx : Fin (j + 1) := ⟨typeRank K η.1.supp y, hcard ▸ typeRank_lt hy⟩
            rw [Finset.sum_eq_single idx]
            · simp [idx]
            · intro i _ hi
              rw [if_neg]
              intro h
              exact hi (Fin.ext h.symm)
            · intro h; exact absurd (Finset.mem_univ idx) h
      _ = 1 := η.1.sum_eq_one

private noncomputable def toBarycenter {j : ℕ} (η : stratum K j) : Barycenters K j := by
  classical
  have hcard : η.1.supp.card = j + 1 := card_supp_eq_of_mem_stratum η.2
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos j))
  let b : GeomRealization K :=
    { val := fun y => if y ∈ η.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0
      supp := η.1.supp
      base := η.1.base
      supp_mem := η.1.supp_mem
      supp_fiber := η.1.supp_fiber
      pos_of_mem := fun y hy => by rw [if_pos hy]; exact hpos
      zero_of_not_mem := fun y hnot => by simp [hnot]
      sum_eq_one := by
        calc
          ∑ y ∈ η.1.supp, (if y ∈ η.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0)
              = ∑ _y ∈ η.1.supp, ((j + 1 : ℕ) : ℝ)⁻¹ :=
                Finset.sum_congr rfl (fun y hy => by simp [hy])
          _ = (η.1.supp.card : ℝ) * ((j + 1 : ℕ) : ℝ)⁻¹ := by simp
          _ = 1 := by
                rw [hcard]
                exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) }
  exact ⟨b, hcard, fun y hy => by simp [b, hy]⟩

private noncomputable def fromProd {j : ℕ} (p : OpenSimplex j × Barycenters K j) : stratum K j := by
  classical
  rcases p with ⟨t, b⟩
  have hcard : b.1.supp.card = j + 1 := b.2.1
  let val' : Y → ℝ := fun y =>
    if hy : y ∈ b.1.supp then t.1 ⟨typeRank K b.1.supp y, hcard ▸ typeRank_lt hy⟩ else 0
  have hsum : ∑ y ∈ b.1.supp, val' y = 1 := by
    rw [← t.2.2]
    refine Finset.sum_bij (fun y hy => ⟨typeRank K b.1.supp y, hcard ▸ typeRank_lt hy⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ heq
      exact typeRank_injOn b.1.supp_mem hy₁ hy₂ (congrArg Fin.val heq)
    · intro i _
      have hi : i.1 < b.1.supp.card := hcard.symm ▸ i.2
      obtain ⟨y, hy, hry⟩ := typeRank_surj b.1.supp_mem hi
      exact ⟨y, hy, Fin.ext hry⟩
    · intro y hy
      dsimp only [val']
      rw [dif_pos hy]
  let η : GeomRealization K :=
    { val := val'
      supp := b.1.supp
      base := b.1.base
      supp_mem := b.1.supp_mem
      supp_fiber := b.1.supp_fiber
      pos_of_mem := fun y hy => by
        dsimp only [val']
        rw [dif_pos hy]
        exact t.2.1 _
      zero_of_not_mem := fun y hnot => by
        dsimp only [val']
        rw [dif_neg hnot]
      sum_eq_one := hsum }
  refine ⟨η, ?_⟩
  cases j with
  | zero => exact le_of_eq hcard
  | succ m => exact ⟨le_of_eq hcard, by change ¬ b.1.supp.card ≤ m + 1; omega⟩

private lemma fromProd_toProd {j : ℕ} (η : stratum K j) :
    fromProd (K := K) (toSimplex η, toBarycenter η) = η := by
  classical
  apply Subtype.ext
  apply geomRealization_ext
  funext y
  change (if hy : y ∈ η.1.supp then (toSimplex η).1 ⟨typeRank K η.1.supp y, _⟩ else 0) = η.1.val y
  split_ifs with hy
  · change (∑ z ∈ η.1.supp, if typeRank K η.1.supp z = typeRank K η.1.supp y then η.1.val z else 0) =
      η.1.val y
    rw [Finset.sum_eq_single y]
    · simp
    · intro z hz hzy
      split_ifs with hrz
      · exact absurd (typeRank_injOn η.1.supp_mem hz hy hrz) hzy
      · rfl
    · intro hnot; exact absurd hy hnot
  · exact (η.1.zero_of_not_mem y hy).symm

private lemma toProd_fromProd {j : ℕ} (p : OpenSimplex j × Barycenters K j) :
    (toSimplex (fromProd (K := K) p), toBarycenter (fromProd (K := K) p)) = p := by
  classical
  rcases p with ⟨t, b⟩
  have hcard : b.1.supp.card = j + 1 := b.2.1
  apply Prod.ext
  · apply Subtype.ext
    funext i
    have hi : i.1 < b.1.supp.card := hcard.symm ▸ i.2
    obtain ⟨y, hy, hry⟩ := typeRank_surj b.1.supp_mem hi
    change (∑ z ∈ b.1.supp, if typeRank K b.1.supp z = i.1 then
      (if hz : z ∈ b.1.supp then t.1 ⟨typeRank K b.1.supp z, hcard ▸ typeRank_lt hz⟩ else 0) else 0) =
      t.1 i
    rw [Finset.sum_eq_single y]
    · rw [if_pos hry, dif_pos hy]
      exact congrArg t.1 (Fin.ext (show (⟨typeRank K b.1.supp y, hcard ▸ typeRank_lt hy⟩ : Fin (j + 1)).1 = i.1 from hry))
    · intro z hz hzy
      split_ifs with hrz
      · exact absurd (typeRank_injOn b.1.supp_mem hz hy (hrz.trans hry.symm)) hzy
      · rfl
    · intro hnot; exact absurd hy hnot
  · apply Subtype.ext
    apply geomRealization_ext
    funext y
    change (if y ∈ b.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0) = b.1.val y
    split_ifs with hy
    · exact (b.2.2 y hy).symm
    · exact (b.1.zero_of_not_mem y hy).symm

private lemma equivariant_toProd {j : ℕ} (g : Mor) (η η' : stratum K j)
    (h : IsGAct K g η.1 η'.1) :
    toSimplex η' = toSimplex η ∧ IsGAct K g (toBarycenter η).1 (toBarycenter η').1 := by
  classical
  have hfib : ∀ y ∈ η.1.supp, K.p y = G.src g := fun y hy => (η.1.supp_fiber y hy).trans h.1
  constructor
  · apply Subtype.ext
    funext i
    change (∑ z ∈ η'.1.supp, if typeRank K η'.1.supp z = i.1 then η'.1.val z else 0) =
      ∑ y ∈ η.1.supp, if typeRank K η.1.supp y = i.1 then η.1.val y else 0
    symm
    refine Finset.sum_bij (fun y hy => K.act g y (hfib y hy)) ?_ ?_ ?_ ?_
    · intro y hy; exact (isGAct_supp_iff h y (hfib y hy)).mp hy
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := K.act_inv g y₁ (hfib y₁ hy₁)
      have h2 := K.act_inv g y₂ (hfib y₂ hy₂)
      rw [← h1, ← h2]
      congr 1
    · intro z hz
      have hzp : K.p z = G.rng g := (η'.1.supp_fiber z hz).trans h.2.1
      let w := K.act (G.inv g) z (hzp.trans (G.src_inv g).symm)
      have hw : K.p w = G.src g :=
        (K.p_act (G.inv g) z (hzp.trans (G.src_inv g).symm)).trans (G.rng_inv g)
      have hact_w : K.act g w hw = z := by
        have hinv := K.act_inv (G.inv g) z (hzp.trans (G.src_inv g).symm)
        have heq : ∀ (g₁ g₂ : Mor) (hg : g₁ = g₂) (x : Y) (h1 : K.p x = G.src g₁) (h2 : K.p x = G.src g₂),
            K.act g₁ x h1 = K.act g₂ x h2 := by
          rintro g₁ _ rfl x h1 h2; rfl
        rw [heq (G.inv (G.inv g)) g (G.inv_inv g) w _ hw] at hinv
        exact hinv
      exact ⟨w, (isGAct_supp_iff h w hw).mpr (hact_w.symm ▸ hz), hact_w⟩
    · intro y hy
      rw [typeRank_isGAct h (hfib y hy), h.2.2 y (hfib y hy)]
  · refine ⟨h.1, h.2.1, fun y hy => ?_⟩
    change (if K.act g y hy ∈ η'.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0) =
      if y ∈ η.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0
    by_cases hm : y ∈ η.1.supp
    · rw [if_pos ((isGAct_supp_iff h y hy).mp hm), if_pos hm]
    · rw [if_neg (mt (isGAct_supp_iff h y hy).mpr hm), if_neg hm]

/-- Key local neighborhood lemma: near `η₀` in the `j`-stratum, every `η` in the open
neighborhood `W₀ = { η | ∀ y ∈ η₀.supp, patchWeight (typedPatch K y) η > 0 }` has a
canonical bijection `y ↦ z_y` from `η₀.supp` to `η.supp` preserving `typeMap` and `typeRank`. -/
private lemma local_stratum_bijection {j : ℕ} {η₀ η : GeomRealization K}
    (hcard₀ : η₀.supp.card = j + 1) (hcard : η.supp.card = j + 1)
    (hW : ∀ y ∈ η₀.supp, 0 < patchWeight (typedPatch K y) η) :
    ∃ f : ∀ y, y ∈ η₀.supp → Y,
      (∀ y hy, f y hy ∈ η.supp) ∧
      (∀ y hy, f y hy ∈ (typedPatch K y).carrier) ∧
      (∀ y hy, typeRank K η.supp (f y hy) = typeRank K η₀.supp y) ∧
      (∀ z ∈ η.supp, ∃ y, ∃ hy : y ∈ η₀.supp, f y hy = z) ∧
      (∀ y₁ hy₁ y₂ hy₂, f y₁ hy₁ = f y₂ hy₂ → y₁ = y₂) := by
  classical
  have hex : ∀ y ∈ η₀.supp, ∃ z ∈ η.supp, z ∈ (typedPatch K y).carrier :=
    fun y hy => exists_mem_supp_of_patchWeight_pos (hW y hy)
  let f : ∀ y, y ∈ η₀.supp → Y := fun y hy => (hex y hy).choose
  have hf_supp : ∀ y hy, f y hy ∈ η.supp := fun y hy => (hex y hy).choose_spec.1
  have hf_patch : ∀ y hy, f y hy ∈ (typedPatch K y).carrier := fun y hy => (hex y hy).choose_spec.2
  have hf_type : ∀ y hy, K.typeMap (f y hy) = K.typeMap y :=
    fun y hy => typeMap_eq_of_mem_typedPatch (hf_patch y hy)
  have hf_inj : ∀ y₁ hy₁ y₂ hy₂, f y₁ hy₁ = f y₂ hy₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hteq : K.typeMap y₁ = K.typeMap y₂ := by
      rw [← hf_type y₁ hy₁, ← hf_type y₂ hy₂, heq]
    exact K.typeMap_inj η₀.supp η₀.supp_mem hy₁ hy₂ hteq
  have hf_surj : ∀ z ∈ η.supp, ∃ y, ∃ hy : y ∈ η₀.supp, f y hy = z := by
    let img := η₀.supp.attach.image (fun y => f y.1 y.2)
    have hsub : img ⊆ η.supp := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨y, hy⟩, _, rfl⟩
      exact hf_supp y hy
    have hcard_img : img.card = η.supp.card := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hcard₀, hcard]
      · intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
        exact Subtype.ext (hf_inj y₁ hy₁ y₂ hy₂ heq)
    have heq : img = η.supp := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
    intro z hz
    rcases Finset.mem_image.mp (heq.symm ▸ hz) with ⟨⟨y, hy⟩, _, rfl⟩
    exact ⟨y, hy, rfl⟩
  have hf_rank : ∀ y hy, typeRank K η.supp (f y hy) = typeRank K η₀.supp y := by
    intro y hy
    unfold typeRank
    symm
    refine Finset.card_bij (fun w hw => f w (Finset.mem_filter.mp hw).1) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hf_supp w hw.1, ?_⟩
      rw [hf_type w hw.1, hf_type y hy]
      exact hw.2
    · intro w₁ hw₁ w₂ hw₂ heq
      exact hf_inj w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1 heq
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨w, hw, rfl⟩ := hf_surj z hz.1
      refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, rfl⟩
      rw [← hf_type w hw, ← hf_type y hy]
      exact hz.2
  exact ⟨f, hf_supp, hf_patch, hf_rank, hf_surj, hf_inj⟩

omit [LinearOrder T] in
private lemma mem_patch_iff_base_mem_image_inter {U V : LocalPatch K.p} {η : GeomRealization K}
    {z : Y} (hz_supp : z ∈ η.supp) (hz_U : z ∈ U.carrier) :
    z ∈ V.carrier ↔ η.base ∈ K.p '' (U.carrier ∩ V.carrier) := by
  constructor
  · intro hz_V
    exact ⟨z, ⟨hz_U, hz_V⟩, η.supp_fiber z hz_supp⟩
  · rintro ⟨w, ⟨hw_U, hw_V⟩, hpw⟩
    have hzw : z = w := U.injOn hz_U hw_U ((η.supp_fiber z hz_supp).trans hpw.symm)
    exact hzw ▸ hw_V

private lemma continuous_toProd {j : ℕ} :
    Continuous (fun η : stratum K j => (toSimplex (K := K) η, toBarycenter (K := K) η)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro η₀
  have hcard₀ : η₀.1.supp.card = j + 1 := card_supp_eq_of_mem_stratum η₀.2
  let W : Set (stratum K j) :=
    ⋂ y ∈ η₀.1.supp, { η : stratum K j | 0 < patchWeight (typedPatch K y) η.1 }
  have hW_open : IsOpen W := by
    apply isOpen_biInter_finset
    intro y _
    exact isOpen_Ioi.preimage ((continuous_patchWeight (typedPatch K y)).comp continuous_subtype_val)
  have hη₀_W : η₀ ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    intro y hy
    rw [patchWeight_eq_of_mem hy (mem_typedPatch K y)]
    exact η₀.1.pos_of_mem y hy
  have hW_nhds : W ∈ nhds η₀ := hW_open.mem_nhds hη₀_W
  apply ContinuousAt.prodMk
  · -- Continuity of `toSimplex` at `η₀`:
    refine continuousAt_subtype_mk' ?_ _
    rw [continuousAt_pi]
    intro i
    have hi : i.1 < η₀.1.supp.card := hcard₀.symm ▸ i.2
    obtain ⟨y₀, hy₀, hry₀⟩ := typeRank_surj η₀.1.supp_mem hi
    have hcont : ContinuousAt (fun η : stratum K j => patchWeight (typedPatch K y₀) η.1) η₀ :=
      ((continuous_patchWeight (typedPatch K y₀)).comp continuous_subtype_val).continuousAt
    refine hcont.congr ?_
    filter_upwards [hW_nhds] with η hη
    have hWη : ∀ y ∈ η₀.1.supp, 0 < patchWeight (typedPatch K y) η.1 := fun y hy =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hη y) hy
    obtain ⟨f, hf_supp, hf_patch, hf_rank, _, _⟩ :=
      local_stratum_bijection hcard₀ (card_supp_eq_of_mem_stratum η.2) hWη
    rw [patchWeight_eq_of_mem (hf_supp y₀ hy₀) (hf_patch y₀ hy₀)]
    change η.1.val (f y₀ hy₀) =
      ∑ z ∈ η.1.supp, if typeRank K η.1.supp z = i.1 then η.1.val z else 0
    symm
    rw [Finset.sum_eq_single (f y₀ hy₀)]
    · rw [if_pos ((hf_rank y₀ hy₀).trans hry₀)]
    · intro z hz hzf
      split_ifs with hrz
      · exact absurd (typeRank_injOn η.1.supp_mem hz (hf_supp y₀ hy₀)
          (hrz.trans ((hf_rank y₀ hy₀).trans hry₀).symm)) hzf
      · rfl
    · intro hnot; exact absurd (hf_supp y₀ hy₀) hnot
  · -- Continuity of `toBarycenter` at `η₀`:
    refine continuousAt_subtype_mk' ?_ _
    -- Prove `ContinuousAt` into `GeomRealization K` via `nhds_inf` / `nhds_iInf` / `nhds_induced`.
    rw [ContinuousAt]
    change Filter.Tendsto (fun η : stratum K j => (toBarycenter (K := K) η).1) (nhds η₀)
      (nhds (toBarycenter (K := K) η₀).1)
    have hbase_t : Filter.Tendsto (fun η : stratum K j => ((toBarycenter (K := K) η).1).base)
        (nhds η₀) (nhds ((toBarycenter (K := K) η₀).1).base) :=
      (continuous_base.comp continuous_subtype_val).continuousAt
    have hpatch_t : ∀ V : LocalPatch K.p,
        Filter.Tendsto (fun η : stratum K j => patchWeight V (toBarycenter (K := K) η).1)
          (nhds η₀) (nhds (patchWeight V (toBarycenter (K := K) η₀).1)) := by
      intro V
      let gV : stratum K j → ℝ := fun η =>
        ∑ y ∈ η₀.1.supp,
          if η.1.base ∈ K.p '' ((typedPatch K y).carrier ∩ V.carrier) then
            ((j + 1 : ℕ) : ℝ)⁻¹
          else 0
      have hgV_cont : Continuous gV := by
        apply continuous_finsetSum
        intro y _
        exact (continuous_indicator_clopen
          (isClopen_image_inter (typedPatch K y) V) continuous_const).comp
          (continuous_base.comp continuous_subtype_val)
      have heq_on_W : ∀ η ∈ W, gV η = patchWeight V (toBarycenter (K := K) η).1 := by
        intro η hη
        have hWη : ∀ y ∈ η₀.1.supp, 0 < patchWeight (typedPatch K y) η.1 := fun y hy =>
          Set.mem_iInter.mp (Set.mem_iInter.mp hη y) hy
        obtain ⟨f, hf_supp, hf_patch, _, hf_surj, hf_inj⟩ :=
          local_stratum_bijection hcard₀ (card_supp_eq_of_mem_stratum η.2) hWη
        dsimp only [gV]
        unfold patchWeight
        refine Finset.sum_bij (fun y hy => f y hy) ?_ ?_ ?_ ?_
        · intro y hy; exact hf_supp y hy
        · intro y₁ hy₁ y₂ hy₂ heq; exact hf_inj y₁ hy₁ y₂ hy₂ heq
        · intro z hz; exact hf_surj z hz
        · intro y hy
          have hiff := mem_patch_iff_base_mem_image_inter (V := V) (hf_supp y hy) (hf_patch y hy)
          change (if η.1.base ∈ K.p '' ((typedPatch K y).carrier ∩ V.carrier) then
              ((j + 1 : ℕ) : ℝ)⁻¹ else 0) =
            if f y hy ∈ V.carrier then
              (if f y hy ∈ η.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0) else 0
          rw [if_pos (hf_supp y hy)]
          by_cases hm : f y hy ∈ V.carrier
          · rw [if_pos (hiff.mp hm), if_pos hm]
          · rw [if_neg (mt hiff.mpr hm), if_neg hm]
      have htend : ContinuousAt (fun η : stratum K j => patchWeight V (toBarycenter (K := K) η).1) η₀ :=
        hgV_cont.continuousAt.congr (Filter.eventually_of_mem hW_nhds heq_on_W)
      exact htend
    rw [nhds_geom, Filter.tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_iInf]
    exact ⟨hbase_t, fun V => Filter.tendsto_comap_iff.mpr (hpatch_t V)⟩

private lemma continuous_fromProd {j : ℕ} :
    Continuous (fromProd (K := K) (j := j)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p₀
  rcases p₀ with ⟨t₀, b₀⟩
  have hcard₀ : b₀.1.supp.card = j + 1 := b₀.2.1
  let W : Set (OpenSimplex j × Barycenters K j) :=
    ⋂ y ∈ b₀.1.supp, { p : OpenSimplex j × Barycenters K j | 0 < patchWeight (typedPatch K y) p.2.1 }
  have hW_open : IsOpen W := by
    apply isOpen_biInter_finset
    intro y _
    exact isOpen_Ioi.preimage
      ((continuous_patchWeight (typedPatch K y)).comp (continuous_subtype_val.comp continuous_snd))
  have hp₀_W : (t₀, b₀) ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    intro y hy
    rw [patchWeight_eq_of_mem hy (mem_typedPatch K y)]
    exact b₀.1.pos_of_mem y hy
  have hW_nhds : W ∈ nhds (t₀, b₀) := hW_open.mem_nhds hp₀_W
  refine continuousAt_subtype_mk' ?_ _
  rw [ContinuousAt]
  have hbase_t : Filter.Tendsto (fun p : OpenSimplex j × Barycenters K j => (fromProd (K := K) p).1.base)
      (nhds (t₀, b₀)) (nhds (fromProd (K := K) (t₀, b₀)).1.base) :=
    (continuous_base.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hpatch_t : ∀ V : LocalPatch K.p,
      Filter.Tendsto (fun p : OpenSimplex j × Barycenters K j => patchWeight V (fromProd (K := K) p).1)
        (nhds (t₀, b₀)) (nhds (patchWeight V (fromProd (K := K) (t₀, b₀)).1)) := by
    intro V
    let gV : OpenSimplex j × Barycenters K j → ℝ := fun p =>
      ∑ y ∈ b₀.1.supp.attach,
        (if p.2.1.base ∈ K.p '' ((typedPatch K y.1).carrier ∩ V.carrier) then (1 : ℝ) else 0) *
          p.1.1 ⟨typeRank K b₀.1.supp y.1, hcard₀ ▸ typeRank_lt y.2⟩
    have hgV_cont : Continuous gV := by
      apply continuous_finsetSum
      intro y _
      apply Continuous.mul
      · exact (continuous_indicator_clopen
          (isClopen_image_inter (typedPatch K y.1) V) continuous_const).comp
          (continuous_base.comp (continuous_subtype_val.comp continuous_snd))
      · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    have heq_on_W : ∀ p ∈ W, gV p = patchWeight V (fromProd (K := K) p).1 := by
      intro p hp
      rcases p with ⟨t, b⟩
      have hWb : ∀ y ∈ b₀.1.supp, 0 < patchWeight (typedPatch K y) b.1 := fun y hy =>
        Set.mem_iInter.mp (Set.mem_iInter.mp hp y) hy
      obtain ⟨f, hf_supp, hf_patch, hf_rank, hf_surj, hf_inj⟩ :=
        local_stratum_bijection hcard₀ b.2.1 hWb
      dsimp only [gV]
      unfold patchWeight
      refine Finset.sum_bij (fun y _ => f y.1 y.2) ?_ ?_ ?_ ?_
      · intro y _; exact hf_supp y.1 y.2
      · intro y₁ _ y₂ _ heq; exact Subtype.ext (hf_inj y₁.1 y₁.2 y₂.1 y₂.2 heq)
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := hf_surj z hz
        exact ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      · intro y _
        have hiff := mem_patch_iff_base_mem_image_inter (V := V) (hf_supp y.1 y.2) (hf_patch y.1 y.2)
        have hval_eq : (fromProd (K := K) (t, b)).1.val (f y.1 y.2) =
            t.1 ⟨typeRank K b₀.1.supp y.1, hcard₀ ▸ typeRank_lt y.2⟩ := by
          change (if hmem : f y.1 y.2 ∈ b.1.supp then
              t.1 ⟨typeRank K b.1.supp (f y.1 y.2), b.2.1 ▸ typeRank_lt hmem⟩ else 0) = _
          rw [dif_pos (hf_supp y.1 y.2)]
          exact congrArg t.1 (Fin.ext (hf_rank y.1 y.2))
        rw [hval_eq]
        by_cases hm : f y.1 y.2 ∈ V.carrier
        · rw [if_pos (hiff.mp hm), one_mul, if_pos hm]
        · rw [if_neg (mt hiff.mpr hm), zero_mul, if_neg hm]
    exact hgV_cont.continuousAt.congr (Filter.eventually_of_mem hW_nhds heq_on_W)
  change Filter.Tendsto (fun p : OpenSimplex j × Barycenters K j => (fromProd (K := K) p).1)
    (nhds (t₀, b₀)) (nhds (fromProd (K := K) (t₀, b₀)).1)
  rw [nhds_geom, Filter.tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_iInf]
  exact ⟨hbase_t, fun V => Filter.tendsto_comap_iff.mpr (hpatch_t V)⟩

private noncomputable def stratumHomeomorph (K : TypedGSimplicialComplex G Y T n) (j : ℕ) :
    (stratum K j) ≃ₜ (OpenSimplex j × Barycenters K j) where
  toFun := fun η => (toSimplex η, toBarycenter η)
  invFun := fromProd
  left_inv := fromProd_toProd
  right_inv := toProd_fromProd
  continuous_toFun := continuous_toProd
  continuous_invFun := continuous_fromProd

end WithOrder

end General

end OMA.P_mo_375449

/-! ## Section 4: Main theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_375449.main := by
  intro Obj Mor Y T _ _ _ G _ _ _ _ n K
  open OMA.S_mo_375449 OMA.P_mo_375449 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g η hbase
    exact existsUnique_isGAct g η hbase
  · intro j η hη
    exact Nat.le_succ_of_le hη
  · ext η
    simp only [skeleton, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact K.simplex_card_le η.supp η.supp_mem
  · intro j
    exact isClosed_skeleton K j
  · intro j g η η' hact hη
    change η'.supp.card ≤ j + 1
    rw [card_supp_eq_of_isGAct hact]
    exact hη
  · intro j η hη
    exact card_supp_eq_of_mem_stratum hη
  · intro j _
    let _ : DecidableRel (WellOrderingRel (α := T)) := Classical.decRel _
    let _ : LinearOrder T := linearOrderOfSTO WellOrderingRel
    refine ⟨stratumHomeomorph K j, ?_⟩
    intro g η η' hact
    exact equivariant_toProd g η η' hact
