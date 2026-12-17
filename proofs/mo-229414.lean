import OMAStatements.S_mo_229414

namespace OMA.P_mo_229414

open OMA.S_mo_229414

private lemma subrep_isCompl_iff {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (W U : Subrepresentation ρ) :
    IsCompl W U ↔ IsCompl W.toSubmodule U.toSubmodule := by
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hvW hvU
      have hmem : v ∈ (W ⊓ U : Subrepresentation ρ) := ⟨hvW, hvU⟩
      rw [hd.eq_bot] at hmem
      exact hmem
    · rw [codisjoint_iff]
      have htop : (W ⊔ U : Subrepresentation ρ) = ⊤ := hc.eq_top
      ext v
      simp only [Submodule.mem_top, iff_true]
      have hv : v ∈ (W ⊔ U : Subrepresentation ρ) := by rw [htop]; trivial
      exact hv
  · rintro ⟨hd, hc⟩
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      apply Subrepresentation.toSubmodule_injective
      exact hd.eq_bot
    · rw [codisjoint_iff]
      apply Subrepresentation.toSubmodule_injective
      exact hc.eq_top

private lemma semisimple_iff_proj {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    Representation.IsSemisimpleRepresentation ρ ↔
      ∀ W : Subrepresentation ρ,
        ∃ π : V →ₗ[k] V,
          (∀ v : V, π v ∈ W) ∧
          (∀ w : V, w ∈ W → π w = w) ∧
          (∀ (g : G) (v : V), π (ρ g v) = ρ g (π v)) := by
  constructor
  · intro hss W
    rcases hss.exists_isCompl W with ⟨U, hWU⟩
    have hWU' : IsCompl W.toSubmodule U.toSubmodule := (subrep_isCompl_iff W U).1 hWU
    let π : V →ₗ[k] V := W.toSubmodule.subtype.comp (W.toSubmodule.projectionOnto U.toSubmodule hWU')
    refine ⟨π, ?_, ?_, ?_⟩
    · intro v
      exact (W.toSubmodule.projectionOnto U.toSubmodule hWU' v).2
    · intro w hw
      change (W.toSubmodule.projectionOnto U.toSubmodule hWU' (⟨w, hw⟩ : W.toSubmodule) : V) = w
      rw [Submodule.projectionOnto_apply_left]
    · intro g v
      have hv : v ∈ W.toSubmodule ⊔ U.toSubmodule := by rw [hWU'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.1 hv with ⟨w, hw, u, hu, rfl⟩
      have hgw : ρ g w ∈ W.toSubmodule := W.apply_mem_toSubmodule g hw
      have hgu : ρ g u ∈ U.toSubmodule := U.apply_mem_toSubmodule g hu
      have hπw : π w = w := by
        change (W.toSubmodule.projectionOnto U.toSubmodule hWU' (⟨w, hw⟩ : W.toSubmodule) : V) = w
        rw [Submodule.projectionOnto_apply_left]
      have hπu : π u = 0 := by
        change (W.toSubmodule.projectionOnto U.toSubmodule hWU' (⟨u, hu⟩ : U.toSubmodule) : V) = 0
        rw [Submodule.projectionOnto_apply_right]
        rfl
      have hπgw : π (ρ g w) = ρ g w := by
        change (W.toSubmodule.projectionOnto U.toSubmodule hWU' (⟨ρ g w, hgw⟩ : W.toSubmodule) : V) = ρ g w
        rw [Submodule.projectionOnto_apply_left]
      have hπgu : π (ρ g u) = 0 := by
        change (W.toSubmodule.projectionOnto U.toSubmodule hWU' (⟨ρ g u, hgu⟩ : U.toSubmodule) : V) = 0
        rw [Submodule.projectionOnto_apply_right]
        rfl
      rw [map_add, map_add, map_add, hπgw, hπgu, hπw, hπu, add_zero, add_zero]
  · intro hproj
    refine ⟨fun W => ?_⟩
    rcases hproj W with ⟨π, hmem, hfix, heq⟩
    let U : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker π
        apply_mem_toSubmodule := fun g v hv => by
          rw [LinearMap.mem_ker] at hv ⊢
          rw [heq, hv, map_zero] }
    refine ⟨U, (subrep_isCompl_iff W U).2 ⟨?_, ?_⟩⟩
    · rw [Submodule.disjoint_def]
      intro v hvW hvU
      rw [LinearMap.mem_ker] at hvU
      rw [← hfix v hvW, hvU]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨π v, hmem v, v - π v, ?_, add_sub_cancel _ _⟩
      change π (v - π v) = 0
      rw [map_sub, hfix (π v) (hmem v), sub_self]

private lemma semisimple_subrep {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hss : Representation.IsSemisimpleRepresentation ρ) (W : Subrepresentation ρ) :
    Representation.IsSemisimpleRepresentation W.toRepresentation := by
  rw [semisimple_iff_proj]
  intro U
  let U' : Subrepresentation ρ :=
    { toSubmodule := U.toSubmodule.map W.toSubmodule.subtype
      apply_mem_toSubmodule := fun g v hv => by
        rcases Submodule.mem_map.1 hv with ⟨w, hw, rfl⟩
        exact Submodule.mem_map.2 ⟨W.toRepresentation g w, U.apply_mem_toSubmodule g hw, rfl⟩ }
  rcases (semisimple_iff_proj ρ).1 hss U' with ⟨π, hmem, hfix, heq⟩
  have hmemW : ∀ w : W.toSubmodule, π w.1 ∈ W.toSubmodule := fun w => by
    rcases Submodule.mem_map.1 (hmem w.1) with ⟨u, _, hu⟩
    rw [← hu]
    exact u.2
  let πW : W.toSubmodule →ₗ[k] W.toSubmodule :=
    { toFun := fun w => ⟨π w.1, hmemW w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add π w₁.1 w₂.1)
      map_smul' := fun c w => Subtype.ext (map_smul π c w.1) }
  refine ⟨πW, ?_, ?_, ?_⟩
  · intro w
    rcases Submodule.mem_map.1 (hmem w.1) with ⟨u, hu, hequ⟩
    have hsub : πW w = u := Subtype.ext hequ.symm
    rw [hsub]
    exact hu
  · intro u hu
    apply Subtype.ext
    exact hfix u.1 (Submodule.mem_map.2 ⟨u, hu, rfl⟩)
  · intro g w
    apply Subtype.ext
    exact heq g w.1

private lemma weight_sum_mem {k T V : Type*} [Field k] [Group T]
    [AddCommGroup V] [Module k V] {ρ : Representation k T V}
    (W : Subrepresentation ρ) (s : Finset (T →* kˣ)) (f : (T →* kˣ) → V)
    (hf : ∀ χ ∈ s, f χ ∈ weightSpace ρ χ)
    (hsum : (∑ χ ∈ s, f χ) ∈ W.toSubmodule) :
    ∀ χ ∈ s, f χ ∈ W.toSubmodule := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => intro χ hχ; exact absurd hχ (Finset.notMem_empty χ)
  | insert χ₀ s' hnot ih =>
    rw [Finset.sum_insert hnot] at hsum
    have hs' : ∀ χ ∈ s', f χ ∈ W.toSubmodule := by
      have hscaled : ∀ (t : T), ∀ χ ∈ s', ((χ t : k) - (χ₀ t : k)) • f χ ∈ W.toSubmodule := by
        intro t
        have hdiff : ρ t (f χ₀ + ∑ χ ∈ s', f χ) - (χ₀ t : k) • (f χ₀ + ∑ χ ∈ s', f χ) ∈
            W.toSubmodule :=
          W.toSubmodule.sub_mem (W.apply_mem_toSubmodule t hsum)
            (W.toSubmodule.smul_mem _ hsum)
        have hcalc : ρ t (f χ₀ + ∑ χ ∈ s', f χ) - (χ₀ t : k) • (f χ₀ + ∑ χ ∈ s', f χ) =
            ∑ χ ∈ s', ((χ t : k) - (χ₀ t : k)) • f χ := by
          rw [map_add, map_sum, hf χ₀ (Finset.mem_insert_self χ₀ s') t, smul_add,
            add_sub_add_left_eq_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun χ hχ => ?_)
          rw [hf χ (Finset.mem_insert_of_mem hχ) t, sub_smul]
        rw [hcalc] at hdiff
        refine ih (fun χ => ((χ t : k) - (χ₀ t : k)) • f χ) ?_ hdiff
        intro χ hχ
        exact (weightSpace ρ χ).smul_mem _ (hf χ (Finset.mem_insert_of_mem hχ))
      intro χ hχ
      have hne : χ ≠ χ₀ := fun h => hnot (h ▸ hχ)
      have hex : ∃ t : T, (χ t : k) ≠ (χ₀ t : k) := by
        by_contra hall
        push Not at hall
        apply hne
        ext t
        exact hall t
      rcases hex with ⟨t, ht⟩
      have hnz : (χ t : k) - (χ₀ t : k) ≠ 0 := sub_ne_zero.2 ht
      have hmem := W.toSubmodule.smul_mem ((χ t : k) - (χ₀ t : k))⁻¹ (hscaled t χ hχ)
      rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hmem
    intro χ hχ
    rcases Finset.mem_insert.1 hχ with rfl | hχ'
    · have hsum' : (∑ χ' ∈ s', f χ') ∈ W.toSubmodule := W.toSubmodule.sum_mem hs'
      have hsub := W.toSubmodule.sub_mem hsum hsum'
      rwa [add_sub_cancel_right] at hsub
    · exact hs' χ hχ'

private lemma mem_iSup_iff_exists_finset_sum {k ι V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (p : ι → Submodule k V) (v : V) :
    v ∈ ⨆ i : ι, p i ↔
      ∃ (s : Finset ι) (f : ι → V), (∀ i ∈ s, f i ∈ p i) ∧ v = ∑ i ∈ s, f i := by
  classical
  constructor
  · intro hv
    refine Submodule.iSup_induction p (motive := fun x =>
        ∃ (s : Finset ι) (f : ι → V), (∀ i ∈ s, f i ∈ p i) ∧ x = ∑ i ∈ s, f i) hv ?_ ?_ ?_
    · intro i x hx
      refine ⟨{i}, fun j => if j = i then x else 0, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_singleton.1 hj]
        simpa using hx
      · simp
    · exact ⟨∅, fun _ => 0, by simp, by simp⟩
    · rintro x y ⟨sx, fx, hfx, rfl⟩ ⟨sy, fy, hfy, rfl⟩
      refine ⟨sx ∪ sy, fun i => (if i ∈ sx then fx i else 0) + (if i ∈ sy then fy i else 0), ?_, ?_⟩
      · intro i _
        apply Submodule.add_mem
        · split_ifs with hi
          · exact hfx i hi
          · exact Submodule.zero_mem _
        · split_ifs with hi
          · exact hfy i hi
          · exact Submodule.zero_mem _
      · rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 Finset.subset_union_left]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 Finset.subset_union_right]
  · rintro ⟨s, f, hf, rfl⟩
    exact Submodule.sum_mem _ (fun i hi => Submodule.mem_iSup_of_mem i (hf i hi))

private lemma weightSpace_iSupIndep {k T V : Type*} [Field k] [Group T]
    [AddCommGroup V] [Module k V] (ρ : Representation k T V) :
    iSupIndep (weightSpace ρ) := by
  classical
  rw [iSupIndep_def]
  intro χ₀
  rw [Submodule.disjoint_def]
  intro v hv₀ hvrest
  have hvrest' : v ∈ ⨆ χ : {χ : T →* kˣ // χ ≠ χ₀}, weightSpace ρ χ.1 := by
    simpa [iSup_subtype'] using hvrest
  rcases (mem_iSup_iff_exists_finset_sum (fun χ : {χ : T →* kˣ // χ ≠ χ₀} => weightSpace ρ χ.1) v).1
      hvrest' with ⟨s, f, hf, rfl⟩
  let s' : Finset (T →* kˣ) := s.image Subtype.val
  have hnot : χ₀ ∉ s' := by
    intro h
    rcases Finset.mem_image.1 h with ⟨⟨χ, hne⟩, _, hχ⟩
    exact hne hχ
  let g : (T →* kˣ) → V := fun χ =>
    if h : χ = χ₀ then -(∑ x ∈ s, f x)
    else if hmem : ⟨χ, h⟩ ∈ s then f ⟨χ, h⟩ else 0
  have hsum0 : ∑ χ ∈ insert χ₀ s', g χ = 0 := by
    rw [Finset.sum_insert hnot]
    have h1 : g χ₀ = -(∑ x ∈ s, f x) := by simp [g]
    have h2 : ∑ χ ∈ s', g χ = ∑ x ∈ s, f x := by
      rw [Finset.sum_image (by intro a _ b _ hab; exact Subtype.ext hab)]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp [g, x.2, hx]
    rw [h1, h2, neg_add_cancel]
  have hgf : ∀ χ ∈ insert χ₀ s', g χ ∈ weightSpace ρ χ := by
    intro χ hχ
    rcases Finset.mem_insert.1 hχ with rfl | hχ'
    · simp only [g, ↓reduceDIte]
      exact (weightSpace ρ χ).neg_mem hv₀
    · have hne : χ ≠ χ₀ := fun h => hnot (h ▸ hχ')
      simp only [g, hne, ↓reduceDIte]
      split_ifs with hmem
      · exact hf ⟨χ, hne⟩ hmem
      · exact (weightSpace ρ χ).zero_mem
  have hmem0 : g χ₀ ∈ (⊥ : Subrepresentation ρ).toSubmodule :=
    weight_sum_mem (⊥ : Subrepresentation ρ) (insert χ₀ s') g hgf
      (by rw [hsum0]; exact Submodule.zero_mem _) χ₀ (Finset.mem_insert_self χ₀ s')
  have hg0 : g χ₀ = 0 := hmem0
  simp only [g, ↓reduceDIte, neg_eq_zero] at hg0
  exact hg0

private lemma subrep_eq_iSup_inf_weightSpace {k T V : Type*} [Field k] [Group T]
    [AddCommGroup V] [Module k V] {ρ : Representation k T V}
    (hwd : IsWeightDecomposable ρ) (W : Subrepresentation ρ) :
    W.toSubmodule = ⨆ χ : T →* kˣ, W.toSubmodule ⊓ weightSpace ρ χ := by
  apply le_antisymm
  · intro v hv
    have htop : v ∈ ⨆ χ : T →* kˣ, weightSpace ρ χ := by rw [hwd]; trivial
    rcases (mem_iSup_iff_exists_finset_sum (weightSpace ρ) v).1 htop with ⟨s, f, hf, rfl⟩
    have hmemW := weight_sum_mem W s f hf hv
    exact (mem_iSup_iff_exists_finset_sum (fun χ => W.toSubmodule ⊓ weightSpace ρ χ) _).2
      ⟨s, f, fun χ hχ => ⟨hmemW χ hχ, hf χ hχ⟩, rfl⟩
  · exact iSup_le (fun χ => inf_le_left)

private lemma semisimple_of_weightDecomposable {k T V : Type*} [Field k] [Group T]
    [AddCommGroup V] [Module k V] {ρ : Representation k T V}
    (hwd : IsWeightDecomposable ρ) :
    Representation.IsSemisimpleRepresentation ρ := by
  refine ⟨fun W => ?_⟩
  have hex : ∀ χ : T →* kˣ, ∃ C : Submodule k (weightSpace ρ χ),
      IsCompl ((W.toSubmodule ⊓ weightSpace ρ χ).comap (weightSpace ρ χ).subtype) C :=
    fun χ => Submodule.exists_isCompl _
  choose C hC using hex
  let U_piece : (T →* kˣ) → Submodule k V := fun χ => (C χ).map (weightSpace ρ χ).subtype
  have hU_le : ∀ χ, U_piece χ ≤ weightSpace ρ χ := fun χ => by
    intro v hv
    rcases Submodule.mem_map.1 hv with ⟨x, _, rfl⟩
    exact x.2
  have hU_disj : ∀ χ, Disjoint W.toSubmodule (U_piece χ) := fun χ => by
    rw [Submodule.disjoint_def]
    intro v hvW hvU
    rcases Submodule.mem_map.1 hvU with ⟨x, hxC, rfl⟩
    have hxW : x ∈ (W.toSubmodule ⊓ weightSpace ρ χ).comap (weightSpace ρ χ).subtype := ⟨hvW, x.2⟩
    have hx0 : x = 0 := (Submodule.disjoint_def.1 (hC χ).1) x hxW hxC
    exact congrArg Subtype.val hx0
  have hU_sup : ∀ χ, (W.toSubmodule ⊓ weightSpace ρ χ) ⊔ U_piece χ = weightSpace ρ χ := fun χ => by
    apply le_antisymm
    · exact sup_le inf_le_right (hU_le χ)
    · intro v hv
      have hmem : (⟨v, hv⟩ : weightSpace ρ χ) ∈
          (W.toSubmodule ⊓ weightSpace ρ χ).comap (weightSpace ρ χ).subtype ⊔ C χ := by
        rw [(hC χ).2.eq_top]; trivial
      rcases Submodule.mem_sup.1 hmem with ⟨a, ha, b, hb, hab⟩
      have hab' : a.1 + b.1 = v := congrArg Subtype.val hab
      rw [← hab']
      exact Submodule.add_mem_sup ha (Submodule.mem_map.2 ⟨b, hb, rfl⟩)
  let U_sub : Submodule k V := ⨆ χ : T →* kˣ, U_piece χ
  let U : Subrepresentation ρ :=
    { toSubmodule := U_sub
      apply_mem_toSubmodule := fun t v hv => by
        rcases (mem_iSup_iff_exists_finset_sum U_piece v).1 hv with ⟨s, f, hf, rfl⟩
        rw [map_sum]
        refine Submodule.sum_mem _ (fun χ hχ => ?_)
        have hfw : f χ ∈ weightSpace ρ χ := hU_le χ (hf χ hχ)
        rw [hfw t]
        exact Submodule.mem_iSup_of_mem χ ((U_piece χ).smul_mem _ (hf χ hχ)) }
  refine ⟨U, (subrep_isCompl_iff W U).2 ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    intro v hvW hvU
    rcases (mem_iSup_iff_exists_finset_sum U_piece v).1 hvU with ⟨s, f, hf, rfl⟩
    have hfw : ∀ χ ∈ s, f χ ∈ weightSpace ρ χ := fun χ hχ => hU_le χ (hf χ hχ)
    have hfW := weight_sum_mem W s f hfw hvW
    refine Finset.sum_eq_zero (fun χ hχ => ?_)
    exact Submodule.disjoint_def.1 (hU_disj χ) (f χ) (hfW χ hχ) (hf χ hχ)
  · rw [codisjoint_iff, eq_top_iff, ← hwd]
    refine iSup_le (fun χ => ?_)
    rw [← hU_sup χ]
    exact sup_le (inf_le_left.trans le_sup_left)
      ((le_iSup U_piece χ).trans le_sup_right)

private lemma semisimple_of_normal_finiteIndex {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (hN : Representation.IsSemisimpleRepresentation (ρ.comp N.subtype)) :
    Representation.IsSemisimpleRepresentation ρ := by
  rw [semisimple_iff_proj]
  intro W
  let WN : Subrepresentation (ρ.comp N.subtype) :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun n v hv => W.apply_mem_toSubmodule n.1 hv }
  rcases (semisimple_iff_proj (ρ.comp N.subtype)).1 hN WN with ⟨π₀, hmem₀, hfix₀, heq₀⟩
  let conjOp : G → (V →ₗ[k] V) := fun g => (ρ g).comp (π₀.comp (ρ g⁻¹))
  have hconj_wd : ∀ g₁ g₂ : G, (g₁ : G ⧸ N) = (g₂ : G ⧸ N) → conjOp g₁ = conjOp g₂ := by
    intro g₁ g₂ hq
    rw [QuotientGroup.eq] at hq
    have hmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by simp
    let n : N := ⟨g₁⁻¹ * g₂, hq⟩
    have hg₂ : g₂ = g₁ * n.1 := hmul
    ext v
    change ρ g₁ (π₀ (ρ g₁⁻¹ v)) = ρ g₂ (π₀ (ρ g₂⁻¹ v))
    rw [hg₂, mul_inv_rev, map_mul ρ g₁ n.1, map_mul ρ n.1⁻¹ g₁⁻¹]
    simp only [Module.End.mul_apply]
    have hinv : π₀ (ρ n.1⁻¹ (ρ g₁⁻¹ v)) = ρ n.1⁻¹ (π₀ (ρ g₁⁻¹ v)) := heq₀ n⁻¹ (ρ g₁⁻¹ v)
    rw [hinv]
    have hcancel : ρ n.1 (ρ n.1⁻¹ (π₀ (ρ g₁⁻¹ v))) = π₀ (ρ g₁⁻¹ v) := by
      change (ρ n.1 * ρ n.1⁻¹) (π₀ (ρ g₁⁻¹ v)) = π₀ (ρ g₁⁻¹ v)
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hcancel]
  let conjQ : G ⧸ N → (V →ₗ[k] V) :=
    fun q => Quotient.liftOn' q conjOp (fun g₁ g₂ hr => hconj_wd g₁ g₂ (Quotient.sound' hr))
  have hconjQ_mk : ∀ g : G, conjQ (g : G ⧸ N) = conjOp g := fun _ => rfl
  let c : k := (Fintype.card (G ⧸ N) : k)
  have hc_ne : c ≠ 0 := by
    have hpos : 0 < Fintype.card (G ⧸ N) := Fintype.card_pos_iff.2 ⟨(1 : G ⧸ N)⟩
    exact Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hpos)
  let π : V →ₗ[k] V := c⁻¹ • ∑ q : G ⧸ N, conjQ q
  refine ⟨π, ?_, ?_, ?_⟩
  · intro v
    change c⁻¹ • (∑ q : G ⧸ N, conjQ q) v ∈ W.toSubmodule
    rw [LinearMap.sum_apply]
    refine W.toSubmodule.smul_mem _ (W.toSubmodule.sum_mem (fun q _ => ?_))
    induction q using QuotientGroup.induction_on with | H g =>
    rw [hconjQ_mk]
    exact W.apply_mem_toSubmodule g (hmem₀ (ρ g⁻¹ v))
  · intro w hw
    change c⁻¹ • (∑ q : G ⧸ N, conjQ q) w = w
    rw [LinearMap.sum_apply]
    have hterm : ∀ q : G ⧸ N, conjQ q w = w := by
      intro q
      induction q using QuotientGroup.induction_on with | H g =>
      rw [hconjQ_mk]
      change ρ g (π₀ (ρ g⁻¹ w)) = w
      have hgw : ρ g⁻¹ w ∈ WN := W.apply_mem_toSubmodule g⁻¹ hw
      rw [hfix₀ (ρ g⁻¹ w) hgw]
      change (ρ g * ρ g⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  · intro h v
    change c⁻¹ • (∑ q : G ⧸ N, conjQ q) (ρ h v) = ρ h (c⁻¹ • (∑ q : G ⧸ N, conjQ q) v)
    rw [LinearMap.sum_apply, map_smul, LinearMap.sum_apply, map_sum]
    congr 1
    have hshift : ∀ q : G ⧸ N, conjQ q (ρ h v) = ρ h (conjQ ((h⁻¹ : G) * q) v) := by
      intro q
      induction q using QuotientGroup.induction_on with | H g =>
      change conjQ (g : G ⧸ N) (ρ h v) = ρ h (conjQ ((h⁻¹ * g : G) : G ⧸ N) v)
      rw [hconjQ_mk, hconjQ_mk]
      change ρ g (π₀ (ρ g⁻¹ (ρ h v))) = ρ h (ρ (h⁻¹ * g) (π₀ (ρ (h⁻¹ * g)⁻¹ v)))
      have hlhs : ρ g⁻¹ (ρ h v) = ρ (g⁻¹ * h) v := by
        rw [map_mul]; rfl
      have hrhs1 : ρ h (ρ (h⁻¹ * g) (π₀ (ρ (h⁻¹ * g)⁻¹ v))) =
          ρ g (π₀ (ρ (h⁻¹ * g)⁻¹ v)) := by
        change (ρ h * ρ (h⁻¹ * g)) (π₀ (ρ (h⁻¹ * g)⁻¹ v)) = _
        rw [← map_mul, mul_inv_cancel_left]
      have hrhs2 : (h⁻¹ * g)⁻¹ = g⁻¹ * h := by simp
      rw [hlhs, hrhs1, hrhs2]
    rw [Finset.sum_congr rfl (fun q _ => hshift q)]
    exact Fintype.sum_equiv (Equiv.mulLeft ((h⁻¹ : G) : G ⧸ N)) _ _ (fun _ => rfl)

private lemma semisimple_of_commuting_product {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (T S : Subgroup G) (hgen : T ⊔ S = ⊤)
    (hcomm : ∀ t ∈ T, ∀ s ∈ S, t * s = s * t)
    (hT : IsWeightDecomposable (ρ.comp T.subtype))
    (hS : Representation.IsSemisimpleRepresentation (ρ.comp S.subtype)) :
    Representation.IsSemisimpleRepresentation ρ := by
  refine ⟨fun W => ?_⟩
  let WT : Subrepresentation (ρ.comp T.subtype) :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun t v hv => W.apply_mem_toSubmodule t.1 hv }
  let Vχ : (T →* kˣ) → Subrepresentation (ρ.comp S.subtype) := fun χ =>
    { toSubmodule := weightSpace (ρ.comp T.subtype) χ
      apply_mem_toSubmodule := fun s v hv t => by
        change ρ t.1 (ρ s.1 v) = (χ t : k) • ρ s.1 v
        have hts : ρ t.1 (ρ s.1 v) = ρ s.1 (ρ t.1 v) := by
          change (ρ t.1 * ρ s.1) v = (ρ s.1 * ρ t.1) v
          rw [← map_mul, ← map_mul, hcomm t.1 t.2 s.1 s.2]
        have hvt : ρ t.1 v = (χ t : k) • v := hv t
        rw [hts, hvt, map_smul] }
  let Wχ : (χ : T →* kˣ) → Subrepresentation (Vχ χ).toRepresentation := fun χ =>
    { toSubmodule := (W.toSubmodule ⊓ weightSpace (ρ.comp T.subtype) χ).comap
        (weightSpace (ρ.comp T.subtype) χ).subtype
      apply_mem_toSubmodule := fun s v hv =>
        ⟨W.apply_mem_toSubmodule s.1 hv.1, (Vχ χ).apply_mem_toSubmodule s hv.2⟩ }
  have hex : ∀ χ : T →* kˣ, ∃ C : Subrepresentation (Vχ χ).toRepresentation,
      IsCompl (Wχ χ) C := fun χ =>
    (semisimple_subrep hS (Vχ χ)).exists_isCompl (Wχ χ)
  choose C hC using hex
  let U_piece : (T →* kˣ) → Submodule k V :=
    fun χ => (C χ).toSubmodule.map (weightSpace (ρ.comp T.subtype) χ).subtype
  have hU_le : ∀ χ, U_piece χ ≤ weightSpace (ρ.comp T.subtype) χ := fun χ => by
    intro v hv
    rcases Submodule.mem_map.1 hv with ⟨x, _, rfl⟩
    exact x.2
  have hU_disj : ∀ χ, Disjoint W.toSubmodule (U_piece χ) := fun χ => by
    rw [Submodule.disjoint_def]
    intro v hvW hvU
    rcases Submodule.mem_map.1 hvU with ⟨x, hxC, rfl⟩
    have hxW : x ∈ (Wχ χ).toSubmodule := ⟨hvW, x.2⟩
    have hC' : IsCompl (Wχ χ).toSubmodule (C χ).toSubmodule :=
      (subrep_isCompl_iff (Wχ χ) (C χ)).1 (hC χ)
    have hx0 : x = 0 := (Submodule.disjoint_def.1 hC'.1) x hxW hxC
    exact congrArg Subtype.val hx0
  have hU_sup : ∀ χ, (W.toSubmodule ⊓ weightSpace (ρ.comp T.subtype) χ) ⊔ U_piece χ =
      weightSpace (ρ.comp T.subtype) χ := fun χ => by
    apply le_antisymm
    · exact sup_le inf_le_right (hU_le χ)
    · intro v hv
      have hC' : IsCompl (Wχ χ).toSubmodule (C χ).toSubmodule :=
        (subrep_isCompl_iff (Wχ χ) (C χ)).1 (hC χ)
      have hmem : (⟨v, hv⟩ : weightSpace (ρ.comp T.subtype) χ) ∈
          (Wχ χ).toSubmodule ⊔ (C χ).toSubmodule := by
        rw [hC'.2.eq_top]; trivial
      rcases Submodule.mem_sup.1 hmem with ⟨a, ha, b, hb, hab⟩
      have hab' : a.1 + b.1 = v := congrArg Subtype.val hab
      rw [← hab']
      exact Submodule.add_mem_sup ha (Submodule.mem_map.2 ⟨b, hb, rfl⟩)
  let U_sub : Submodule k V := ⨆ χ : T →* kˣ, U_piece χ
  have hU_T : ∀ t ∈ T, ∀ v ∈ U_sub, ρ t v ∈ U_sub := by
    intro t ht v hv
    rcases (mem_iSup_iff_exists_finset_sum U_piece v).1 hv with ⟨s, f, hf, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ (fun χ hχ => ?_)
    have hfw : f χ ∈ weightSpace (ρ.comp T.subtype) χ := hU_le χ (hf χ hχ)
    have hact : ρ t (f χ) = (χ ⟨t, ht⟩ : k) • f χ := hfw ⟨t, ht⟩
    rw [hact]
    exact Submodule.mem_iSup_of_mem χ ((U_piece χ).smul_mem _ (hf χ hχ))
  have hU_S : ∀ s ∈ S, ∀ v ∈ U_sub, ρ s v ∈ U_sub := by
    intro s hs v hv
    rcases (mem_iSup_iff_exists_finset_sum U_piece v).1 hv with ⟨sfin, f, hf, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ (fun χ hχ => ?_)
    rcases Submodule.mem_map.1 (hf χ hχ) with ⟨x, hxC, hfx⟩
    rw [← hfx]
    exact Submodule.mem_iSup_of_mem χ
      (Submodule.mem_map.2 ⟨(Vχ χ).toRepresentation ⟨s, hs⟩ x,
        (C χ).apply_mem_toSubmodule ⟨s, hs⟩ hxC, rfl⟩)
  let stab : Subgroup G :=
    { carrier := {g : G | (∀ v ∈ U_sub, ρ g v ∈ U_sub) ∧ (∀ v ∈ U_sub, ρ g⁻¹ v ∈ U_sub)}
      one_mem' := ⟨fun v hv => by simp [hv], fun v hv => by simp [hv]⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨fun v hv => by rw [map_mul]; exact ha.1 _ (hb.1 _ hv),
         fun v hv => by rw [mul_inv_rev, map_mul]; exact hb.2 _ (ha.2 _ hv)⟩
      inv_mem' := fun {a} ha => ⟨ha.2, fun v hv => by simpa using ha.1 v hv⟩ }
  have hstab_top : stab = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine sup_le ?_ ?_
    · intro t ht
      exact ⟨hU_T t ht, hU_T t⁻¹ (T.inv_mem ht)⟩
    · intro s hs
      exact ⟨hU_S s hs, hU_S s⁻¹ (S.inv_mem hs)⟩
  let U : Subrepresentation ρ :=
    { toSubmodule := U_sub
      apply_mem_toSubmodule := fun g v hv => by
        have hg : g ∈ stab := by rw [hstab_top]; trivial
        exact hg.1 v hv }
  refine ⟨U, (subrep_isCompl_iff W U).2 ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    intro v hvW hvU
    rcases (mem_iSup_iff_exists_finset_sum U_piece v).1 hvU with ⟨s, f, hf, rfl⟩
    have hfw : ∀ χ ∈ s, f χ ∈ weightSpace (ρ.comp T.subtype) χ := fun χ hχ => hU_le χ (hf χ hχ)
    have hfW := weight_sum_mem WT s f hfw hvW
    refine Finset.sum_eq_zero (fun χ hχ => ?_)
    exact Submodule.disjoint_def.1 (hU_disj χ) (f χ) (hfW χ hχ) (hf χ hχ)
  · rw [codisjoint_iff, eq_top_iff, ← hT]
    refine iSup_le (fun χ => ?_)
    rw [← hU_sup χ]
    exact sup_le (inf_le_left.trans le_sup_left)
      ((le_iSup U_piece χ).trans le_sup_right)

private theorem not_semisimple_char_p (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type) [Field k] [CharP k p] :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (ρ : Representation k G (k × k)),
      ¬ Representation.IsSemisimpleRepresentation ρ := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let toK : ZMod p →+ k := ZMod.castHom (dvd_refl p) k
  let ρ : Representation k (Multiplicative (ZMod p)) (k × k) :=
    { toFun := fun g =>
        { toFun := fun v => (v.1 + toK (Multiplicative.toAdd g) * v.2, v.2)
          map_add' := fun u v => by
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.snd_add, mul_add]
              ac_rfl
            · rfl
          map_smul' := fun c v => by
            apply Prod.ext
            · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_add]
              congr 1
              ac_rfl
            · rfl }
      map_one' := by
        apply LinearMap.ext; intro v; apply Prod.ext <;> simp
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro v; apply Prod.ext
        · change v.1 + toK (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) * v.2 =
            (v.1 + toK (Multiplicative.toAdd g₂) * v.2) + toK (Multiplicative.toAdd g₁) * v.2
          rw [map_add, add_mul]
          ac_rfl
        · rfl }
  refine ⟨Multiplicative (ZMod p), inferInstance, Fintype.ofEquiv (ZMod p) Multiplicative.ofAdd, ρ, ?_⟩
  intro hss
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (LinearMap.snd k k k)
      apply_mem_toSubmodule := fun g v hv => hv }
  rcases hss.exists_isCompl W with ⟨U, hWU⟩
  have hWU' : IsCompl W.toSubmodule U.toSubmodule := (subrep_isCompl_iff W U).1 hWU
  have hmem : ((0 : k), (1 : k)) ∈ W.toSubmodule ⊔ U.toSubmodule := by
    rw [hWU'.sup_eq_top]; trivial
  rcases Submodule.mem_sup.1 hmem with ⟨w, hw, u, hu, hwu⟩
  have hw2 : w.2 = 0 := hw
  have hu2 : u.2 = 1 := by
    have h2 : w.2 + u.2 = (1 : k) := congrArg Prod.snd hwu
    rwa [hw2, zero_add] at h2
  have hact : ρ (Multiplicative.ofAdd (1 : ZMod p)) u ∈ U.toSubmodule :=
    U.apply_mem_toSubmodule _ hu
  have hdiff : ρ (Multiplicative.ofAdd (1 : ZMod p)) u - u ∈ U.toSubmodule :=
    U.toSubmodule.sub_mem hact hu
  have htoK1 : toK (1 : ZMod p) = 1 := map_one (ZMod.castHom (dvd_refl p) k)
  have heq10 : ρ (Multiplicative.ofAdd (1 : ZMod p)) u - u = ((1 : k), (0 : k)) := by
    apply Prod.ext
    · change (u.1 + toK (1 : ZMod p) * u.2) - u.1 = 1
      rw [htoK1, hu2, mul_one, add_sub_cancel_left]
    · change u.2 - u.2 = 0
      exact sub_self u.2
  rw [heq10] at hdiff
  have h10W : ((1 : k), (0 : k)) ∈ W.toSubmodule := rfl
  have h10_0 : ((1 : k), (0 : k)) = 0 :=
    (Submodule.disjoint_def.1 hWU'.1) _ h10W hdiff
  have h10 : (1 : k) = 0 := congrArg Prod.fst h10_0
  exact one_ne_zero h10

private theorem proof_main :
    (∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
        (ρ : Representation k G V),
      (Representation.IsSemisimpleRepresentation ρ ↔
        ∀ W : Subrepresentation ρ,
          ∃ π : V →ₗ[k] V,
            (∀ v : V, π v ∈ W) ∧
            (∀ w : V, w ∈ W → π w = w) ∧
            (∀ (g : G) (v : V), π (ρ g v) = ρ g (π v))) ∧
      (Representation.IsSemisimpleRepresentation ρ →
        ∀ W : Subrepresentation ρ,
          Representation.IsSemisimpleRepresentation W.toRepresentation)) ∧
    (∀ (k T V : Type) [Field k] [Group T] [AddCommGroup V] [Module k V]
        (ρ : Representation k T V),
      iSupIndep (weightSpace ρ) ∧
      (IsWeightDecomposable ρ →
        (∀ W : Subrepresentation ρ,
          W.toSubmodule = ⨆ χ : T →* kˣ, W.toSubmodule ⊓ weightSpace ρ χ) ∧
        Representation.IsSemisimpleRepresentation ρ)) ∧
    (∀ (k G V : Type) [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
        (ρ : Representation k G V),
      (∀ (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)],
        Representation.IsSemisimpleRepresentation (ρ.comp N.subtype) →
        Representation.IsSemisimpleRepresentation ρ) ∧
      (∀ (T S : Subgroup G),
        T ⊔ S = ⊤ →
        (∀ t ∈ T, ∀ s ∈ S, t * s = s * t) →
        IsWeightDecomposable (ρ.comp T.subtype) →
        Representation.IsSemisimpleRepresentation (ρ.comp S.subtype) →
        Representation.IsSemisimpleRepresentation ρ) ∧
      (∀ (G₀ : Subgroup G) [G₀.Normal] [Fintype (G ⧸ G₀)] (T S : Subgroup G₀),
        T ⊔ S = ⊤ →
        (∀ t ∈ T, ∀ s ∈ S, t * s = s * t) →
        IsWeightDecomposable ((ρ.comp G₀.subtype).comp T.subtype) →
        Representation.IsSemisimpleRepresentation ((ρ.comp G₀.subtype).comp S.subtype) →
        Representation.IsSemisimpleRepresentation ρ)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (k : Type) [Field k] [CharP k p],
      ∃ (G : Type) (_ : Group G) (_ : Fintype G)
        (ρ : Representation k G (k × k)),
        ¬ Representation.IsSemisimpleRepresentation ρ) := by
  refine ⟨fun k G V _ _ _ _ ρ => ⟨semisimple_iff_proj ρ, semisimple_subrep⟩,
    fun k T V _ _ _ _ ρ => ⟨weightSpace_iSupIndep ρ, fun hwd =>
      ⟨subrep_eq_iSup_inf_weightSpace hwd, semisimple_of_weightDecomposable hwd⟩⟩,
    fun k G V _ _ _ _ _ ρ =>
      ⟨fun N _ _ hN => semisimple_of_normal_finiteIndex ρ N hN,
       fun T S hgen hcomm hT hS => semisimple_of_commuting_product ρ T S hgen hcomm hT hS,
       fun G₀ _ _ T S hgen hcomm hT hS =>
         semisimple_of_normal_finiteIndex ρ G₀
           (semisimple_of_commuting_product (ρ.comp G₀.subtype) T S hgen hcomm hT hS)⟩,
    fun p _ k _ _ => not_semisimple_char_p p k⟩

end OMA.P_mo_229414

theorem OMA.solution : type_of% @OMA.S_mo_229414.main :=
  OMA.P_mo_229414.proof_main
