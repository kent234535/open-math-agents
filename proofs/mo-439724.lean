import OMAStatements.S_mo_439724

open Set Topology
open OMA.S_mo_439724

namespace OMA.S_mo_439724_Proof

section OrderPart

variable {X : Type*} [LinearOrder X]

/-- Convex component of `x` inside `U`. -/
private def convComp (x : X) (U : Set X) : Set X :=
  {z | Icc (min x z) (max x z) ⊆ U}

private lemma self_mem_convComp {x : X} {U : Set X} (hx : x ∈ U) : x ∈ convComp x U := by
  intro w hw
  simp only [min_self, max_self, mem_Icc] at hw
  have : w = x := le_antisymm hw.2 hw.1
  rwa [this]

private lemma convComp_subset {x : X} {U : Set X} : convComp x U ⊆ U := by
  intro z hz
  exact hz ⟨min_le_right x z, le_max_right x z⟩

private lemma convComp_mono {x : X} {U V : Set X} (hUV : U ⊆ V) :
    convComp x U ⊆ convComp x V :=
  fun _ hz => hz.trans hUV

private lemma mem_convComp_of_between_left {x l z : X} {U : Set X}
    (hl : l ∈ convComp x U) (hlz : l ≤ z) (hzx : z ≤ x) : z ∈ convComp x U := by
  intro w hw
  rw [min_eq_right hzx, max_eq_left hzx] at hw
  apply hl
  rw [min_eq_right (le_trans hlz hzx), max_eq_left (le_trans hlz hzx)]
  exact ⟨le_trans hlz hw.1, hw.2⟩

private lemma mem_convComp_of_between_right {x r z : X} {U : Set X}
    (hr : r ∈ convComp x U) (hxz : x ≤ z) (hzr : z ≤ r) : z ∈ convComp x U := by
  intro w hw
  rw [min_eq_left hxz, max_eq_right hxz] at hw
  apply hr
  rw [min_eq_left (le_trans hxz hzr), max_eq_right (le_trans hxz hzr)]
  exact ⟨hw.1, le_trans hw.2 hzr⟩

private def leftComp (x : X) (U : Set X) : Set X :=
  convComp x U ∩ Iio x

private def rightComp (x : X) (U : Set X) : Set X :=
  convComp x U ∩ Ioi x

end OrderPart

section WellOrderPart

variable {X : Type*}

private noncomputable def wellMin {S : Set X} (hS : S.Nonempty) : X :=
  (inferInstance : IsWellFounded X WellOrderingRel).wf.min S hS

private lemma wellMin_mem {S : Set X} (hS : S.Nonempty) : wellMin hS ∈ S :=
  (inferInstance : IsWellFounded X WellOrderingRel).wf.min_mem S hS

private lemma not_lt_wellMin {S : Set X} (hS : S.Nonempty) {a : X} (ha : a ∈ S) :
    ¬ WellOrderingRel a (wellMin hS) :=
  (inferInstance : IsWellFounded X WellOrderingRel).wf.not_lt_min S ha

private lemma wellMin_eq_of_le_le {S T : Set X} (hS : S.Nonempty) (hT : T.Nonempty)
    (h1 : wellMin hT ∈ S) (h2 : wellMin hS ∈ T) : wellMin hS = wellMin hT := by
  by_contra hne
  rcases trichotomous_of WellOrderingRel (wellMin hS) (wellMin hT) with hlt | heq | hgt
  · exact not_lt_wellMin hT h2 hlt
  · exact hne heq
  · exact not_lt_wellMin hS h1 hgt

end WellOrderPart

section OrderPart2

variable {X : Type*} [LinearOrder X]

private noncomputable def leftHalf (x : X) (U : Set X) : Set X :=
  open Classical in
  if h : (leftComp x U).Nonempty then Ioi (wellMin h) else Ici x

private noncomputable def rightHalf (x : X) (U : Set X) : Set X :=
  open Classical in
  if h : (rightComp x U).Nonempty then Iio (wellMin h) else Iic x

private noncomputable def mu (x : X) (U : Set X) : Set X :=
  leftHalf x U ∩ rightHalf x U

private lemma self_mem_mu {x : X} {U : Set X} : x ∈ mu x U := by
  refine ⟨?_, ?_⟩
  · unfold leftHalf
    split_ifs with h
    · exact (wellMin_mem h).2
    · exact le_rfl
  · unfold rightHalf
    split_ifs with h
    · exact (wellMin_mem h).2
    · exact le_rfl

private lemma mu_subset_convComp {x : X} {U : Set X} (hx : x ∈ U) :
    mu x U ⊆ convComp x U := by
  intro z ⟨hzL, hzR⟩
  rcases lt_trichotomy z x with hlt | rfl | hgt
  · unfold leftHalf at hzL
    split_ifs at hzL with h
    · exact mem_convComp_of_between_left (wellMin_mem h).1 (le_of_lt hzL) (le_of_lt hlt)
    · exact absurd hlt (not_lt_of_ge hzL)
  · exact self_mem_convComp hx
  · unfold rightHalf at hzR
    split_ifs at hzR with h
    · exact mem_convComp_of_between_right (wellMin_mem h).1 (le_of_lt hgt) (le_of_lt hzR)
    · exact absurd hgt (not_lt_of_ge hzR)

private lemma leftHalf_mono {x : X} {U V : Set X} (hUV : U ⊆ V) :
    leftHalf x U ⊆ leftHalf x V := by
  unfold leftHalf
  split_ifs with hU hV hV
  · intro z hz
    have hle : wellMin hV ≤ wellMin hU := by
      by_contra hgt
      push Not at hgt
      have hmemU : wellMin hV ∈ leftComp x U :=
        ⟨mem_convComp_of_between_left (wellMin_mem hU).1 (le_of_lt hgt)
          (le_of_lt (wellMin_mem hV).2), (wellMin_mem hV).2⟩
      have hmemV : wellMin hU ∈ leftComp x V :=
        ⟨convComp_mono hUV (wellMin_mem hU).1, (wellMin_mem hU).2⟩
      have heq := wellMin_eq_of_le_le hU hV hmemU hmemV
      exact ne_of_lt hgt heq
    exact lt_of_le_of_lt hle hz
  · exfalso
    obtain ⟨w, hw⟩ := hU
    exact hV ⟨w, convComp_mono hUV hw.1, hw.2⟩
  · intro z hz
    exact lt_of_lt_of_le (wellMin_mem hV).2 hz
  · exact Subset.rfl

private lemma rightHalf_mono {x : X} {U V : Set X} (hUV : U ⊆ V) :
    rightHalf x U ⊆ rightHalf x V := by
  unfold rightHalf
  split_ifs with hU hV hV
  · intro z hz
    have hle : wellMin hU ≤ wellMin hV := by
      by_contra hgt
      push Not at hgt
      have hmemU : wellMin hV ∈ rightComp x U :=
        ⟨mem_convComp_of_between_right (wellMin_mem hU).1
          (le_of_lt (wellMin_mem hV).2) (le_of_lt hgt), (wellMin_mem hV).2⟩
      have hmemV : wellMin hU ∈ rightComp x V :=
        ⟨convComp_mono hUV (wellMin_mem hU).1, (wellMin_mem hU).2⟩
      have heq := wellMin_eq_of_le_le hU hV hmemU hmemV
      exact ne_of_gt hgt heq
    exact lt_of_lt_of_le hz hle
  · exfalso
    obtain ⟨w, hw⟩ := hU
    exact hV ⟨w, convComp_mono hUV hw.1, hw.2⟩
  · intro z hz
    exact lt_of_le_of_lt hz (wellMin_mem hV).2
  · exact Subset.rfl

private lemma mu_mono {x : X} {U V : Set X} (hUV : U ⊆ V) :
    mu x U ⊆ mu x V :=
  inter_subset_inter (leftHalf_mono hUV) (rightHalf_mono hUV)

private lemma mu_sep_ordered {x y z : X} {U V : Set X}
    (hx : x ∈ U) (hy : y ∈ V) (hxy : x < y)
    (hzU : z ∈ mu x U) (hzV : z ∈ mu y V)
    (hxV : x ∉ V) (hyU : y ∉ U) : False := by
  have hzCU : z ∈ convComp x U := mu_subset_convComp hx hzU
  have hzCV : z ∈ convComp y V := mu_subset_convComp hy hzV
  have hzy : z < y := by
    by_contra hyz
    push Not at hyz
    have hyC : y ∈ convComp x U := mem_convComp_of_between_right hzCU (le_of_lt hxy) hyz
    exact hyU (convComp_subset hyC)
  have hxz : x < z := by
    by_contra hzx
    push Not at hzx
    have hxC : x ∈ convComp y V := mem_convComp_of_between_left hzCV hzx (le_of_lt hxy)
    exact hxV (convComp_subset hxC)
  have hR : (rightComp x U).Nonempty := ⟨z, hzCU, hxz⟩
  have hL : (leftComp y V).Nonempty := ⟨z, hzCV, hzy⟩
  have hzr : z < wellMin hR := by
    have hzR := hzU.2
    unfold rightHalf at hzR
    rwa [dif_pos hR] at hzR
  have hlz : wellMin hL < z := by
    have hzL := hzV.1
    unfold leftHalf at hzL
    rwa [dif_pos hL] at hzL
  have hlr : wellMin hL < wellMin hR := lt_trans hlz hzr
  have hry : wellMin hR < y := by
    by_contra hyr
    push Not at hyr
    have hyC : y ∈ convComp x U :=
      mem_convComp_of_between_right (wellMin_mem hR).1 (le_of_lt hxy) hyr
    exact hyU (convComp_subset hyC)
  have hxl : x < wellMin hL := by
    by_contra hlx
    push Not at hlx
    have hxC : x ∈ convComp y V :=
      mem_convComp_of_between_left (wellMin_mem hL).1 hlx (le_of_lt hxy)
    exact hxV (convComp_subset hxC)
  have hl_in_R : wellMin hL ∈ rightComp x U :=
    ⟨mem_convComp_of_between_right (wellMin_mem hR).1 (le_of_lt hxl) (le_of_lt hlr), hxl⟩
  have hr_in_L : wellMin hR ∈ leftComp y V :=
    ⟨mem_convComp_of_between_left (wellMin_mem hL).1 (le_of_lt hlr) (le_of_lt hry), hry⟩
  have heq := wellMin_eq_of_le_le hR hL hl_in_R hr_in_L
  exact ne_of_lt hlr heq.symm

private lemma mu_sep {x y z : X} {U V : Set X}
    (hx : x ∈ U) (hy : y ∈ V) (hzU : z ∈ mu x U) (hzV : z ∈ mu y V) :
    x ∈ V ∨ y ∈ U := by
  by_contra h
  push Not at h
  rcases h with ⟨hxV, hyU⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact mu_sep_ordered hx hy hxy hzU hzV hxV hyU
  · exact hxV hy
  · exact mu_sep_ordered hy hx hyx hzV hzU hyU hxV

end OrderPart2

section TopoPart

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

private lemma isOpen_leftHalf {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    IsOpen (leftHalf x U) := by
  unfold leftHalf
  split_ifs with h
  · exact isOpen_Ioi
  · by_cases hne : (Iio x).Nonempty
    · obtain ⟨a, hax, haU⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hx) hne
      have heq : Ici x = Ioi a := by
        ext z
        simp only [mem_Ici, mem_Ioi]
        constructor
        · exact fun hxz => lt_of_lt_of_le hax hxz
        · intro haz
          by_contra hzx
          push Not at hzx
          have hzL : z ∈ leftComp x U := by
            refine ⟨?_, hzx⟩
            intro w hw
            rw [min_eq_right (le_of_lt hzx), max_eq_left (le_of_lt hzx)] at hw
            exact haU ⟨lt_of_lt_of_le haz hw.1, hw.2⟩
          exact h ⟨z, hzL⟩
      rw [heq]
      exact isOpen_Ioi
    · have heq : Ici x = univ := by
        ext z
        simp only [mem_Ici, mem_univ, iff_true]
        by_contra hzx
        push Not at hzx
        exact hne ⟨z, hzx⟩
      rw [heq]
      exact isOpen_univ

private lemma isOpen_rightHalf {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    IsOpen (rightHalf x U) := by
  unfold rightHalf
  split_ifs with h
  · exact isOpen_Iio
  · by_cases hne : (Ioi x).Nonempty
    · obtain ⟨b, hxb, hbU⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds hx) hne
      have heq : Iic x = Iio b := by
        ext z
        simp only [mem_Iic, mem_Iio]
        constructor
        · exact fun hzx => lt_of_le_of_lt hzx hxb
        · intro hzb
          by_contra hxz
          push Not at hxz
          have hzR : z ∈ rightComp x U := by
            refine ⟨?_, hxz⟩
            intro w hw
            rw [min_eq_left (le_of_lt hxz), max_eq_right (le_of_lt hxz)] at hw
            exact hbU ⟨hw.1, lt_of_le_of_lt hw.2 hzb⟩
          exact h ⟨z, hzR⟩
      rw [heq]
      exact isOpen_Iio
    · have heq : Iic x = univ := by
        ext z
        simp only [mem_Iic, mem_univ, iff_true]
        by_contra hxz
        push Not at hxz
        exact hne ⟨z, hxz⟩
      rw [heq]
      exact isOpen_univ

private lemma isOpen_mu {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    IsOpen (mu x U) :=
  (isOpen_leftHalf hU hx).inter (isOpen_rightHalf hU hx)

private lemma lots_isMonotonicallyNormal : IsMonotonicallyNormal X := by
  refine ⟨fun A B => ⋃ a ∈ A, mu a Bᶜ, ?_, ?_, ?_, ?_⟩
  · intro A B _ hB hAB
    refine isOpen_biUnion fun a ha => isOpen_mu hB.isOpen_compl ?_
    exact disjoint_left.mp hAB ha
  · intro A B _ _ _ a ha
    exact mem_biUnion ha self_mem_mu
  · intro A B hA _ hAB
    rw [disjoint_right]
    intro b hb hcl
    have hbA : b ∈ Aᶜ := disjoint_right.mp hAB hb
    have hopen : IsOpen (mu b Aᶜ) := isOpen_mu hA.isOpen_compl hbA
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hcl (mu b Aᶜ) hopen self_mem_mu
    rw [mem_iUnion₂] at hzU
    obtain ⟨a, ha, hzUa⟩ := hzU
    have haB : a ∈ Bᶜ := disjoint_left.mp hAB ha
    rcases mu_sep haB hbA hzUa hzV with haA | hbB
    · exact haA ha
    · exact hbB hb
  · intro A B A' B' _ _ _ _ _ _ hAA' hB'B
    dsimp only
    have hBc : Bᶜ ⊆ B'ᶜ := compl_subset_compl.mpr hB'B
    refine iUnion₂_subset fun a ha => ?_
    exact (mu_mono hBc).trans (subset_biUnion_of_mem (u := fun x => mu x B'ᶜ) (hAA' ha))

end TopoPart

private lemma closed_surj_isMonotonicallyNormal {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hcont : Continuous f) (hclosed : IsClosedMap f) (hsurj : Function.Surjective f)
    (hMN : IsMonotonicallyNormal X) : IsMonotonicallyNormal Y := by
  obtain ⟨HX, hopen, hsub, hdisj, hmono⟩ := hMN
  let HY : Set Y → Set Y → Set Y := fun A B => (f '' (HX (f ⁻¹' A) (f ⁻¹' B))ᶜ)ᶜ
  refine ⟨HY, ?_, ?_, ?_, ?_⟩
  · intro A B hA hB hAB
    have hU : IsOpen (HX (f ⁻¹' A) (f ⁻¹' B)) :=
      hopen _ _ (hA.preimage hcont) (hB.preimage hcont) (hAB.preimage f)
    exact (hclosed _ hU.isClosed_compl).isOpen_compl
  · intro A B hA hB hAB y hy ⟨x, hxU, hxy⟩
    have hxA : x ∈ f ⁻¹' A := by
      show f x ∈ A
      rwa [hxy]
    exact hxU (hsub _ _ (hA.preimage hcont) (hB.preimage hcont) (hAB.preimage f) hxA)
  · intro A B hA hB hAB
    set U := HX (f ⁻¹' A) (f ⁻¹' B)
    have hHY_sub : HY A B ⊆ f '' closure U := by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, subset_closure ?_, rfl⟩
      by_contra hxU
      exact hy ⟨x, hxU, rfl⟩
    have hcl_sub : closure (HY A B) ⊆ f '' closure U :=
      closure_minimal hHY_sub (hclosed _ isClosed_closure)
    have hd : Disjoint (f '' closure U) B := by
      rw [disjoint_left]
      rintro y ⟨x, hxcl, rfl⟩ hyB
      exact disjoint_left.mp
        (hdisj _ _ (hA.preimage hcont) (hB.preimage hcont) (hAB.preimage f)) hxcl hyB
    exact hd.mono_left hcl_sub
  · intro A B A' B' hA hB hAB hA' hB' hA'B' hAA' hB'B
    have hUsub : HX (f ⁻¹' A) (f ⁻¹' B) ⊆ HX (f ⁻¹' A') (f ⁻¹' B') :=
      hmono _ _ _ _ (hA.preimage hcont) (hB.preimage hcont) (hAB.preimage f)
        (hA'.preimage hcont) (hB'.preimage hcont) (hA'B'.preimage f)
        (preimage_mono hAA') (preimage_mono hB'B)
    exact compl_subset_compl.mpr (image_mono (compl_subset_compl.mpr hUsub))

end OMA.S_mo_439724_Proof

theorem OMA.solution : type_of% @OMA.S_mo_439724.main := by
  intro X Y _ _ _ _ f hcont hclosed hsurj
  refine ⟨?_, ?_⟩
  · refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← Set.image_singleton]
    exact hclosed {x} isClosed_singleton
  · exact OMA.S_mo_439724_Proof.closed_surj_isMonotonicallyNormal f hcont hclosed hsurj
      OMA.S_mo_439724_Proof.lots_isMonotonicallyNormal
