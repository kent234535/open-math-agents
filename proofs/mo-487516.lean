import OMAStatements.S_mo_487516

namespace OMA.P_mo_487516

open OMA.S_mo_487516

/-! ## Section 1: Basic Coordinate Lemmas and Milnor's Strong Topology -/

private lemma milnorEG_ext {G : Type} {x y : MilnorEG G}
    (ht : ∀ i : Nat, coordT x i = coordT y i)
    (hg : ∀ (i : Nat) (hx : 0 < (coordT x i : ℝ)) (hy : 0 < (coordT y i : ℝ)),
      coordG x i hx = coordG y i hy) : x = y := by
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b htb hgb => ?_)) ht hg
  apply Quot.sound
  refine ⟨htb, fun i hi => ?_⟩
  have hti : a.t i = b.t i := htb i
  have hbi : 0 < (b.t i : ℝ) := by rw [← hti]; exact hi
  exact hgb i hi hbi

private lemma sum_range_eq_of_zero_above (f : Nat → ℝ) (m n : Nat)
    (hm : ∀ i : Nat, m < i → f i = 0) (hn : ∀ i : Nat, n < i → f i = 0) :
    ∑ i ∈ Finset.range (m + 1), f i = ∑ i ∈ Finset.range (n + 1), f i := by
  have hle : ∀ a b : Nat, a ≤ b → (∀ i : Nat, a < i → f i = 0) →
      ∑ i ∈ Finset.range (a + 1), f i = ∑ i ∈ Finset.range (b + 1), f i := by
    intro a b hab ha
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hab)) ?_
    intro i _ hnot
    have hgt : a < i := by
      have h1 : ¬ (i < a + 1) := by simpa [Finset.mem_range] using hnot
      omega
    exact ha i hgt
  rcases Nat.le_total m n with hmn | hnm
  · exact hle m n hmn hm
  · exact (hle n m hnm hn).symm

private lemma exists_pos_coordT {G : Type} (x : MilnorEG G) :
    ∃ i : Nat, 0 < (coordT x i : ℝ) := by
  refine Quot.inductionOn x fun r => ?_
  by_contra hall
  have hzero : ∀ i ∈ Finset.range (r.bound + 1), (r.t i : ℝ) = 0 := by
    intro i _
    have hle : (r.t i : ℝ) ≤ 0 := by
      by_contra hpos
      exact hall ⟨i, lt_of_not_ge hpos⟩
    exact le_antisymm hle (r.t i).2.1
  have hsum : ∑ i ∈ Finset.range (r.bound + 1), (r.t i : ℝ) = 0 :=
    Finset.sum_eq_zero hzero
  rw [r.sum_eq_one] at hsum
  exact one_ne_zero hsum

private lemma milnorStrongTop_continuous_coordT (G : Type) [TopologicalSpace G] (i : Nat) :
    @Continuous _ _ (milnorStrongTop G) inferInstance (fun x : MilnorEG G => coordT x i) := by
  let _ := milnorStrongTop G
  refine continuous_def.mpr fun V hV => ?_
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨i, V, hV, rfl⟩)

private lemma milnorStrongTop_isOpen_cyl (G : Type) [TopologicalSpace G] (i : Nat)
    (U : Set G) (hU : IsOpen U) :
    @IsOpen _ (milnorStrongTop G)
      {x : MilnorEG G | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨i, U, hU, rfl⟩)

private lemma milnorStrongTop_coarsest (G : Type) [TopologicalSpace G]
    (τ : TopologicalSpace (MilnorEG G))
    (ht : ∀ i : Nat, @Continuous _ _ τ inferInstance (fun x => coordT x i))
    (hg : ∀ (i : Nat) (U : Set G), IsOpen U →
      @IsOpen _ τ {x : MilnorEG G | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U}) :
    τ ≤ milnorStrongTop G := by
  refine continuous_id_iff_le.mp (@continuous_generateFrom_iff _ _ id τ _ |>.mpr fun S hS => ?_)
  rcases hS with ⟨i, V, hV, rfl⟩ | ⟨i, U, hU, rfl⟩
  · exact (ht i).isOpen_preimage V hV
  · exact hg i U hU

private lemma milnorStrongTop_t2 (G : Type) [TopologicalSpace G] [T2Space G] :
    @T2Space (MilnorEG G) (milnorStrongTop G) := by
  let _ := milnorStrongTop G
  refine ⟨fun x y hxy => ?_⟩
  by_cases ht : ∀ i : Nat, coordT x i = coordT y i
  · have hex : ∃ (i : Nat) (hx : 0 < (coordT x i : ℝ)) (hy : 0 < (coordT y i : ℝ)),
        coordG x i hx ≠ coordG y i hy := by
      by_contra hno
      apply hxy
      refine milnorEG_ext ht fun i hx hy => ?_
      by_contra hne
      exact hno ⟨i, hx, hy, hne⟩
    rcases hex with ⟨i, hx, hy, hne⟩
    rcases t2_separation hne with ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hdisj⟩
    refine ⟨{z | ∃ h : 0 < (coordT z i : ℝ), coordG z i h ∈ U₁},
            {z | ∃ h : 0 < (coordT z i : ℝ), coordG z i h ∈ U₂},
            milnorStrongTop_isOpen_cyl G i U₁ hU₁,
            milnorStrongTop_isOpen_cyl G i U₂ hU₂,
            ⟨hx, hxU₁⟩, ⟨hy, hyU₂⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨hz₁, hmem₁⟩ ⟨hz₂, hmem₂⟩
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
  · have hex : ∃ i : Nat, coordT x i ≠ coordT y i := by
      by_contra hno
      apply ht
      intro i
      by_contra hne
      exact hno ⟨i, hne⟩
    rcases hex with ⟨i, hne⟩
    rcases t2_separation hne with ⟨V₁, V₂, hV₁, hV₂, hxV₁, hyV₂, hdisj⟩
    refine ⟨(fun z => coordT z i) ⁻¹' V₁, (fun z => coordT z i) ⁻¹' V₂,
            (milnorStrongTop_continuous_coordT G i).isOpen_preimage V₁ hV₁,
            (milnorStrongTop_continuous_coordT G i).isOpen_preimage V₂ hV₂,
            hxV₁, hyV₂, hdisj.preimage (fun z => coordT z i)⟩

/-! ## Section 2: Part 1 — Finite Join Stages `E_G^n` and Closed Embeddings -/

private lemma stageParam_compact (G : Type) [TopologicalSpace G] [CompactSpace G] (n : Nat) :
    CompactSpace (StageParam G n) := by
  have hcont : Continuous
      (fun p : (Fin (n + 2) → unitInterval) × (Fin (n + 2) → G) =>
        ∑ j : Fin (n + 2), (p.1 j : ℝ)) := by
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
  have hclosed : IsClosed
      {p : (Fin (n + 2) → unitInterval) × (Fin (n + 2) → G) |
        ∑ j : Fin (n + 2), (p.1 j : ℝ) = 1} :=
    isClosed_eq hcont continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private lemma stageQuotMap_surjective (G : Type) (n : Nat) :
    Function.Surjective (stageQuotMap G n) := by
  rintro ⟨x, hx⟩
  refine Quot.inductionOn x (fun r hr => ?_) hx
  have hsum_range : ∑ i ∈ Finset.range (n + 2), (r.t i : ℝ) = 1 := by
    rw [← r.sum_eq_one]
    exact sum_range_eq_of_zero_above (fun i => (r.t i : ℝ)) (n + 1) r.bound hr r.supp
  have hsum_fin : ∑ j : Fin (n + 2), (r.t j.val : ℝ) = 1 := by
    rw [← hsum_range]
    refine (Finset.sum_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin (n + 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩)
      (fun _ _ => rfl)).symm
  refine ⟨⟨(fun j => r.t j.val, fun j => r.g j.val), hsum_fin⟩, ?_⟩
  apply Subtype.ext
  apply Quot.sound
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · dsimp only
    split_ifs with hlt
    · rfl
    · apply Subtype.ext
      have hgt : n + 1 < i := by omega
      exact (hr i hgt).symm
  · dsimp only at hi ⊢
    split_ifs with hlt
    · rfl
    · exfalso
      have hgt : n + 1 < i := by omega
      simp [hlt] at hi

private lemma stageJoinTop_compact (G : Type) [TopologicalSpace G] [CompactSpace G] (n : Nat) :
    @CompactSpace (EGStage G n) (stageJoinTop G n) := by
  let _ := stageParam_compact G n
  let _ := stageJoinTop G n
  have hcont : Continuous (stageQuotMap G n) := continuous_coinduced_rng
  have huniv : Set.univ = (stageQuotMap G n) '' Set.univ := by
    ext x
    simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
    exact stageQuotMap_surjective G n x
  refine ⟨?_⟩
  rw [huniv]
  exact isCompact_univ.image hcont

private lemma stageIncl_continuous_strong (G : Type) [TopologicalSpace G] (n : Nat) :
    @Continuous _ _ (stageJoinTop G n) (milnorStrongTop G) (stageIncl G n) := by
  let _ := stageJoinTop G n
  let _ := milnorStrongTop G
  rw [continuous_coinduced_dom, continuous_generateFrom_iff]
  intro S hS
  rcases hS with ⟨i, V, hV, rfl⟩ | ⟨i, U, hU, rfl⟩
  · by_cases hlt : i < n + 2
    · have heq : (stageIncl G n ∘ stageQuotMap G n) ⁻¹' {x | coordT x i ∈ V} =
          {p : StageParam G n | p.1.1 ⟨i, hlt⟩ ∈ V} := by
        ext p
        change (if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0) ∈ V ↔ p.1.1 ⟨i, hlt⟩ ∈ V
        simp [hlt]
      rw [heq]
      exact hV.preimage (((continuous_apply (⟨i, hlt⟩ : Fin (n + 2))).comp continuous_fst).comp continuous_subtype_val)
    · by_cases h0V : (0 : unitInterval) ∈ V
      · have heq : (stageIncl G n ∘ stageQuotMap G n) ⁻¹' {x | coordT x i ∈ V} = Set.univ := by
          ext p
          change (if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0) ∈ V ↔ True
          simp [hlt, h0V]
        rw [heq]; exact isOpen_univ
      · have heq : (stageIncl G n ∘ stageQuotMap G n) ⁻¹' {x | coordT x i ∈ V} = ∅ := by
          ext p
          change (if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0) ∈ V ↔ False
          simp [hlt, h0V]
        rw [heq]; exact isOpen_empty
  · by_cases hlt : i < n + 2
    · have heq : (stageIncl G n ∘ stageQuotMap G n) ⁻¹'
          {x | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U} =
          {p : StageParam G n | 0 < (p.1.1 ⟨i, hlt⟩ : ℝ)} ∩
            {p : StageParam G n | p.1.2 ⟨i, hlt⟩ ∈ U} := by
        ext p
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hpos, hg⟩
          have hpos' : 0 < (p.1.1 ⟨i, hlt⟩ : ℝ) := by
            change 0 < ((if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0 : unitInterval) : ℝ) at hpos
            simpa [hlt] using hpos
          have hg' : p.1.2 ⟨i, hlt⟩ ∈ U := by
            change (if h : i < n + 2 then p.1.2 ⟨i, h⟩ else p.1.2 ⟨0, Nat.zero_lt_succ (n + 1)⟩) ∈ U at hg
            simpa [hlt] using hg
          exact ⟨hpos', hg'⟩
        · rintro ⟨hpos, hg⟩
          refine ⟨?_, ?_⟩
          · change 0 < ((if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0 : unitInterval) : ℝ)
            simpa [hlt] using hpos
          · change (if h : i < n + 2 then p.1.2 ⟨i, h⟩ else p.1.2 ⟨0, Nat.zero_lt_succ (n + 1)⟩) ∈ U
            simpa [hlt] using hg
      rw [heq]
      refine IsOpen.inter ?_ ?_
      · have hcont : Continuous (fun p : StageParam G n => (p.1.1 ⟨i, hlt⟩ : ℝ)) :=
          continuous_subtype_val.comp (((continuous_apply (⟨i, hlt⟩ : Fin (n + 2))).comp continuous_fst).comp continuous_subtype_val)
        exact isOpen_lt continuous_const hcont
      · exact hU.preimage (((continuous_apply (⟨i, hlt⟩ : Fin (n + 2))).comp continuous_snd).comp continuous_subtype_val)
    · have heq : (stageIncl G n ∘ stageQuotMap G n) ⁻¹'
          {x | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U} = ∅ := by
        ext p
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_exists]
        intro hpos
        change 0 < ((if h : i < n + 2 then p.1.1 ⟨i, h⟩ else 0 : unitInterval) : ℝ) at hpos
        simp [hlt] at hpos
      rw [heq]
      exact isOpen_empty

private lemma stageJoinTop_t2 (G : Type) [TopologicalSpace G] [T2Space G] (n : Nat) :
    @T2Space (EGStage G n) (stageJoinTop G n) := by
  let _ := stageJoinTop G n
  let _ := milnorStrongTop G
  have ht2 := milnorStrongTop_t2 G
  have hcont := stageIncl_continuous_strong G n
  refine ⟨fun x y hxy => ?_⟩
  have hne : stageIncl G n x ≠ stageIncl G n y := fun heq => hxy (Subtype.ext heq)
  rcases @t2_separation _ (milnorStrongTop G) ht2 _ _ hne with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
  exact ⟨stageIncl G n ⁻¹' U, stageIncl G n ⁻¹' V,
    hcont.isOpen_preimage U hU, hcont.isOpen_preimage V hV, hxU, hyV, hdisj.preimage (stageIncl G n)⟩

private lemma stageIncl_induced_strong (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (n : Nat) :
    TopologicalSpace.induced (stageIncl G n) (milnorStrongTop G) = stageJoinTop G n := by
  apply le_antisymm
  · rw [TopologicalSpace.le_def]
    intro U hU
    have hclosed_join : @IsClosed _ (stageJoinTop G n) Uᶜ :=
      (@isClosed_compl_iff _ (stageJoinTop G n) U).mpr hU
    have hcomp_join : @IsCompact _ (stageJoinTop G n) Uᶜ :=
      @IsClosed.isCompact _ (stageJoinTop G n) _ (stageJoinTop_compact G n) hclosed_join
    have hcomp_img : @IsCompact _ (milnorStrongTop G) (stageIncl G n '' Uᶜ) :=
      @IsCompact.image _ _ (stageJoinTop G n) (milnorStrongTop G) _ _
        hcomp_join (stageIncl_continuous_strong G n)
    have hclosed_img : @IsClosed _ (milnorStrongTop G) (stageIncl G n '' Uᶜ) :=
      @IsCompact.isClosed _ (milnorStrongTop G) (milnorStrongTop_t2 G) _ hcomp_img
    have hopen_img : @IsOpen _ (milnorStrongTop G) (stageIncl G n '' Uᶜ)ᶜ := by
      let _ := milnorStrongTop G
      exact isOpen_compl_iff.mpr hclosed_img
    refine ⟨(stageIncl G n '' Uᶜ)ᶜ, hopen_img, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
    constructor
    · intro hx
      by_contra hnot
      exact hx ⟨x, hnot, rfl⟩
    · rintro hx ⟨y, hy, heq⟩
      have hxy : y = x := Subtype.ext heq
      rw [hxy] at hy
      exact hy hx
  · exact (continuous_iff_le_induced.mp (stageIncl_continuous_strong G n))

private lemma stageStep_continuous (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (n : Nat) :
    @Continuous _ _ (stageJoinTop G n) (stageJoinTop G (n + 1)) (stageStep G n) := by
  rw [← stageIncl_induced_strong G (n + 1)]
  exact continuous_induced_rng.mpr (stageIncl_continuous_strong G n)

private lemma stageStep_injective (G : Type) (n : Nat) :
    Function.Injective (stageStep G n) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : EGStage G (n + 1) => z.1) h)

private lemma stageStep_isClosed_range (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (n : Nat) :
    @IsClosed _ (stageJoinTop G (n + 1)) (Set.range (stageStep G n)) := by
  have hcomp : @IsCompact _ (stageJoinTop G (n + 1)) (stageStep G n '' Set.univ) :=
    @IsCompact.image _ _ (stageJoinTop G n) (stageJoinTop G (n + 1)) _ _
      (@isCompact_univ _ (stageJoinTop G n) (stageJoinTop_compact G n))
      (stageStep_continuous G n)
  rw [Set.image_univ] at hcomp
  exact @IsCompact.isClosed _ (stageJoinTop G (n + 1)) (stageJoinTop_t2 G (n + 1)) _ hcomp

private lemma stageStep_induced (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (n : Nat) :
    TopologicalSpace.induced (stageStep G n) (stageJoinTop G (n + 1)) = stageJoinTop G n := by
  rw [← stageIncl_induced_strong G (n + 1), induced_compose]
  exact stageIncl_induced_strong G n

/-! ## Section 3: Part 2 — Direct Limit Topology vs. Milnor's Strong Topology -/

private lemma milnorDirectLimitTop_le_strong (G : Type) [TopologicalSpace G] :
    milnorDirectLimitTop G ≤ milnorStrongTop G :=
  iSup_le fun n => continuous_iff_coinduced_le.mp (stageIncl_continuous_strong G n)

private lemma stageIncl_continuous_colim (G : Type) [TopologicalSpace G] (n : Nat) :
    @Continuous _ _ (stageJoinTop G n) (milnorDirectLimitTop G) (stageIncl G n) :=
  continuous_iff_coinduced_le.mpr
    (le_iSup (fun m => TopologicalSpace.coinduced (stageIncl G m) (stageJoinTop G m)) n)

private lemma stageIncl_induced_colim (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (n : Nat) :
    TopologicalSpace.induced (stageIncl G n) (milnorDirectLimitTop G) = stageJoinTop G n := by
  apply le_antisymm
  · calc TopologicalSpace.induced (stageIncl G n) (milnorDirectLimitTop G)
        ≤ TopologicalSpace.induced (stageIncl G n) (milnorStrongTop G) :=
          induced_mono (milnorDirectLimitTop_le_strong G)
      _ = stageJoinTop G n := stageIncl_induced_strong G n
  · exact continuous_iff_le_induced.mp (stageIncl_continuous_colim G n)

private lemma milnorDirectLimitTop_ne_strong (G : Type) [TopologicalSpace G] [CompactSpace G]
    [T2Space G] (hne : Nonempty G) :
    milnorDirectLimitTop G ≠ milnorStrongTop G := by
  rcases hne with ⟨e⟩
  let ptInfRep : MilnorRep G :=
    { t := fun i => if i = 0 then 1 else 0
      g := fun _ => e
      bound := 0
      supp := fun i hi => by
        have hne0 : i ≠ 0 := by omega
        simp [hne0]
      sum_eq_one := by simp }
  let ptInf : MilnorEG G := milnorMk ptInfRep
  let ptSeqRep : Nat → MilnorRep G := fun k =>
    let r : ℝ := 1 / ((k : ℝ) + 2)
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hr0 : (0 : ℝ) ≤ r := div_nonneg zero_le_one (le_of_lt hpos)
    have hr1 : r ≤ 1 := by
      have hge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
      exact (div_le_one hpos).mpr hge
    let u0 : unitInterval := ⟨1 - r, by linarith, by linarith⟩
    let u1 : unitInterval := ⟨r, hr0, hr1⟩
    { t := fun i => if i = 0 then u0 else if i = k + 1 then u1 else 0
      g := fun _ => e
      bound := k + 1
      supp := fun i hi => by
        have h0 : i ≠ 0 := by omega
        have hk : i ≠ k + 1 := by omega
        simp [h0, hk]
      sum_eq_one := by
        rw [Finset.sum_range_succ]
        have hsum0 : ∑ i ∈ Finset.range (k + 1),
            ((if i = 0 then u0 else if i = k + 1 then u1 else 0 : unitInterval) : ℝ) =
            (u0 : ℝ) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b hb hne0
            have hlt : b < k + 1 := Finset.mem_range.mp hb
            have hnek : b ≠ k + 1 := by omega
            simp [hne0, hnek]
          · intro h0
            exfalso
            exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))
        rw [hsum0]
        simp [u0, u1] }
  let ptSeq : Nat → MilnorEG G := fun k => milnorMk (ptSeqRep k)
  let A : Set (MilnorEG G) := {x | ∃ k : Nat, x = ptSeq k}
  -- Step 1: A is closed in milnorDirectLimitTop G (its intersection with each E_G^n is finite)
  have hA_open_compl_colim : @IsOpen _ (milnorDirectLimitTop G) Aᶜ := by
    rw [isOpen_iSup_iff]
    intro n
    rw [isOpen_coinduced]
    let _ := stageJoinTop G n
    have _ := stageJoinTop_t2 G n
    rw [← isClosed_compl_iff]
    have hcompl : (stageIncl G n ⁻¹' Aᶜ)ᶜ = stageIncl G n ⁻¹' A := by
      ext x; simp
    rw [hcompl]
    have hfin : (stageIncl G n ⁻¹' A).Finite := by
      have hsub_img : stageIncl G n '' (stageIncl G n ⁻¹' A) ⊆
          ptSeq '' ((Finset.range (n + 1) : Finset Nat) : Set Nat) := by
        rintro _ ⟨y, ⟨k, hk⟩, rfl⟩
        refine ⟨k, ?_, hk.symm⟩
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        have hgt : n + 1 < k + 1 := by omega
        have hzero : (coordT y.1 (k + 1) : ℝ) = 0 := y.2 (k + 1) hgt
        have hy1 : y.1 = ptSeq k := hk
        rw [hy1] at hzero
        have hpos : (coordT (ptSeq k) (k + 1) : ℝ) = 1 / ((k : ℝ) + 2) := by
          change ((ptSeqRep k).t (k + 1) : ℝ) = _
          simp [ptSeqRep]
        rw [hpos] at hzero
        have hgt0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hfin_img : (stageIncl G n '' (stageIncl G n ⁻¹' A)).Finite :=
        ((Finset.finite_toSet (Finset.range (n + 1))).image ptSeq).subset hsub_img
      exact Set.Finite.of_finite_image hfin_img (fun a _ b _ h => Subtype.ext h)
    exact hfin.isClosed
  -- Step 2: Every milnorStrongTop open neighborhood of ptInf contains ptSeq k for all large k
  have hstrong_ev : ∀ W : Set (MilnorEG G),
      TopologicalSpace.GenerateOpen (milnorStrongSubbasis G) W →
      ptInf ∈ W → ∃ N : Nat, ∀ k : Nat, N ≤ k → ptSeq k ∈ W := by
    intro W hW
    induction hW with
    | basic S hS =>
      intro hpt
      rcases hS with ⟨i, V, hV, rfl⟩ | ⟨i, U, hU, rfl⟩
      · cases i with
        | zero =>
          have h1V : (1 : unitInterval) ∈ V := by exact hpt
          rcases Metric.isOpen_iff.mp hV 1 h1V with ⟨ε, hε, hball⟩
          rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
          refine ⟨N, fun k hk => ?_⟩
          change coordT (ptSeq k) 0 ∈ V
          apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change |(1 - 1 / ((k : ℝ) + 2)) - 1| < ε
          have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have habs : |(1 - 1 / ((k : ℝ) + 2)) - 1| = 1 / ((k : ℝ) + 2) := by
            have h1 : (1 - 1 / ((k : ℝ) + 2)) - 1 = -(1 / ((k : ℝ) + 2)) := by ring
            rw [h1, abs_neg, abs_of_pos (div_pos one_pos hpos)]
          rw [habs]
          have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          have hlt : 1 / ε < (k : ℝ) + 2 := by linarith
          exact (div_lt_iff₀ hpos).mpr (by
            have h2 := (div_lt_iff₀ hε).mp hlt
            linarith)
        | succ m =>
          have h0V : (0 : unitInterval) ∈ V := by exact hpt
          refine ⟨m + 1, fun k hk => ?_⟩
          change coordT (ptSeq k) (m + 1) ∈ V
          have hmk : m ≠ k := by omega
          have heq : coordT (ptSeq k) (m + 1) = 0 := by
            change (ptSeqRep k).t (m + 1) = 0
            simp [ptSeqRep, hmk]
          rw [heq]
          exact h0V
      · cases i with
        | zero =>
          rcases hpt with ⟨_, heU⟩
          refine ⟨0, fun k _ => ?_⟩
          have hpos : 0 < (coordT (ptSeq k) 0 : ℝ) := by
            change 0 < 1 - 1 / ((k : ℝ) + 2)
            have hden : (1 : ℝ) < (k : ℝ) + 2 := by linarith
            have hlt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hden
            linarith
          exact ⟨hpos, heU⟩
        | succ m =>
          rcases hpt with ⟨hpos, _⟩
          change 0 < ((if m + 1 = 0 then 1 else 0 : unitInterval) : ℝ) at hpos
          simp at hpos
    | univ => intro _; exact ⟨0, fun _ _ => trivial⟩
    | inter s t _ _ ihs iht =>
      rintro ⟨hs, ht⟩
      rcases ihs hs with ⟨Ns, hNs⟩
      rcases iht ht with ⟨Nt, hNt⟩
      exact ⟨max Ns Nt, fun k hk =>
        ⟨hNs k (le_trans (le_max_left _ _) hk), hNt k (le_trans (le_max_right _ _) hk)⟩⟩
    | sUnion 𝒮 _ ih =>
      rintro ⟨s, hs, hpts⟩
      rcases ih s hs hpts with ⟨Ns, hNs⟩
      exact ⟨Ns, fun k hk => ⟨s, hs, hNs k hk⟩⟩
  -- Step 3: Conclude contradiction if the two topologies were equal
  intro heq
  have hA_open_strong : @IsOpen _ (milnorStrongTop G) Aᶜ := by
    rw [← heq]; exact hA_open_compl_colim
  have hptInf_mem : ptInf ∈ Aᶜ := by
    rintro ⟨k, hk⟩
    have h0 : coordT ptInf (k + 1) = coordT (ptSeq k) (k + 1) := congrArg (fun z => coordT z (k + 1)) hk
    have h0' : (coordT ptInf (k + 1) : ℝ) = (coordT (ptSeq k) (k + 1) : ℝ) :=
      congrArg Subtype.val h0
    have hlhs : (coordT ptInf (k + 1) : ℝ) = 0 := by
      change ((if k + 1 = 0 then 1 else 0 : unitInterval) : ℝ) = 0
      simp
    have hrhs : (coordT (ptSeq k) (k + 1) : ℝ) = 1 / ((k : ℝ) + 2) := by
      change ((ptSeqRep k).t (k + 1) : ℝ) = _
      simp [ptSeqRep]
    rw [hlhs, hrhs] at h0'
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  rcases hstrong_ev Aᶜ hA_open_strong hptInf_mem with ⟨N, hN⟩
  exact hN N (le_refl N) ⟨N, rfl⟩

/-! ## Section 4: Part 3 — Hausdorff, σ-Compact, Normal, and Regular -/

private lemma milnorDirectLimitTop_t2 (G : Type) [TopologicalSpace G] [T2Space G] :
    @T2Space (MilnorEG G) (milnorDirectLimitTop G) := by
  let _ := milnorDirectLimitTop G
  refine ⟨fun x y hxy => ?_⟩
  rcases @t2_separation _ (milnorStrongTop G) (milnorStrongTop_t2 G) _ _ hxy with
    ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
  exact ⟨U, V, milnorDirectLimitTop_le_strong G U hU, milnorDirectLimitTop_le_strong G V hV,
    hxU, hyV, hdisj⟩

private lemma milnorEG_eq_iUnion_stages (G : Type) :
    (Set.univ : Set (MilnorEG G)) = ⋃ n : Nat, stageIncl G n '' Set.univ := by
  ext x
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_and, true_iff]
  refine Quot.inductionOn x fun r => ?_
  refine ⟨r.bound, ⟨milnorMk r, fun i hi => r.supp i (by omega)⟩, rfl⟩

private lemma milnorDirectLimitTop_sigmaCompact (G : Type) [TopologicalSpace G] [CompactSpace G] :
    @SigmaCompactSpace (MilnorEG G) (milnorDirectLimitTop G) := by
  let _ := milnorDirectLimitTop G
  refine ⟨⟨fun n => stageIncl G n '' Set.univ, fun n => ?_, (milnorEG_eq_iUnion_stages G).symm⟩⟩
  exact @IsCompact.image _ _ (stageJoinTop G n) (milnorDirectLimitTop G) _ _
    (@isCompact_univ _ (stageJoinTop G n) (stageJoinTop_compact G n))
    (stageIncl_continuous_colim G n)

private lemma milnorStrongTop_sigmaCompact (G : Type) [TopologicalSpace G] [CompactSpace G] :
    @SigmaCompactSpace (MilnorEG G) (milnorStrongTop G) := by
  let _ := milnorStrongTop G
  refine ⟨⟨fun n => stageIncl G n '' Set.univ, fun n => ?_, (milnorEG_eq_iUnion_stages G).symm⟩⟩
  exact @IsCompact.image _ _ (stageJoinTop G n) (milnorStrongTop G) _ _
    (@isCompact_univ _ (stageJoinTop G n) (stageJoinTop_compact G n))
    (stageIncl_continuous_strong G n)

private def stageLift {G : Type} {m n : Nat} (hmn : m ≤ n) (x : EGStage G m) : EGStage G n :=
  ⟨x.1, fun i hi => x.2 i (by omega)⟩

private lemma stageLift_continuous (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {m n : Nat} (hmn : m ≤ n) :
    @Continuous _ _ (stageJoinTop G m) (stageJoinTop G n) (stageLift hmn) := by
  rw [← stageIncl_induced_strong G n]
  exact continuous_induced_rng.mpr (stageIncl_continuous_strong G m)

private lemma compact_t2_strong_separation {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hdisj : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint (closure U) (closure V) := by
  rcases normal_separation hA hB hdisj with ⟨W₁, W₂, hW₁, hW₂, hAW₁, hBW₂, hdisjW⟩
  have hA_disj : Disjoint A W₁ᶜ := Set.disjoint_compl_right_iff_subset.mpr hAW₁
  have hB_disj : Disjoint B W₂ᶜ := Set.disjoint_compl_right_iff_subset.mpr hBW₂
  rcases normal_separation hA (isClosed_compl_iff.mpr hW₁) hA_disj with
    ⟨U, U', hU, hU', hAU, hW₁cU', hdisjU⟩
  rcases normal_separation hB (isClosed_compl_iff.mpr hW₂) hB_disj with
    ⟨V, V', hV, hV', hBV, hW₂cV', hdisjV⟩
  have hclU : closure U ⊆ W₁ := by
    have hcl_sub : closure U ⊆ U'ᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hdisjU) (isClosed_compl_iff.mpr hU')
    exact hcl_sub.trans (Set.compl_subset_comm.mp hW₁cU')
  have hclV : closure V ⊆ W₂ := by
    have hcl_sub : closure V ⊆ V'ᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hdisjV) (isClosed_compl_iff.mpr hV')
    exact hcl_sub.trans (Set.compl_subset_comm.mp hW₂cV')
  exact ⟨U, V, hU, hV, hAU, hBV, hdisjW.mono hclU hclV⟩

private lemma milnorDirectLimitTop_normal (G : Type) [TopologicalSpace G] [CompactSpace G]
    [T2Space G] :
    @NormalSpace (MilnorEG G) (milnorDirectLimitTop G) := by
  let _ := milnorDirectLimitTop G
  refine NormalSpace.mk fun A B hA hB hdisj => ?_
  have hAn : ∀ n : Nat, @IsClosed _ (stageJoinTop G n) (stageIncl G n ⁻¹' A) := fun n => by
    let _ := stageJoinTop G n
    exact hA.preimage (stageIncl_continuous_colim G n)
  have hBn : ∀ n : Nat, @IsClosed _ (stageJoinTop G n) (stageIncl G n ⁻¹' B) := fun n => by
    let _ := stageJoinTop G n
    exact hB.preimage (stageIncl_continuous_colim G n)
  -- Recursive separation pair (U_n, V_n) on each finite stage E_G^n
  let P (n : Nat) :=
    {p : Set (EGStage G n) × Set (EGStage G n) //
      @IsOpen _ (stageJoinTop G n) p.1 ∧
      @IsOpen _ (stageJoinTop G n) p.2 ∧
      stageIncl G n ⁻¹' A ⊆ p.1 ∧
      stageIncl G n ⁻¹' B ⊆ p.2 ∧
      Disjoint (@closure _ (stageJoinTop G n) p.1) (@closure _ (stageJoinTop G n) p.2)}
  have hbase : P 0 := by
    let _ := stageJoinTop G 0
    have _ := stageJoinTop_compact G 0
    have _ := stageJoinTop_t2 G 0
    have hspec := compact_t2_strong_separation (hAn 0) (hBn 0) (hdisj.preimage (stageIncl G 0))
    exact ⟨(hspec.choose, hspec.choose_spec.choose),
      hspec.choose_spec.choose_spec.1,
      hspec.choose_spec.choose_spec.2.1,
      hspec.choose_spec.choose_spec.2.2.1,
      hspec.choose_spec.choose_spec.2.2.2.1,
      hspec.choose_spec.choose_spec.2.2.2.2⟩
  have hstep : ∀ (n : Nat) (pn : P n),
      {p1 : P (n + 1) //
        stageStep G n '' pn.1.1 ⊆ p1.1.1 ∧
        stageStep G n '' pn.1.2 ⊆ p1.1.2} := by
    intro n pn
    let clU : Set (EGStage G n) := @closure _ (stageJoinTop G n) pn.1.1
    let clV : Set (EGStage G n) := @closure _ (stageJoinTop G n) pn.1.2
    have hclU_closed_next : @IsClosed _ (stageJoinTop G (n + 1)) (stageStep G n '' clU) := by
      have hcomp : @IsCompact _ (stageJoinTop G n) clU :=
        @IsClosed.isCompact _ (stageJoinTop G n) _ (stageJoinTop_compact G n)
          (@isClosed_closure _ (stageJoinTop G n) _)
      have himg : @IsCompact _ (stageJoinTop G (n + 1)) (stageStep G n '' clU) :=
        @IsCompact.image _ _ (stageJoinTop G n) (stageJoinTop G (n + 1)) _ _
          hcomp (stageStep_continuous G n)
      exact @IsCompact.isClosed _ (stageJoinTop G (n + 1)) (stageJoinTop_t2 G (n + 1)) _ himg
    have hclV_closed_next : @IsClosed _ (stageJoinTop G (n + 1)) (stageStep G n '' clV) := by
      have hcomp : @IsCompact _ (stageJoinTop G n) clV :=
        @IsClosed.isCompact _ (stageJoinTop G n) _ (stageJoinTop_compact G n)
          (@isClosed_closure _ (stageJoinTop G n) _)
      have himg : @IsCompact _ (stageJoinTop G (n + 1)) (stageStep G n '' clV) :=
        @IsCompact.image _ _ (stageJoinTop G n) (stageJoinTop G (n + 1)) _ _
          hcomp (stageStep_continuous G n)
      exact @IsCompact.isClosed _ (stageJoinTop G (n + 1)) (stageJoinTop_t2 G (n + 1)) _ himg
    let A' : Set (EGStage G (n + 1)) := (stageIncl G (n + 1) ⁻¹' A) ∪ (stageStep G n '' clU)
    let B' : Set (EGStage G (n + 1)) := (stageIncl G (n + 1) ⁻¹' B) ∪ (stageStep G n '' clV)
    have hA'_closed : @IsClosed _ (stageJoinTop G (n + 1)) A' :=
      @IsClosed.union _ _ _ (stageJoinTop G (n + 1)) (hAn (n + 1)) hclU_closed_next
    have hB'_closed : @IsClosed _ (stageJoinTop G (n + 1)) B' :=
      @IsClosed.union _ _ _ (stageJoinTop G (n + 1)) (hBn (n + 1)) hclV_closed_next
    have hdisj' : Disjoint A' B' := by
      rw [Set.disjoint_left]
      intro z hzA hzB
      rcases hzA with hzA1 | ⟨u, hu, rfl⟩
      · rcases hzB with hzB1 | ⟨v, hv, rfl⟩
        · exact Set.disjoint_left.mp hdisj hzA1 hzB1
        · have hvA : v ∈ stageIncl G n ⁻¹' A := hzA1
          have hvclU : v ∈ clU := @subset_closure _ (stageJoinTop G n) _ _ (pn.2.2.2.1 hvA)
          exact Set.disjoint_left.mp pn.2.2.2.2.2 hvclU hv
      · rcases hzB with hzB1 | ⟨v, hv, heq⟩
        · have huB : u ∈ stageIncl G n ⁻¹' B := hzB1
          have huclV : u ∈ clV := @subset_closure _ (stageJoinTop G n) _ _ (pn.2.2.2.2.1 huB)
          exact Set.disjoint_left.mp pn.2.2.2.2.2 hu huclV
        · have huv : u = v := stageStep_injective G n heq.symm
          rw [huv] at hu
          exact Set.disjoint_left.mp pn.2.2.2.2.2 hu hv
    let _ := stageJoinTop G (n + 1)
    have _ := stageJoinTop_compact G (n + 1)
    have _ := stageJoinTop_t2 G (n + 1)
    have hspec := compact_t2_strong_separation hA'_closed hB'_closed hdisj'
    refine ⟨⟨(hspec.choose, hspec.choose_spec.choose),
      hspec.choose_spec.choose_spec.1,
      hspec.choose_spec.choose_spec.2.1,
      Set.subset_union_left.trans hspec.choose_spec.choose_spec.2.2.1,
      Set.subset_union_left.trans hspec.choose_spec.choose_spec.2.2.2.1,
      hspec.choose_spec.choose_spec.2.2.2.2⟩, ?_, ?_⟩
    · refine (Set.image_mono (@subset_closure _ (stageJoinTop G n) _)).trans ?_
      exact Set.subset_union_right.trans hspec.choose_spec.choose_spec.2.2.1
    · refine (Set.image_mono (@subset_closure _ (stageJoinTop G n) _)).trans ?_
      exact Set.subset_union_right.trans hspec.choose_spec.choose_spec.2.2.2.1
  let seq : (n : Nat) → P n := Nat.rec hbase (fun n pn => (hstep n pn).1)
  have hmonoU : ∀ {m n : Nat} (hmn : m ≤ n),
      stageIncl G m '' (seq m).1.1 ⊆ stageIncl G n '' (seq n).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k hmk ih =>
      refine ih.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : stageStep G k x ∈ (seq (k + 1)).1.1 := by
        change stageStep G k x ∈ (hstep k (seq k)).1.1.1
        exact (hstep k (seq k)).2.1 ⟨x, hx, rfl⟩
      exact ⟨stageStep G k x, hx', rfl⟩
  have hmonoV : ∀ {m n : Nat} (hmn : m ≤ n),
      stageIncl G m '' (seq m).1.2 ⊆ stageIncl G n '' (seq n).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k hmk ih =>
      refine ih.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : stageStep G k x ∈ (seq (k + 1)).1.2 := by
        change stageStep G k x ∈ (hstep k (seq k)).1.1.2
        exact (hstep k (seq k)).2.2 ⟨x, hx, rfl⟩
      exact ⟨stageStep G k x, hx', rfl⟩
  let U : Set (MilnorEG G) := ⋃ n : Nat, stageIncl G n '' (seq n).1.1
  let V : Set (MilnorEG G) := ⋃ n : Nat, stageIncl G n '' (seq n).1.2
  have hU_open : IsOpen U := by
    rw [isOpen_iSup_iff]
    intro m
    rw [isOpen_coinduced]
    have heq : stageIncl G m ⁻¹' U =
        ⋃ (n : Nat) (hmn : m ≤ n), stageLift hmn ⁻¹' (seq n).1.1 := by
      ext x
      simp only [Set.mem_preimage, U, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨n, y, hy, heq⟩
        rcases Nat.le_total m n with hmn | hnm
        · refine ⟨n, hmn, ?_⟩
          have hlift : stageLift hmn x = y := Subtype.ext heq.symm
          rw [hlift]; exact hy
        · refine ⟨m, le_refl m, ?_⟩
          have hmem : stageIncl G n y ∈ stageIncl G m '' (seq m).1.1 := hmonoU hnm ⟨y, hy, rfl⟩
          rcases hmem with ⟨z, hz, hzeq⟩
          have hzx : z = x := Subtype.ext (hzeq.trans heq)
          rw [← hzx]; exact hz
      · rintro ⟨n, hmn, hx⟩
        exact ⟨n, stageLift hmn x, hx, rfl⟩
    rw [heq]
    let _ := stageJoinTop G m
    refine isOpen_iUnion fun n => isOpen_iUnion fun hmn => ?_
    exact @Continuous.isOpen_preimage _ _ (stageJoinTop G m) (stageJoinTop G n) _ (stageLift_continuous G hmn) (seq n).1.1 (seq n).2.1
  have hV_open : IsOpen V := by
    rw [isOpen_iSup_iff]
    intro m
    rw [isOpen_coinduced]
    have heq : stageIncl G m ⁻¹' V =
        ⋃ (n : Nat) (hmn : m ≤ n), stageLift hmn ⁻¹' (seq n).1.2 := by
      ext x
      simp only [Set.mem_preimage, V, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨n, y, hy, heq⟩
        rcases Nat.le_total m n with hmn | hnm
        · refine ⟨n, hmn, ?_⟩
          have hlift : stageLift hmn x = y := Subtype.ext heq.symm
          rw [hlift]; exact hy
        · refine ⟨m, le_refl m, ?_⟩
          have hmem : stageIncl G n y ∈ stageIncl G m '' (seq m).1.2 := hmonoV hnm ⟨y, hy, rfl⟩
          rcases hmem with ⟨z, hz, hzeq⟩
          have hzx : z = x := Subtype.ext (hzeq.trans heq)
          rw [← hzx]; exact hz
      · rintro ⟨n, hmn, hx⟩
        exact ⟨n, stageLift hmn x, hx, rfl⟩
    rw [heq]
    let _ := stageJoinTop G m
    refine isOpen_iUnion fun n => isOpen_iUnion fun hmn => ?_
    exact @Continuous.isOpen_preimage _ _ (stageJoinTop G m) (stageJoinTop G n) _ (stageLift_continuous G hmn) (seq n).1.2 (seq n).2.2.1
  have hAU : A ⊆ U := by
    intro x hxA
    have hxuniv : x ∈ ⋃ n : Nat, stageIncl G n '' Set.univ := by
      rw [← milnorEG_eq_iUnion_stages G]; trivial
    rcases Set.mem_iUnion.mp hxuniv with ⟨n, y, _, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, y, (seq n).2.2.2.1 hxA, rfl⟩
  have hBV : B ⊆ V := by
    intro x hxB
    have hxuniv : x ∈ ⋃ n : Nat, stageIncl G n '' Set.univ := by
      rw [← milnorEG_eq_iUnion_stages G]; trivial
    rcases Set.mem_iUnion.mp hxuniv with ⟨n, y, _, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, y, (seq n).2.2.2.2.1 hxB, rfl⟩
  have hdisjUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    rcases Set.mem_iUnion.mp hxU with ⟨m, xm, hxm, rfl⟩
    rcases Set.mem_iUnion.mp hxV with ⟨k, xk, hxk, heq⟩
    let N := max m k
    have h1 : stageIncl G m xm ∈ stageIncl G N '' (seq N).1.1 :=
      hmonoU (le_max_left m k) ⟨xm, hxm, rfl⟩
    have h2 : stageIncl G m xm ∈ stageIncl G N '' (seq N).1.2 := by
      rw [← heq]
      exact hmonoV (le_max_right m k) ⟨xk, hxk, rfl⟩
    rcases h1 with ⟨y₁, hy₁, heq₁⟩
    rcases h2 with ⟨y₂, hy₂, heq₂⟩
    have hy : y₁ = y₂ := Subtype.ext (heq₁.trans heq₂.symm)
    rw [hy] at hy₁
    exact Set.disjoint_left.mp (seq N).2.2.2.2.2
      (@subset_closure _ (stageJoinTop G N) _ _ hy₁)
      (@subset_closure _ (stageJoinTop G N) _ _ hy₂)
  exact ⟨U, V, hU_open, hV_open, hAU, hBV, hdisjUV⟩

private lemma milnorDirectLimitTop_regular (G : Type) [TopologicalSpace G] [CompactSpace G]
    [T2Space G] :
    @RegularSpace (MilnorEG G) (milnorDirectLimitTop G) := by
  let _ := milnorDirectLimitTop G
  have _ := milnorDirectLimitTop_t2 G
  have _ := milnorDirectLimitTop_normal G
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs => ?_
  rcases mem_nhds_iff.mp hs with ⟨W, hWs, hW, hxW⟩
  have hdisj : Disjoint ({x} : Set (MilnorEG G)) Wᶜ := by
    rw [Set.disjoint_singleton_left]
    exact fun h => h hxW
  rcases normal_separation isClosed_singleton (isClosed_compl_iff.mpr hW) hdisj with
    ⟨U, V, hU, hV, hxU, hWcV, hdisjUV⟩
  refine ⟨Vᶜ, ?_, isClosed_compl_iff.mpr hV, (Set.compl_subset_comm.mp hWcV).trans hWs⟩
  exact mem_nhds_iff.mpr ⟨U, Set.subset_compl_iff_disjoint_right.mpr hdisjUV, hU, hxU rfl⟩

/-! ## Section 5: Part 4 — Free Right `G`-Action and Continuity -/

private lemma milnorAct_one {G : Type} [Group G] (x : MilnorEG G) :
    milnorAct x 1 = x := by
  refine Quot.inductionOn x fun r => ?_
  apply Quot.sound
  exact ⟨fun _ => rfl, fun i _ => mul_one (r.g i)⟩

private lemma milnorAct_mul {G : Type} [Group G] (x : MilnorEG G) (h₁ h₂ : G) :
    milnorAct (milnorAct x h₁) h₂ = milnorAct x (h₁ * h₂) := by
  refine Quot.inductionOn x fun r => ?_
  apply Quot.sound
  exact ⟨fun _ => rfl, fun i _ => mul_assoc (r.g i) h₁ h₂⟩

private lemma milnorAct_free {G : Type} [Group G] (x : MilnorEG G) (h : G)
    (heq : milnorAct x h = x) : h = 1 := by
  rcases exists_pos_coordT x with ⟨i, hi⟩
  have hcoord : ∀ z : MilnorEG G, ∀ hz : 0 < (coordT z i : ℝ),
      coordG (milnorAct z h) i (by
        refine Quot.inductionOn z (fun _ hr => hr) hz) = coordG z i hz * h := by
    intro z hz
    refine Quot.inductionOn z (fun _ _ => rfl) hz
  have h1 : coordG (milnorAct x h) i (by
      refine Quot.inductionOn x (fun _ hr => hr) hi) = coordG x i hi := by
    have hrec : ∀ {u v : MilnorEG G} (e : u = v)
        (hu : 0 < (coordT u i : ℝ)) (hv : 0 < (coordT v i : ℝ)),
        coordG u i hu = coordG v i hv := by
      intro _ _ e _ _; cases e; rfl
    exact hrec heq _ hi
  rw [hcoord x hi] at h1
  have h2 := congrArg (fun a => (coordG x i hi)⁻¹ * a) h1
  rw [← mul_assoc, inv_mul_cancel, one_mul] at h2
  exact h2

private lemma coordT_milnorAct {G : Type} [Group G] (x : MilnorEG G) (h : G) (i : Nat) :
    coordT (milnorAct x h) i = coordT x i :=
  Quot.inductionOn x fun _ => rfl

private lemma coordG_milnorAct {G : Type} [Group G] (x : MilnorEG G) (h : G) (i : Nat)
    (hx : 0 < (coordT x i : ℝ)) :
    coordG (milnorAct x h) i (by rw [coordT_milnorAct]; exact hx) = coordG x i hx * h :=
  Quot.inductionOn x (fun _ _ => rfl) hx

private lemma milnorAct_continuous_strong (G : Type) [Group G] [TopologicalSpace G]
    (hmul : Continuous (fun p : G × G => p.1 * p.2)) (h : G) :
    @Continuous _ _ (milnorStrongTop G) (milnorStrongTop G) (fun x => milnorAct x h) := by
  let _ := milnorStrongTop G
  rw [continuous_generateFrom_iff]
  intro S hS
  rcases hS with ⟨i, V, hV, rfl⟩ | ⟨i, U, hU, rfl⟩
  · have heq : (fun x => milnorAct x h) ⁻¹' {x | coordT x i ∈ V} = {x | coordT x i ∈ V} := by
      ext x; simp [coordT_milnorAct]
    rw [heq]
    exact (milnorStrongTop_continuous_coordT G i).isOpen_preimage V hV
  · let U' : Set G := (fun g : G => g * h) ⁻¹' U
    have hU' : IsOpen U' :=
      hU.preimage (hmul.comp (Continuous.prodMk continuous_id continuous_const))
    have heq : (fun x => milnorAct x h) ⁻¹'
        {x | ∃ hpos : 0 < (coordT x i : ℝ), coordG x i hpos ∈ U} =
        {x | ∃ hpos : 0 < (coordT x i : ℝ), coordG x i hpos ∈ U'} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, U']
      constructor
      · rintro ⟨hpos, hg⟩
        have hpos' : 0 < (coordT x i : ℝ) := by rwa [coordT_milnorAct] at hpos
        refine ⟨hpos', ?_⟩
        rwa [coordG_milnorAct x h i hpos'] at hg
      · rintro ⟨hpos, hg⟩
        refine ⟨by rw [coordT_milnorAct]; exact hpos, ?_⟩
        rw [coordG_milnorAct x h i hpos]
        exact hg
    rw [heq]
    exact milnorStrongTop_isOpen_cyl G i U' hU'

private lemma stageAct_continuous (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
    [T2Space G] (hmul : Continuous (fun p : G × G => p.1 * p.2)) (n : Nat) :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (stageJoinTop G n) inferInstance)
      (stageJoinTop G n) (fun p : EGStage G n × G => stageAct n p.1 p.2) := by
  have hcont_strong :
      @Continuous _ _ (@instTopologicalSpaceProd _ _ (stageJoinTop G n) inferInstance)
        (milnorStrongTop G) (stageIncl G n ∘ (fun p : EGStage G n × G => stageAct n p.1 p.2)) := by
    let _ := stageJoinTop G n
    let _ := milnorStrongTop G
    rw [continuous_generateFrom_iff]
    intro S hS
    rcases hS with ⟨i, V, hV, rfl⟩ | ⟨i, U, hU, rfl⟩
    · have heq : (stageIncl G n ∘ (fun p : EGStage G n × G => stageAct n p.1 p.2)) ⁻¹'
          {x | coordT x i ∈ V} =
          ((fun x : EGStage G n => coordT (stageIncl G n x) i) ⁻¹' V) ×ˢ Set.univ := by
        ext ⟨x, h⟩
        change coordT (milnorAct x.1 h) i ∈ V ↔ coordT x.1 i ∈ V ∧ True
        rw [coordT_milnorAct, and_true]
      rw [heq]
      have hopen1 : @IsOpen _ (stageJoinTop G n)
          ((fun x : EGStage G n => coordT (stageIncl G n x) i) ⁻¹' V) :=
        @Continuous.isOpen_preimage _ _ (stageJoinTop G n) inferInstance _
          ((milnorStrongTop_continuous_coordT G i).comp (stageIncl_continuous_strong G n)) V hV
      exact hopen1.prod isOpen_univ
    · rw [isOpen_iff_forall_mem_open]
      rintro ⟨x₀, h₀⟩ ⟨hpos₀, hg₀⟩
      have hpos_x0 : 0 < (coordT x₀.1 i : ℝ) := by
        change 0 < (coordT (milnorAct x₀.1 h₀) i : ℝ) at hpos₀
        rwa [coordT_milnorAct] at hpos₀
      have hg_x0 : coordG x₀.1 i hpos_x0 * h₀ ∈ U := by
        change coordG (milnorAct x₀.1 h₀) i hpos₀ ∈ U at hg₀
        rwa [coordG_milnorAct x₀.1 h₀ i hpos_x0] at hg₀
      have hnhds : (coordG x₀.1 i hpos_x0, h₀) ∈ (fun p : G × G => p.1 * p.2) ⁻¹' U := hg_x0
      have hopen_pre : IsOpen ((fun p : G × G => p.1 * p.2) ⁻¹' U) := hU.preimage hmul
      rcases isOpen_prod_iff.mp hopen_pre _ _ hnhds with ⟨W₁, W₂, hW₁, hW₂, hmem₁, hmem₂, hsub⟩
      let B₁ : Set (EGStage G n) :=
        stageIncl G n ⁻¹' {z : MilnorEG G | ∃ hpos : 0 < (coordT z i : ℝ), coordG z i hpos ∈ W₁}
      have hB₁_open : @IsOpen _ (stageJoinTop G n) B₁ :=
        @Continuous.isOpen_preimage _ _ (stageJoinTop G n) (milnorStrongTop G) _
          (stageIncl_continuous_strong G n) _ (milnorStrongTop_isOpen_cyl G i W₁ hW₁)
      refine ⟨B₁ ×ˢ W₂, ?_, hB₁_open.prod hW₂, ⟨⟨hpos_x0, hmem₁⟩, hmem₂⟩⟩
      rintro ⟨x, h⟩ ⟨⟨hpos_x, hxW₁⟩, hhW₂⟩
      refine ⟨by change 0 < (coordT (milnorAct x.1 h) i : ℝ); rw [coordT_milnorAct]; exact hpos_x, ?_⟩
      change coordG (milnorAct x.1 h) i _ ∈ U
      rw [coordG_milnorAct x.1 h i hpos_x]
      exact hsub (Set.mk_mem_prod hxW₁ hhW₂)
  have hret :
      @Continuous _ _ (@instTopologicalSpaceProd _ _ (stageJoinTop G n) inferInstance)
        (TopologicalSpace.induced (stageIncl G n) (milnorStrongTop G))
        (fun p : EGStage G n × G => stageAct n p.1 p.2) :=
    continuous_induced_rng.mpr hcont_strong
  rw [stageIncl_induced_strong G n] at hret
  exact hret

private lemma milnorAct_continuous_colim (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] (hmul : Continuous (fun p : G × G => p.1 * p.2)) (h : G) :
    @Continuous _ _ (milnorDirectLimitTop G) (milnorDirectLimitTop G) (fun x => milnorAct x h) := by
  let _ := milnorDirectLimitTop G
  rw [continuous_iSup_dom]
  intro n
  rw [continuous_coinduced_dom]
  have hcomp : (fun x => milnorAct x h) ∘ stageIncl G n =
      stageIncl G n ∘ (fun x : EGStage G n => stageAct n x h) := rfl
  rw [hcomp]
  let _ := stageJoinTop G n
  have hact_h : @Continuous _ _ (stageJoinTop G n) (stageJoinTop G n)
      (fun x : EGStage G n => stageAct n x h) :=
    (stageAct_continuous G hmul n).comp (Continuous.prodMk continuous_id continuous_const)
  exact (stageIncl_continuous_colim G n).comp hact_h

end OMA.P_mo_487516

/-! ## Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_487516.main := by
  open OMA.S_mo_487516 OMA.P_mo_487516 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Finite join stages E_G^n are compact Hausdorff and E_G^n ↪ E_G^{n+1} is a closed embedding
    intro G _ _ _ n
    exact ⟨stageJoinTop_compact G n,
      stageJoinTop_t2 G n,
      stageStep_continuous G n,
      stageStep_injective G n,
      stageStep_isClosed_range G n,
      stageStep_induced G n⟩
  · -- Part 2: Exact comparison of Milnor's strong (= Dold/tom Dieck coarsest) and direct limit topologies
    intro G _ _ _
    exact ⟨milnorStrongTop_coarsest G,
      milnorStrongTop_continuous_coordT G,
      milnorStrongTop_isOpen_cyl G,
      milnorDirectLimitTop_le_strong G,
      fun n => ⟨stageIncl_induced_strong G n, stageIncl_induced_colim G n⟩,
      milnorDirectLimitTop_ne_strong G⟩
  · -- Part 3: (EG, τ_colim) is Hausdorff, σ-compact, normal, and regular; (EG, τ_strong) is Hausdorff and σ-compact
    intro G _ _ _
    exact ⟨milnorDirectLimitTop_t2 G,
      milnorDirectLimitTop_sigmaCompact G,
      milnorDirectLimitTop_normal G,
      milnorDirectLimitTop_regular G,
      milnorStrongTop_t2 G,
      milnorStrongTop_sigmaCompact G⟩
  · -- Part 4: Free right G-action and continuity for compact Hausdorff topological groups
    intro G _ _ _ _ hmul
    exact ⟨milnorAct_one,
      milnorAct_mul,
      milnorAct_free,
      fun h => ⟨milnorAct_continuous_strong G hmul h, milnorAct_continuous_colim G hmul h⟩,
      fun n => stageAct_continuous G hmul n⟩
