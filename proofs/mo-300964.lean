import OMAStatements.S_mo_300964

/-!
# Proof of MathOverflow 300964: Indestructible Lindelöfness and Suslin-tree / ccc forcing

Complete proof of `OMA.S_mo_300964.main`:
1. Covering hierarchy: `IsCompact` / `OMA.S_mo_300964.IsSigmaCompact` / `IsRothberger` → `IsMenger` → `IsLindelof`.
2. Continuous image preservation for `OMA.S_mo_300964.IsSigmaCompact`, `IsRothberger`, `IsMenger`, `IsLindelof`.
3. Hereditary Lindelöfness of second-countable spaces.
4. Forcing-name Lindelöfness preservation under any ccc forcing poset (including all Suslin trees)
   via Zorn's lemma for maximal antichains and countable bases.
-/

namespace MO300964Proof

open OMA.S_mo_300964
open scoped Classical

/-!
## Section 1: Covering Hierarchy (`Compact / σ-Compact / Rothberger → Menger → Lindelöf`)
-/

section CoveringHierarchy

private theorem compact_isMenger {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hK : IsCompact S) : IsMenger S := by
  intro U hU
  rcases hK.elim_finite_subcover_image (hU 0).1 (hU 0).2 with ⟨t, htU, htfin, htcov⟩
  refine ⟨fun n => if n = 0 then htfin.toFinset else ∅, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      intro V hV
      exact htU ((Set.Finite.mem_toFinset htfin).mp hV)
    · simp only [hn, ite_false, Finset.coe_empty]
      exact Set.empty_subset _
  · intro y hy
    rcases Set.mem_iUnion₂.mp (htcov hy) with ⟨V, hVt, hyV⟩
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simp only [ite_true]
    exact Set.mem_iUnion₂.mpr ⟨V, (Set.Finite.mem_toFinset htfin).mpr hVt, hyV⟩

private theorem sigmaCompact_isMenger {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hSC : OMA.S_mo_300964.IsSigmaCompact S) : IsMenger S := by
  rcases hSC with ⟨K, hK, rfl⟩
  intro U hU
  have hex : ∀ n : ℕ, ∃ F : Finset (Set Y),
      (F : Set (Set Y)) ⊆ U n ∧ K n ⊆ ⋃ V ∈ F, V := by
    intro n
    have hKn_cov : K n ⊆ ⋃ V ∈ U n, V :=
      Set.Subset.trans (Set.subset_iUnion K n) (hU n).2
    rcases (hK n).elim_finite_subcover_image (hU n).1 hKn_cov with ⟨t, htU, htfin, htcov⟩
    refine ⟨htfin.toFinset, ?_, ?_⟩
    · intro V hV
      exact htU ((Set.Finite.mem_toFinset htfin).mp hV)
    · intro y hy
      rcases Set.mem_iUnion₂.mp (htcov hy) with ⟨V, hVt, hyV⟩
      exact Set.mem_iUnion₂.mpr ⟨V, (Set.Finite.mem_toFinset htfin).mpr hVt, hyV⟩
  refine ⟨fun n => Classical.choose (hex n), fun n => (Classical.choose_spec (hex n)).1, ?_⟩
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
  exact Set.mem_iUnion.mpr ⟨n, (Classical.choose_spec (hex n)).2 hyn⟩

private theorem rothberger_isMenger {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hR : IsRothberger S) : IsMenger S := by
  intro U hU
  rcases hR U hU with ⟨V, hVmem, hVcov⟩
  refine ⟨fun n => {V n}, ?_, ?_⟩
  · intro n W hW
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hW
    rw [hW]
    exact hVmem n
  · intro y hy
    rcases Set.mem_iUnion.mp (hVcov hy) with ⟨n, hyn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨V n, Finset.mem_singleton_self _, hyn⟩

private theorem menger_isLindelof {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hM : IsMenger S) : IsLindelof S := by
  rw [isLindelof_iff_countable_subcover]
  intro ι U hUo hUcov
  let 𝒰 : ℕ → Set (Set Y) := fun _ => Set.range U
  have h𝒰 : ∀ n : ℕ, (∀ V ∈ 𝒰 n, IsOpen V) ∧ S ⊆ ⋃ V ∈ 𝒰 n, V := by
    intro _
    refine ⟨?_, ?_⟩
    · rintro V ⟨i, rfl⟩
      exact hUo i
    · intro y hy
      rcases Set.mem_iUnion.mp (hUcov hy) with ⟨i, hyi⟩
      exact Set.mem_iUnion₂.mpr ⟨U i, ⟨i, rfl⟩, hyi⟩
  rcases hM 𝒰 h𝒰 with ⟨F, hFsub, hFcov⟩
  let pick (n : ℕ) (V : { W : Set Y // W ∈ F n }) : ι :=
    Classical.choose (hFsub n V.2)
  let t : Set ι := ⋃ n : ℕ, ⋃ V : { W : Set Y // W ∈ F n }, {pick n V}
  have ht_cnt : t.Countable := by
    refine Set.countable_iUnion fun n => ?_
    have : Finite { W : Set Y // W ∈ F n } := (F n).finite_toSet.to_subtype
    exact Set.countable_iUnion fun _ => Set.countable_singleton _
  refine ⟨t, ht_cnt, ?_⟩
  intro y hy
  rcases Set.mem_iUnion.mp (hFcov hy) with ⟨n, hyn⟩
  rcases Set.mem_iUnion₂.mp hyn with ⟨V, hVF, hyV⟩
  refine Set.mem_iUnion₂.mpr ⟨pick n ⟨V, hVF⟩, ?_, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨V, hVF⟩, Set.mem_singleton _⟩⟩
  · have hpick : U (pick n ⟨V, hVF⟩) = V := Classical.choose_spec (hFsub n hVF)
    rw [hpick]
    exact hyV

end CoveringHierarchy

/-!
## Section 2: Continuous Image Preservation
-/

section ContinuousPreservation

private theorem sigmaCompact_image {X Y : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (hf : Continuous f) (hSC : OMA.S_mo_300964.IsSigmaCompact S) :
    OMA.S_mo_300964.IsSigmaCompact (f '' S) := by
  rcases hSC with ⟨K, hK, rfl⟩
  exact ⟨fun n => f '' K n, fun n => (hK n).image hf, Set.image_iUnion⟩

private theorem rothberger_image {X Y : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (hf : Continuous f) (hR : IsRothberger S) :
    IsRothberger (f '' S) := by
  intro U hU
  let U' : ℕ → Set (Set X) := fun n => (fun V => f ⁻¹' V) '' U n
  have hU' : ∀ n : ℕ, (∀ W ∈ U' n, IsOpen W) ∧ S ⊆ ⋃ W ∈ U' n, W := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro W ⟨V, hVU, rfl⟩
      exact ((hU n).1 V hVU).preimage hf
    · intro x hx
      rcases Set.mem_iUnion₂.mp ((hU n).2 ⟨x, hx, rfl⟩) with ⟨V, hVU, hfxV⟩
      exact Set.mem_iUnion₂.mpr ⟨f ⁻¹' V, ⟨V, hVU, rfl⟩, hfxV⟩
  rcases hR U' hU' with ⟨W, hWmem, hWcov⟩
  refine ⟨fun n => Classical.choose (hWmem n),
    fun n => (Classical.choose_spec (hWmem n)).1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases Set.mem_iUnion.mp (hWcov hx) with ⟨n, hxn⟩
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  have heq : f ⁻¹' Classical.choose (hWmem n) = W n := (Classical.choose_spec (hWmem n)).2
  rw [← heq] at hxn
  exact hxn

private theorem menger_image {X Y : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (hf : Continuous f) (hM : IsMenger S) :
    IsMenger (f '' S) := by
  intro U hU
  let U' : ℕ → Set (Set X) := fun n => (fun V => f ⁻¹' V) '' U n
  have hU' : ∀ n : ℕ, (∀ W ∈ U' n, IsOpen W) ∧ S ⊆ ⋃ W ∈ U' n, W := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro W ⟨V, hVU, rfl⟩
      exact ((hU n).1 V hVU).preimage hf
    · intro x hx
      rcases Set.mem_iUnion₂.mp ((hU n).2 ⟨x, hx, rfl⟩) with ⟨V, hVU, hfxV⟩
      exact Set.mem_iUnion₂.mpr ⟨f ⁻¹' V, ⟨V, hVU, rfl⟩, hfxV⟩
  rcases hM U' hU' with ⟨F', hF'sub, hF'cov⟩
  let liftSet (n : ℕ) (W : Set X) : Set Y :=
    if h : W ∈ U' n then Classical.choose h else ∅
  refine ⟨fun n => (F' n).image (liftSet n), ?_, ?_⟩
  · intro n V hV
    rcases Finset.mem_image.mp hV with ⟨W, hWF, rfl⟩
    have hWU : W ∈ U' n := hF'sub n hWF
    simp only [liftSet, dif_pos hWU]
    exact (Classical.choose_spec hWU).1
  · rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion.mp (hF'cov hx) with ⟨n, hxn⟩
    rcases Set.mem_iUnion₂.mp hxn with ⟨W, hWF, hxW⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨liftSet n W, Finset.mem_image_of_mem _ hWF, ?_⟩
    have hWU : W ∈ U' n := hF'sub n hWF
    simp only [liftSet, dif_pos hWU]
    have heq : f ⁻¹' Classical.choose hWU = W := (Classical.choose_spec hWU).2
    rw [← heq] at hxW
    exact hxW

end ContinuousPreservation

/-!
## Section 3: Hereditary Lindelöfness of Second-Countable Spaces
-/

section HereditaryLindelof

private theorem secondCountable_isLindelof {Y : Type 0} [TopologicalSpace Y]
    [SecondCountableTopology Y] (S : Set Y) : IsLindelof S := by
  rw [isLindelof_iff_countable_subcover]
  intro ι U hUo hUcov
  rcases TopologicalSpace.exists_countable_basis Y with ⟨ℬ, hℬcnt, _, hℬbasis⟩
  let good : Set (Set Y) := { B ∈ ℬ | ∃ i : ι, B ⊆ U i }
  have hgood_cnt : good.Countable := hℬcnt.mono fun _ h => h.1
  let pick (B : good) : ι := Classical.choose B.2.2
  let t : Set ι := Set.range pick
  have : Countable good := hgood_cnt.to_subtype
  refine ⟨t, Set.countable_range pick, ?_⟩
  intro y hy
  rcases Set.mem_iUnion.mp (hUcov hy) with ⟨i, hyi⟩
  rcases hℬbasis.exists_subset_of_mem_open hyi (hUo i) with ⟨B, hBℬ, hyB, hBU⟩
  have hBgood : B ∈ good := ⟨hBℬ, ⟨i, hBU⟩⟩
  refine Set.mem_iUnion₂.mpr ⟨pick ⟨B, hBgood⟩, ⟨⟨B, hBgood⟩, rfl⟩, ?_⟩
  exact Classical.choose_spec hBgood.2 hyB

end HereditaryLindelof

/-!
## Section 4: Suslin-Tree / ccc Forcing Preservation of Lindelöfness
-/

section ForcingPreservation

private theorem exists_maximal_antichain_subset {T : Type 0} [Preorder T] (D : Set T) :
    ∃ A : Set T, A ⊆ D ∧ IsForcingAntichain A ∧
      ∀ p ∈ D, ∃ q ∈ A, ∃ r : T, r ≤ p ∧ r ≤ q := by
  let 𝒜 : Set (Set T) := { A : Set T | A ⊆ D ∧ IsForcingAntichain A }
  have hzorn : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro p hp
      rcases Set.mem_sUnion.mp hp with ⟨s, hsc, hps⟩
      exact (hc hsc).1 hps
    · intro p hp q hq hpq
      rcases Set.mem_sUnion.mp hp with ⟨s₁, hs₁, hp₁⟩
      rcases Set.mem_sUnion.mp hq with ⟨s₂, hs₂, hq₂⟩
      rcases hchain.total hs₁ hs₂ with hsub | hsub
      · exact (hc hs₂).2 p (hsub hp₁) q hq₂ hpq
      · exact (hc hs₁).2 p hp₁ q (hsub hq₂) hpq
  rcases zorn_subset 𝒜 hzorn with ⟨A, hA_mem, hA_max⟩
  refine ⟨A, hA_mem.1, hA_mem.2, fun p hpD => ?_⟩
  by_contra hnone
  push Not at hnone
  have hins_mem : insert p A ∈ 𝒜 := by
    refine ⟨Set.insert_subset hpD hA_mem.1, ?_⟩
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxA
    · rcases Set.mem_insert_iff.mp hy with rfl | hyA
      · exact (hxy rfl).elim
      · rintro ⟨r, hrp, hry⟩
        exact hnone y hyA r hrp hry
    · rcases Set.mem_insert_iff.mp hy with rfl | hyA
      · rintro ⟨r, hrx, hrp⟩
        exact hnone x hxA r hrp hrx
      · exact hA_mem.2 x hxA y hyA hxy
  have hsub : insert p A ⊆ A := hA_max hins_mem (Set.subset_insert p A)
  have hpA : p ∈ A := hsub (Set.mem_insert p A)
  exact hnone p hpA p (le_refl p) (le_refl p)

private theorem ccc_forcing_lindelof_preservation
    (T : Type 0) [Preorder T] (Y : Type 0) [TopologicalSpace Y] [SecondCountableTopology Y]
    (S : Set Y) (ι : Type 0) (V : ι → Set Y) (cond : ι → T)
    (hccc : HasCCC T) (hVo : ∀ i : ι, IsOpen (V i))
    (hdense : ∀ y ∈ S, ∀ q : T, ∃ p : T, p ≤ q ∧ ∃ i : ι, p ≤ cond i ∧ y ∈ V i) :
    ∃ J : Set ι, J.Countable ∧
      ∀ y ∈ S, ∀ q : T, ∃ r : T, r ≤ q ∧ ∃ j ∈ J, r ≤ cond j ∧ y ∈ V j := by
  rcases TopologicalSpace.exists_countable_basis Y with ⟨ℬ, hℬcnt, _, hℬbasis⟩
  let D (B : Set Y) : Set T := { p : T | ∃ i : ι, p ≤ cond i ∧ B ⊆ V i }
  let A (B : Set Y) : Set T := Classical.choose (exists_maximal_antichain_subset (D B))
  have hA_sub : ∀ B : Set Y, A B ⊆ D B :=
    fun B => (Classical.choose_spec (exists_maximal_antichain_subset (D B))).1
  have hA_anti : ∀ B : Set Y, IsForcingAntichain (A B) :=
    fun B => (Classical.choose_spec (exists_maximal_antichain_subset (D B))).2.1
  have hA_max : ∀ (B : Set Y) (p : T), p ∈ D B → ∃ q ∈ A B, ∃ r : T, r ≤ p ∧ r ≤ q :=
    fun B => (Classical.choose_spec (exists_maximal_antichain_subset (D B))).2.2
  let J : Set ι := ⋃ B ∈ ℬ, ⋃ (p : T) (hp : p ∈ A B), {Classical.choose (hA_sub B hp)}
  have hJ_cnt : J.Countable := by
    refine hℬcnt.biUnion fun B _ => ?_
    refine (hccc (A B) (hA_anti B)).biUnion fun p _ => ?_
    exact Set.countable_singleton _
  refine ⟨J, hJ_cnt, fun y hy q => ?_⟩
  rcases hdense y hy q with ⟨p, hpq, i, hpci, hyVi⟩
  rcases hℬbasis.exists_subset_of_mem_open hyVi (hVo i) with ⟨B, hBℬ, hyB, hBVi⟩
  have hpDB : p ∈ D B := ⟨i, hpci, hBVi⟩
  rcases hA_max B p hpDB with ⟨p', hp'A, r, hrp, hrp'⟩
  let j : ι := Classical.choose (hA_sub B hp'A)
  have hj_spec : p' ≤ cond j ∧ B ⊆ V j := Classical.choose_spec (hA_sub B hp'A)
  have hjJ : j ∈ J :=
    Set.mem_iUnion₂.mpr ⟨B, hBℬ, Set.mem_iUnion₂.mpr ⟨p', hp'A, Set.mem_singleton _⟩⟩
  exact ⟨r, le_trans hrp hpq, j, hjJ, le_trans hrp' hj_spec.1, hj_spec.2 hyB⟩

end ForcingPreservation

end MO300964Proof

/-- Complete proof of `OMA.S_mo_300964.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_300964.main :=
  ⟨fun _ _ _ =>
     ⟨MO300964Proof.compact_isMenger,
      MO300964Proof.sigmaCompact_isMenger,
      MO300964Proof.rothberger_isMenger,
      MO300964Proof.menger_isLindelof⟩,
   fun _ _ _ _ _ _ hf =>
     ⟨MO300964Proof.sigmaCompact_image hf,
      MO300964Proof.rothberger_image hf,
      MO300964Proof.menger_image hf,
      fun hs => hs.image hf⟩,
   fun _ _ _ S => MO300964Proof.secondCountable_isLindelof S,
   MO300964Proof.ccc_forcing_lindelof_preservation⟩
