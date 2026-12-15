import OMAStatements.S_mo_467747

namespace OMA.P_mo_467747

open OMA.S_mo_467747

/-! ### Helper Lemmas -/

private def mkUltrafilter {I : Type} (F : Filter I) (hne : F.NeBot)
    (hcompl : ∀ A : Set I, A ∈ F ∨ Aᶜ ∈ F) : Ultrafilter I :=
  { toFilter := F
    neBot' := hne
    le_of_le := by
      intro G hG hGF A hAG
      rcases hcompl A with hAF | hAcF
      · exact hAF
      · exfalso
        have hAcG : Aᶜ ∈ G := hGF hAcF
        have hemp : (∅ : Set I) ∈ G := by
          rw [← Set.inter_compl_self A]
          exact Filter.inter_mem hAG hAcG
        exact hG.ne (Filter.empty_mem_iff_bot.mp hemp) }

private lemma blassMapFilter_incl {I : Type} (F : Filter I) (A : Set I) :
    blassMapFilter (blassIncl F A) = F ⊓ Filter.principal A := by
  change Filter.map (Subtype.val : A → I) (F.comap Subtype.val) = F ⊓ Filter.principal A
  rw [Filter.map_comap, Subtype.range_coe]

private lemma isBlassCover_incl_of_mem {I : Type} {F : Filter I} {A : Set I} (hA : A ∈ F) :
    IsBlassCover F (fun _ : Fin 1 => blassIncl F A) := by
  intro B hB
  have h1 : B ∈ blassMapFilter (blassIncl F A) := by
    have hle : blassMapFilter (blassIncl F A) ≤ ⨆ _ : Fin 1, blassMapFilter (blassIncl F A) :=
      le_iSup (fun _ : Fin 1 => blassMapFilter (blassIncl F A)) (0 : Fin 1)
    exact hle hB
  rw [blassMapFilter_incl, inf_eq_left.mpr (Filter.le_principal_iff.mpr hA)] at h1
  exact h1

private lemma isBlassCover_empty_bot {I : Type} :
    IsBlassCover (⊥ : Filter I)
      (I := fun k : Fin 0 => Fin.elim0 k)
      (F := fun k : Fin 0 => Fin.elim0 k)
      (fun k : Fin 0 => Fin.elim0 k) :=
  bot_le

/-! ### Part 1: No Representable Point Exists (Cantor Diagonal Proper Filter) -/

private lemma cantor_list_escape (U : Type) (l : List (U → Set (ℕ × U))) :
    ∃ S : Set (ℕ × U), ∀ f ∈ l, S ∉ Set.range f := by
  refine ⟨{ p : ℕ × U | ∃ h : p.1 < l.length, p ∉ l[p.1] p.2 }, ?_⟩
  intro f hf hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨u, hu⟩ := hmem
  have heq : ((i, u) ∈ l[i] u) ↔
      ((i, u) ∈ ({ p : ℕ × U | ∃ h : p.1 < l.length, p ∉ l[p.1] p.2 } : Set (ℕ × U))) := by
    rw [hu]
  simp only [Set.mem_ofPred_eq] at heq
  by_cases h : (i, u) ∈ l[i] u
  · obtain ⟨_, hnot⟩ := heq.mp h
    exact hnot h
  · exact h (heq.mpr ⟨hi, h⟩)

private lemma finite_subset_list_rep (U : Type)
    {t : Set (Set (Set (ℕ × U)))} (ht : t.Finite)
    (hsub : t ⊆ { T : Set (Set (ℕ × U)) | ∃ f : U → Set (ℕ × U), T = (Set.range f)ᶜ }) :
    ∃ l : List (U → Set (ℕ × U)), ∀ T ∈ t, ∃ f ∈ l, T = (Set.range f)ᶜ := by
  revert hsub
  refine Set.Finite.induction_on (s := t) ht ?_ ?_
  · intro _
    exact ⟨[], fun _ h => False.elim h⟩
  · intro a s _ _ ih hsub'
    obtain ⟨f, hf⟩ := hsub' (Set.mem_insert a s)
    obtain ⟨l, hl⟩ := ih (Set.Subset.trans (Set.subset_insert a s) hsub')
    refine ⟨f :: l, ?_⟩
    intro T hT
    rcases Set.mem_insert_iff.mp hT with rfl | hTs
    · exact ⟨f, List.mem_cons_self, hf⟩
    · obtain ⟨g, hg, hTg⟩ := hl T hTs
      exact ⟨g, List.mem_cons_of_mem f hg, hTg⟩

private theorem part1_no_representable_point (U : Type) (F₀ : Filter U) :
    ¬ IsBlassPoint (fun F => BlassHom F₀ F) (fun g h => blassComp g h) := by
  intro hpt
  by_cases hbot : F₀ = ⊥
  · subst hbot
    obtain ⟨k, _, _⟩ := hpt.2.2.2
      (I := fun k : Fin 0 => Fin.elim0 k)
      (F := fun k : Fin 0 => Fin.elim0 k)
      (fun k : Fin 0 => Fin.elim0 k)
      isBlassCover_empty_bot
      (blassId (⊥ : Filter U))
    exact Fin.elim0 k
  · have hne : F₀.NeBot := Filter.neBot_iff.mpr hbot
    let I : Type := Set (ℕ × U)
    let gen : Set (Set I) := { T : Set I | ∃ f : U → I, T = (Set.range f)ᶜ }
    let G : Filter I := Filter.generate gen
    have hG_neBot : G.NeBot := by
      rw [Filter.neBot_iff]
      intro hGbot
      have hemp : (∅ : Set I) ∈ G := by rw [hGbot]; exact Filter.mem_bot
      rw [Filter.mem_generate_iff] at hemp
      obtain ⟨t, htsub, htfin, htsub_empty⟩ := hemp
      obtain ⟨l, hl⟩ := finite_subset_list_rep U htfin htsub
      obtain ⟨S, hS⟩ := cantor_list_escape U l
      have hSin : S ∈ ⋂₀ t := by
        intro T hT
        obtain ⟨f, hf, rfl⟩ := hl T hT
        exact hS f hf
      exact htsub_empty hSin
    let bang : BlassHom G (⊤ : Filter PUnit) :=
      Quotient.mk (BlassSetoid G (⊤ : Filter PUnit)) ⟨fun _ => PUnit.unit, Filter.tendsto_top⟩
    have hcover : IsBlassCover (⊤ : Filter PUnit) (fun _ : Fin 1 => bang) := by
      intro B hB
      have h1 : B ∈ blassMapFilter bang := by
        have hle : blassMapFilter bang ≤ ⨆ _ : Fin 1, blassMapFilter bang :=
          le_iSup (fun _ : Fin 1 => blassMapFilter bang) (0 : Fin 1)
        exact hle hB
      change (fun _ : I => PUnit.unit) ⁻¹' B ∈ G at h1
      rw [Filter.mem_top]
      ext x
      cases x
      simp only [Set.mem_univ, iff_true]
      by_contra hnot
      have hpre : (fun _ : I => PUnit.unit) ⁻¹' B = ∅ := by
        ext i
        simp [hnot]
      rw [hpre] at h1
      exact hG_neBot.ne (Filter.empty_mem_iff_bot.mp h1)
    let y : BlassHom F₀ (⊤ : Filter PUnit) :=
      Quotient.mk (BlassSetoid F₀ (⊤ : Filter PUnit)) ⟨fun _ => PUnit.unit, Filter.tendsto_top⟩
    obtain ⟨_, x, _⟩ := hpt.2.2.2 (fun _ : Fin 1 => bang) hcover y
    refine Quotient.inductionOn x (fun f => ?_)
    have hmemG : (Set.range f.1)ᶜ ∈ G := Filter.mem_generate_of_mem ⟨f.1, rfl⟩
    have hmemF : f.1 ⁻¹' (Set.range f.1)ᶜ ∈ F₀ := f.2 hmemG
    have hpre_empty : f.1 ⁻¹' (Set.range f.1)ᶜ = ∅ := by
      ext u
      simp
    rw [hpre_empty] at hmemF
    exact hne.ne (Filter.empty_mem_iff_bot.mp hmemF)

/-! ### Part 2: Representable Subset-Cover Points ↔ Ultrafilters -/

private theorem part2_representable_subset_cover_iff_ultrafilter (U : Type) (F₀ : Filter U) :
    ((IsEmpty (BlassHom F₀ (⊥ : Filter PUnit))) ∧
      (∀ (I : Type) (F : Filter I) (A : Set I) (h : BlassHom F₀ F),
        (∃ h₁ : BlassHom F₀ (F.comap (Subtype.val : A → I)),
          blassComp (blassIncl F A) h₁ = h) ∨
        (∃ h₂ : BlassHom F₀ (F.comap (Subtype.val : (Aᶜ : Set I) → I)),
          blassComp (blassIncl F Aᶜ) h₂ = h))) ↔
    ∃ u : Ultrafilter U, (u : Filter U) = F₀ := by
  constructor
  · rintro ⟨hemp, hbin⟩
    have hne : F₀.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      subst hbot
      exact hemp.false
        (Quotient.mk (BlassSetoid (⊥ : Filter U) (⊥ : Filter PUnit))
          ⟨fun _ => PUnit.unit, Filter.tendsto_bot⟩)
    have hcompl : ∀ A : Set U, A ∈ F₀ ∨ Aᶜ ∈ F₀ := by
      intro A
      rcases hbin U F₀ A (blassId F₀) with ⟨h₁, hh₁⟩ | ⟨h₂, hh₂⟩
      · left
        refine Quotient.inductionOn h₁ (fun f hf => ?_) hh₁
        have heq : (Subtype.val ∘ f.1) =ᶠ[F₀] id := Quotient.exact hf
        have hsub : { u : U | (f.1 u).1 = u } ⊆ A := by
          intro u hu
          rw [← hu]
          exact (f.1 u).2
        exact Filter.mem_of_superset heq hsub
      · right
        refine Quotient.inductionOn h₂ (fun f hf => ?_) hh₂
        have heq : (Subtype.val ∘ f.1) =ᶠ[F₀] id := Quotient.exact hf
        have hsub : { u : U | (f.1 u).1 = u } ⊆ Aᶜ := by
          intro u hu
          rw [← hu]
          exact (f.1 u).2
        exact Filter.mem_of_superset heq hsub
    exact ⟨mkUltrafilter F₀ hne hcompl, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨fun h => ?_⟩
      refine Quotient.inductionOn h (fun f => ?_)
      have hmem : f.1 ⁻¹' (∅ : Set PUnit) ∈ (u : Filter U) := f.2 Filter.mem_bot
      simp only [Set.preimage_empty] at hmem
      exact u.neBot.ne (Filter.empty_mem_iff_bot.mp hmem)
    · intro I F A h
      classical
      refine Quotient.inductionOn h (fun f => ?_)
      rcases Ultrafilter.mem_or_compl_mem u (f.1 ⁻¹' A) with hA | hAc
      · left
        have hnonempty : (f.1 ⁻¹' A).Nonempty := Filter.nonempty_of_mem hA
        obtain ⟨u₀, hu₀⟩ := hnonempty
        let a₀ : A := ⟨f.1 u₀, hu₀⟩
        let g : U → A := fun x => if hx : f.1 x ∈ A then ⟨f.1 x, hx⟩ else a₀
        have heq : (Subtype.val ∘ g) =ᶠ[(u : Filter U)] f.1 := by
          refine Filter.mem_of_superset hA ?_
          intro x hx
          have hx' : f.1 x ∈ A := hx
          change (g x).1 = f.1 x
          simp only [g, dif_pos hx']
        have hg_tendsto : Filter.Tendsto g (u : Filter U) (F.comap (Subtype.val : A → I)) := by
          rw [Filter.tendsto_comap_iff]
          exact f.2.congr' heq.symm
        exact ⟨Quotient.mk (BlassSetoid (u : Filter U) (F.comap Subtype.val)) ⟨g, hg_tendsto⟩,
          Quotient.sound heq⟩
      · right
        have hAc' : f.1 ⁻¹' Aᶜ ∈ (u : Filter U) := hAc
        have hnonempty : (f.1 ⁻¹' Aᶜ).Nonempty := Filter.nonempty_of_mem hAc'
        obtain ⟨u₀, hu₀⟩ := hnonempty
        let a₀ : (Aᶜ : Set I) := ⟨f.1 u₀, hu₀⟩
        let g : U → (Aᶜ : Set I) := fun x => if hx : f.1 x ∈ Aᶜ then ⟨f.1 x, hx⟩ else a₀
        have heq : (Subtype.val ∘ g) =ᶠ[(u : Filter U)] f.1 := by
          refine Filter.mem_of_superset hAc' ?_
          intro x hx
          have hx' : f.1 x ∈ Aᶜ := hx
          change (g x).1 = f.1 x
          simp only [g, dif_pos hx']
        have hg_tendsto :
            Filter.Tendsto g (u : Filter U) (F.comap (Subtype.val : (Aᶜ : Set I) → I)) := by
          rw [Filter.tendsto_comap_iff]
          exact f.2.congr' heq.symm
        exact ⟨Quotient.mk (BlassSetoid (u : Filter U) (F.comap Subtype.val)) ⟨g, hg_tendsto⟩,
          Quotient.sound heq⟩

/-! ### Part 3: Atomic Covering Topology on Ultrafilters (Awodey–Eliasson) -/

private lemma ultrafilter_single_arrow_cover {I J : Type} {F : Filter I} {u : Ultrafilter J}
    (hF : F.NeBot) (g : BlassHom F (u : Filter J)) :
    IsBlassCover (u : Filter J) (fun _ : Fin 1 => g) := by
  refine Quotient.inductionOn g (fun f => ?_)
  have hmap_neBot : (Filter.map f.1 F).NeBot := hF.map f.1
  have hle : Filter.map f.1 F ≤ (u : Filter J) := f.2
  have heq : Filter.map f.1 F = (u : Filter J) :=
    le_antisymm hle (u.le_of_le (Filter.map f.1 F) hmap_neBot hle)
  have htop : blassMapFilter (Quotient.mk (BlassSetoid F (u : Filter J)) f) = (u : Filter J) := heq
  intro B hB
  have hle1 : blassMapFilter (Quotient.mk (BlassSetoid F (u : Filter J)) f) ≤
      ⨆ _ : Fin 1, blassMapFilter (Quotient.mk (BlassSetoid F (u : Filter J)) f) :=
    le_iSup (fun _ : Fin 1 => blassMapFilter (Quotient.mk (BlassSetoid F (u : Filter J)) f))
      (0 : Fin 1)
  have h1 := hle1 hB
  rw [htop] at h1
  exact h1

private theorem part3_ultrafilter_atomic_topology (J : Type) (u : Ultrafilter J) :
    (∀ (I : Type) (F : Filter I), F.NeBot →
      ∀ g : BlassHom F (u : Filter J),
        IsBlassCover (u : Filter J) (fun _ : Fin 1 => g)) ∧
    (∀ (m : ℕ) (I : Fin m → Type) (F : ∀ k : Fin m, Filter (I k))
      (fs : ∀ k : Fin m, BlassHom (F k) (u : Filter J)),
      IsBlassCover (u : Filter J) fs →
      ∃ k : Fin m, (F k).NeBot ∧ IsBlassCover (u : Filter J) (fun _ : Fin 1 => fs k)) := by
  refine ⟨fun _ _ hF g => ultrafilter_single_arrow_cover hF g, ?_⟩
  intro m I F fs hcov
  have hex : ∃ k : Fin m, (F k).NeBot := by
    by_contra hall
    have hbot_all : ∀ k : Fin m, blassMapFilter (fs k) = ⊥ := by
      intro k
      have hFk : F k = ⊥ := Filter.not_neBot.mp (fun h => hall ⟨k, h⟩)
      refine Quotient.inductionOn (fs k) (fun f => ?_)
      change Filter.map f.1 (F k) = ⊥
      exact (congrArg (Filter.map f.1) hFk).trans Filter.map_bot
    have hsup : (⨆ k : Fin m, blassMapFilter (fs k)) = ⊥ := by
      simp [hbot_all]
    have hle : (u : Filter J) ≤ ⊥ := by
      rw [← hsup]
      exact hcov
    exact u.neBot.ne (le_bot_iff.mp hle)
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, ultrafilter_single_arrow_cover hk (fs k)⟩

/-! ### Part 4: Canonical Ultrafilter Extraction for Arbitrary Points -/

private theorem part4_point_extracts_ultrafilter
    (obj : ∀ {I : Type}, Filter I → Type)
    (map : ∀ {I J : Type} {F : Filter I} {G : Filter J}, BlassHom F G → obj F → obj G)
    (hpt : IsBlassPoint obj map)
    {I : Type} (F : Filter I) (x : obj F) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ F ∧
      ∀ A : Set I, A ∈ u ↔
        ∃ y : obj (F.comap (Subtype.val : A → I)), map (blassIncl F A) y = x := by
  let S : Set (Set I) :=
    { A : Set I | ∃ y : obj (F.comap (Subtype.val : A → I)), map (blassIncl F A) y = x }
  have hmem_of_F : ∀ A : Set I, A ∈ F → A ∈ S := by
    intro A hA
    obtain ⟨_, y, hy⟩ := hpt.2.2.2 (fun _ : Fin 1 => blassIncl F A) (isBlassCover_incl_of_mem hA) x
    exact ⟨y, hy⟩
  let Ux : Filter I :=
    { sets := S
      univ_sets := hmem_of_F Set.univ Filter.univ_mem
      sets_of_superset := by
        intro A B hA hAB
        obtain ⟨y, hy⟩ := hA
        let inc : BlassHom (F.comap (Subtype.val : A → I)) (F.comap (Subtype.val : B → I)) :=
          Quotient.mk (BlassSetoid _ _)
            ⟨Set.inclusion hAB, Filter.tendsto_comap_iff.mpr Filter.tendsto_comap⟩
        have hcomp : blassComp (blassIncl F B) inc = blassIncl F A := by
          apply Quotient.sound
          exact Filter.EventuallyEq.rfl
        refine ⟨map inc y, ?_⟩
        have h21 := hpt.2.1 (blassIncl F B) inc y
        dsimp only at h21
        rw [← h21, hcomp, hy]
      inter_sets := by
        intro A B hA hB
        exact hpt.2.2.1 A B x hA hB }
  have hUx_neBot : Ux.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set I) ∈ S := by
      change (∅ : Set I) ∈ Ux
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨y, _⟩ := hemp
    have hcomap_bot : F.comap (Subtype.val : (∅ : Set I) → I) = ⊥ := by
      rw [← Filter.empty_mem_iff_bot]
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      intro a _
      exact False.elim a.2
    have hcov0 : IsBlassCover (F.comap (Subtype.val : (∅ : Set I) → I))
        (I := fun k : Fin 0 => Fin.elim0 k)
        (F := fun k : Fin 0 => Fin.elim0 k)
        (fun k : Fin 0 => Fin.elim0 k) := by
      rw [hcomap_bot]
      exact bot_le
    obtain ⟨k, _, _⟩ := hpt.2.2.2
      (I := fun k : Fin 0 => Fin.elim0 k)
      (F := fun k : Fin 0 => Fin.elim0 k)
      (fun k : Fin 0 => Fin.elim0 k)
      hcov0 y
    exact Fin.elim0 k
  have hUx_compl : ∀ A : Set I, A ∈ Ux ∨ Aᶜ ∈ Ux := by
    intro A
    let Ik : Fin 2 → Type := fun k => Fin.cases (A : Type) (fun _ => (Aᶜ : Set I)) k
    let Fk : ∀ k : Fin 2, Filter (Ik k) :=
      fun k => Fin.cases (F.comap (Subtype.val : A → I))
        (fun _ => F.comap (Subtype.val : (Aᶜ : Set I) → I)) k
    let fs : ∀ k : Fin 2, BlassHom (Fk k) F :=
      fun k => Fin.cases (blassIncl F A) (fun _ => blassIncl F Aᶜ) k
    have hcov2 : IsBlassCover F fs := by
      intro B hB
      have h0 : B ∈ blassMapFilter (fs 0) :=
        (le_iSup (fun k : Fin 2 => blassMapFilter (fs k)) (0 : Fin 2)) hB
      have h1 : B ∈ blassMapFilter (fs 1) :=
        (le_iSup (fun k : Fin 2 => blassMapFilter (fs k)) (1 : Fin 2)) hB
      have h0' : B ∈ F ⊓ Filter.principal A := by
        change B ∈ blassMapFilter (blassIncl F A) at h0
        rwa [blassMapFilter_incl] at h0
      have h1' : B ∈ F ⊓ Filter.principal Aᶜ := by
        change B ∈ blassMapFilter (blassIncl F Aᶜ) at h1
        rwa [blassMapFilter_incl] at h1
      rw [Filter.mem_inf_principal] at h0' h1'
      refine Filter.mem_of_superset (Filter.inter_mem h0' h1') ?_
      intro i ⟨hi0, hi1⟩
      by_cases hi : i ∈ A
      · exact hi0 hi
      · exact hi1 hi
    obtain ⟨k, y, hy⟩ := hpt.2.2.2 fs hcov2 x
    rcases k with ⟨_ | _ | n, hn⟩
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
    · omega
  refine ⟨mkUltrafilter Ux hUx_neBot hUx_compl, fun A hA => hmem_of_F A hA, fun _ => Iff.rfl⟩

end OMA.P_mo_467747

theorem OMA.solution : type_of% @OMA.S_mo_467747.main :=
  ⟨OMA.P_mo_467747.part1_no_representable_point,
   OMA.P_mo_467747.part2_representable_subset_cover_iff_ultrafilter,
   OMA.P_mo_467747.part3_ultrafilter_atomic_topology,
   OMA.P_mo_467747.part4_point_extracts_ultrafilter⟩
