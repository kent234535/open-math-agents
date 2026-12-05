import OMAStatements.S_mo_451314

/-!
# Proof for MO 451314

In any complete Boolean algebra `L`:
- `(→)`: Given a pairwise disjoint subset `A ⊆ L \ {⊥}`, take a countable `C ⊆ A` with
  `sSup C = sSup A`. Any `a ∈ A \ C` would satisfy `a ⊓ sSup C = ⨆ c ∈ C, a ⊓ c = ⊥`
  while `a ≤ sSup A = sSup C`, forcing `a = ⊥`, contradiction; hence `A ⊆ C` is countable.
- `(←)`: Assuming the countable chain condition (`CCC`), for any `S : Set L`, Zorn's lemma
  produces a maximal pairwise disjoint subset `A` of nonzero elements each bounded above
  by some `s ∈ S`. By `CCC`, `A` is countable, and picking one upper bound `u a ∈ S` for each
  `a ∈ A` gives a countable `C ⊆ S`. If `¬ (sSup S ≤ sSup C)`, then `(sSup S) ⊓ (sSup C)ᶜ ≠ ⊥`,
  yielding `s ∈ S` with `x = s ⊓ (sSup C)ᶜ ≠ ⊥` disjoint from every `a ∈ A`, contradicting
  maximality of `A`. Duality `x ↦ xᶜ` on `compl '' S` transfers the result to `sInf`.
-/

open Set

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro hS A hbot hpd
    obtain ⟨C, hCA, hCc, hCsup⟩ := (hS A).1
    have hAC : A ⊆ C := by
      intro a ha
      by_contra haC
      have hdisj : a ⊓ sSup C = ⊥ := by
        rw [inf_sSup_eq]
        refine iSup₂_eq_bot.mpr fun c hc => ?_
        have hca : a ≠ c := fun heq => haC (heq ▸ hc)
        exact (hpd ha (hCA hc) hca).eq_bot
      have hle : a ≤ sSup C := hCsup ▸ le_sSup ha
      have ha_bot : a = ⊥ := by
        simpa [inf_eq_left.mpr hle] using hdisj
      exact hbot (ha_bot ▸ ha)
    exact hCc.mono hAC
  · intro hccc
    have hsup : ∀ S : Set L, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
      intro S
      let P : Set (Set L) :=
        { A | (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s }
      obtain ⟨A, hA_mem, hA_max⟩ := zorn_subset P (by
        intro c hcP hchain
        refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun A hAc => subset_sUnion_of_mem hAc⟩
        · rintro ⟨A, hAc, hbot⟩
          exact (hcP hAc).1 hbot
        · intro x hx y hy hne
          rcases hx with ⟨Ax, hAx, hxAx⟩
          rcases hy with ⟨Ay, hAy, hyAy⟩
          rcases hchain.total hAx hAy with hxy | hyx
          · exact (hcP hAy).2.1 (hxy hxAx) hyAy hne
          · exact (hcP hAx).2.1 hxAx (hyx hyAy) hne
        · rintro x ⟨Ax, hAx, hxAx⟩
          exact (hcP hAx).2.2 x hxAx)
      have hA_cnt : A.Countable := hccc A hA_mem.1 hA_mem.2.1
      choose u huS hau using fun a (ha : a ∈ A) => hA_mem.2.2 a ha
      let C : Set L := Set.range (fun a : A => u a.1 a.2)
      have hCS : C ⊆ S := by
        rintro _ ⟨⟨a, ha⟩, rfl⟩
        exact huS a ha
      have hC_cnt : C.Countable := by
        have : Countable A := hA_cnt.to_subtype
        exact Set.countable_range _
      refine ⟨C, hCS, hC_cnt, le_antisymm (sSup_le_sSup hCS) ?_⟩
      by_contra hnot
      have hpos : sSup S ⊓ (sSup C)ᶜ ≠ ⊥ := by
        intro hbot
        apply hnot
        calc
          sSup S = sSup S ⊓ (sSup C ⊔ (sSup C)ᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
          _ = (sSup S ⊓ sSup C) ⊔ (sSup S ⊓ (sSup C)ᶜ) := inf_sup_left _ _ _
          _ = sSup S ⊓ sSup C := by rw [hbot, sup_bot_eq]
          _ ≤ sSup C := inf_le_right
      rw [sSup_inf_eq] at hpos
      have hex : ∃ s ∈ S, s ⊓ (sSup C)ᶜ ≠ ⊥ := by
        by_contra hall
        push Not at hall
        apply hpos
        exact iSup₂_eq_bot.mpr hall
      obtain ⟨s, hsS, hxne⟩ := hex
      let x : L := s ⊓ (sSup C)ᶜ
      have hx_bot : x ≠ ⊥ := hxne
      have hx_disj : ∀ a ∈ A, Disjoint a x := by
        intro a ha
        have hau_le : u a ha ≤ sSup C := le_sSup ⟨⟨a, ha⟩, rfl⟩
        have ha_le : a ≤ sSup C := (hau a ha).trans hau_le
        rw [disjoint_iff, ← le_bot_iff]
        calc
          a ⊓ x = (a ⊓ (sSup C)ᶜ) ⊓ s := by
            simp only [x]
            ac_rfl
          _ ≤ (sSup C ⊓ (sSup C)ᶜ) ⊓ s :=
            inf_le_inf_right s (inf_le_inf_right _ ha_le)
          _ = ⊥ := by simp
      have hxA : x ∉ A := by
        intro hxmem
        have hxx := (hx_disj x hxmem).eq_bot
        rw [inf_idem] at hxx
        exact hx_bot hxx
      have hinsP : insert x A ∈ P := by
        refine ⟨?_, ?_, ?_⟩
        · rintro (hbot | hbot)
          · exact hx_bot hbot.symm
          · exact hA_mem.1 hbot
        · intro y hy z hz hyz
          rcases hy with rfl | hyA
          · rcases hz with rfl | hzA
            · exact absurd rfl hyz
            · exact (hx_disj z hzA).symm
          · rcases hz with rfl | hzA
            · exact hx_disj y hyA
            · exact hA_mem.2.1 hyA hzA hyz
        · intro y hy
          rcases hy with rfl | hyA
          · exact ⟨s, hsS, inf_le_left⟩
          · exact hA_mem.2.2 y hyA
      exact hxA ((hA_max hinsP (subset_insert x A)) (mem_insert x A))
    intro S
    refine ⟨hsup S, ?_⟩
    let S' : Set L := (fun x : L => xᶜ) '' S
    obtain ⟨C', hC'S', hC'cnt, hC'sup⟩ := hsup S'
    let D : Set L := (fun y : L => yᶜ) '' C'
    have hDS : D ⊆ S := by
      rintro z ⟨y, hyC', rfl⟩
      obtain ⟨s, hsS, rfl⟩ := hC'S' hyC'
      simpa using hsS
    have hD_cnt : D.Countable := hC'cnt.image _
    have hD_compl : (fun x : L => xᶜ) '' D = C' := by
      ext y
      simp only [D, Set.mem_image]
      constructor
      · rintro ⟨z, ⟨w, hwC', rfl⟩, rfl⟩
        simpa using hwC'
      · intro hyC'
        exact ⟨yᶜ, ⟨y, hyC', rfl⟩, compl_compl y⟩
    have hDinf : sInf D = sInf S := by
      have h1 : (sInf D)ᶜ = sSup C' := by
        rw [compl_sInf, ← sSup_image, hD_compl]
      have h2 : (sInf S)ᶜ = sSup S' := by
        rw [compl_sInf, ← sSup_image]
      exact compl_inj_iff.mp (h1.trans (hC'sup.trans h2.symm))
    exact ⟨D, hDS, hD_cnt, hDinf⟩
