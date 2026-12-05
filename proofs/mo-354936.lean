import OMAStatements.S_mo_354936

namespace OMA.P_mo_354936

open OMA.S_mo_354936 Finset

/-- Criterion for partitioning a set `A` of cardinality `n + m` into evaluation tuples `(u, v)`
making `P` and `Q` simultaneously vanish or simultaneously nonvanish via Hall's marriage theorem. -/
theorem solution_main : type_of% @OMA.S_mo_354936.main := by
  intro p q n m _ _ _ A hA P Q vanish
  constructor
  · rintro ⟨d, hP, hQ⟩
    refine ⟨fun i => ((d (.inl i)).val : ZMod p),
      fun j => ((d (.inr j)).val : ZMod q), hP, hQ, ?_⟩
    intro S
    rw [← Finset.card_image_of_injective S d.injective]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, ?_⟩
    simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and]
    cases i <;> rfl
  · rintro ⟨u, v, hP, hQ, hhall⟩
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (choices A u v)).mp hhall
    have hcard : Fintype.card (Fin n ⊕ Fin m) = Fintype.card A := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hA]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
    let d : (Fin n ⊕ Fin m) ≃ A := Equiv.ofBijective f hbij
    have hd_l : (fun i => ((d (.inl i)).val : ZMod p)) = u := by
      classical
      funext i
      have hmem := hfmem (.inl i)
      dsimp only [choices] at hmem
      erw [Finset.mem_filter] at hmem
      exact hmem.2
    have hd_r : (fun j => ((d (.inr j)).val : ZMod q)) = v := by
      classical
      funext j
      have hmem := hfmem (.inr j)
      dsimp only [choices] at hmem
      erw [Finset.mem_filter] at hmem
      exact hmem.2
    refine ⟨d, ?_, ?_⟩
    · rwa [hd_l]
    · rwa [hd_r]

end OMA.P_mo_354936

theorem OMA.solution : type_of% @OMA.S_mo_354936.main :=
  OMA.P_mo_354936.solution_main
