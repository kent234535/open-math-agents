import OMAStatements.S_mo_444845

open CategoryTheory OMA.S_mo_444845

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T T₁ T₂ u₁ u₂ hu₁ hu₂
    obtain ⟨f, hf⟩ := (hu₁ T₂).2 u₂
    obtain ⟨g, hg⟩ := (hu₂ T₁).2 u₁
    have hfg : f ≫ g = 𝟙 T₁ := (hu₁ T₁).1 <| by
      simp only [Functor.map_comp, ← Category.assoc, hf, hg, Functor.map_id, Category.comp_id]
    have hgf : g ≫ f = 𝟙 T₂ := (hu₂ T₂).1 <| by
      simp only [Functor.map_comp, ← Category.assoc, hg, hf, Functor.map_id, Category.comp_id]
    exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩
  · intro C D _ _ ι _ _ X A
    refine ⟨?_, ?_⟩
    · intro f g h
      apply ι.map_injective
      simpa using h
    · intro g
      obtain ⟨f, hf⟩ := ι.map_surjective g
      exact ⟨f, by simpa using hf⟩
  · intro C D _ _ L ι adj T A
    have heq : (fun f : L.obj T ⟶ A => adj.unit.app T ≫ ι.map f) = (adj.homEquiv T A) := by
      ext f
      exact (adj.homEquiv_unit T A f).symm
    rw [heq]
    exact (adj.homEquiv T A).bijective
  · intro C D _ _ ι T₁ T₂ P_C j₁ j₂ hPC T₁' T₂' P_D k₁ k₂ hPD u₁ u₂ hu₁ hu₂
    obtain ⟨u, ⟨hu_j₁, hu_j₂⟩, hu_uniq⟩ := hPC (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)
    refine ⟨u, hu_j₁, hu_j₂, ?_⟩
    intro A
    refine ⟨?_, ?_⟩
    · intro f g hfg
      dsimp only at hfg
      have h1 : k₁ ≫ f = k₁ ≫ g := (hu₁ A).1 <| by
        calc
          u₁ ≫ ι.map (k₁ ≫ f) = (u₁ ≫ ι.map k₁) ≫ ι.map f := by
              rw [Functor.map_comp, Category.assoc]
          _ = j₁ ≫ (u ≫ ι.map f) := by rw [← hu_j₁, Category.assoc]
          _ = j₁ ≫ (u ≫ ι.map g) := by rw [hfg]
          _ = (u₁ ≫ ι.map k₁) ≫ ι.map g := by rw [← Category.assoc, hu_j₁]
          _ = u₁ ≫ ι.map (k₁ ≫ g) := by rw [Functor.map_comp, Category.assoc]
      have h2 : k₂ ≫ f = k₂ ≫ g := (hu₂ A).1 <| by
        calc
          u₂ ≫ ι.map (k₂ ≫ f) = (u₂ ≫ ι.map k₂) ≫ ι.map f := by
              rw [Functor.map_comp, Category.assoc]
          _ = j₂ ≫ (u ≫ ι.map f) := by rw [← hu_j₂, Category.assoc]
          _ = j₂ ≫ (u ≫ ι.map g) := by rw [hfg]
          _ = (u₂ ≫ ι.map k₂) ≫ ι.map g := by rw [← Category.assoc, hu_j₂]
          _ = u₂ ≫ ι.map (k₂ ≫ g) := by rw [Functor.map_comp, Category.assoc]
      obtain ⟨_, _, huniqD⟩ := hPD (k₁ ≫ g) (k₂ ≫ g)
      exact (huniqD f ⟨h1, h2⟩).trans (huniqD g ⟨rfl, rfl⟩).symm
    · intro g
      obtain ⟨f₁, hf₁⟩ := (hu₁ A).2 (j₁ ≫ g)
      obtain ⟨f₂, hf₂⟩ := (hu₂ A).2 (j₂ ≫ g)
      obtain ⟨f, ⟨hk₁, hk₂⟩, _⟩ := hPD f₁ f₂
      refine ⟨f, ?_⟩
      obtain ⟨_, _, huniqC⟩ := hPC (j₁ ≫ g) (j₂ ≫ g)
      have hcomp1 : j₁ ≫ (u ≫ ι.map f) = j₁ ≫ g := by
        calc
          j₁ ≫ (u ≫ ι.map f) = (j₁ ≫ u) ≫ ι.map f := by rw [Category.assoc]
          _ = u₁ ≫ (ι.map k₁ ≫ ι.map f) := by rw [hu_j₁, Category.assoc]
          _ = u₁ ≫ ι.map f₁ := by rw [← Functor.map_comp, hk₁]
          _ = j₁ ≫ g := hf₁
      have hcomp2 : j₂ ≫ (u ≫ ι.map f) = j₂ ≫ g := by
        calc
          j₂ ≫ (u ≫ ι.map f) = (j₂ ≫ u) ≫ ι.map f := by rw [Category.assoc]
          _ = u₂ ≫ (ι.map k₂ ≫ ι.map f) := by rw [hu_j₂, Category.assoc]
          _ = u₂ ≫ ι.map f₂ := by rw [← Functor.map_comp, hk₂]
          _ = j₂ ≫ g := hf₂
      exact (huniqC (u ≫ ι.map f) ⟨hcomp1, hcomp2⟩).trans (huniqC g ⟨rfl, rfl⟩).symm
  · intro C D _ _ ι T T' u
    constructor
    · intro hu A
      refine ⟨?_, ?_⟩
      · intro f g hfg
        apply Quiver.Hom.unop_inj
        apply (hu A.unop).1
        apply Quiver.Hom.op_inj
        simpa [Functor.op_map, ← op_comp] using hfg
      · intro g
        obtain ⟨f, hf⟩ := (hu A.unop).2 g.unop
        refine ⟨f.op, Quiver.Hom.unop_inj ?_⟩
        simpa [Functor.op_map, ← op_comp] using hf
    · intro hop A
      refine ⟨?_, ?_⟩
      · intro f g hfg
        apply Quiver.Hom.op_inj
        apply (hop (Opposite.op A)).1
        apply Quiver.Hom.unop_inj
        dsimp only at hfg ⊢
        simpa [Functor.op_map, ← op_comp] using hfg
      · intro g
        obtain ⟨f, hf⟩ := (hop (Opposite.op A)).2 g.op
        refine ⟨f.unop, Quiver.Hom.op_inj ?_⟩
        simpa [Functor.op_map, ← op_comp] using hf
  · rintro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hne h2 ⟨T', u, hu⟩
    obtain ⟨f, hf⟩ := (hu A).2 α
    dsimp only at hf
    have h2f : twoD T' f = zD T' := (hu A).1 <| by
      dsimp only
      rw [htwo, hf, h2, hz]
    have hf0 : f = zD T' := htf T' f h2f
    apply hne
    rw [← hf, hf0, hz]
