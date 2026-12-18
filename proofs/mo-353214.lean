import OMAStatements.S_mo_353214

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_353214.main := by
  intro C _ _ W X I _ z o a H h₀ h₁ hw Y e
  let T := ⊤_ C
  let K : W.Localization ⥤ W.Localization :=
    (Functor.const W.Localization).obj (W.Q.obj T)
  let cone : W.Q ⋙ 𝟭 W.Localization ⟶ W.Q ⋙ K :=
    { app := fun Z => W.Q.map (terminal.from Z)
      naturality := by
        intro Z Z' f
        change W.Q.map f ≫ W.Q.map (terminal.from Z') = W.Q.map (terminal.from Z) ≫ 𝟙 _
        rw [Category.comp_id, ← W.Q.map_comp, terminal.hom_ext (f ≫ terminal.from Z') (terminal.from Z)] }
  let u := Localization.Construction.natTransExtension
    (F₁ := 𝟭 W.Localization) (F₂ := K) cone
  have uc (Z : C) : u.app (W.Q.obj Z) = W.Q.map (terminal.from Z) := by
    exact Localization.Construction.NatTransExtension.app_eq cone Z
  have ht (f : W.Q.obj T ⟶ W.Q.obj T) : f = 𝟙 _ := by
    have eq := u.naturality f
    change f ≫ u.app (W.Q.obj T) = u.app (W.Q.obj T) ≫ 𝟙 _ at eq
    rw [uc, terminal.hom_ext (terminal.from T) (𝟙 T), W.Q.map_id,
      Category.comp_id, Category.comp_id] at eq
    exact eq
  have : IsIso (W.Q.map (prod.fst : X ⨯ I ⟶ X)) := W.Q_inverts _ hw
  have hs : W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ z)) =
      W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ o)) := by
    apply (cancel_mono (W.Q.map (prod.fst : X ⨯ I ⟶ X))).mp
    rw [← W.Q.map_comp, ← W.Q.map_comp, prod.lift_fst, prod.lift_fst]
  have hc := congrArg (fun j => j ≫ W.Q.map H) hs
  rw [← W.Q.map_comp, ← W.Q.map_comp, h₀, h₁, W.Q.map_id, W.Q.map_comp] at hc
  have only (f : W.Q.obj T ⟶ Y) : f = W.Q.map a ≫ e.inv := by
    have hu : f ≫ e.hom = W.Q.map a := by
      calc
        f ≫ e.hom = (f ≫ e.hom) ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = W.Q.map a := by rw [hc, ← Category.assoc, ht ((f ≫ e.hom) ≫ W.Q.map (terminal.from X)), Category.id_comp]
    rw [← hu, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact ⟨⟨⟨W.Q.map a ≫ e.inv⟩, only⟩⟩
