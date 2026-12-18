import OMAStatements.S_mo_500562

open CategoryTheory Limits OMA.S_mo_500562

private theorem transportSplit {X k : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] [Field k] (M : Loc X k) (x : FundamentalGroupoid X)
    [Module.Finite k (M.obj x)] :
    ∃ (r : ℕ) (p : Fin r → (M ⟶ unitSystem X k)) (i : Fin r → (unitSystem X k ⟶ M)),
      ∑ j, p j ≫ i j = 𝟙 M := by
  classical
  let walk (a b : FundamentalGroupoid X) : a ⟶ b :=
    ((simply_connected_iff_unique_homotopic X).mp inferInstance).2 a.as b.as |>.some |>.default
  have uniq {a b : FundamentalGroupoid X} (u v : a ⟶ b) : u = v :=
    @Subsingleton.elim (Path.Homotopic.Quotient a.as b.as) _ u v
  let r := Module.finrank k (M.obj x)
  let b := Module.finBasis k (M.obj x)
  let proj (j : Fin r) : M.obj x ⟶ ModuleCat.of k k := ModuleCat.ofHom (b.coord j)
  let inc (j : Fin r) : ModuleCat.of k k ⟶ M.obj x :=
    ModuleCat.ofHom (LinearMap.id.smulRight (b j))
  have total : ∑ j, proj j ≫ inc j = 𝟙 (M.obj x) := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_sum, ModuleCat.hom_id]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact b.sum_repr v
  let p (j : Fin r) : M ⟶ unitSystem X k :=
    { app := fun y => M.map (walk y x) ≫ proj j
      naturality := by
        intro y z f
        change M.map f ≫ M.map (walk z x) ≫ proj j = (M.map (walk y x) ≫ proj j) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← M.map_comp, uniq (f ≫ walk z x) (walk y x)] }
  let i (j : Fin r) : unitSystem X k ⟶ M :=
    { app := fun y => inc j ≫ M.map (walk x y)
      naturality := by
        intro y z f
        change 𝟙 _ ≫ inc j ≫ M.map (walk x z) = (inc j ≫ M.map (walk x y)) ≫ M.map f
        rw [Category.id_comp, Category.assoc, ← M.map_comp, uniq (walk x y ≫ f) (walk x z)] }
  refine ⟨r, p, i, ?_⟩
  apply NatTrans.ext
  funext y
  rw [NatTrans.app_sum]
  change ∑ j, (M.map (walk y x) ≫ proj j) ≫ inc j ≫ M.map (walk x y) = 𝟙 (M.obj y)
  simp only [Category.assoc, ← Preadditive.comp_sum]
  rw [← Preadditive.sum_comp' _ proj inc, total, Category.id_comp, ← M.map_comp,
    uniq (walk y x ≫ walk x y) (𝟙 y), M.map_id]

theorem OMA.solution : type_of% @OMA.S_mo_500562.main := by
  intro X k _ _ _ P C _ _ _ _ _ _ A B _ η H _ d base M x _ n hn
  obtain ⟨r, p, i, ht⟩ := transportSplit M x
  let U := unitSystem X k
  let q (j : Fin r) : image (η.app M) ⟶ image (η.app U) :=
    image.map (Arrow.homMk' (A.map (p j)) (B.map (p j)) (η.naturality (p j)))
  let t (j : Fin r) : image (η.app U) ⟶ image (η.app M) :=
    image.map (Arrow.homMk' (A.map (i j)) (B.map (i j)) (η.naturality (i j)))
  have hq (j : Fin r) : q j ≫ image.ι (η.app U) = image.ι (η.app M) ≫ B.map (p j) :=
    image.map_homMk'_ι (η.naturality (p j))
  have hi (j : Fin r) : t j ≫ image.ι (η.app M) = image.ι (η.app U) ≫ B.map (i j) :=
    image.map_homMk'_ι (η.naturality (i j))
  have him : ∑ j, q j ≫ t j = 𝟙 (image (η.app M)) := by
    apply (cancel_mono (image.ι (η.app M))).mp
    rw [Preadditive.sum_comp, Category.id_comp]
    simp only [Category.assoc, hi]
    simp only [← Category.assoc, hq]
    simp only [Category.assoc, ← B.map_comp, ← Preadditive.comp_sum, ← B.map_sum, ht,
      B.map_id, Category.comp_id]
  rw [IsZero.iff_id_eq_zero, ← (H n).map_id, ← him, (H n).map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [(H n).map_comp, (base n hn).eq_of_src ((H n).map (t j)) 0, comp_zero]
