import OMAStatements.S_mo_178429

namespace OMA.P_mo_178429

open OMA.S_mo_178429

/-! ## General Isomorphism Helpers -/

private theorem isIso_symm {K : SmallCat} {X Y : K.Obj} {f : K.Hom X Y}
    (hf : IsIso K f) : ∃ g : K.Hom Y X, IsIso K g := by
  rcases hf with ⟨g, hgf, hfg⟩
  exact ⟨g, f, hfg, hgf⟩

private theorem isIso_comp {K : SmallCat} {X Y Z : K.Obj}
    {g : K.Hom Y Z} {f : K.Hom X Y} (hg : IsIso K g) (hf : IsIso K f) :
    IsIso K (K.comp g f) := by
  rcases hf with ⟨f', hfl, hfr⟩
  rcases hg with ⟨g', hgl, hgr⟩
  refine ⟨K.comp f' g', ?_, ?_⟩
  · rw [K.comp_assoc, ← K.comp_assoc g' g f, hgl, K.id_comp, hfl]
  · rw [K.comp_assoc, ← K.comp_assoc f f' g', hfr, K.id_comp, hgr]

/-! ## Part 1: Canonical Assembly Morphism & Limit-Limit Fubini -/

private theorem limFunctor_proj {D E K : SmallCat}
    (F : CatFunctor (prodCat D E) K)
    (L : (e : E.Obj) → LimitCone (sliceLeft F e))
    {e1 e2 : E.Obj} (v : E.Hom e1 e2) (d : D.Obj) :
    K.comp ((L e2).proj d) ((limFunctor F L).map v) =
    K.comp (F.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d) := by
  dsimp only [limFunctor]
  apply (L e2).lift_proj
  intro d1 d2 u
  rw [← K.comp_assoc]
  have hnat : K.comp (F.map (X := (d1, e2)) (Y := (d2, e2)) (u, E.id e2))
        (F.map (X := (d1, e1)) (Y := (d1, e2)) (D.id d1, v)) =
      K.comp (F.map (X := (d2, e1)) (Y := (d2, e2)) (D.id d2, v))
        (F.map (X := (d1, e1)) (Y := (d2, e1)) (u, E.id e1)) := by
    rw [← F.map_comp (X := (d1, e1)) (Y := (d1, e2)) (Z := (d2, e2)) (u, E.id e2) (D.id d1, v),
        ← F.map_comp (X := (d1, e1)) (Y := (d2, e1)) (Z := (d2, e2)) (D.id d2, v) (u, E.id e1)]
    dsimp [prodCat]
    rw [D.comp_id, D.id_comp, E.id_comp, E.comp_id]
  dsimp [sliceLeft]
  rw [hnat, K.comp_assoc, (L e1).comm u]

private theorem colimFunctor_inj {D E K : SmallCat}
    (F : CatFunctor (prodCat D E) K)
    (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
    {d1 d2 : D.Obj} (u : D.Hom d1 d2) (e : E.Obj) :
    K.comp ((colimFunctor F C).map u) ((C d1).inj e) =
    K.comp ((C d2).inj e) (F.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) := by
  dsimp only [colimFunctor]
  apply (C d1).desc_inj
  intro e1 e2 v
  rw [K.comp_assoc]
  have hnat : K.comp (F.map (X := (d1, e2)) (Y := (d2, e2)) (u, E.id e2))
        (F.map (X := (d1, e1)) (Y := (d1, e2)) (D.id d1, v)) =
      K.comp (F.map (X := (d2, e1)) (Y := (d2, e2)) (D.id d2, v))
        (F.map (X := (d1, e1)) (Y := (d2, e1)) (u, E.id e1)) := by
    rw [← F.map_comp (X := (d1, e1)) (Y := (d1, e2)) (Z := (d2, e2)) (u, E.id e2) (D.id d1, v),
        ← F.map_comp (X := (d1, e1)) (Y := (d2, e1)) (Z := (d2, e2)) (D.id d2, v) (u, E.id e1)]
    dsimp [prodCat]
    rw [D.comp_id, D.id_comp, E.id_comp, E.comp_id]
  dsimp [sliceRight]
  rw [hnat, ← K.comp_assoc, (C d2).comm v]

private theorem limRightFunctor_proj {D E K : SmallCat}
    (G : CatFunctor (prodCat D E) K)
    (R : (d : D.Obj) → LimitCone (sliceRight G d))
    {d1 d2 : D.Obj} (u : D.Hom d1 d2) (e : E.Obj) :
    K.comp ((R d2).proj e) ((limRightFunctor G R).map u) =
    K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((R d1).proj e) := by
  dsimp only [limRightFunctor]
  apply (R d2).lift_proj
  intro e1 e2 v
  rw [← K.comp_assoc]
  have hnat : K.comp (G.map (X := (d2, e1)) (Y := (d2, e2)) (D.id d2, v))
        (G.map (X := (d1, e1)) (Y := (d2, e1)) (u, E.id e1)) =
      K.comp (G.map (X := (d1, e2)) (Y := (d2, e2)) (u, E.id e2))
        (G.map (X := (d1, e1)) (Y := (d1, e2)) (D.id d1, v)) := by
    rw [← G.map_comp (X := (d1, e1)) (Y := (d2, e1)) (Z := (d2, e2)) (D.id d2, v) (u, E.id e1),
        ← G.map_comp (X := (d1, e1)) (Y := (d1, e2)) (Z := (d2, e2)) (u, E.id e2) (D.id d1, v)]
    dsimp [prodCat]
    rw [D.id_comp, D.comp_id, E.comp_id, E.id_comp]
  dsimp [sliceRight]
  rw [hnat, K.comp_assoc, (R d1).comm v]

private theorem part1_assembly (D E K : SmallCat)
    (F : CatFunctor (prodCat D E) K)
    (L : (e : E.Obj) → LimitCone (sliceLeft F e))
    (CL : ColimitCocone (limFunctor F L))
    (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
    (LC : LimitCone (colimFunctor F C)) :
    ∃ α : K.Hom CL.apex LC.apex,
      (∀ (d : D.Obj) (e : E.Obj),
        K.comp (LC.proj d) (K.comp α (CL.inj e)) =
        K.comp ((C d).inj e) ((L e).proj d)) ∧
      (∀ β : K.Hom CL.apex LC.apex,
        (∀ (d : D.Obj) (e : E.Obj),
          K.comp (LC.proj d) (K.comp β (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) → β = α) := by
  let legE : (d : D.Obj) → K.Hom CL.apex (C d).apex := fun d =>
    CL.desc (C d).apex
      (fun e => K.comp ((C d).inj e) ((L e).proj d))
      (fun {e1 e2} v => by
        have h1 : K.comp (K.comp ((C d).inj e2) ((L e2).proj d)) ((limFunctor F L).map v) =
            K.comp ((C d).inj e2) (K.comp ((L e2).proj d) ((limFunctor F L).map v)) :=
          K.comp_assoc _ _ _
        have h2 : K.comp ((C d).inj e2) (K.comp ((L e2).proj d) ((limFunctor F L).map v)) =
            K.comp ((C d).inj e2) (K.comp (F.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d)) :=
          congrArg (K.comp ((C d).inj e2)) (limFunctor_proj F L v d)
        have h3 : K.comp ((C d).inj e2) (K.comp (F.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d)) =
            K.comp (K.comp ((C d).inj e2) (F.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v))) ((L e1).proj d) :=
          (K.comp_assoc _ _ _).symm
        have h4 : K.comp (K.comp ((C d).inj e2) (F.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v))) ((L e1).proj d) =
            K.comp ((C d).inj e1) ((L e1).proj d) :=
          congrArg (fun m => K.comp m ((L e1).proj d)) ((C d).comm v)
        exact h1.trans (h2.trans (h3.trans h4)))
  have hlegE_comm : ∀ {d1 d2 : D.Obj} (u : D.Hom d1 d2),
      K.comp ((colimFunctor F C).map u) (legE d1) = legE d2 := by
    intro d1 d2 u
    apply CL.desc_uniq
    intro e
    have h1 : K.comp (K.comp ((colimFunctor F C).map u) (legE d1)) (CL.inj e) =
        K.comp ((colimFunctor F C).map u) (K.comp (legE d1) (CL.inj e)) :=
      K.comp_assoc _ _ _
    have h2 : K.comp ((colimFunctor F C).map u) (K.comp (legE d1) (CL.inj e)) =
        K.comp ((colimFunctor F C).map u) (K.comp ((C d1).inj e) ((L e).proj d1)) :=
      congrArg (K.comp ((colimFunctor F C).map u)) (CL.desc_inj _ _ _ e)
    have h3 : K.comp ((colimFunctor F C).map u) (K.comp ((C d1).inj e) ((L e).proj d1)) =
        K.comp (K.comp ((colimFunctor F C).map u) ((C d1).inj e)) ((L e).proj d1) :=
      (K.comp_assoc _ _ _).symm
    have h4 : K.comp (K.comp ((colimFunctor F C).map u) ((C d1).inj e)) ((L e).proj d1) =
        K.comp (K.comp ((C d2).inj e) (F.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e))) ((L e).proj d1) :=
      congrArg (fun m => K.comp m ((L e).proj d1)) (colimFunctor_inj F C u e)
    have h5 : K.comp (K.comp ((C d2).inj e) (F.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e))) ((L e).proj d1) =
        K.comp ((C d2).inj e) (K.comp (F.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((L e).proj d1)) :=
      K.comp_assoc _ _ _
    have h6 : K.comp ((C d2).inj e) (K.comp (F.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((L e).proj d1)) =
        K.comp ((C d2).inj e) ((L e).proj d2) :=
      congrArg (K.comp ((C d2).inj e)) ((L e).comm u)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  let α : K.Hom CL.apex LC.apex := LC.lift CL.apex legE hlegE_comm
  refine ⟨α, ?_, ?_⟩
  · intro d e
    have h1 : K.comp (LC.proj d) (K.comp α (CL.inj e)) =
        K.comp (K.comp (LC.proj d) α) (CL.inj e) :=
      (K.comp_assoc _ _ _).symm
    have h2 : K.comp (K.comp (LC.proj d) α) (CL.inj e) =
        K.comp (legE d) (CL.inj e) :=
      congrArg (fun m => K.comp m (CL.inj e)) (LC.lift_proj _ _ _ d)
    have h3 : K.comp (legE d) (CL.inj e) =
        K.comp ((C d).inj e) ((L e).proj d) :=
      CL.desc_inj _ _ _ e
    exact h1.trans (h2.trans h3)
  · intro β hβ
    apply LC.lift_uniq
    intro d
    apply CL.desc_uniq
    intro e
    rw [K.comp_assoc]
    exact hβ d e

private theorem part1_fubini (D E K : SmallCat)
    (G : CatFunctor (prodCat D E) K)
    (L : (e : E.Obj) → LimitCone (sliceLeft G e))
    (LL : LimitCone (limFunctor G L))
    (R : (d : D.Obj) → LimitCone (sliceRight G d))
    (RR : LimitCone (limRightFunctor G R)) :
    ∃ φ : K.Hom RR.apex LL.apex,
      IsIso K φ ∧
      ∀ (d : D.Obj) (e : E.Obj),
        K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
        K.comp ((R d).proj e) (RR.proj d) := by
  let toL : (e : E.Obj) → K.Hom RR.apex (L e).apex := fun e =>
    (L e).lift RR.apex
      (fun d => K.comp ((R d).proj e) (RR.proj d))
      (fun {d1 d2} u => by
        have h1 : K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) (K.comp ((R d1).proj e) (RR.proj d1)) =
            K.comp (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((R d1).proj e)) (RR.proj d1) :=
          (K.comp_assoc _ _ _).symm
        have h2 : K.comp (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((R d1).proj e)) (RR.proj d1) =
            K.comp (K.comp ((R d2).proj e) ((limRightFunctor G R).map u)) (RR.proj d1) :=
          congrArg (fun m => K.comp m (RR.proj d1)) (limRightFunctor_proj G R u e).symm
        have h3 : K.comp (K.comp ((R d2).proj e) ((limRightFunctor G R).map u)) (RR.proj d1) =
            K.comp ((R d2).proj e) (K.comp ((limRightFunctor G R).map u) (RR.proj d1)) :=
          K.comp_assoc _ _ _
        have h4 : K.comp ((R d2).proj e) (K.comp ((limRightFunctor G R).map u) (RR.proj d1)) =
            K.comp ((R d2).proj e) (RR.proj d2) :=
          congrArg (K.comp ((R d2).proj e)) (RR.comm u)
        exact h1.trans (h2.trans (h3.trans h4)))
  have htoL_comm : ∀ {e1 e2 : E.Obj} (v : E.Hom e1 e2),
      K.comp ((limFunctor G L).map v) (toL e1) = toL e2 := by
    intro e1 e2 v
    apply (L e2).lift_uniq
    intro d
    have h1 : K.comp ((L e2).proj d) (K.comp ((limFunctor G L).map v) (toL e1)) =
        K.comp (K.comp ((L e2).proj d) ((limFunctor G L).map v)) (toL e1) :=
      (K.comp_assoc _ _ _).symm
    have h2 : K.comp (K.comp ((L e2).proj d) ((limFunctor G L).map v)) (toL e1) =
        K.comp (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d)) (toL e1) :=
      congrArg (fun m => K.comp m (toL e1)) (limFunctor_proj G L v d)
    have h3 : K.comp (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d)) (toL e1) =
        K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) (K.comp ((L e1).proj d) (toL e1)) :=
      K.comp_assoc _ _ _
    have h4 : K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) (K.comp ((L e1).proj d) (toL e1)) =
        K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) (K.comp ((R d).proj e1) (RR.proj d)) :=
      congrArg (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v))) ((L e1).lift_proj _ _ _ d)
    have h5 : K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) (K.comp ((R d).proj e1) (RR.proj d)) =
        K.comp (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((R d).proj e1)) (RR.proj d) :=
      (K.comp_assoc _ _ _).symm
    have h6 : K.comp (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((R d).proj e1)) (RR.proj d) =
        K.comp ((R d).proj e2) (RR.proj d) :=
      congrArg (fun m => K.comp m (RR.proj d)) ((R d).comm v)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  let φ : K.Hom RR.apex LL.apex := LL.lift RR.apex toL htoL_comm
  let toR : (d : D.Obj) → K.Hom LL.apex (R d).apex := fun d =>
    (R d).lift LL.apex
      (fun e => K.comp ((L e).proj d) (LL.proj e))
      (fun {e1 e2} v => by
        have h1 : K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) (K.comp ((L e1).proj d) (LL.proj e1)) =
            K.comp (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d)) (LL.proj e1) :=
          (K.comp_assoc _ _ _).symm
        have h2 : K.comp (K.comp (G.map (X := (d, e1)) (Y := (d, e2)) (D.id d, v)) ((L e1).proj d)) (LL.proj e1) =
            K.comp (K.comp ((L e2).proj d) ((limFunctor G L).map v)) (LL.proj e1) :=
          congrArg (fun m => K.comp m (LL.proj e1)) (limFunctor_proj G L v d).symm
        have h3 : K.comp (K.comp ((L e2).proj d) ((limFunctor G L).map v)) (LL.proj e1) =
            K.comp ((L e2).proj d) (K.comp ((limFunctor G L).map v) (LL.proj e1)) :=
          K.comp_assoc _ _ _
        have h4 : K.comp ((L e2).proj d) (K.comp ((limFunctor G L).map v) (LL.proj e1)) =
            K.comp ((L e2).proj d) (LL.proj e2) :=
          congrArg (K.comp ((L e2).proj d)) (LL.comm v)
        exact h1.trans (h2.trans (h3.trans h4)))
  have htoR_comm : ∀ {d1 d2 : D.Obj} (u : D.Hom d1 d2),
      K.comp ((limRightFunctor G R).map u) (toR d1) = toR d2 := by
    intro d1 d2 u
    apply (R d2).lift_uniq
    intro e
    have h1 : K.comp ((R d2).proj e) (K.comp ((limRightFunctor G R).map u) (toR d1)) =
        K.comp (K.comp ((R d2).proj e) ((limRightFunctor G R).map u)) (toR d1) :=
      (K.comp_assoc _ _ _).symm
    have h2 : K.comp (K.comp ((R d2).proj e) ((limRightFunctor G R).map u)) (toR d1) =
        K.comp (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((R d1).proj e)) (toR d1) :=
      congrArg (fun m => K.comp m (toR d1)) (limRightFunctor_proj G R u e)
    have h3 : K.comp (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((R d1).proj e)) (toR d1) =
        K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) (K.comp ((R d1).proj e) (toR d1)) :=
      K.comp_assoc _ _ _
    have h4 : K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) (K.comp ((R d1).proj e) (toR d1)) =
        K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) (K.comp ((L e).proj d1) (LL.proj e)) :=
      congrArg (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e))) ((R d1).lift_proj _ _ _ e)
    have h5 : K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) (K.comp ((L e).proj d1) (LL.proj e)) =
        K.comp (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((L e).proj d1)) (LL.proj e) :=
      (K.comp_assoc _ _ _).symm
    have h6 : K.comp (K.comp (G.map (X := (d1, e)) (Y := (d2, e)) (u, E.id e)) ((L e).proj d1)) (LL.proj e) =
        K.comp ((L e).proj d2) (LL.proj e) :=
      congrArg (fun m => K.comp m (LL.proj e)) ((L e).comm u)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  let ψ : K.Hom LL.apex RR.apex := RR.lift LL.apex toR htoR_comm
  have hψφ : K.comp ψ φ = K.id RR.apex := by
    have h1 : K.comp ψ φ = RR.lift RR.apex RR.proj (fun u => RR.comm u) := by
      apply RR.lift_uniq
      intro d
      have ha : K.comp (RR.proj d) (K.comp ψ φ) =
          (R d).lift RR.apex (fun e => K.comp ((R d).proj e) (RR.proj d))
            (fun v => (K.comp_assoc _ _ _).symm.trans (congrArg (fun m => K.comp m (RR.proj d)) ((R d).comm v))) := by
        apply (R d).lift_uniq
        intro e
        have s1 : K.comp ((R d).proj e) (K.comp (RR.proj d) (K.comp ψ φ)) =
            K.comp ((R d).proj e) (K.comp (K.comp (RR.proj d) ψ) φ) :=
          congrArg (K.comp ((R d).proj e)) (K.comp_assoc _ _ _).symm
        have s2 : K.comp ((R d).proj e) (K.comp (K.comp (RR.proj d) ψ) φ) =
            K.comp ((R d).proj e) (K.comp (toR d) φ) :=
          congrArg (fun m => K.comp ((R d).proj e) (K.comp m φ)) (RR.lift_proj _ _ _ d)
        have s3 : K.comp ((R d).proj e) (K.comp (toR d) φ) =
            K.comp (K.comp ((R d).proj e) (toR d)) φ :=
          (K.comp_assoc _ _ _).symm
        have s4 : K.comp (K.comp ((R d).proj e) (toR d)) φ =
            K.comp (K.comp ((L e).proj d) (LL.proj e)) φ :=
          congrArg (fun m => K.comp m φ) ((R d).lift_proj _ _ _ e)
        have s5 : K.comp (K.comp ((L e).proj d) (LL.proj e)) φ =
            K.comp ((L e).proj d) (K.comp (LL.proj e) φ) :=
          K.comp_assoc _ _ _
        have s6 : K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
            K.comp ((L e).proj d) (toL e) :=
          congrArg (K.comp ((L e).proj d)) (LL.lift_proj _ _ _ e)
        have s7 : K.comp ((L e).proj d) (toL e) =
            K.comp ((R d).proj e) (RR.proj d) :=
          (L e).lift_proj _ _ _ d
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
      have hb : RR.proj d =
          (R d).lift RR.apex (fun e => K.comp ((R d).proj e) (RR.proj d))
            (fun v => (K.comp_assoc _ _ _).symm.trans (congrArg (fun m => K.comp m (RR.proj d)) ((R d).comm v))) := by
        apply (R d).lift_uniq
        intro e
        rfl
      exact ha.trans hb.symm
    have h2 : K.id RR.apex = RR.lift RR.apex RR.proj (fun u => RR.comm u) := by
      apply RR.lift_uniq
      intro d
      exact K.comp_id (RR.proj d)
    exact h1.trans h2.symm
  have hφψ : K.comp φ ψ = K.id LL.apex := by
    have h1 : K.comp φ ψ = LL.lift LL.apex LL.proj (fun v => LL.comm v) := by
      apply LL.lift_uniq
      intro e
      have ha : K.comp (LL.proj e) (K.comp φ ψ) =
          (L e).lift LL.apex (fun d => K.comp ((L e).proj d) (LL.proj e))
            (fun u => (K.comp_assoc _ _ _).symm.trans (congrArg (fun m => K.comp m (LL.proj e)) ((L e).comm u))) := by
        apply (L e).lift_uniq
        intro d
        have s1 : K.comp ((L e).proj d) (K.comp (LL.proj e) (K.comp φ ψ)) =
            K.comp ((L e).proj d) (K.comp (K.comp (LL.proj e) φ) ψ) :=
          congrArg (K.comp ((L e).proj d)) (K.comp_assoc _ _ _).symm
        have s2 : K.comp ((L e).proj d) (K.comp (K.comp (LL.proj e) φ) ψ) =
            K.comp ((L e).proj d) (K.comp (toL e) ψ) :=
          congrArg (fun m => K.comp ((L e).proj d) (K.comp m ψ)) (LL.lift_proj _ _ _ e)
        have s3 : K.comp ((L e).proj d) (K.comp (toL e) ψ) =
            K.comp (K.comp ((L e).proj d) (toL e)) ψ :=
          (K.comp_assoc _ _ _).symm
        have s4 : K.comp (K.comp ((L e).proj d) (toL e)) ψ =
            K.comp (K.comp ((R d).proj e) (RR.proj d)) ψ :=
          congrArg (fun m => K.comp m ψ) ((L e).lift_proj _ _ _ d)
        have s5 : K.comp (K.comp ((R d).proj e) (RR.proj d)) ψ =
            K.comp ((R d).proj e) (K.comp (RR.proj d) ψ) :=
          K.comp_assoc _ _ _
        have s6 : K.comp ((R d).proj e) (K.comp (RR.proj d) ψ) =
            K.comp ((R d).proj e) (toR d) :=
          congrArg (K.comp ((R d).proj e)) (RR.lift_proj _ _ _ d)
        have s7 : K.comp ((R d).proj e) (toR d) =
            K.comp ((L e).proj d) (LL.proj e) :=
          (R d).lift_proj _ _ _ e
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
      have hb : LL.proj e =
          (L e).lift LL.apex (fun d => K.comp ((L e).proj d) (LL.proj e))
            (fun u => (K.comp_assoc _ _ _).symm.trans (congrArg (fun m => K.comp m (LL.proj e)) ((L e).comm u))) := by
        apply (L e).lift_uniq
        intro d
        rfl
      exact ha.trans hb.symm
    have h2 : K.id LL.apex = LL.lift LL.apex LL.proj (fun v => LL.comm v) := by
      apply LL.lift_uniq
      intro e
      exact K.comp_id (LL.proj e)
    exact h1.trans h2.symm
  refine ⟨φ, ⟨ψ, hψφ, hφψ⟩, ?_⟩
  intro d e
  have s1 : K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
      K.comp ((L e).proj d) (toL e) :=
    congrArg (K.comp ((L e).proj d)) (LL.lift_proj _ _ _ e)
  have s2 : K.comp ((L e).proj d) (toL e) =
      K.comp ((R d).proj e) (RR.proj d) :=
    (L e).lift_proj _ _ _ d
  exact s1.trans s2

/-! ## Part 2: Right-Adjointable (`Pr^L` / Lurie HTT 5.5.3.18) Commutation -/

private theorem limit_iso_of_natIso {J K : SmallCat} {F G : CatFunctor J K}
    (LF : LimitCone F) (LG : LimitCone G) (η : NatIso F G) :
    ∃ γ : K.Hom LG.apex LF.apex, IsIso K γ := by
  have hinv_nat : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2),
      K.comp (F.map u) (η.inv j1) = K.comp (η.inv j2) (G.map u) := by
    intro j1 j2 u
    calc K.comp (F.map u) (η.inv j1)
        = K.comp (K.id (F.obj j2)) (K.comp (F.map u) (η.inv j1)) := (K.id_comp _).symm
      _ = K.comp (K.comp (η.inv j2) (η.hom j2)) (K.comp (F.map u) (η.inv j1)) := by
            rw [η.inv_hom j2]
      _ = K.comp (η.inv j2) (K.comp (K.comp (η.hom j2) (F.map u)) (η.inv j1)) := by
            rw [K.comp_assoc, ← K.comp_assoc (η.hom j2)]
      _ = K.comp (η.inv j2) (K.comp (K.comp (G.map u) (η.hom j1)) (η.inv j1)) := by
            rw [← η.nat u]
      _ = K.comp (η.inv j2) (K.comp (G.map u) (K.comp (η.hom j1) (η.inv j1))) := by
            rw [K.comp_assoc (G.map u)]
      _ = K.comp (η.inv j2) (G.map u) := by
            rw [η.hom_inv j1, K.comp_id]
  let γ : K.Hom LG.apex LF.apex :=
    LF.lift LG.apex (fun j => K.comp (η.inv j) (LG.proj j))
      (fun u => by rw [← K.comp_assoc, hinv_nat u, K.comp_assoc, LG.comm u])
  let δ : K.Hom LF.apex LG.apex :=
    LG.lift LF.apex (fun j => K.comp (η.hom j) (LF.proj j))
      (fun u => by rw [← K.comp_assoc, η.nat u, K.comp_assoc, LF.comm u])
  have hδγ : K.comp δ γ = K.id LG.apex := by
    have h1 : K.comp δ γ = LG.lift LG.apex LG.proj (fun u => LG.comm u) := by
      apply LG.lift_uniq
      intro j
      dsimp only [δ, γ]
      rw [← K.comp_assoc, LG.lift_proj, K.comp_assoc, LF.lift_proj,
          ← K.comp_assoc, η.hom_inv j, K.id_comp]
    have h2 : K.id LG.apex = LG.lift LG.apex LG.proj (fun u => LG.comm u) := by
      apply LG.lift_uniq
      intro j
      exact K.comp_id (LG.proj j)
    exact h1.trans h2.symm
  have hγδ : K.comp γ δ = K.id LF.apex := by
    have h1 : K.comp γ δ = LF.lift LF.apex LF.proj (fun u => LF.comm u) := by
      apply LF.lift_uniq
      intro j
      dsimp only [γ, δ]
      rw [← K.comp_assoc, LF.lift_proj, K.comp_assoc, LG.lift_proj,
          ← K.comp_assoc, η.inv_hom j, K.id_comp]
    have h2 : K.id LF.apex = LF.lift LF.apex LF.proj (fun u => LF.comm u) := by
      apply LF.lift_uniq
      intro j
      exact K.comp_id (LF.proj j)
    exact h1.trans h2.symm
  exact ⟨γ, δ, hδγ, hγδ⟩

private theorem part2_right_adjointable (D E K : SmallCat)
    (F : CatFunctor (prodCat D E) K)
    (FR : CatFunctor (prodCat D (opCat E)) K)
    (L : (e : E.Obj) → LimitCone (sliceLeft F e))
    (CL : ColimitCocone (limFunctor F L))
    (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
    (LC : LimitCone (colimFunctor F C))
    (LR : (e : E.Obj) → LimitCone (sliceLeft FR e))
    (LLR : LimitCone (limFunctor FR LR))
    (RR : (d : D.Obj) → LimitCone (sliceRight FR d))
    (RRR : LimitCone (limRightFunctor FR RR))
    (hnat : NatIso (colimFunctor F C) (limRightFunctor FR RR))
    (hψ : ∃ ψ : K.Hom CL.apex LLR.apex, IsIso K ψ) :
    ∃ θ : K.Hom CL.apex LC.apex, IsIso K θ := by
  rcases hψ with ⟨ψ, hψ_iso⟩
  rcases part1_fubini D (opCat E) K FR LR LLR RR RRR with ⟨φ, hφ_iso, _⟩
  rcases isIso_symm hφ_iso with ⟨φinv, hφinv_iso⟩
  rcases limit_iso_of_natIso LC RRR hnat with ⟨γ, hγ_iso⟩
  exact ⟨K.comp γ (K.comp φinv ψ), isIso_comp hγ_iso (isIso_comp hφinv_iso hψ_iso)⟩

/-! ## Part 3: Filtered Colimits Commute with Finite Limits in `Type` -/

private theorem dirRel_refl {E : DirectedPoset} {X : DirDiagram E}
    (p : Sigma X.obj) : DirRel X p p :=
  ⟨p.1, E.le_refl p.1, E.le_refl p.1, rfl⟩

private theorem dirRel_symm {E : DirectedPoset} {X : DirDiagram E}
    {p q : Sigma X.obj} (h : DirRel X p q) : DirRel X q p :=
  let ⟨e, h1, h2, heq⟩ := h
  ⟨e, h2, h1, heq.symm⟩

private theorem dirRel_trans {E : DirectedPoset} {X : DirDiagram E}
    {p q r : Sigma X.obj} (h12 : DirRel X p q) (h23 : DirRel X q r) :
    DirRel X p r := by
  rcases h12 with ⟨e12, hp, hq1, heq1⟩
  rcases h23 with ⟨e23, hq2, hr, heq2⟩
  rcases E.directed e12 e23 with ⟨e, he1, he2⟩
  refine ⟨e, E.le_trans hp he1, E.le_trans hr he2, ?_⟩
  rw [X.map_comp hp he1 p.2, heq1, ← X.map_comp hq1 he1 q.2,
      X.map_comp hq2 he2 q.2, heq2, ← X.map_comp hr he2 r.2]

private theorem dirColim_eq_iff {E : DirectedPoset} {X : DirDiagram E}
    {p q : Sigma X.obj} :
    Quot.mk (DirRel X) p = Quot.mk (DirRel X) q ↔ DirRel X p q := by
  constructor
  · intro heq
    let P : DirColim X → Prop :=
      Quot.lift (fun r => DirRel X p r) (fun _ _ hr =>
        propext ⟨fun hpr1 => dirRel_trans hpr1 hr,
                 fun hpr2 => dirRel_trans hpr2 (dirRel_symm hr)⟩)
    have hp : P (Quot.mk (DirRel X) p) := dirRel_refl p
    rw [heq] at hp
    exact hp
  · exact Quot.sound

private theorem part3_filtered_unit (E : DirectedPoset) :
    IsTypeBijective (fun _ : DirColim (dirUnit E) => ()) := by
  constructor
  · intro a b _
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rcases E.directed p.1 q.1 with ⟨e, h1, h2⟩
    exact Quot.sound (r := DirRel (dirUnit E)) ⟨e, h1, h2, rfl⟩
  · intro u
    cases u
    exact ⟨dirInj (dirUnit E) E.nonempty (), rfl⟩

private theorem part3_filtered_prod (E : DirectedPoset) (X Y : DirDiagram E) :
    IsTypeBijective (Quot.lift
      (fun p : Sigma (dirProd X Y).obj => (dirInj X p.1 p.2.1, dirInj Y p.1 p.2.2))
      (fun p q (hrel : DirRel (dirProd X Y) p q) =>
        let ⟨e, h1, h2, heq⟩ := hrel
        Prod.ext
          (Quot.sound (r := DirRel X) ⟨e, h1, h2, congrArg Prod.fst heq⟩)
          (Quot.sound (r := DirRel Y) ⟨e, h1, h2, congrArg Prod.snd heq⟩))) := by
  constructor
  · intro a b
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    intro h
    have hx : DirRel X ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ :=
      dirColim_eq_iff.mp (congrArg Prod.fst h)
    have hy : DirRel Y ⟨p.1, p.2.2⟩ ⟨q.1, q.2.2⟩ :=
      dirColim_eq_iff.mp (congrArg Prod.snd h)
    rcases hx with ⟨ex, hpx, hqx, heqx⟩
    rcases hy with ⟨ey, hpy, hqy, heqy⟩
    rcases E.directed ex ey with ⟨e, hex, hey⟩
    apply Quot.sound (r := DirRel (dirProd X Y))
    refine ⟨e, E.le_trans hpx hex, E.le_trans hqx hex, ?_⟩
    apply Prod.ext
    · dsimp only [dirProd]
      rw [X.map_comp hpx hex p.2.1, heqx, ← X.map_comp hqx hex q.2.1]
    · dsimp only [dirProd]
      have hp_eq : E.le_trans hpx hex = E.le_trans hpy hey := rfl
      have hq_eq : E.le_trans hqx hex = E.le_trans hqy hey := rfl
      rw [hp_eq, hq_eq, Y.map_comp hpy hey p.2.2, heqy, ← Y.map_comp hqy hey q.2.2]
  · intro ab
    rcases ab with ⟨a, b⟩
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rcases E.directed p.1 q.1 with ⟨e, h1, h2⟩
    refine ⟨dirInj (dirProd X Y) e (X.map h1 p.2, Y.map h2 q.2), ?_⟩
    apply Prod.ext
    · exact Quot.sound (r := DirRel X) ⟨e, E.le_refl e, h1, X.map_id e _⟩
    · exact Quot.sound (r := DirRel Y) ⟨e, E.le_refl e, h2, Y.map_id e _⟩

private theorem part3_filtered_eq (E : DirectedPoset) (X Y : DirDiagram E)
    (f g : DirNatTrans X Y) :
    IsTypeBijective (Quot.lift
      (fun p : Sigma (dirEqDiag f g).obj =>
        (⟨dirInj X p.1 p.2.1,
          by change dirInj Y p.1 (f.app p.1 p.2.1) = dirInj Y p.1 (g.app p.1 p.2.1)
             rw [p.2.2]⟩ :
          { x : DirColim X // dirColimMap f x = dirColimMap g x }))
      (fun p q (hrel : DirRel (dirEqDiag f g) p q) =>
        let ⟨e, h1, h2, heq⟩ := hrel
        Subtype.ext (Quot.sound (r := DirRel X) ⟨e, h1, h2, congrArg Subtype.val heq⟩))) := by
  constructor
  · intro a b
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    intro h
    have hx : DirRel X ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ :=
      dirColim_eq_iff.mp (congrArg Subtype.val h)
    rcases hx with ⟨e, h1, h2, heq⟩
    apply Quot.sound (r := DirRel (dirEqDiag f g))
    exact ⟨e, h1, h2, Subtype.ext heq⟩
  · intro s
    rcases s with ⟨a, hfg⟩
    induction a using Quot.ind with | _ p =>
    have hy : DirRel Y ⟨p.1, f.app p.1 p.2⟩ ⟨p.1, g.app p.1 p.2⟩ :=
      dirColim_eq_iff.mp hfg
    rcases hy with ⟨e, h1, h2, heq⟩
    have h12 : h1 = h2 := rfl
    subst h12
    have hfeq : f.app e (X.map h1 p.2) = g.app e (X.map h1 p.2) := by
      rw [f.nat h1 p.2, g.nat h1 p.2, heq]
    refine ⟨dirInj (dirEqDiag f g) e ⟨X.map h1 p.2, hfeq⟩, ?_⟩
    apply Subtype.ext
    exact Quot.sound (r := DirRel X) ⟨e, E.le_refl e, h1, X.map_id e _⟩

/-! ## Part 4: Sharpness Counterexample (Span Pushouts vs. Binary Products) -/

private abbrev finSetCat : SmallCat where
  Obj := Nat
  Hom := fun m n => Fin m → Fin n
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private abbrev spanObjCard : SpanObj → Nat
  | SpanObj.mid => 0
  | SpanObj.left => 1
  | SpanObj.right => 1

private abbrev counterF : CatFunctor (prodCat discBoolCat spanCat) finSetCat where
  obj := fun p => spanObjCard p.2
  map := fun {p q} uv =>
    match p.2, q.2, uv.2 with
    | SpanObj.mid, _, _ => fun x => Fin.elim0 x
    | SpanObj.left, SpanObj.left, SpanHom.id _ => fun x => x
    | SpanObj.right, SpanObj.right, SpanHom.id _ => fun x => x
  map_id := fun p => by
    rcases p with ⟨d, s⟩
    cases s <;> funext x <;> first | exact Fin.elim0 x | rfl
  map_comp := fun {p q r} g f => by
    rcases p with ⟨dp, sp⟩
    rcases q with ⟨dq, sq⟩
    rcases r with ⟨dr, sr⟩
    rcases g with ⟨gd, gs⟩
    rcases f with ⟨fd, fs⟩
    cases fs <;> cases gs <;> (try cases sp) <;> funext x <;> first | exact Fin.elim0 x | rfl

private abbrev counterL : (e : SpanObj) → LimitCone (sliceLeft counterF e)
  | SpanObj.mid =>
    { apex := 0
      proj := fun _ x => x
      comm := fun {d1 d2} u => by
        cases u with
        | up h => subst h; funext x; exact Fin.elim0 x
      lift := fun _ legs _ w => legs false w
      lift_proj := fun _ legs _ d => by
        funext w
        exact Fin.elim0 (legs false w)
      lift_uniq := fun _ _ _ m _ => by
        funext w
        exact Fin.elim0 (m w) }
  | SpanObj.left =>
    { apex := 1
      proj := fun _ x => x
      comm := fun {d1 d2} u => by
        cases u with
        | up h => subst h; rfl
      lift := fun _ _ _ _ => ⟨0, by decide⟩
      lift_proj := fun _ legs _ d => by
        funext w
        have hlt : (legs d w).val < 1 := (legs d w).isLt
        exact Fin.ext (by dsimp only [finSetCat]; omega)
      lift_uniq := fun _ _ _ m _ => by
        funext w
        exact Fin.ext (by have := (m w).isLt; omega) }
  | SpanObj.right =>
    { apex := 1
      proj := fun _ x => x
      comm := fun {d1 d2} u => by
        cases u with
        | up h => subst h; rfl
      lift := fun _ _ _ _ => ⟨0, by decide⟩
      lift_proj := fun _ legs _ d => by
        funext w
        have hlt : (legs d w).val < 1 := (legs d w).isLt
        exact Fin.ext (by dsimp only [finSetCat]; omega)
      lift_uniq := fun _ _ _ m _ => by
        funext w
        exact Fin.ext (by have := (m w).isLt; omega) }

private abbrev spanPushout101 {G : CatFunctor spanCat finSetCat}
    (h0 : G.obj SpanObj.mid = 0)
    (h1 : G.obj SpanObj.left = 1)
    (h2 : G.obj SpanObj.right = 1) : ColimitCocone G where
  apex := 2
  inj := fun
    | SpanObj.mid => fun x => Fin.elim0 (h0 ▸ x)
    | SpanObj.left => fun _ => ⟨0, by decide⟩
    | SpanObj.right => fun _ => ⟨1, by decide⟩
  comm := fun {s1 s2} u => by
    cases u <;> funext x
    · cases s1
      · exact Fin.elim0 (h0 ▸ x)
      · rfl
      · rfl
    · exact Fin.elim0 (h0 ▸ x)
    · exact Fin.elim0 (h0 ▸ x)
  desc := fun W legs _ k =>
    if k.val = 0 then legs SpanObj.left ⟨0, by rw [h1]; decide⟩
    else legs SpanObj.right ⟨0, by rw [h2]; decide⟩
  desc_inj := fun W legs _ s => by
    cases s <;> funext x
    · exact Fin.elim0 (h0 ▸ x)
    · dsimp only
      have hx : x = ⟨0, by rw [h1]; decide⟩ := by
        apply Fin.ext
        have hlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt h1
        show x.val = 0; omega
      rw [hx, if_pos rfl]
    · dsimp only
      have hx : x = ⟨0, by rw [h2]; decide⟩ := by
        apply Fin.ext
        have hlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt h2
        show x.val = 0; omega
      rw [hx, if_neg (by decide)]
  desc_uniq := fun W legs _ m hm => by
    funext k
    have hk : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
    rcases hk with h0k | h1k
    · have hk0 : k = ⟨0, by decide⟩ := Fin.ext h0k
      subst hk0
      exact congrFun (hm SpanObj.left) ⟨0, by rw [h1]; decide⟩
    · have hk1 : k = ⟨1, by decide⟩ := Fin.ext h1k
      subst hk1
      exact congrFun (hm SpanObj.right) ⟨0, by rw [h2]; decide⟩

private abbrev counterCL : ColimitCocone (limFunctor counterF counterL) :=
  spanPushout101 (G := limFunctor counterF counterL) rfl rfl rfl

private abbrev counterC (d : Bool) : ColimitCocone (sliceRight counterF d) :=
  spanPushout101 (G := sliceRight counterF d) rfl rfl rfl

private abbrev counterLC : LimitCone (colimFunctor counterF counterC) where
  apex := 4
  proj := fun d k =>
    match d with
    | false => ⟨k.val / 2, by change k.val / 2 < 2; have := k.isLt; omega⟩
    | true => ⟨k.val % 2, by change k.val % 2 < 2; have := k.isLt; omega⟩
  comm := fun {d1 d2} u => by
    cases u with
    | up h =>
      subst h
      have hid : (colimFunctor counterF counterC).map (discBoolCat.id d1) =
          finSetCat.id 2 := (colimFunctor counterF counterC).map_id d1
      exact congrArg (fun f => finSetCat.comp f _) hid
  lift := fun W legs _ w =>
    ⟨2 * (legs false w).val + (legs true w).val, by
      have hf : (legs false w).val < 2 := (legs false w).isLt
      have ht : (legs true w).val < 2 := (legs true w).isLt
      omega⟩
  lift_proj := fun W legs _ d => by
    cases d <;> funext w <;> apply Fin.ext
    · dsimp only
      have ht : (legs true w).val < 2 := (legs true w).isLt
      omega
    · dsimp only
      have ht : (legs true w).val < 2 := (legs true w).isLt
      omega
  lift_uniq := fun W legs _ m hm => by
    funext w
    have h0 := congrArg Fin.val (congrFun (hm false) w)
    have h1 := congrArg Fin.val (congrFun (hm true) w)
    apply Fin.ext
    dsimp only at h0 h1 ⊢
    omega

private theorem part4_sharpness :
    ∃ (K : SmallCat) (F : CatFunctor (prodCat discBoolCat spanCat) K)
      (L : (e : SpanObj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : Bool) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C)),
      (∀ (d1 d2 : Bool), F.obj (d1, SpanObj.mid) = F.obj (d2, SpanObj.mid)) ∧
      ∀ α : K.Hom CL.apex LC.apex,
        (∀ (d : Bool) (e : SpanObj),
          K.comp (LC.proj d) (K.comp α (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) →
        ¬ IsIso K α := by
  refine ⟨finSetCat, counterF, counterL, counterCL, counterC, counterLC,
          fun _ _ => rfl, ?_⟩
  intro α hα hiso
  rcases hiso with ⟨β, _, hαβ⟩
  have h0f := congrArg Fin.val (congrFun (hα false SpanObj.left) ⟨0, by decide⟩)
  have h0t := congrArg Fin.val (congrFun (hα true SpanObj.left) ⟨0, by decide⟩)
  have h1f := congrArg Fin.val (congrFun (hα false SpanObj.right) ⟨0, by decide⟩)
  have h1t := congrArg Fin.val (congrFun (hα true SpanObj.right) ⟨0, by decide⟩)
  dsimp only [finSetCat, counterLC, counterCL, counterC, counterL, spanPushout101] at h0f h0t h1f h1t
  have hα0 : (α ⟨0, by decide⟩).val = 0 := by omega
  have hα1 : (α ⟨1, by decide⟩).val = 3 := by omega
  let x : Fin 4 := ⟨1, by decide⟩
  have hx : (α (β x)).val = 1 :=
    congrArg Fin.val (congrFun hαβ x)
  have hβ : (β x).val = 0 ∨ (β x).val = 1 := by have hlt : (β x).val < 2 := (β x).isLt; omega
  rcases hβ with hβ0 | hβ1
  · have hEq : β x = ⟨0, by decide⟩ := Fin.ext hβ0
    rw [hEq, hα0] at hx
    omega
  · have hEq : β x = ⟨1, by decide⟩ := Fin.ext hβ1
    rw [hEq, hα1] at hx
    omega

end OMA.P_mo_178429

theorem OMA.solution : type_of% @OMA.S_mo_178429.main :=
  ⟨OMA.P_mo_178429.part1_assembly,
   OMA.P_mo_178429.part1_fubini,
   OMA.P_mo_178429.part2_right_adjointable,
   fun E =>
     ⟨OMA.P_mo_178429.part3_filtered_unit E,
      OMA.P_mo_178429.part3_filtered_prod E,
      OMA.P_mo_178429.part3_filtered_eq E⟩,
   OMA.P_mo_178429.part4_sharpness⟩
