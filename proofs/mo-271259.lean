import OMAStatements.S_mo_271259

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_271259

universe u

namespace OMA.P_mo_271259

private lemma pullback_map_fst {C : Type*} [Category C] {X Y Z X' Y' Z' : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z')
    (eq₁ : f ≫ i₃ = i₁ ≫ f') (eq₂ : g ≫ i₃ = i₂ ≫ g')
    [HasPullback f g] [HasPullback f' g'] :
    pullback.map f g f' g' i₁ i₂ i₃ eq₁ eq₂ ≫ pullback.fst f' g' = pullback.fst f g ≫ i₁ :=
  pullback.lift_fst _ _ _

private lemma pullback_map_snd {C : Type*} [Category C] {X Y Z X' Y' Z' : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z')
    (eq₁ : f ≫ i₃ = i₁ ≫ f') (eq₂ : g ≫ i₃ = i₂ ≫ g')
    [HasPullback f g] [HasPullback f' g'] :
    pullback.map f g f' g' i₁ i₂ i₃ eq₁ eq₂ ≫ pullback.snd f' g' = pullback.snd f g ≫ i₂ :=
  pullback.lift_snd _ _ _

private lemma pullback_map_snd_assoc {C : Type*} [Category C] {X Y Z X' Y' Z' W : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z')
    (eq₁ : f ≫ i₃ = i₁ ≫ f') (eq₂ : g ≫ i₃ = i₂ ≫ g')
    [HasPullback f g] [HasPullback f' g'] (h : Y' ⟶ W) :
    pullback.map f g f' g' i₁ i₂ i₃ eq₁ eq₂ ≫ pullback.snd f' g' ≫ h =
      pullback.snd f g ≫ i₂ ≫ h := by
  rw [← Category.assoc, pullback_map_snd, Category.assoc]

/-! ### Part 1: Trivial torsor and forward direction -/

private noncomputable def trivialTorsorPair {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {Y : Scheme.{u}} (sY : Y ⟶ S) :
    pullback G.struct (pullback.snd G.struct sY ≫ sY) ⟶ pullback G.struct G.struct :=
  pullback.lift
    (pullback.fst G.struct (pullback.snd G.struct sY ≫ sY))
    (pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct sY)
    (by
      rw [Category.assoc, ← pullback.condition (f := G.struct) (g := sY)]
      exact pullback.condition)

private noncomputable def trivialTorsorAct {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {Y : Scheme.{u}} (sY : Y ⟶ S) :
    SchemeAction G (pullback.snd G.struct sY ≫ sY) where
  act :=
    pullback.lift
      (trivialTorsorPair G sY ≫ G.mul)
      (pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) ≫ pullback.snd G.struct sY)
      (by
        dsimp only [trivialTorsorPair]
        rw [Category.assoc, G.mul_struct, pullback.lift_fst_assoc, Category.assoc]
        exact pullback.condition)
  act_struct := by
    rw [← Category.assoc, pullback.lift_snd, Category.assoc]
  one_act := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      conv_rhs => rw [Category.id_comp]
      have h1 :
          pullback.lift ((pullback.snd G.struct sY ≫ sY) ≫ G.one) (𝟙 (pullback G.struct sY))
            (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) ≫
          trivialTorsorPair G sY =
          pullback.fst G.struct sY ≫
            pullback.lift (G.struct ≫ G.one) (𝟙 G.carrier)
              (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · dsimp only [trivialTorsorPair]
          conv_lhs => rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
          conv_rhs => rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
          rw [pullback.condition (f := G.struct) (g := sY), Category.assoc]
        · dsimp only [trivialTorsorPair]
          rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp,
            Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, h1, Category.assoc, G.one_mul, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
  mul_act := by
    apply pullback.hom_ext
    · conv_lhs => rw [Category.assoc, pullback.lift_fst]
      conv_rhs => rw [Category.assoc, pullback.lift_fst]
      let p3 := pullback (pullback.fst G.struct G.struct ≫ G.struct)
        (pullback.snd G.struct sY ≫ sY)
      let g3 : p3 ⟶ pullback (pullback.fst G.struct G.struct ≫ G.struct) G.struct :=
        pullback.lift
          (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY))
          (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct sY)
          (by
            calc
              pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
                  (pullback.snd G.struct sY ≫ sY) ≫ (pullback.fst G.struct G.struct ≫ G.struct)
                  = pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
                    (pullback.snd G.struct sY ≫ sY) ≫ (pullback.snd G.struct sY ≫ sY) :=
                    pullback.condition
              _ = pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
                    (pullback.snd G.struct sY ≫ sY) ≫ (pullback.fst G.struct sY ≫ G.struct) := by
                    rw [pullback.condition (f := G.struct) (g := sY)]
              _ = (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
                    (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct sY) ≫ G.struct :=
                    (Category.assoc _ _ _).symm)
      have hL :
          pullback.map (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) G.struct (pullback.snd G.struct sY ≫ sY) G.mul
            (𝟙 (pullback G.struct sY)) (𝟙 S)
            (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp]) ≫
          trivialTorsorPair G sY =
          g3 ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) G.struct G.struct G.struct
            G.mul (𝟙 G.carrier) (𝟙 S)
            (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · dsimp only [trivialTorsorPair, g3]
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        · dsimp only [trivialTorsorPair, g3]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback_map_snd,
            Category.comp_id, Category.assoc, pullback_map_snd, Category.comp_id,
            pullback.lift_snd]
      have hpair_fst :
          trivialTorsorPair G sY ≫ pullback.fst G.struct G.struct =
            pullback.fst G.struct (pullback.snd G.struct sY ≫ sY) :=
        pullback.lift_fst _ _ _
      have hpair_snd :
          trivialTorsorPair G sY ≫ pullback.snd G.struct G.struct =
            pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct sY :=
        pullback.lift_snd _ _ _
      have hg3_fst :
          g3 ≫ pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct =
            pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
              (pullback.snd G.struct sY ≫ sY) :=
        pullback.lift_fst _ _ _
      have hg3_snd :
          g3 ≫ pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct =
            pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
              (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct sY :=
        pullback.lift_snd _ _ _
      let b1 : p3 ⟶ pullback G.struct (pullback.snd G.struct sY ≫ sY) :=
        pullback.lift
          (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) ≫ pullback.snd G.struct G.struct)
          (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY))
          (by
            rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
            exact pullback.condition)
      let b2 : pullback G.struct (pullback.snd G.struct sY ≫ sY) ⟶ pullback G.struct sY :=
        pullback.lift (trivialTorsorPair G sY ≫ G.mul)
          (pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) ≫ pullback.snd G.struct sY)
          (by
            rw [Category.assoc, G.mul_struct, ← Category.assoc, hpair_fst, Category.assoc]
            exact pullback.condition)
      let lhsL : p3 ⟶ pullback G.struct (pullback.snd G.struct sY ≫ sY) :=
        pullback.lift
          (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct G.struct)
          (b1 ≫ b2)
          (by
            conv_lhs => rw [Category.assoc]
            conv_rhs => rw [Category.assoc, pullback.lift_snd_assoc]
            conv_rhs => arg 2; rw [Category.assoc]
            conv_rhs => rw [pullback.lift_snd_assoc]
            exact pullback.condition)
      let c1 : pullback (pullback.fst G.struct G.struct ≫ G.struct) G.struct ⟶
          pullback G.struct G.struct :=
        pullback.lift
          (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
            pullback.snd G.struct G.struct)
          (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct)
          (by
            rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
            exact pullback.condition)
      let rhsR : pullback (pullback.fst G.struct G.struct ≫ G.struct) G.struct ⟶
          pullback G.struct G.struct :=
        pullback.lift
          (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
            pullback.fst G.struct G.struct)
          (c1 ≫ G.mul)
          (by
            rw [Category.assoc, Category.assoc, G.mul_struct, pullback.lift_fst_assoc,
              Category.assoc, pullback.condition (f := G.struct) (g := G.struct)])
      have hlhsL_fst : lhsL ≫ pullback.fst G.struct (pullback.snd G.struct sY ≫ sY) =
          pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct G.struct :=
        pullback.lift_fst _ _ _
      have hlhsL_snd : lhsL ≫ pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) = b1 ≫ b2 :=
        pullback.lift_snd _ _ _
      have hb2_fst : b2 ≫ pullback.fst G.struct sY = trivialTorsorPair G sY ≫ G.mul :=
        pullback.lift_fst _ _ _
      have hb1_fst : b1 ≫ pullback.fst G.struct (pullback.snd G.struct sY ≫ sY) =
          pullback.fst (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) ≫ pullback.snd G.struct G.struct :=
        pullback.lift_fst _ _ _
      have hb1_snd : b1 ≫ pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) =
          pullback.snd (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) :=
        pullback.lift_snd _ _ _
      have hrhsR_fst : rhsR ≫ pullback.fst G.struct G.struct =
          pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
            pullback.fst G.struct G.struct :=
        pullback.lift_fst _ _ _
      have hrhsR_snd : rhsR ≫ pullback.snd G.struct G.struct = c1 ≫ G.mul :=
        pullback.lift_snd _ _ _
      have hc1_fst : c1 ≫ pullback.fst G.struct G.struct =
          pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
            pullback.snd G.struct G.struct :=
        pullback.lift_fst _ _ _
      have hc1_snd : c1 ≫ pullback.snd G.struct G.struct =
          pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct :=
        pullback.lift_snd _ _ _
      have hR : lhsL ≫ trivialTorsorPair G sY = g3 ≫ rhsR := by
        apply pullback.hom_ext
        · rw [Category.assoc, hpair_fst, hlhsL_fst, Category.assoc, hrhsR_fst,
            ← Category.assoc, hg3_fst]
        · rw [Category.assoc, hpair_snd, ← Category.assoc, hlhsL_snd, Category.assoc, hb2_fst,
            Category.assoc, hrhsR_snd, ← Category.assoc, ← Category.assoc]
          congr 1
          apply pullback.hom_ext
          · rw [Category.assoc, hpair_fst, hb1_fst, Category.assoc, hc1_fst,
              ← Category.assoc, hg3_fst]
          · rw [Category.assoc, hpair_snd, ← Category.assoc, hb1_snd, Category.assoc, hc1_snd,
              hg3_snd]
      have h_assoc :
          pullback.map (pullback.fst G.struct G.struct ≫ G.struct) G.struct G.struct G.struct
            G.mul (𝟙 G.carrier) (𝟙 S)
            (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp]) ≫
          G.mul = rhsR ≫ G.mul := G.mul_assoc
      have h_lhs :
          pullback.map (pullback.fst G.struct G.struct ≫ G.struct)
            (pullback.snd G.struct sY ≫ sY) G.struct (pullback.snd G.struct sY ≫ sY) G.mul
            (𝟙 (pullback G.struct sY)) (𝟙 S)
            (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp]) ≫
          trivialTorsorPair G sY ≫ G.mul =
          lhsL ≫ trivialTorsorPair G sY ≫ G.mul := by
        calc
          _ = (pullback.map (pullback.fst G.struct G.struct ≫ G.struct)
                (pullback.snd G.struct sY ≫ sY) G.struct (pullback.snd G.struct sY ≫ sY) G.mul
                (𝟙 (pullback G.struct sY)) (𝟙 S)
                (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp]) ≫
              trivialTorsorPair G sY) ≫ G.mul := (Category.assoc _ _ _).symm
          _ = (g3 ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) G.struct G.struct G.struct
                G.mul (𝟙 G.carrier) (𝟙 S)
                (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp])) ≫
              G.mul := by rw [hL]
          _ = g3 ≫ (rhsR ≫ G.mul) := by rw [Category.assoc, h_assoc]
          _ = (g3 ≫ rhsR) ≫ G.mul := (Category.assoc _ _ _).symm
          _ = (lhsL ≫ trivialTorsorPair G sY) ≫ G.mul := by rw [← hR]
          _ = lhsL ≫ trivialTorsorPair G sY ≫ G.mul := Category.assoc _ _ _
      exact h_lhs
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]

private noncomputable def trivialTorsor {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {Y : Scheme.{u}} (sY : Y ⟶ S) : GTorsor G sY where
  carrier := pullback G.struct sY
  pi := pullback.snd G.struct sY
  act := trivialTorsorAct G sY
  pi_invariant := pullback.lift_snd _ _ _
  isSurjective := by
    let sec : Y ⟶ pullback G.struct sY :=
      pullback.lift (sY ≫ G.one) (𝟙 Y)
        (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp])
    refine ⟨fun y ↦ ⟨sec y, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    rfl
  isFlat := by
    have : Flat G.struct := G.isFlat
    infer_instance
  isAffine := MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback G.struct sY) G.isAffine
  actionShear_isIso := by
    let pi := pullback.snd G.struct sY
    let act := trivialTorsorAct G sY
    let σ : pullback G.struct (pi ≫ sY) ⟶ pullback pi pi :=
      pullback.lift act.act (pullback.snd G.struct (pi ≫ sY)) (pullback.lift_snd _ _ _)
    have hσ_fst : σ ≫ pullback.fst pi pi = act.act := pullback.lift_fst _ _ _
    have hσ_snd : σ ≫ pullback.snd pi pi = pullback.snd G.struct (pi ≫ sY) := pullback.lift_snd _ _ _
    have hg'_eq :
        (pullback.fst pi pi ≫ pullback.fst G.struct sY) ≫ G.struct =
        ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) ≫ G.struct := by
      calc
        (pullback.fst pi pi ≫ pullback.fst G.struct sY) ≫ G.struct
            = pullback.fst pi pi ≫ (pullback.fst G.struct sY ≫ G.struct) := Category.assoc _ _ _
        _ = pullback.fst pi pi ≫ (pi ≫ sY) := by rw [pullback.condition]
        _ = (pullback.fst pi pi ≫ pi) ≫ sY := (Category.assoc _ _ _).symm
        _ = (pullback.snd pi pi ≫ pi) ≫ sY := by rw [pullback.condition]
        _ = pullback.snd pi pi ≫ (pi ≫ sY) := Category.assoc _ _ _
        _ = pullback.snd pi pi ≫ (pullback.fst G.struct sY ≫ G.struct) := by
            rw [pullback.condition]
        _ = (pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.struct :=
            (Category.assoc _ _ _).symm
        _ = ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) ≫ G.struct := by
            rw [Category.assoc (pullback.snd pi pi ≫ pullback.fst G.struct sY), G.inv_struct]
    let σ_inv : pullback pi pi ⟶ pullback G.struct (pi ≫ sY) :=
      pullback.lift
        (pullback.lift
          (pullback.fst pi pi ≫ pullback.fst G.struct sY)
          ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) hg'_eq ≫ G.mul)
        (pullback.snd pi pi)
        (by
          rw [Category.assoc, G.mul_struct, pullback.lift_fst_assoc, Category.assoc,
            pullback.condition, ← Category.assoc, pullback.condition, Category.assoc])
    refine ⟨⟨σ_inv, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        let t : pullback G.struct (pi ≫ sY) ⟶
            pullback (pullback.fst G.struct G.struct ≫ G.struct) G.struct :=
          pullback.lift
            (pullback.lift
              (pullback.fst G.struct (pi ≫ sY))
              (pullback.snd G.struct (pi ≫ sY) ≫ pullback.fst G.struct sY)
              (by
                rw [Category.assoc, ← pullback.condition (f := G.struct) (g := sY)]
                exact pullback.condition))
            ((pullback.snd G.struct (pi ≫ sY) ≫ pullback.fst G.struct sY) ≫ G.inv)
            (by
              rw [pullback.lift_fst_assoc, Category.assoc, G.inv_struct,
                Category.assoc, ← pullback.condition (f := G.struct) (g := sY)]
              exact pullback.condition)
        have h1 :
            σ ≫ pullback.lift
              (pullback.fst pi pi ≫ pullback.fst G.struct sY)
              ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) hg'_eq =
            t ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) G.struct G.struct G.struct
              G.mul (𝟙 G.carrier) (𝟙 S)
              (by rw [Category.comp_id, G.mul_struct])
              (by rw [Category.comp_id, Category.id_comp]) := by
          apply pullback.hom_ext
          · conv_lhs => rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hσ_fst]
            conv_rhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
            dsimp only [act, trivialTorsorAct]
            rw [pullback.lift_fst]
            rfl
          · conv_lhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← Category.assoc, hσ_snd]
            conv_rhs => rw [Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd]
        rw [← Category.assoc, h1, Category.assoc, G.mul_assoc]
        have h2 :
            t ≫ pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
                pullback.fst G.struct G.struct)
              (pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
                  pullback.snd G.struct G.struct)
                (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct)
                (by
                  rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                  exact pullback.condition) ≫ G.mul)
              (by
                rw [Category.assoc, Category.assoc, G.mul_struct, pullback.lift_fst_assoc,
                  Category.assoc, pullback.condition (f := G.struct) (g := G.struct)]) =
            pullback.fst G.struct (pi ≫ sY) ≫
              pullback.lift (𝟙 G.carrier) (G.struct ≫ G.one)
                (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
              Category.assoc, pullback.lift_fst, Category.comp_id]
          · conv_lhs => rw [Category.assoc, pullback.lift_snd]
            conv_rhs => rw [Category.assoc, pullback.lift_snd]
            have h3 :
                t ≫ pullback.lift
                  (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
                    pullback.snd G.struct G.struct)
                  (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct)
                  (by
                    rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                    exact pullback.condition) =
                (pullback.snd G.struct (pi ≫ sY) ≫ pullback.fst G.struct sY) ≫
                  pullback.lift (𝟙 G.carrier) G.inv (by rw [G.inv_struct, Category.id_comp]) := by
              apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
                  Category.assoc, pullback.lift_fst, Category.comp_id]
              · conv_lhs => rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
                conv_rhs => rw [Category.assoc, pullback.lift_snd]
            rw [← Category.assoc, h3, Category.assoc, G.mul_inv, ← Category.assoc,
              ← Category.assoc, Category.assoc _ (pullback.fst G.struct sY) G.struct,
              pullback.condition (f := G.struct) (g := sY),
              ← pullback.condition (f := G.struct) (g := pi ≫ sY), Category.assoc]
        rw [← Category.assoc, h2, Category.assoc, G.mul_one, Category.comp_id]
      · conv_lhs => rw [Category.assoc, pullback.lift_snd, hσ_snd]
        conv_rhs => rw [Category.id_comp]
    · apply pullback.hom_ext
      · conv_lhs => rw [Category.assoc, hσ_fst]
        conv_rhs => rw [Category.id_comp]
        apply pullback.hom_ext
        · conv_lhs =>
            dsimp only [act, trivialTorsorAct]
            rw [Category.assoc, pullback.lift_fst]
          let t : pullback pi pi ⟶
              pullback (pullback.fst G.struct G.struct ≫ G.struct) G.struct :=
            pullback.lift
              (pullback.lift
                (pullback.fst pi pi ≫ pullback.fst G.struct sY)
                ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) hg'_eq)
              (pullback.snd pi pi ≫ pullback.fst G.struct sY)
              (by
                rw [pullback.lift_fst_assoc]
                calc
                  (pullback.fst pi pi ≫ pullback.fst G.struct sY) ≫ G.struct
                      = ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) ≫ G.struct :=
                        hg'_eq
                  _ = (pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.struct := by
                      rw [Category.assoc, G.inv_struct])
          have h1 :
              σ_inv ≫ trivialTorsorPair G sY =
              t ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) G.struct G.struct
                G.struct G.mul (𝟙 G.carrier) (𝟙 S)
                (by rw [Category.comp_id, G.mul_struct])
                (by rw [Category.comp_id, Category.id_comp]) := by
            apply pullback.hom_ext
            · dsimp only [trivialTorsorPair]
              conv_lhs => rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
              conv_rhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
            · dsimp only [trivialTorsorPair]
              rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
                Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd]
          rw [← Category.assoc, h1, Category.assoc, G.mul_assoc]
          have h2 :
              t ≫ pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
                  pullback.fst G.struct G.struct)
                (pullback.lift
                  (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
                    pullback.snd G.struct G.struct)
                  (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct)
                  (by
                    rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                    exact pullback.condition) ≫
                  G.mul)
                (by
                  rw [Category.assoc, Category.assoc, G.mul_struct, pullback.lift_fst_assoc,
                    Category.assoc, pullback.condition (f := G.struct) (g := G.struct)]) =
              (pullback.fst pi pi ≫ pullback.fst G.struct sY) ≫
                pullback.lift (𝟙 G.carrier) (G.struct ≫ G.one)
                  (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
                Category.assoc, pullback.lift_fst, Category.comp_id]
            · conv_lhs => rw [Category.assoc, pullback.lift_snd]
              conv_rhs => rw [Category.assoc, pullback.lift_snd]
              have h3 :
                  t ≫ pullback.lift
                    (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) G.struct ≫
                      pullback.snd G.struct G.struct)
                    (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) G.struct)
                    (by
                      rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                      exact pullback.condition) =
                  (pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫
                    pullback.lift G.inv (𝟙 G.carrier) (by rw [G.inv_struct, Category.id_comp]) := by
                apply pullback.hom_ext
                · conv_lhs => rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
                  conv_rhs => rw [Category.assoc, pullback.lift_fst]
                · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
                    pullback.lift_snd, Category.comp_id]
              rw [← Category.assoc, h3, Category.assoc, G.inv_mul, ← Category.assoc,
                ← Category.assoc]
              congr 1
              calc
                (pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.struct
                    = ((pullback.snd pi pi ≫ pullback.fst G.struct sY) ≫ G.inv) ≫ G.struct := by
                      conv_rhs => rw [Category.assoc, G.inv_struct]
                _ = (pullback.fst pi pi ≫ pullback.fst G.struct sY) ≫ G.struct := hg'_eq.symm
          rw [← Category.assoc, h2, Category.assoc, G.mul_one, Category.comp_id]
        · dsimp only [act, trivialTorsorAct]
          rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
          exact pullback.condition.symm
      · conv_lhs => rw [Category.assoc, hσ_snd, pullback.lift_snd]
        conv_rhs => rw [Category.id_comp]

private noncomputable def canonicalAtlasObj {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {Y : Scheme.{u}} {sY : Y ⟶ S} (actY : SchemeAction G sY) :
    QuotientStackObj G actY sY where
  torsor := trivialTorsor G sY
  map :=
    { hom := actY.act
      hom_struct := actY.act_struct
      equivariant := by
        let q : pullback G.struct (pullback.snd G.struct sY ≫ sY) ⟶
            pullback (pullback.fst G.struct G.struct ≫ G.struct) sY :=
          pullback.lift
            (pullback.lift
              (pullback.fst G.struct (pullback.snd G.struct sY ≫ sY))
              (pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) ≫ pullback.fst G.struct sY)
              (by
                rw [Category.assoc, ← pullback.condition (f := G.struct) (g := sY)]
                exact pullback.condition))
            (pullback.snd G.struct (pullback.snd G.struct sY ≫ sY) ≫ pullback.snd G.struct sY)
            (by
              rw [pullback.lift_fst_assoc, Category.assoc]
              exact pullback.condition)
        have h1 :
            pullback.map G.struct (pullback.snd G.struct sY ≫ sY) G.struct sY (𝟙 G.carrier)
              actY.act (𝟙 S) (by rw [Category.comp_id, Category.id_comp])
              (by rw [Category.comp_id, actY.act_struct]) =
            q ≫ pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
                pullback.fst G.struct G.struct)
              (pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
                  pullback.snd G.struct G.struct)
                (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sY)
                (by
                  rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                  exact pullback.condition) ≫ actY.act)
              (by
                conv_rhs => rw [Category.assoc, actY.act_struct, pullback.lift_snd_assoc]
                rw [Category.assoc]
                exact pullback.condition) := by
          apply pullback.hom_ext
          · rw [pullback_map_fst, Category.comp_id, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, pullback.lift_fst]
          · rw [pullback_map_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        have h2 :
            (trivialTorsorAct G sY).act =
            q ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sY G.struct sY G.mul
              (𝟙 Y) (𝟙 S) (by rw [Category.comp_id, G.mul_struct])
              (by rw [Category.comp_id, Category.id_comp]) := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
            exact pullback.lift_fst _ _ _
          · rw [Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd]
            exact pullback.lift_snd _ _ _
        dsimp only [trivialTorsor]
        conv_lhs => rw [h1, Category.assoc]
        conv_rhs => rw [h2, Category.assoc]
        exact congrArg (q ≫ ·) actY.mul_act.symm }

private lemma property_of_quotient {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    (actX : SchemeAction G sX) (actY : SchemeAction G sY)
    (f : EquivariantHom G actX actY)
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hQ : QuotientMapHasProperty G f P) : P f.hom := by
  let ξ₀ := canonicalAtlasObj G actY
  obtain ⟨T', ι, liftUniv, hPι, hUniv⟩ := hQ Y sY ξ₀
  let secY : Y ⟶ ξ₀.torsor.carrier :=
    pullback.lift (sY ≫ G.one) (𝟙 Y)
      (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp])
  let fstG : ξ₀.torsor.carrier ⟶ G.carrier := pullback.fst G.struct sY
  have hfstG_cond : fstG ≫ G.struct = ξ₀.torsor.pi ≫ sY := pullback.condition
  have hsecY_pi : secY ≫ ξ₀.torsor.pi = 𝟙 Y := pullback.lift_snd _ _ _
  have hsecY_fst : secY ≫ fstG = sY ≫ G.one := pullback.lift_fst _ _ _
  have hsecY_act : secY ≫ ξ₀.map.hom = 𝟙 Y := actY.one_act
  -- Build the lift on X over f.hom : X ⟶ Y
  let gxX : pullback f.hom ξ₀.torsor.pi ⟶ pullback G.struct sX :=
    pullback.lift
      (pullback.snd f.hom ξ₀.torsor.pi ≫ fstG)
      (pullback.fst f.hom ξ₀.torsor.pi)
      (by
        calc
          (pullback.snd f.hom ξ₀.torsor.pi ≫ fstG) ≫ G.struct
              = pullback.snd f.hom ξ₀.torsor.pi ≫ (fstG ≫ G.struct) := Category.assoc _ _ _
          _ = pullback.snd f.hom ξ₀.torsor.pi ≫ (ξ₀.torsor.pi ≫ sY) := by rw [hfstG_cond]
          _ = (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi) ≫ sY := (Category.assoc _ _ _).symm
          _ = (pullback.fst f.hom ξ₀.torsor.pi ≫ f.hom) ≫ sY := by rw [pullback.condition]
          _ = pullback.fst f.hom ξ₀.torsor.pi ≫ sX := by rw [Category.assoc, f.hom_struct])
  let liftX : QuotientFiberLift G f ξ₀ f.hom :=
    { lift := gxX ≫ actX.act
      lift_struct := by
        dsimp only [gxX]
        rw [Category.assoc, actX.act_struct, pullback.lift_snd_assoc]
        calc
          pullback.fst f.hom ξ₀.torsor.pi ≫ sX
              = pullback.fst f.hom ξ₀.torsor.pi ≫ (f.hom ≫ sY) := by rw [f.hom_struct]
          _ = (pullback.fst f.hom ξ₀.torsor.pi ≫ f.hom) ≫ sY := (Category.assoc _ _ _).symm
          _ = (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi) ≫ sY := by rw [pullback.condition]
          _ = pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY := Category.assoc _ _ _
      lift_equivariant := by
        let q : pullback G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ⟶
            pullback (pullback.fst G.struct G.struct ≫ G.struct) sX :=
          pullback.lift
            (pullback.lift
              (pullback.fst G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY))
              (pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
                pullback.snd f.hom ξ₀.torsor.pi ≫ fstG)
              (by
                rw [pullback.condition, Category.assoc, Category.assoc, ← hfstG_cond]))
            (pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
              pullback.fst f.hom ξ₀.torsor.pi)
            (by
              rw [pullback.lift_fst_assoc, pullback.condition]
              calc
                pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
                    pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY
                    = pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
                        ((pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi) ≫ sY) := by
                      rw [Category.assoc]
                _ = pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
                      ((pullback.fst f.hom ξ₀.torsor.pi ≫ f.hom) ≫ sY) := by
                    rw [pullback.condition]
                _ = (pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
                      pullback.fst f.hom ξ₀.torsor.pi) ≫ sX := by
                    rw [Category.assoc, f.hom_struct, Category.assoc])
        have hL :
            pullback.map G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) G.struct sX
              (𝟙 G.carrier) (gxX ≫ actX.act) (𝟙 S)
              (by rw [Category.comp_id, Category.id_comp])
              (by
                dsimp only [gxX]
                rw [Category.comp_id, Category.assoc, actX.act_struct, pullback.lift_snd_assoc]
                exact (calc
                  pullback.fst f.hom ξ₀.torsor.pi ≫ sX
                      = pullback.fst f.hom ξ₀.torsor.pi ≫ (f.hom ≫ sY) := by rw [f.hom_struct]
                  _ = (pullback.fst f.hom ξ₀.torsor.pi ≫ f.hom) ≫ sY := (Category.assoc _ _ _).symm
                  _ = (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi) ≫ sY := by rw [pullback.condition]
                  _ = pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY := Category.assoc _ _ _).symm) =
            q ≫ pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                pullback.fst G.struct G.struct)
              (pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                  pullback.snd G.struct G.struct)
                (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sX)
                  (by
                    rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                    exact pullback.condition) ≫ actX.act)
                (by
                  conv_rhs => rw [Category.assoc, actX.act_struct, pullback.lift_snd_assoc]
                  rw [Category.assoc]
                  exact pullback.condition) := by
          apply pullback.hom_ext
          · rw [pullback_map_fst, Category.comp_id, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, pullback.lift_fst]
          · conv_lhs => rw [pullback_map_snd, ← Category.assoc]
            conv_rhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · dsimp only [gxX, q]
              rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
                pullback.lift_fst_assoc, pullback.lift_snd]
            · dsimp only [gxX, q]
              rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
                pullback.lift_snd]
        have hR :
            pullback.lift
              (pullback.snd G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
                pullback.fst f.hom ξ₀.torsor.pi)
              (pullback.map G.struct (pullback.snd f.hom ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY)
                G.struct (ξ₀.torsor.pi ≫ sY) (𝟙 G.carrier) (pullback.snd f.hom ξ₀.torsor.pi) (𝟙 S)
                (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]) ≫
                ξ₀.torsor.act.act)
              (by
                conv_rhs => rw [Category.assoc, ξ₀.torsor.pi_invariant, pullback_map_snd_assoc]
                rw [Category.assoc, pullback.condition]) ≫ gxX =
            q ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sX G.struct sX G.mul
              (𝟙 X) (𝟙 S) (by rw [Category.comp_id, G.mul_struct])
              (by rw [Category.comp_id, Category.id_comp]) := by
          apply pullback.hom_ext
          · conv_lhs => rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
            conv_rhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
            have hact_fst : ξ₀.torsor.act.act ≫ fstG =
                pullback.lift (pullback.fst G.struct (ξ₀.torsor.pi ≫ sY))
                  (pullback.snd G.struct (ξ₀.torsor.pi ≫ sY) ≫ fstG)
                  (by rw [Category.assoc, hfstG_cond]; exact pullback.condition) ≫ G.mul :=
              pullback.lift_fst _ _ _
            conv_lhs => rw [Category.assoc, hact_fst, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · conv_lhs => rw [Category.assoc, pullback.lift_fst, pullback_map_fst, Category.comp_id]
              conv_rhs => rw [pullback.lift_fst]
            · conv_lhs => rw [Category.assoc, pullback.lift_snd, pullback_map_snd_assoc]
              conv_rhs => rw [pullback.lift_snd]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.assoc,
              pullback_map_snd, Category.comp_id, pullback.lift_snd]
        conv_lhs => rw [hL, Category.assoc, ← actX.mul_act, ← Category.assoc, ← hR, Category.assoc]
      lift_comp := by
        rw [Category.assoc, ← f.equivariant, ← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · dsimp only [gxX]
          rw [Category.assoc, pullback_map_fst, Category.comp_id, pullback.lift_fst]
          rfl
        · dsimp only [gxX]
          rw [Category.assoc, pullback_map_snd, pullback.lift_snd_assoc, pullback.condition]
          rfl }
  -- Get u : X ⟶ T' from universal property
  obtain ⟨u, ⟨hu, huLift⟩, _⟩ := hUniv X f.hom liftX
  -- Construct v : T' ⟶ X by evaluating liftUniv at the identity section
  let secT' : T' ⟶ pullback ι ξ₀.torsor.pi :=
    pullback.lift (𝟙 T') (ι ≫ secY)
      (by rw [Category.id_comp, Category.assoc, hsecY_pi, Category.comp_id])
  let v : T' ⟶ X := secT' ≫ liftUniv.lift
  have hv_comp : v ≫ f.hom = ι := by
    dsimp only [v, secT']
    rw [Category.assoc, liftUniv.lift_comp, pullback.lift_snd_assoc, Category.assoc,
      hsecY_act, Category.comp_id]
  have huv : u ≫ v = 𝟙 X := by
    let secX : X ⟶ pullback f.hom ξ₀.torsor.pi :=
      pullback.lift (𝟙 X) (f.hom ≫ secY)
        (by rw [Category.id_comp, Category.assoc, hsecY_pi, Category.comp_id])
    have hsec : u ≫ secT' = secX ≫
        pullback.lift (pullback.fst f.hom ξ₀.torsor.pi ≫ u) (pullback.snd f.hom ξ₀.torsor.pi)
          (by rw [Category.assoc, hu, pullback.condition]) := by
      apply pullback.hom_ext
      · dsimp only [secT', secX]
        rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
      · dsimp only [secT', secX]
        conv_lhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hu]
        conv_rhs => rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    calc
      u ≫ v = (u ≫ secT') ≫ liftUniv.lift := (Category.assoc _ _ _).symm
      _ = secX ≫ (pullback.lift (pullback.fst f.hom ξ₀.torsor.pi ≫ u)
            (pullback.snd f.hom ξ₀.torsor.pi)
            (by rw [Category.assoc, hu, pullback.condition]) ≫ liftUniv.lift) := by
          rw [hsec, Category.assoc]
      _ = secX ≫ liftX.lift := by rw [huLift]
      _ = (secX ≫ gxX) ≫ actX.act := (Category.assoc _ _ _).symm
      _ = pullback.lift (sX ≫ G.one) (𝟙 X)
            (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) ≫
            actX.act := by
          congr 1
          apply pullback.hom_ext
          · dsimp only [secX, gxX]
            rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc,
              hsecY_fst, ← Category.assoc, f.hom_struct]
            exact (pullback.lift_fst _ _ _).symm
          · dsimp only [secX, gxX]
            rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
      _ = 𝟙 X := actX.one_act
  -- Show v ≫ u = 𝟙 T' by uniqueness of hUniv T' ι liftUniv
  have hvu : v ≫ u = 𝟙 T' := by
    obtain ⟨_, _, hUniq⟩ := hUniv T' ι liftUniv
    have h_id : ∃ (h : 𝟙 T' ≫ ι = ι),
        pullback.lift (pullback.fst ι ξ₀.torsor.pi ≫ 𝟙 T') (pullback.snd ι ξ₀.torsor.pi)
          (by rw [Category.assoc, h, pullback.condition]) ≫ liftUniv.lift = liftUniv.lift := by
      refine ⟨Category.id_comp ι, ?_⟩
      have h_eq : pullback.lift (pullback.fst ι ξ₀.torsor.pi ≫ 𝟙 T') (pullback.snd ι ξ₀.torsor.pi)
          (by rw [Category.assoc, Category.id_comp, pullback.condition]) = 𝟙 _ := by
        apply pullback.hom_ext <;> simp
      rw [h_eq, Category.id_comp]
    have h_vu : ∃ (h : (v ≫ u) ≫ ι = ι),
        pullback.lift (pullback.fst ι ξ₀.torsor.pi ≫ (v ≫ u)) (pullback.snd ι ξ₀.torsor.pi)
          (by rw [Category.assoc, h, pullback.condition]) ≫ liftUniv.lift = liftUniv.lift := by
      refine ⟨by rw [Category.assoc, hu, hv_comp], ?_⟩
      -- Factor through liftX.lift via pullback.lift (fst ≫ v) snd
      have hfac :
          pullback.lift (pullback.fst ι ξ₀.torsor.pi ≫ (v ≫ u)) (pullback.snd ι ξ₀.torsor.pi)
            (by rw [Category.assoc, Category.assoc, hu, hv_comp, pullback.condition]) =
          pullback.lift (pullback.fst ι ξ₀.torsor.pi ≫ v) (pullback.snd ι ξ₀.torsor.pi)
            (by rw [Category.assoc, hv_comp, pullback.condition]) ≫
          pullback.lift (pullback.fst f.hom ξ₀.torsor.pi ≫ u) (pullback.snd f.hom ξ₀.torsor.pi)
            (by rw [Category.assoc, hu, pullback.condition]) := by
        apply pullback.hom_ext
        · conv_lhs => rw [pullback.lift_fst]
          conv_rhs => rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
        · conv_lhs => rw [pullback.lift_snd]
          conv_rhs => rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      rw [hfac, Category.assoc, huLift]
      -- Now show pullback.lift (fst ≫ v) snd _ ≫ gxX ≫ actX.act = liftUniv.lift using equivariance!
      let q : pullback ι ξ₀.torsor.pi ⟶
          pullback G.struct (pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) :=
        pullback.lift
          (pullback.snd ι ξ₀.torsor.pi ≫ fstG)
          (pullback.fst ι ξ₀.torsor.pi ≫ secT')
          (by
            dsimp only [secT']
            conv_lhs => rw [Category.assoc, hfstG_cond]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_snd_assoc, Category.assoc,
                ← Category.assoc secY, hsecY_pi, Category.id_comp,
                ← Category.assoc (pullback.fst ι _), pullback.condition, Category.assoc])
      have hqL :
          q ≫ pullback.map G.struct (pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) G.struct sX
            (𝟙 G.carrier) liftUniv.lift (𝟙 S)
            (by rw [Category.comp_id, Category.id_comp])
            (by rw [Category.comp_id, liftUniv.lift_struct]) =
          pullback.lift (pullback.fst ι ξ₀.torsor.pi ≫ v) (pullback.snd ι ξ₀.torsor.pi)
            (by rw [Category.assoc, hv_comp, pullback.condition]) ≫ gxX := by
        apply pullback.hom_ext
        · have hq_fst : q ≫ pullback.fst _ _ = pullback.snd ι ξ₀.torsor.pi ≫ fstG :=
            pullback.lift_fst _ _ _
          dsimp only [gxX]
          conv_lhs => rw [Category.assoc, pullback_map_fst, Category.comp_id, hq_fst]
          conv_rhs => rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
        · have hq_snd : q ≫ pullback.snd _ _ = pullback.fst ι ξ₀.torsor.pi ≫ secT' :=
            pullback.lift_snd _ _ _
          dsimp only [gxX, v]
          conv_lhs => rw [Category.assoc, pullback_map_snd, ← Category.assoc, hq_snd]
          conv_rhs => rw [Category.assoc, pullback.lift_snd, pullback.lift_fst]
          exact Category.assoc _ _ _
      have hqR :
          q ≫ pullback.lift
            (pullback.snd G.struct (pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY) ≫
              pullback.fst ι ξ₀.torsor.pi)
            (pullback.map G.struct (pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY)
              G.struct (ξ₀.torsor.pi ≫ sY) (𝟙 G.carrier) (pullback.snd ι ξ₀.torsor.pi) (𝟙 S)
              (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]) ≫
              ξ₀.torsor.act.act)
            (by
              conv_rhs => rw [Category.assoc, ξ₀.torsor.pi_invariant, pullback_map_snd_assoc]
              rw [Category.assoc, pullback.condition]) = 𝟙 (pullback ι ξ₀.torsor.pi) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc,
            Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · conv_lhs => rw [Category.assoc, pullback.lift_snd]
          conv_rhs => rw [Category.id_comp]
          have hq_fst : q ≫ pullback.fst _ _ = pullback.snd ι ξ₀.torsor.pi ≫ fstG :=
            pullback.lift_fst _ _ _
          have hq_snd : q ≫ pullback.snd _ _ = pullback.fst ι ξ₀.torsor.pi ≫ secT' :=
            pullback.lift_snd _ _ _
          have hsecT'_snd : secT' ≫ pullback.snd ι ξ₀.torsor.pi = ι ≫ secY :=
            pullback.lift_snd _ _ _
          apply pullback.hom_ext
          · change (q ≫ _ ≫ ξ₀.torsor.act.act) ≫ fstG = pullback.snd ι ξ₀.torsor.pi ≫ fstG
            have hact_fst : ξ₀.torsor.act.act ≫ fstG =
                pullback.lift (pullback.fst G.struct (ξ₀.torsor.pi ≫ sY))
                  (pullback.snd G.struct (ξ₀.torsor.pi ≫ sY) ≫ fstG)
                  (by rw [Category.assoc, hfstG_cond]; exact pullback.condition) ≫ G.mul :=
              pullback.lift_fst _ _ _
            have hm :
                q ≫ pullback.map G.struct (pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi ≫ sY)
                  G.struct (ξ₀.torsor.pi ≫ sY) (𝟙 G.carrier) (pullback.snd ι ξ₀.torsor.pi) (𝟙 S)
                  (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]) ≫
                pullback.lift
                  (pullback.fst G.struct (ξ₀.torsor.pi ≫ sY))
                  (pullback.snd G.struct (ξ₀.torsor.pi ≫ sY) ≫ fstG)
                  (by rw [Category.assoc, hfstG_cond]; exact pullback.condition) =
                (pullback.snd ι ξ₀.torsor.pi ≫ fstG) ≫
                  pullback.lift (𝟙 G.carrier) (G.struct ≫ G.one)
                    (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
              apply pullback.hom_ext
              · conv_lhs =>
                  rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback_map_fst,
                    Category.comp_id, hq_fst]
                conv_rhs => rw [Category.assoc, pullback.lift_fst, Category.comp_id]
              · conv_lhs =>
                  rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback_map_snd_assoc,
                    ← Category.assoc, hq_snd, Category.assoc, ← Category.assoc secT', hsecT'_snd,
                    Category.assoc, hsecY_fst]
                conv_rhs =>
                  rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
                    Category.assoc _ fstG G.struct, hfstG_cond, ← Category.assoc,
                    ← pullback.condition, Category.assoc, Category.assoc]
            calc
              (q ≫ _ ≫ ξ₀.torsor.act.act) ≫ fstG
                  = q ≫ _ ≫ (ξ₀.torsor.act.act ≫ fstG) := by
                    rw [Category.assoc, Category.assoc]
              _ = (q ≫ _ ≫ pullback.lift (pullback.fst G.struct (ξ₀.torsor.pi ≫ sY))
                    (pullback.snd G.struct (ξ₀.torsor.pi ≫ sY) ≫ fstG)
                    (by rw [Category.assoc, hfstG_cond]; exact pullback.condition)) ≫ G.mul := by
                    rw [hact_fst, ← Category.assoc, ← Category.assoc, Category.assoc q]
              _ = ((pullback.snd ι ξ₀.torsor.pi ≫ fstG) ≫
                    pullback.lift (𝟙 G.carrier) (G.struct ≫ G.one)
                      (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp])) ≫
                    G.mul := by rw [hm]
              _ = pullback.snd ι ξ₀.torsor.pi ≫ fstG := by
                    rw [Category.assoc, G.mul_one, Category.comp_id]
          · change (q ≫ _ ≫ ξ₀.torsor.act.act) ≫ ξ₀.torsor.pi =
              pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi
            calc
              (q ≫ _ ≫ ξ₀.torsor.act.act) ≫ ξ₀.torsor.pi
                  = q ≫ _ ≫ (ξ₀.torsor.act.act ≫ ξ₀.torsor.pi) := by
                    rw [Category.assoc, Category.assoc]
              _ = q ≫ _ ≫ (pullback.snd G.struct (ξ₀.torsor.pi ≫ sY) ≫ ξ₀.torsor.pi) := by
                    rw [ξ₀.torsor.pi_invariant]
              _ = (q ≫ pullback.snd _ _) ≫ pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi := by
                    rw [pullback_map_snd_assoc, ← Category.assoc]
              _ = pullback.fst ι ξ₀.torsor.pi ≫ (secT' ≫ pullback.snd ι ξ₀.torsor.pi) ≫
                    ξ₀.torsor.pi := by
                    rw [hq_snd, Category.assoc, Category.assoc]
              _ = pullback.fst ι ξ₀.torsor.pi ≫ ι ≫ (secY ≫ ξ₀.torsor.pi) := by
                    rw [hsecT'_snd, Category.assoc]
              _ = pullback.snd ι ξ₀.torsor.pi ≫ ξ₀.torsor.pi := by
                    rw [hsecY_pi, Category.comp_id, pullback.condition]
      rw [← Category.assoc, ← hqL, Category.assoc, liftUniv.lift_equivariant,
        ← Category.assoc, hqR, Category.id_comp]
    exact (hUniq (v ≫ u) h_vu).trans (hUniq (𝟙 T') h_id).symm
  let e : X ≅ T' := ⟨u, v, huv, hvu⟩
  have hcomp : e.hom ≫ ι = f.hom := hu
  rw [← hcomp]
  have : IsIso e.hom := Iso.isIso_hom e
  exact MorphismProperty.RespectsIso.precomp P e.hom ι hPι

/-! ### Part 2: Backward direction for open immersions -/

private lemma quotient_of_openImmersion {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    (actX : SchemeAction G sX) (actY : SchemeAction G sY)
    (f : EquivariantHom G actX actY) [hf : IsOpenImmersion f.hom] :
    QuotientMapHasProperty G f @IsOpenImmersion := by
  intro T sT ξ
  let P := ξ.torsor.carrier
  let π := ξ.torsor.pi
  let α := ξ.map.hom
  have : Surjective π := ξ.torsor.isSurjective
  have : Flat π := ξ.torsor.isFlat
  have : IsAffineHom π := ξ.torsor.isAffine
  let U_P : Set P := α ⁻¹' Set.range f.hom
  have hU_P_open : IsOpen U_P := hf.isOpen_range.preimage α.continuous
  let U_T : Set T := π '' U_P
  -- Show π ⁻¹' U_T = U_P using G-equivariance and actionShear_isIso
  have hpre : π ⁻¹' U_T = U_P := by
    refine Set.Subset.antisymm (fun p₁ hp₁ ↦ ?_) (Set.subset_preimage_image π U_P)
    obtain ⟨p₂, hp₂, hπeq⟩ := hp₁
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback p₁ p₂ hπeq.symm
    let σ := pullback.lift ξ.torsor.act.act (pullback.snd G.struct (π ≫ sT)) ξ.torsor.pi_invariant
    have : IsIso σ := ξ.torsor.actionShear_isIso
    let w := (asIso σ).inv z
    have hσw : σ w = z := by
      change ((asIso σ).inv ≫ (asIso σ).hom) z = z
      rw [Iso.inv_hom_id]
      rfl
    have hw_act : ξ.torsor.act.act w = p₁ := by
      have h : (σ ≫ pullback.fst π π) w = p₁ := by
        rw [Scheme.Hom.comp_apply, hσw]
        exact hz₁
      rwa [pullback.lift_fst] at h
    have hw_snd : (pullback.snd G.struct (π ≫ sT)) w = p₂ := by
      have h : (σ ≫ pullback.snd π π) w = p₂ := by
        rw [Scheme.Hom.comp_apply, hσw]
        exact hz₂
      rwa [pullback.lift_snd] at h
    -- Map w to G ×_S Y; its second projection is α(p₂) ∈ range f.hom
    let mα : pullback G.struct (π ≫ sT) ⟶ pullback G.struct sY :=
      pullback.map G.struct (π ≫ sT) G.struct sY (𝟙 G.carrier) α (𝟙 S)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, ξ.map.hom_struct])
    let mf : pullback G.struct sX ⟶ pullback G.struct sY :=
      pullback.map G.struct sX G.struct sY (𝟙 G.carrier) f.hom (𝟙 S)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, f.hom_struct])
    -- pullback (pullback.snd G.struct sY) f.hom ≅ pullback G.struct sX via mf
    let eGX : pullback (pullback.snd G.struct sY) f.hom ⟶ pullback G.struct sX :=
      pullback.lift
        (pullback.fst (pullback.snd G.struct sY) f.hom ≫ pullback.fst G.struct sY)
        (pullback.snd (pullback.snd G.struct sY) f.hom)
        (by
          rw [Category.assoc, pullback.condition (f := G.struct) (g := sY),
            ← Category.assoc, pullback.condition, Category.assoc, f.hom_struct])
    have heGX : eGX ≫ mf = pullback.fst (pullback.snd G.struct sY) f.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback_map_fst, Category.comp_id, pullback.lift_fst]
      · rw [Category.assoc, pullback_map_snd, ← Category.assoc, pullback.lift_snd, pullback.condition.symm]
    have hmem_range_fst : mα w ∈ Set.range (pullback.fst (pullback.snd G.struct sY) f.hom) := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage]
      rw [← Scheme.Hom.comp_apply, pullback_map_snd, Scheme.Hom.comp_apply, hw_snd]
      exact hp₂
    obtain ⟨q₀, hq₀⟩ := hmem_range_fst
    refine ⟨actX.act (eGX q₀), ?_⟩
    calc
      f.hom (actX.act (eGX q₀))
          = (actX.act ≫ f.hom) (eGX q₀) := rfl
      _ = (mf ≫ actY.act) (eGX q₀) := by rw [f.equivariant]
      _ = (eGX ≫ mf ≫ actY.act) q₀ := rfl
      _ = ((eGX ≫ mf) ≫ actY.act) q₀ := by rw [Category.assoc]
      _ = (pullback.fst (pullback.snd G.struct sY) f.hom ≫ actY.act) q₀ := by rw [heGX]
      _ = actY.act ((pullback.fst (pullback.snd G.struct sY) f.hom) q₀) := rfl
      _ = actY.act (mα w) := by rw [hq₀]
      _ = (mα ≫ actY.act) w := rfl
      _ = (ξ.torsor.act.act ≫ α) w := by rw [ξ.map.equivariant]
      _ = α (ξ.torsor.act.act w) := rfl
      _ = α p₁ := by rw [hw_act]
  have hU_T_open : IsOpen U_T := by
    rw [← (Flat.isQuotientMap_of_surjective π).isOpen_preimage, hpre]
    exact hU_P_open
  let U : T.Opens := ⟨U_T, hU_T_open⟩
  -- Build liftUniv on U.toScheme via IsOpenImmersion.lift
  have hrange_univ : Set.range (pullback.snd U.ι π ≫ α) ⊆ Set.range f.hom := by
    rintro y ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have hz : (pullback.snd U.ι π) z ∈ π ⁻¹' U_T := by
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      exact (pullback.fst U.ι π z).2
    rw [hpre] at hz
    exact hz
  let lUniv : pullback U.ι π ⟶ X := IsOpenImmersion.lift f.hom (pullback.snd U.ι π ≫ α) hrange_univ
  have hlUniv_comp : lUniv ≫ f.hom = pullback.snd U.ι π ≫ α :=
    IsOpenImmersion.lift_fac f.hom (pullback.snd U.ι π ≫ α) hrange_univ
  let liftUniv : QuotientFiberLift G f ξ U.ι :=
    { lift := lUniv
      lift_struct := by
        rw [← f.hom_struct, ← Category.assoc, hlUniv_comp, Category.assoc, ξ.map.hom_struct]
      lift_equivariant := by
        apply (cancel_mono f.hom).mp
        conv_lhs => rw [Category.assoc, ← f.equivariant, ← Category.assoc]
        conv_rhs =>
          rw [Category.assoc, hlUniv_comp, pullback.lift_snd_assoc,
            Category.assoc, ← ξ.map.equivariant, ← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback_map_fst, Category.comp_id]
        · rw [Category.assoc, pullback_map_snd, pullback_map_snd_assoc, hlUniv_comp,
            Category.assoc, pullback_map_snd, pullback_map_snd_assoc]
      lift_comp := hlUniv_comp }
  refine ⟨U.toScheme, U.ι, liftUniv, inferInstance, fun W w lift ↦ ?_⟩
  have hrange_w : Set.range w ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro t ⟨x, rfl⟩
    have : Surjective (pullback.fst w π) := inferInstance
    obtain ⟨z, hz⟩ := (pullback.fst w π).surjective x
    have hmem : (pullback.snd w π) z ∈ U_P := by
      refine ⟨lift.lift z, ?_⟩
      rw [← Scheme.Hom.comp_apply, lift.lift_comp, Scheme.Hom.comp_apply]
    refine ⟨(pullback.snd w π) z, hmem, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hz]
  let u : W ⟶ U.toScheme := IsOpenImmersion.lift U.ι w hrange_w
  have hu : u ≫ U.ι = w := IsOpenImmersion.lift_fac U.ι w hrange_w
  refine ⟨u, ⟨hu, ?_⟩, fun u' ⟨hu', _⟩ ↦ ?_⟩
  · rw [← cancel_mono f.hom, Category.assoc, liftUniv.lift_comp, pullback.lift_snd_assoc,
      lift.lift_comp]
  · rw [← cancel_mono U.ι, hu', hu]

/-! ### Part 3: Faithful flat ideal descent and backward direction for closed immersions -/

private lemma ideal_map_comap_eq_of_flat {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] (I : Ideal A)
    (hI : I.map (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct R A A) =
      I.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom) :
    (I.comap (algebraMap R A)).map (algebraMap R A) = I := by
  let J : Ideal R := I.comap (algebraMap R A)
  refine le_antisymm Ideal.map_comap_le (fun a ha ↦ ?_)
  -- Injective R-linear map R/J → A/I
  let f₀_ring : R ⧸ J →+* A ⧸ I :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk I).comp (algebraMap R A))
      (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  let f₀ : R ⧸ J →ₗ[R] A ⧸ I :=
    { toFun := f₀_ring
      map_add' := f₀_ring.map_add
      map_smul' := fun r x ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change f₀_ring (Ideal.Quotient.mk J (r * x)) = r • f₀_ring (Ideal.Quotient.mk J x)
        rw [map_mul, Algebra.smul_def, map_mul]
        rfl }
  have hf₀_inj : Function.Injective f₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (algebraMap R A r) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp hx)
  have hl_inj : Function.Injective (LinearMap.lTensor A f₀) :=
    Module.Flat.lTensor_preserves_injective_linearMap f₀ hf₀_inj
  -- Linear map ψ : A ⊗[R] A →ₗ[R] A ⊗[R] (A ⧸ I)
  let ψ : TensorProduct R A A →ₗ[R] TensorProduct R A (A ⧸ I) :=
    LinearMap.lTensor A (Ideal.Quotient.mkₐ R I).toLinearMap
  have hψ_vanish : ∀ t ∈ I.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom,
      ψ t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      change ψ (1 ⊗ₜ[R] i) = 0
      simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hi]
    | zero => exact map_zero ψ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx =>
      -- c : A ⊗[R] A, x : A ⊗[R] A, c • x = c * x
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul c₁ c₂ =>
        -- Multiplication by c₁ ⊗ₜ c₂ commutes with ψ via lTensor (mulLeft c₁) and rTensor (mulLeft c₂)
        have hmul : ∀ u : TensorProduct R A A,
            ψ ((c₁ ⊗ₜ[R] c₂) * u) =
            (TensorProduct.map (LinearMap.mulLeft R c₁)
              (LinearMap.mulLeft R (Ideal.Quotient.mk I c₂))) (ψ u) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul u₁ u₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            simp [ψ, map_mul]
          | add u₁ u₂ hu₁ hu₂ => simp [mul_add, map_add, hu₁, hu₂]
        rw [smul_eq_mul, hmul, hx, map_zero]
      | add c₁ c₂ hc₁ hc₂ =>
        rw [smul_eq_mul, add_mul, map_add, ← smul_eq_mul, ← smul_eq_mul, hc₁, hc₂, add_zero]
  have ha_mem : (a ⊗ₜ[R] (1 : A)) ∈
      I.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom := by
    rw [← hI]
    exact Ideal.mem_map_of_mem _ ha
  have hψa : ψ (a ⊗ₜ[R] (1 : A)) = 0 := hψ_vanish _ ha_mem
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A J
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply e.injective
  apply hl_inj
  rw [map_zero, map_zero]
  have heq : (LinearMap.lTensor A f₀) (e (Ideal.Quotient.mk (J.map (algebraMap R A)) a)) =
      ψ (a ⊗ₜ[R] (1 : A)) := by
    change (LinearMap.lTensor A f₀) (a ⊗ₜ[R] Ideal.Quotient.mk J 1) = a ⊗ₜ[R] Ideal.Quotient.mk I 1
    simp [f₀, f₀_ring]
  rw [heq, hψa]

private lemma ideal_comap_of_isAffine {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (I : Y.IdealSheafData) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  have hle : ∀ K₀ : Ideal Γ(X, ⊤),
      (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ ≤ K₀ ↔
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom ≤ K₀ := by
    intro K₀
    let K : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop K₀
    have hK : K.ideal ⟨⊤, isAffineOpen_top X⟩ = K₀ := by simp [K]
    calc
      (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ ≤ K₀
          ↔ I.comap f ≤ K := by
            rw [← hK]
            exact ⟨Scheme.IdealSheafData.le_of_isAffine, fun h ↦ h _⟩
      _ ↔ I ≤ K.map f := Scheme.IdealSheafData.le_map_iff_comap_le.symm
      _ ↔ I.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤ (K.map f).ideal ⟨⊤, isAffineOpen_top Y⟩ :=
            ⟨fun h ↦ h _, Scheme.IdealSheafData.le_of_isAffine⟩
      _ ↔ I.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤ K₀.comap f.appTop.hom := by
            rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ← hK]
            rfl
      _ ↔ (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom ≤ K₀ :=
            Ideal.map_le_iff_le_comap.symm
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private lemma ideal_comap_map_of_iso {R S : CommRingCat.{u}} (e : R ≅ S) (I : Ideal R) :
    (I.map e.hom.hom).comap e.hom.hom = I :=
  I.comap_map_of_bijective e.hom.hom e.commRingCatIsoToRingEquiv.bijective

private lemma ideal_map_comap_of_iso {R S : CommRingCat.{u}} (e : R ≅ S) (I : Ideal S) :
    (I.comap e.hom.hom).map e.hom.hom = I := by
  have he : (e.commRingCatIsoToRingEquiv : R →+* S) = e.hom.hom := rfl
  rw [← he, Ideal.map_comap_of_equiv e.commRingCatIsoToRingEquiv]
  ext x
  simp only [Ideal.mem_comap]
  change e.commRingCatIsoToRingEquiv (e.commRingCatIsoToRingEquiv.symm x) ∈ I ↔ x ∈ I
  rw [e.commRingCatIsoToRingEquiv.apply_symm_apply]

private lemma ideal_comap_opens_ι {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.affineOpens) :
    (I.comap V.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = (I.ideal V).map V.1.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hV : (⟨V.1.ι ''ᵁ ⊤, (isAffineOpen_top V.1.toScheme).image_of_isOpenImmersion V.1.ι⟩ :
      X.affineOpens) = V := Subtype.ext V.1.ι_image_top
  have hmap : (I.ideal V).map V.1.topIso.inv.hom = (I.ideal V).comap V.1.topIso.hom.hom := by
    have he : (V.1.topIso.symm.commRingCatIsoToRingEquiv : Γ(X, V.1) →+* Γ(V.1.toScheme, ⊤)) =
        V.1.topIso.inv.hom := rfl
    rw [← he, Ideal.map_comap_of_equiv V.1.topIso.symm.commRingCatIsoToRingEquiv]
    rfl
  rw [hmap]
  ext r
  simp only [Ideal.mem_comap]
  have hfun : (V.1.ι.appIso ⊤).inv.hom r =
      X.presheaf.map (eqToHom V.1.ι_image_top).op (V.1.topIso.hom.hom r) := by
    have h1 : (V.1.ι.appIso ⊤).inv =
        V.1.topIso.hom ≫ X.presheaf.map (eqToHom V.1.ι_image_top).op := by
      apply (cancel_epi (V.1.ι.appIso ⊤).hom).mp
      rw [Iso.hom_inv_id, Scheme.Hom.appIso_hom]
      simp only [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app,
        Scheme.Opens.toScheme_presheaf_map, ← X.presheaf.map_id]
      erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
    exact congrArg (fun φ : Γ(V.1.toScheme, ⊤) ⟶ Γ(X, V.1.ι ''ᵁ ⊤) ↦ φ r) h1
  rw [hfun]
  have hmem : ∀ (W : X.affineOpens) (hW : W = V) (x : Γ(X, V.1)),
      X.presheaf.map (eqToHom (congrArg Subtype.val hW)).op x ∈ I.ideal W ↔ x ∈ I.ideal V := by
    intro W hW x
    subst hW
    simp
  exact hmem ⟨V.1.ι ''ᵁ ⊤, (isAffineOpen_top V.1.toScheme).image_of_isOpenImmersion V.1.ι⟩ hV _

private lemma resLE_spec_comm {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (U : Y.affineOpens) :
    let V : X.affineOpens := ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩
    have : IsAffine U.1.toScheme := U.2
    have : IsAffine V.1.toScheme := V.2
    let eR : U.1.toScheme ≅ Spec Γ(Y, U.1) :=
      U.1.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso U.1.topIso.symm.op
    let eA : V.1.toScheme ≅ Spec Γ(X, V.1) :=
      V.1.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso V.1.topIso.symm.op
    f.resLE U.1 V.1 le_rfl ≫ eR.hom = eA.hom ≫ Spec.map (f.app U.1) := by
  intro V _ _ eR eA
  dsimp only [eR, eA]
  simp only [Iso.trans_hom, Scheme.Spec.mapIso_hom]
  rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality (f.resLE U.1 V.1 le_rfl),
    Category.assoc, Category.assoc]
  change V.1.toScheme.isoSpec.hom ≫ (Spec.map (f.resLE U.1 V.1 le_rfl).appTop ≫ Spec.map U.1.topIso.inv) =
    V.1.toScheme.isoSpec.hom ≫ (Spec.map V.1.topIso.inv ≫ Spec.map (f.app U.1))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 2
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc, Scheme.Hom.appLE_eq_app]

private lemma ker_eq_bot_of_faithfullyFlat {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Surjective f] [Flat f] [IsAffineHom f] : f.ker = ⊥ := by
  ext U : 2
  let V : X.affineOpens := ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩
  have hker : f.ker.ideal U = RingHom.ker (f.app U.1).hom := by
    rw [← Scheme.IdealSheafData.map_bot f, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    exact RingHom.ker_eq_comap_bot (f.app U.1).hom
  rw [hker]
  change RingHom.ker (f.app U.1).hom = ⊥
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  let fU : V.1.toScheme ⟶ U.1.toScheme := f.resLE U.1 V.1 le_rfl
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  have : Flat fU := inferInstance
  have : Surjective fU := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := f.surjective y.1
    refine ⟨⟨x, by change f x ∈ U.1; rw [hx]; exact y.2⟩, Subtype.ext ?_⟩
    have hcomm := congrArg (fun g : V.1.toScheme ⟶ Y ↦ g ⟨x, by change f x ∈ U.1; rw [hx]; exact y.2⟩)
      (Scheme.Hom.resLE_comp_ι f (U := U.1) (V := V.1) le_rfl)
    exact hcomm.trans hx⟩
  let eR : U.1.toScheme ≅ Spec Γ(Y, U.1) :=
    U.1.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso U.1.topIso.symm.op
  let eA : V.1.toScheme ≅ Spec Γ(X, V.1) :=
    V.1.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso V.1.topIso.symm.op
  have hcomm : eA.inv ≫ fU ≫ eR.hom = Spec.map (f.app U.1) := by
    rw [resLE_spec_comm f U, Iso.inv_hom_id_assoc]
  let : Algebra Γ(Y, U.1) Γ(X, V.1) := (f.app U.1).hom.toAlgebra
  have hflat : RingHom.Flat (f.app U.1).hom := by
    have hspec : Flat (Spec.map (f.app U.1)) := by
      rw [← hcomm]
      infer_instance
    rwa [HasRingHomProperty.Spec_iff (P := @Flat)] at hspec
  have hsurj : Function.Surjective (PrimeSpectrum.comap (f.app U.1).hom) := by
    have hspec : Surjective (Spec.map (f.app U.1)) := by
      rw [← hcomm]
      infer_instance
    exact (Spec.map (f.app U.1)).surjective
  have : Module.FaithfullyFlat Γ(Y, U.1) Γ(X, V.1) := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    exact ⟨hflat, hsurj⟩
  intro x hx
  exact FaithfulSMul.algebraMap_injective Γ(Y, U.1) Γ(X, V.1) (hx.trans (map_zero _).symm)

private lemma ideal_comap_map_eq_of_flat_affine_desc {P T : Scheme.{u}} (π : P ⟶ T)
    [Flat π] [IsAffineHom π] (I : P.IdealSheafData)
    (hI : I.comap (pullback.fst π π) = I.comap (pullback.snd π π)) :
    (I.map π).comap π = I := by
  have hcov : (⨆ U : T.affineOpens, (⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩ : P.affineOpens).1) = ⊤ := by
    refine le_antisymm le_top (fun x _ ↦ ?_)
    rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π x)) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩
  have hloc : ∀ U : T.affineOpens,
      I.ideal ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩ ≤
        ((I.map π).comap π).ideal ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩ := by
    intro U
    let V : P.affineOpens := ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩
    let πU : V.1.toScheme ⟶ U.1.toScheme := π.resLE U.1 V.1 le_rfl
    have hπU_comm : πU ≫ U.1.ι = V.1.ι ≫ π := Scheme.Hom.resLE_comp_ι π le_rfl
    have : IsAffine U.1.toScheme := U.2
    have : IsAffine V.1.toScheme := V.2
    have : Flat πU := inferInstance
    let R := Γ(T, U.1)
    let A := Γ(P, V.1)
    let φ : R →+* A := (π.app U.1).hom
    let : Algebra R A := φ.toAlgebra
    let eR : U.1.toScheme ≅ Spec (CommRingCat.of R) :=
      U.1.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso U.1.topIso.symm.op
    let eA : V.1.toScheme ≅ Spec (CommRingCat.of A) :=
      V.1.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso V.1.topIso.symm.op
    have hπU_spec : πU ≫ eR.hom = eA.hom ≫ Spec.map (CommRingCat.ofHom φ) :=
      resLE_spec_comm π U
    have hflat_φ : RingHom.Flat φ := by
      have hspec : Flat (Spec.map (CommRingCat.ofHom φ)) := by
        have hcomm : eA.inv ≫ πU ≫ eR.hom = Spec.map (CommRingCat.ofHom φ) := by
          rw [hπU_spec, Iso.inv_hom_id_assoc]
        rw [← hcomm]
        infer_instance
      rwa [HasRingHomProperty.Spec_iff (P := @Flat)] at hspec
    have : Module.Flat R A := hflat_φ
    let IV : V.1.toScheme.IdealSheafData := I.comap V.1.ι
    let JU : U.1.toScheme.IdealSheafData := (I.map π).comap U.1.ι
    have hIV_eq : IV.ideal ⟨⊤, isAffineOpen_top _⟩ = (I.ideal V).map V.1.topIso.inv.hom :=
      ideal_comap_opens_ι I V
    have hIV_desc : IV.comap (pullback.fst πU πU) = IV.comap (pullback.snd πU πU) := by
      let mVV : pullback πU πU ⟶ pullback π π :=
        pullback.map πU πU π π V.1.ι V.1.ι U.1.ι hπU_comm hπU_comm
      calc
        IV.comap (pullback.fst πU πU)
            = I.comap (pullback.fst πU πU ≫ V.1.ι) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = I.comap (mVV ≫ pullback.fst π π) := by rw [pullback_map_fst]
        _ = (I.comap (pullback.fst π π)).comap mVV := Scheme.IdealSheafData.comap_comp _ _ _
        _ = (I.comap (pullback.snd π π)).comap mVV := by rw [hI]
        _ = I.comap (mVV ≫ pullback.snd π π) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = I.comap (pullback.snd πU πU ≫ V.1.ι) := by rw [pullback_map_snd]
        _ = IV.comap (pullback.snd πU πU) := Scheme.IdealSheafData.comap_comp _ _ _
    let IS : (Spec (CommRingCat.of A)).IdealSheafData := IV.comap eA.inv
    have hIS_desc :
        IS.comap (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct R A A))) =
        IS.comap (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom)) := by
      have hm_eq : Spec.map (CommRingCat.ofHom φ) ≫ eR.inv = eA.inv ≫ πU := by
        rw [Iso.comp_inv_eq, Category.assoc, hπU_spec, Iso.inv_hom_id_assoc]
      let mSpec : pullback (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom φ)) ⟶
          pullback πU πU :=
        pullback.map _ _ πU πU eA.inv eA.inv eR.inv hm_eq hm_eq
      let t := (pullbackSpecIso R A A).inv ≫ mSpec
      calc
        IS.comap (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
            = IS.comap ((pullbackSpecIso R A A).inv ≫ pullback.fst _ _) := by
              rw [pullbackSpecIso_inv_fst]
        _ = IV.comap (((pullbackSpecIso R A A).inv ≫ pullback.fst _ _) ≫ eA.inv) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = IV.comap (t ≫ pullback.fst πU πU) := by
              rw [Category.assoc, Category.assoc, pullback_map_fst]
        _ = (IV.comap (pullback.fst πU πU)).comap t := Scheme.IdealSheafData.comap_comp _ _ _
        _ = (IV.comap (pullback.snd πU πU)).comap t := by rw [hIV_desc]
        _ = IV.comap (t ≫ pullback.snd πU πU) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = IV.comap (((pullbackSpecIso R A A).inv ≫ pullback.snd _ _) ≫ eA.inv) := by
              rw [Category.assoc, Category.assoc, pullback_map_snd]
        _ = IS.comap ((pullbackSpecIso R A A).inv ≫ pullback.snd _ _) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = IS.comap (Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom)) := by
              rw [pullbackSpecIso_inv_snd]
              rfl
    let I₀ : Ideal A :=
      (IS.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
    have hI₀_eq : IS.ideal ⟨⊤, isAffineOpen_top _⟩ =
        I₀.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
      (ideal_map_comap_of_iso (Scheme.ΓSpecIso (CommRingCat.of A)).symm _).symm
    have hI₀_desc :
        I₀.map (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct R A A) =
        I₀.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom := by
      have h1 := congrArg (fun K : (Spec (CommRingCat.of (TensorProduct R A A))).IdealSheafData ↦
        (K.ideal ⟨⊤, isAffineOpen_top _⟩).comap
          (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct R A A))).inv.hom) hIS_desc
      simp only [ideal_comap_of_isAffine, hI₀_eq, Ideal.map_map] at h1
      have hl : (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct R A A))).appTop.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom =
          (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct R A A))).inv.hom.comp
            Algebra.TensorProduct.includeLeftRingHom := by
        have := Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct R A A))
        exact congrArg CommRingCat.Hom.hom this.symm
      have hr : (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom)).appTop.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom =
          (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct R A A))).inv.hom.comp
            (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom := by
        have := Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom)
        exact congrArg CommRingCat.Hom.hom this.symm
      rw [hl, hr, ← Ideal.map_map, ← Ideal.map_map] at h1
      have hL := ideal_comap_map_of_iso (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct R A A))).symm
        (I₀.map (Algebra.TensorProduct.includeLeftRingHom : A →+* TensorProduct R A A))
      have hR := ideal_comap_map_of_iso (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct R A A))).symm
        (I₀.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom)
      exact hL.symm.trans (h1.trans hR)
    have hdesc := ideal_map_comap_eq_of_flat I₀ hI₀_desc
    have hI₀_is_IV : I₀ = I.ideal V := by
      have h1 : IS.ideal ⟨⊤, isAffineOpen_top _⟩ =
          (IV.ideal ⟨⊤, isAffineOpen_top _⟩).map eA.inv.appTop.hom :=
        ideal_comap_of_isAffine eA.inv IV
      simp only [I₀, h1, hIV_eq, Ideal.map_map]
      have hiso_inv : V.1.toScheme.isoSpec.inv.appTop =
          (Scheme.ΓSpecIso Γ(V.1.toScheme, ⊤)).inv := by
        rw [← Iso.hom_comp_eq_id]
        have hcomp := congrArg Scheme.Hom.appTop V.1.toScheme.isoSpec.inv_hom_id
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at hcomp
        simpa [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] using hcomp
      have h3 : eA.inv.appTop.hom.comp V.1.topIso.inv.hom =
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
        have h3' : V.1.topIso.inv ≫ eA.inv.appTop = (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
          dsimp only [eA]
          rw [Iso.trans_inv, Scheme.Spec.mapIso_inv, Scheme.Hom.comp_appTop, hiso_inv]
          change V.1.topIso.inv ≫ (Scheme.ΓSpecIso Γ(V.1.toScheme, ⊤)).inv ≫
            (Spec.map V.1.topIso.hom).appTop = (Scheme.ΓSpecIso (CommRingCat.of A)).inv
          rw [← Scheme.ΓSpecIso_inv_naturality V.1.topIso.hom, Iso.inv_hom_id_assoc]
          rfl
        exact congrArg CommRingCat.Hom.hom h3'
      rw [h3]
      exact ideal_comap_map_of_iso (Scheme.ΓSpecIso (CommRingCat.of A)).symm _
    have hJU_comap : ((I.map π).comap π).comap V.1.ι = JU.comap πU := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hπU_comm]
    have hJ_ideal : (I.map π).ideal U = (I.ideal V).comap φ :=
      Scheme.IdealSheafData.ideal_map_of_isAffineHom I π U
    have hcomap_V : ((I.map π).comap π).ideal V = ((I.map π).ideal U).map φ := by
      have h1 : (((I.map π).comap π).comap V.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
          (((I.map π).comap π).ideal V).map V.1.topIso.inv.hom :=
        ideal_comap_opens_ι ((I.map π).comap π) V
      have h2 : (JU.comap πU).ideal ⟨⊤, isAffineOpen_top _⟩ =
          (JU.ideal ⟨⊤, isAffineOpen_top _⟩).map πU.appTop.hom :=
        ideal_comap_of_isAffine πU JU
      have h3 : JU.ideal ⟨⊤, isAffineOpen_top _⟩ =
          ((I.map π).ideal U).map U.1.topIso.inv.hom :=
        ideal_comap_opens_ι (I.map π) U
      rw [hJU_comap, h2, h3, Ideal.map_map] at h1
      have hnat : πU.appTop.hom.comp U.1.topIso.inv.hom = V.1.topIso.inv.hom.comp φ := by
        have hnat' : U.1.topIso.inv ≫ πU.appTop = π.app U.1 ≫ V.1.topIso.inv := by
          rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc,
            Scheme.Hom.appLE_eq_app]
        exact congrArg CommRingCat.Hom.hom hnat'
      rw [hnat, ← Ideal.map_map] at h1
      have h4 := congrArg (Ideal.comap V.1.topIso.inv.hom) h1
      have hL := ideal_comap_map_of_iso V.1.topIso.symm (((I.map π).ideal U).map φ)
      have hR := ideal_comap_map_of_iso V.1.topIso.symm (((I.map π).comap π).ideal V)
      exact hR.symm.trans (h4.symm.trans hL)
    rw [hcomap_V, hJ_ideal, ← hI₀_is_IV]
    exact hdesc.ge
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : T.affineOpens ↦ ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩) hcov
    (fun U ↦ le_antisymm (Scheme.IdealSheafData.comap_map_le (f := π) I _) (hloc U))

private lemma ideal_comap_act_eq_snd {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    (actX : SchemeAction G sX) (actY : SchemeAction G sY)
    (f : EquivariantHom G actX actY) [hf : IsClosedImmersion f.hom] :
    f.hom.ker.comap actY.act = f.hom.ker.comap (pullback.snd G.struct sY) := by
  -- Automorphism τY : (g, y) ↦ (g, g · y) on G ×_S Y, inverse (g, y) ↦ (g, g⁻¹ · y)
  let τY : pullback G.struct sY ⟶ pullback G.struct sY :=
    pullback.lift (pullback.fst G.struct sY) actY.act
      (by rw [actY.act_struct, pullback.condition])
  let τY_inv : pullback G.struct sY ⟶ pullback G.struct sY :=
    pullback.lift (pullback.fst G.struct sY)
      (pullback.lift (pullback.fst G.struct sY ≫ G.inv) (pullback.snd G.struct sY)
        (by rw [Category.assoc, G.inv_struct, pullback.condition]) ≫ actY.act)
      (by
        rw [Category.assoc, actY.act_struct, pullback.lift_snd_assoc, pullback.condition])
  have hτY_hom_inv : τY ≫ τY_inv = 𝟙 (pullback G.struct sY) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      let q : pullback G.struct sY ⟶
          pullback (pullback.fst G.struct G.struct ≫ G.struct) sY :=
        pullback.lift
          (pullback.lift (pullback.fst G.struct sY ≫ G.inv) (pullback.fst G.struct sY)
            (by rw [Category.assoc, G.inv_struct]))
          (pullback.snd G.struct sY)
          (by rw [pullback.lift_fst_assoc, Category.assoc, G.inv_struct, pullback.condition])
      have h1 :
          τY ≫ pullback.lift (pullback.fst G.struct sY ≫ G.inv) (pullback.snd G.struct sY) (by rw [Category.assoc, G.inv_struct, pullback.condition]) =
          q ≫ pullback.lift
            (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
              pullback.fst G.struct G.struct)
            (pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
                pullback.snd G.struct G.struct)
              (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sY)
              (by
                rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                exact pullback.condition) ≫ actY.act)
            (by
              conv_rhs => rw [Category.assoc, actY.act_struct, pullback.lift_snd_assoc]
              rw [Category.assoc]
              exact pullback.condition) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
            pullback.lift_snd, ← Category.assoc]
          have h2 :
              q ≫ pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
                  pullback.snd G.struct G.struct)
                (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sY)
                (by
                  rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                  exact pullback.condition) =
              𝟙 (pullback G.struct sY) := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
                Category.id_comp]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
          rw [h2, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, ← actY.mul_act]
      have h3 :
          q ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sY G.struct sY G.mul
            (𝟙 Y) (𝟙 S) (by rw [Category.comp_id, G.mul_struct])
            (by rw [Category.comp_id, Category.id_comp]) =
          pullback.snd G.struct sY ≫
            pullback.lift (sY ≫ G.one) (𝟙 Y)
              (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · conv_lhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
          conv_rhs =>
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
              ← pullback.condition (f := G.struct) (g := sY)]
          have h4 :
              pullback.lift (pullback.fst G.struct sY ≫ G.inv) (pullback.fst G.struct sY) (by rw [Category.assoc, G.inv_struct]) =
              pullback.fst G.struct sY ≫
                pullback.lift G.inv (𝟙 G.carrier) (by rw [G.inv_struct, Category.id_comp]) := by
            apply pullback.hom_ext
            · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
            · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
          rw [h4, Category.assoc, G.inv_mul, Category.assoc]
        · rw [Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd,
            Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, h3, Category.assoc, actY.one_act, Category.comp_id]
  have hτY_inv_hom : τY_inv ≫ τY = 𝟙 (pullback G.struct sY) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      let q : pullback G.struct sY ⟶
          pullback (pullback.fst G.struct G.struct ≫ G.struct) sY :=
        pullback.lift
          (pullback.lift (pullback.fst G.struct sY) (pullback.fst G.struct sY ≫ G.inv)
            (by rw [Category.assoc, G.inv_struct]))
          (pullback.snd G.struct sY)
          (by rw [pullback.lift_fst_assoc, pullback.condition])
      have h1 :
          τY_inv =
          q ≫ pullback.lift
            (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
              pullback.fst G.struct G.struct)
            (pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sY ≫
                pullback.snd G.struct G.struct)
              (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sY)
              (by
                rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                exact pullback.condition) ≫ actY.act)
            (by
              conv_rhs => rw [Category.assoc, actY.act_struct, pullback.lift_snd_assoc]
              rw [Category.assoc]
              exact pullback.condition) := by
        apply pullback.hom_ext
        · dsimp only [τY_inv]
          rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            pullback.lift_fst]
        · dsimp only [τY_inv]
          conv_lhs => rw [pullback.lift_snd]
          conv_rhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
          congr 1
          apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              pullback.lift_snd]
          · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      rw [h1, Category.assoc, ← actY.mul_act]
      have h3 :
          q ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sY G.struct sY G.mul
            (𝟙 Y) (𝟙 S) (by rw [Category.comp_id, G.mul_struct])
            (by rw [Category.comp_id, Category.id_comp]) =
          pullback.snd G.struct sY ≫
            pullback.lift (sY ≫ G.one) (𝟙 Y)
              (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · conv_lhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
          conv_rhs =>
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
              ← pullback.condition (f := G.struct) (g := sY)]
          have h4 :
              pullback.lift (pullback.fst G.struct sY) (pullback.fst G.struct sY ≫ G.inv) (by rw [Category.assoc, G.inv_struct]) =
              pullback.fst G.struct sY ≫
                pullback.lift (𝟙 G.carrier) G.inv (by rw [G.inv_struct, Category.id_comp]) := by
            apply pullback.hom_ext
            · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
            · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
          rw [h4, Category.assoc, G.mul_inv, Category.assoc]
        · rw [Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd,
            Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, h3, Category.assoc, actY.one_act, Category.comp_id]
  -- Similarly τX : (g, x) ↦ (g, g · x) on G ×_S X
  let τX : pullback G.struct sX ⟶ pullback G.struct sX :=
    pullback.lift (pullback.fst G.struct sX) actX.act
      (by rw [actX.act_struct, pullback.condition])
  let τX_inv : pullback G.struct sX ⟶ pullback G.struct sX :=
    pullback.lift (pullback.fst G.struct sX)
      (pullback.lift (pullback.fst G.struct sX ≫ G.inv) (pullback.snd G.struct sX)
        (by rw [Category.assoc, G.inv_struct, pullback.condition]) ≫ actX.act)
      (by
        rw [Category.assoc, actX.act_struct, pullback.lift_snd_assoc, pullback.condition])
  have hτX_iso : IsIso τX := by
    refine ⟨⟨τX_inv, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        let q : pullback G.struct sX ⟶
            pullback (pullback.fst G.struct G.struct ≫ G.struct) sX :=
          pullback.lift
            (pullback.lift (pullback.fst G.struct sX ≫ G.inv) (pullback.fst G.struct sX)
              (by rw [Category.assoc, G.inv_struct]))
            (pullback.snd G.struct sX)
            (by rw [pullback.lift_fst_assoc, Category.assoc, G.inv_struct, pullback.condition])
        have h1 :
            τX ≫ pullback.lift (pullback.fst G.struct sX ≫ G.inv) (pullback.snd G.struct sX) (by rw [Category.assoc, G.inv_struct, pullback.condition]) =
            q ≫ pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                pullback.fst G.struct G.struct)
              (pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                  pullback.snd G.struct G.struct)
                (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sX)
                  (by
                    rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                    exact pullback.condition) ≫ actX.act)
                (by
                  conv_rhs => rw [Category.assoc, actX.act_struct, pullback.lift_snd_assoc]
                  rw [Category.assoc]
                  exact pullback.condition) := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
              pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
              pullback.lift_snd, ← Category.assoc]
            have h2 :
                q ≫ pullback.lift
                  (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                    pullback.snd G.struct G.struct)
                  (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sX)
                  (by
                    rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                    exact pullback.condition) =
                𝟙 (pullback G.struct sX) := by
              apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
                  Category.id_comp]
              · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
            rw [h2, Category.id_comp]
        rw [← Category.assoc, h1, Category.assoc, ← actX.mul_act]
        have h3 :
            q ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sX G.struct sX G.mul
              (𝟙 X) (𝟙 S) (by rw [Category.comp_id, G.mul_struct])
              (by rw [Category.comp_id, Category.id_comp]) =
            pullback.snd G.struct sX ≫
              pullback.lift (sX ≫ G.one) (𝟙 X)
                (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
          apply pullback.hom_ext
          · conv_lhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
                ← pullback.condition (f := G.struct) (g := sX)]
            have h4 :
                pullback.lift (pullback.fst G.struct sX ≫ G.inv) (pullback.fst G.struct sX) (by rw [Category.assoc, G.inv_struct]) =
                pullback.fst G.struct sX ≫
                  pullback.lift G.inv (𝟙 G.carrier) (by rw [G.inv_struct, Category.id_comp]) := by
              apply pullback.hom_ext
              · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
              · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
            rw [h4, Category.assoc, G.inv_mul, Category.assoc]
          · rw [Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd,
              Category.assoc, pullback.lift_snd, Category.comp_id]
        rw [← Category.assoc, h3, Category.assoc, actX.one_act, Category.comp_id]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        let q : pullback G.struct sX ⟶
            pullback (pullback.fst G.struct G.struct ≫ G.struct) sX :=
          pullback.lift
            (pullback.lift (pullback.fst G.struct sX) (pullback.fst G.struct sX ≫ G.inv)
              (by rw [Category.assoc, G.inv_struct]))
            (pullback.snd G.struct sX)
            (by rw [pullback.lift_fst_assoc, pullback.condition])
        have h1 :
            τX_inv =
            q ≫ pullback.lift
              (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                pullback.fst G.struct G.struct)
              (pullback.lift
                (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
                  pullback.snd G.struct G.struct)
                (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sX)
                  (by
                    rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
                    exact pullback.condition) ≫ actX.act)
                (by
                  conv_rhs => rw [Category.assoc, actX.act_struct, pullback.lift_snd_assoc]
                  rw [Category.assoc]
                  exact pullback.condition) := by
          apply pullback.hom_ext
          · dsimp only [τX_inv]
            rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              pullback.lift_fst]
          · dsimp only [τX_inv]
            conv_lhs => rw [pullback.lift_snd]
            conv_rhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
                pullback.lift_snd]
            · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
        rw [h1, Category.assoc, ← actX.mul_act]
        have h3 :
            q ≫ pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sX G.struct sX G.mul
              (𝟙 X) (𝟙 S) (by rw [Category.comp_id, G.mul_struct])
              (by rw [Category.comp_id, Category.id_comp]) =
            pullback.snd G.struct sX ≫
              pullback.lift (sX ≫ G.one) (𝟙 X)
                (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
          apply pullback.hom_ext
          · conv_lhs => rw [Category.assoc, pullback_map_fst, pullback.lift_fst_assoc]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
                ← pullback.condition (f := G.struct) (g := sX)]
            have h4 :
                pullback.lift (pullback.fst G.struct sX) (pullback.fst G.struct sX ≫ G.inv) (by rw [Category.assoc, G.inv_struct]) =
                pullback.fst G.struct sX ≫
                  pullback.lift (𝟙 G.carrier) G.inv (by rw [G.inv_struct, Category.id_comp]) := by
              apply pullback.hom_ext
              · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
              · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
            rw [h4, Category.assoc, G.mul_inv, Category.assoc]
          · rw [Category.assoc, pullback_map_snd, Category.comp_id, pullback.lift_snd,
              Category.assoc, pullback.lift_snd, Category.comp_id]
        rw [← Category.assoc, h3, Category.assoc, actX.one_act, Category.comp_id]
  -- Now compare both comaps to mf.ker
  let mf : pullback G.struct sX ⟶ pullback G.struct sY :=
    pullback.map G.struct sX G.struct sY (𝟙 G.carrier) f.hom (𝟙 S)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, f.hom_struct])
  have hmf_comm : mf ≫ τY = τX ≫ mf := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback_map_fst, Category.comp_id,
        Category.assoc, pullback_map_fst, Category.comp_id, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, f.equivariant, Category.assoc,
        pullback_map_snd, pullback.lift_snd_assoc]
  -- First pullback square: pullback (pullback.snd G.struct sY) f.hom ≅ pullback G.struct sX
  let e1 : pullback (pullback.snd G.struct sY) f.hom ≅ pullback G.struct sX :=
    { hom :=
        pullback.lift
          (pullback.fst (pullback.snd G.struct sY) f.hom ≫ pullback.fst G.struct sY)
          (pullback.snd (pullback.snd G.struct sY) f.hom)
          (by
            rw [Category.assoc, pullback.condition (f := G.struct) (g := sY),
              ← Category.assoc, pullback.condition, Category.assoc, f.hom_struct])
      inv :=
        pullback.lift mf (pullback.snd G.struct sX) (by rw [pullback_map_snd])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback_map_fst, Category.comp_id, pullback.lift_fst]
          · rw [Category.assoc, pullback_map_snd, ← Category.assoc, pullback.lift_snd, pullback.condition.symm]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback_map_fst,
            Category.comp_id]
          conv_rhs => rw [Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }
  have : IsIso e1.inv := Iso.isIso_inv e1
  have hker1 : f.hom.ker.comap (pullback.snd G.struct sY) = mf.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion f.hom (pullback.snd G.struct sY)]
    have hfac : e1.inv ≫ pullback.fst (pullback.snd G.struct sY) f.hom = mf :=
      pullback.lift_fst _ _ _
    exact (Scheme.Hom.ker_comp_of_isIso e1.inv _).symm.trans (by rw [hfac])
  -- Second pullback square: pullback actY.act f.hom ≅ pullback G.struct sX via τY and τX
  have : IsIso τY := ⟨⟨τY_inv, hτY_hom_inv, hτY_inv_hom⟩⟩
  have hact_eq : actY.act = τY ≫ pullback.snd G.struct sY := (pullback.lift_snd _ _ _).symm
  calc
    f.hom.ker.comap actY.act
        = f.hom.ker.comap (τY ≫ pullback.snd G.struct sY) := by rw [hact_eq]
    _ = (f.hom.ker.comap (pullback.snd G.struct sY)).comap τY :=
          Scheme.IdealSheafData.comap_comp _ _ _
    _ = mf.ker.comap τY := by rw [hker1]
    _ = (pullback.fst τY mf).ker := by
          have : IsClosedImmersion mf := by
            have hfac : e1.inv ≫ pullback.fst (pullback.snd G.struct sY) f.hom = mf :=
              pullback.lift_fst _ _ _
            rw [← hfac]
            infer_instance
          exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion mf τY).symm
    _ = mf.ker := by
          -- τX ≫ mf = mf ≫ τY and τX, τY are isomorphisms, so pullback.fst τY mf ≅ mf
          let e2 : pullback G.struct sX ⟶ pullback τY mf :=
            pullback.lift mf τX hmf_comm
          have : IsIso e2 := by
            refine ⟨⟨pullback.snd τY mf ≫ inv τX, ?_, ?_⟩⟩
            · rw [pullback.lift_snd_assoc, IsIso.hom_inv_id]
            · apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono τY,
                  Category.assoc, Category.assoc, hmf_comm, IsIso.inv_hom_id_assoc,
                  pullback.condition.symm]
              · rw [Category.assoc, pullback.lift_snd, Category.assoc, IsIso.inv_hom_id,
                  Category.comp_id, Category.id_comp]
          have hfac : e2 ≫ pullback.fst τY mf = mf := pullback.lift_fst _ _ _
          exact (Scheme.Hom.ker_comp_of_isIso e2 (pullback.fst τY mf)).symm.trans (by rw [hfac])
    _ = f.hom.ker.comap (pullback.snd G.struct sY) := hker1.symm

private lemma quotient_of_closedImmersion {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    (actX : SchemeAction G sX) (actY : SchemeAction G sY)
    (f : EquivariantHom G actX actY) [hf : IsClosedImmersion f.hom] :
    QuotientMapHasProperty G f @IsClosedImmersion := by
  intro T sT ξ
  let P := ξ.torsor.carrier
  let π := ξ.torsor.pi
  let α := ξ.map.hom
  have : Surjective π := ξ.torsor.isSurjective
  have : Flat π := ξ.torsor.isFlat
  have : IsAffineHom π := ξ.torsor.isAffine
  let I : P.IdealSheafData := f.hom.ker.comap α
  let J : T.IdealSheafData := I.map π
  -- Show I satisfies the descent condition I.comap (pullback.fst π π) = I.comap (pullback.snd π π)
  have hI_desc : I.comap (pullback.fst π π) = I.comap (pullback.snd π π) := by
    let σ := pullback.lift ξ.torsor.act.act (pullback.snd G.struct (π ≫ sT)) ξ.torsor.pi_invariant
    have : IsIso σ := ξ.torsor.actionShear_isIso
    have hσ_eq : (I.comap (pullback.fst π π)).comap σ = (I.comap (pullback.snd π π)).comap σ := by
      have hσ1 : σ ≫ pullback.fst π π = ξ.torsor.act.act := pullback.lift_fst _ _ _
      have hσ2 : σ ≫ pullback.snd π π = pullback.snd G.struct (π ≫ sT) := pullback.lift_snd _ _ _
      rw [← Scheme.IdealSheafData.comap_comp I σ (pullback.fst π π),
        ← Scheme.IdealSheafData.comap_comp I σ (pullback.snd π π), hσ1, hσ2]
      let mα : pullback G.struct (π ≫ sT) ⟶ pullback G.struct sY :=
        pullback.map G.struct (π ≫ sT) G.struct sY (𝟙 G.carrier) α (𝟙 S)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, ξ.map.hom_struct])
      calc
        I.comap ξ.torsor.act.act
            = f.hom.ker.comap (ξ.torsor.act.act ≫ α) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = f.hom.ker.comap (mα ≫ actY.act) := by rw [← ξ.map.equivariant]
        _ = (f.hom.ker.comap actY.act).comap mα := Scheme.IdealSheafData.comap_comp _ _ _
        _ = (f.hom.ker.comap (pullback.snd G.struct sY)).comap mα := by
              rw [ideal_comap_act_eq_snd G actX actY f]
        _ = f.hom.ker.comap (mα ≫ pullback.snd G.struct sY) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = f.hom.ker.comap (pullback.snd G.struct (π ≫ sT) ≫ α) := by rw [pullback_map_snd]
        _ = I.comap (pullback.snd G.struct (π ≫ sT)) := Scheme.IdealSheafData.comap_comp _ _ _
    have h1 := congrArg (fun K ↦ K.comap (inv σ)) hσ_eq
    rw [← Scheme.IdealSheafData.comap_comp (I.comap (pullback.fst π π)) (inv σ) σ,
      ← Scheme.IdealSheafData.comap_comp (I.comap (pullback.snd π π)) (inv σ) σ,
      IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at h1
    exact h1
  have hJ_comap : J.comap π = I := ideal_comap_map_eq_of_flat_affine_desc π I hI_desc
  -- Key equivalence: for any w : W ⟶ T, f.hom.ker ≤ (pullback.snd w π ≫ α).ker ↔ J ≤ w.ker
  have hker_iff : ∀ {W : Scheme.{u}} (w : W ⟶ T),
      f.hom.ker ≤ (pullback.snd w π ≫ α).ker ↔ J ≤ w.ker := by
    intro W w
    have : Surjective (pullback.fst w π) := inferInstance
    have : Flat (pullback.fst w π) := inferInstance
    have : IsAffineHom (pullback.fst w π) := MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback w π).flip ξ.torsor.isAffine
    have hfst_ker : (pullback.fst w π).ker = ⊥ := ker_eq_bot_of_faithfullyFlat (pullback.fst w π)
    calc
      f.hom.ker ≤ (pullback.snd w π ≫ α).ker
          ↔ f.hom.ker ≤ (pullback.snd w π).ker.map α := by rw [Scheme.IdealSheafData.map_ker]
      _ ↔ I ≤ (pullback.snd w π).ker := Scheme.IdealSheafData.le_map_iff_comap_le
      _ ↔ J.comap π ≤ (pullback.snd w π).ker := by rw [hJ_comap]
      _ ↔ J ≤ (pullback.snd w π).ker.map π := Scheme.IdealSheafData.le_map_iff_comap_le.symm
      _ ↔ J ≤ (pullback.snd w π ≫ π).ker := by rw [Scheme.IdealSheafData.map_ker]
      _ ↔ J ≤ (pullback.fst w π ≫ w).ker := by rw [pullback.condition]
      _ ↔ J ≤ w.ker := by
            rw [← Scheme.IdealSheafData.map_ker, hfst_ker, Scheme.IdealSheafData.map_bot]
  -- Construct universal lift on J.subschemeι : J.subscheme ⟶ T
  have hker_univ : f.hom.ker ≤ (pullback.snd J.subschemeι π ≫ α).ker := by
    rw [hker_iff, Scheme.IdealSheafData.ker_subschemeι]
  let lUniv : pullback J.subschemeι π ⟶ X :=
    IsClosedImmersion.lift f.hom (pullback.snd J.subschemeι π ≫ α) hker_univ
  have hlUniv_comp : lUniv ≫ f.hom = pullback.snd J.subschemeι π ≫ α :=
    IsClosedImmersion.lift_fac f.hom (pullback.snd J.subschemeι π ≫ α) hker_univ
  let liftUniv : QuotientFiberLift G f ξ J.subschemeι :=
    { lift := lUniv
      lift_struct := by
        rw [← f.hom_struct, ← Category.assoc, hlUniv_comp, Category.assoc, ξ.map.hom_struct]
      lift_equivariant := by
        apply (cancel_mono f.hom).mp
        conv_lhs => rw [Category.assoc, ← f.equivariant, ← Category.assoc]
        conv_rhs =>
          rw [Category.assoc, hlUniv_comp, pullback.lift_snd_assoc,
            Category.assoc, ← ξ.map.equivariant, ← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback_map_fst, Category.comp_id]
        · rw [Category.assoc, pullback_map_snd, pullback_map_snd_assoc, hlUniv_comp,
            Category.assoc, pullback_map_snd, pullback_map_snd_assoc]
      lift_comp := hlUniv_comp }
  refine ⟨J.subscheme, J.subschemeι, liftUniv, inferInstance, fun W w lift ↦ ?_⟩
  have hw_ker : J.subschemeι.ker ≤ w.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← hker_iff, ← lift.lift_comp]
    exact Scheme.Hom.le_ker_comp lift.lift f.hom
  let u : W ⟶ J.subscheme := IsClosedImmersion.lift J.subschemeι w hw_ker
  have hu : u ≫ J.subschemeι = w := IsClosedImmersion.lift_fac J.subschemeι w hw_ker
  refine ⟨u, ⟨hu, ?_⟩, fun u' ⟨hu', _⟩ ↦ ?_⟩
  · rw [← cancel_mono f.hom, Category.assoc, liftUniv.lift_comp, pullback.lift_snd_assoc,
      lift.lift_comp]
  · rw [← cancel_mono J.subschemeι, hu', hu]

end OMA.P_mo_271259

theorem OMA.solution : type_of% @OMA.S_mo_271259.main := by
  intro S G X Y sX sY actX actY f
  exact
    ⟨⟨OMA.P_mo_271259.property_of_quotient G actX actY f @IsOpenImmersion,
      fun hf ↦ @OMA.P_mo_271259.quotient_of_openImmersion S G X Y sX sY actX actY f hf⟩,
     ⟨OMA.P_mo_271259.property_of_quotient G actX actY f @IsClosedImmersion,
      fun hf ↦ @OMA.P_mo_271259.quotient_of_closedImmersion S G X Y sX sY actX actY f hf⟩⟩
