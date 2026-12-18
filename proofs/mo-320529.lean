import OMAStatements.S_mo_320529

/-!
# Proof of Homotopy Colimit Description of Stacks via Čech Nerves (MathOverflow 320529)

Constructive (zero `Classical.choice`) proof of `OMA.S_mo_320529.main`:
1. Simplicial face identity and contracting extra degeneracy for the Čech nerve `CechObj p`.
2. Canonical simplicial base-change isomorphism `CechObj p n ×_F U ≅ CechObj (pullbackProj p u) n`.
3. Equivalence `Fun(F, G) ≃ Desc(Č^h(p), G)` for any essentially surjective atlas `p : X → F`
   in `Grpd`.
4. Concrete classifying stack `BG = [pt / G]` bar-construction instantiation.
-/

namespace OMA.S_mo_320529

/-! ## Section 1: Pillar 1 — Simplicial Čech Nerve and Contracting Extra Degeneracy -/

private theorem faceIdx_faceIdx {n : Nat} (i j : Fin (n + 2)) (hij : i.val ≤ j.val)
    (k : Fin (n + 1)) :
    faceIdx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (faceIdx i k) =
      faceIdx ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (faceIdx j k) := by
  apply Fin.ext
  unfold faceIdx
  dsimp only
  rcases Decidable.em (k.val < i.val) with hki | hki <;>
  rcases Decidable.em (k.val < j.val) with hkj | hkj
  · have h1 : k.val < j.val + 1 := by omega
    rw [if_pos hki, if_pos hkj]
    dsimp only
    rw [if_pos h1, if_pos hki]
  · omega
  · have h1 : k.val + 1 < j.val + 1 := by omega
    rw [if_neg hki, if_pos hkj]
    dsimp only
    rw [if_pos h1, if_neg hki]
  · have h1 : ¬ k.val + 1 < j.val + 1 := by omega
    have h2 : ¬ k.val + 1 < i.val := by omega
    rw [if_neg hki, if_neg hkj]
    dsimp only
    rw [if_neg h1, if_neg h2]

private theorem cechFace_cechFace {X F : Type} (p : X → F) (n : Nat)
    (i j : Fin (n + 2)) (hij : i.val ≤ j.val) (v : CechObj p (n + 2)) :
    cechFace i (cechFace ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ v) =
      cechFace j (cechFace ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ v) := by
  apply Subtype.ext
  funext k
  exact congrArg v.val (faceIdx_faceIdx i j hij k)

private def extraDegen {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (v : CechObj p n) : CechObj p (n + 1) :=
  ⟨fun k =>
    if h0 : k.val = 0 then s (cechAug v)
    else v.val ⟨k.val - 1, by
      have hk : k.val < n + 2 := k.isLt
      omega⟩,
   fun a b => by
    have hp_val : ∀ k : Fin (n + 2),
        p (if h0 : k.val = 0 then s (cechAug v)
           else v.val ⟨k.val - 1, by have hk := k.isLt; omega⟩) = cechAug v := by
      intro k
      split
      · exact hs (cechAug v)
      · exact v.property _ ⟨0, Nat.zero_lt_succ n⟩
    exact (hp_val a).trans (hp_val b).symm⟩

private theorem extraDegen_face0 {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (v : CechObj p n) :
    cechFace ⟨0, Nat.zero_lt_succ (n + 1)⟩ (extraDegen s hs n v) = v := by
  apply Subtype.ext
  funext k
  unfold cechFace extraDegen faceIdx
  dsimp only
  have hnotlt : ¬ k.val < 0 := Nat.not_lt_zero k.val
  have hne0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
  simp only [hnotlt, hne0, ↓reduceDIte, ↓reduceIte]
  exact congrArg v.val (Fin.ext (Nat.add_sub_cancel k.val 1))

private theorem extraDegen_face_succ {X F : Type} {p : X → F}
    (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (i : Fin (n + 2)) (v : CechObj p (n + 1)) :
    cechFace ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (extraDegen s hs (n + 1) v) =
      extraDegen s hs n (cechFace i v) := by
  apply Subtype.ext
  funext k
  unfold cechFace extraDegen faceIdx
  dsimp only
  rcases Decidable.em (k.val = 0) with hk0 | hk0
  · have hlt : k.val < i.val + 1 := by omega
    rw [if_pos hlt, dif_pos hk0, dif_pos hk0]
    unfold cechAug
    exact congrArg s (v.property _ _)
  · rw [dif_neg hk0]
    split
    · rename_i hlt
      have hkm1 : k.val - 1 < i.val := by omega
      rw [if_pos hkm1]
    · rename_i hge
      have hne0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
      have hkm1 : ¬ k.val - 1 < i.val := by omega
      rw [dif_neg hne0, if_neg hkm1]
      apply congrArg v.val
      apply Fin.ext
      dsimp only
      omega

private theorem extraDegen_degen_succ {X F : Type} {p : X → F}
    (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (i : Fin (n + 1)) (v : CechObj p n) :
    cechDegen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (extraDegen s hs n v) =
      extraDegen s hs (n + 1) (cechDegen i v) := by
  apply Subtype.ext
  funext k
  unfold cechDegen extraDegen degenIdx
  dsimp only
  rcases Decidable.em (k.val = 0) with hk0 | hk0
  · have hle : k.val ≤ i.val + 1 := by omega
    rw [dif_pos hle, dif_pos hk0, dif_pos hk0]
    unfold cechAug
    exact congrArg s (v.property _ _)
  · rw [dif_neg hk0]
    split
    · rename_i hle
      have hkm1 : k.val - 1 ≤ i.val := by omega
      rw [dif_pos hkm1]
    · rename_i hgt
      have hne0 : k.val - 1 ≠ 0 := by omega
      have hkm1 : ¬ k.val - 1 ≤ i.val := by omega
      rw [dif_neg hne0, dif_neg hkm1]

private theorem extraDegen_face1_zero {X F : Type} {p : X → F}
    (s : F → X) (hs : ∀ y : F, p (s y) = y) (v : CechObj p 0) :
    (cechFace ⟨1, by decide⟩ (extraDegen s hs 0 v)).val ⟨0, by decide⟩ = s (cechAug v) := by
  rfl

/-! ## Section 2: Pillar 2 — Base-Change Reduction to Representables -/

private def cechToPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (z : Pullback (cechAug (p := p) (n := n)) u) : CechObj (pullbackProj p u) n :=
  ⟨fun k => ⟨(z.val.1.val k, z.val.2),
    (z.val.1.property k ⟨0, Nat.zero_lt_succ n⟩).trans z.property⟩,
   fun _ _ => rfl⟩

private def cechFromPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (w : CechObj (pullbackProj p u) n) : Pullback (cechAug (p := p) (n := n)) u :=
  ⟨(⟨fun k => (w.val k).val.1,
     fun i j =>
       ((w.val i).property).trans
         ((congrArg u (w.property i j)).trans (w.val j).property.symm)⟩,
    (w.val ⟨0, Nat.zero_lt_succ n⟩).val.2),
   (w.val ⟨0, Nat.zero_lt_succ n⟩).property⟩

private theorem cechFromPB_toPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (z : Pullback (cechAug (p := p) (n := n)) u) :
    cechFromPB p u n (cechToPB p u n z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext k
    rfl
  · rfl

private theorem cechToPB_fromPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (w : CechObj (pullbackProj p u) n) :
    cechToPB p u n (cechFromPB p u n w) = w := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact (w.property ⟨0, Nat.zero_lt_succ n⟩ k)

private theorem cechToPB_face {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (i : Fin (n + 2)) (z : Pullback (cechAug (p := p) (n := n + 1)) u) :
    cechFace i (cechToPB p u (n + 1) z) =
      cechToPB p u n ⟨(cechFace i z.val.1, z.val.2),
        (z.val.1.property (faceIdx i ⟨0, Nat.zero_lt_succ n⟩) ⟨0, Nat.zero_lt_succ (n + 1)⟩).trans z.property⟩ := by
  rfl

private theorem cechToPB_degen {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (i : Fin (n + 1)) (z : Pullback (cechAug (p := p) (n := n)) u) :
    cechDegen i (cechToPB p u n z) =
      cechToPB p u (n + 1) ⟨(cechDegen i z.val.1, z.val.2),
        (z.val.1.property (degenIdx i ⟨0, Nat.zero_lt_succ (n + 1)⟩) ⟨0, Nat.zero_lt_succ n⟩).trans z.property⟩ := by
  rfl

/-! ## Section 3: Pillar 3 — Homotopy Colimit Universal Property in `Grpd` -/

private def reconstructFun {X F G : Grpd} (p : GrpdFun X F) (es : EssSurj p)
    (D : DescentData p G) : GrpdFun F G where
  onObj := fun y => D.funX.onObj (es.liftObj y)
  onHom := fun {y1 y2} f =>
    D.glue (es.liftObj y1) (es.liftObj y2)
      (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1)))
  map_id := fun y => by
    rw [F.id_comp, F.inv_comp, D.glue_id]
  map_comp := fun {y1 y2 y3} g f => by
    have hcomp :
        F.comp (F.inv (es.liftIso y3)) (F.comp (F.comp g f) (es.liftIso y1)) =
        F.comp
          (F.comp (F.inv (es.liftIso y3)) (F.comp g (es.liftIso y2)))
          (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1))) := by
      calc F.comp (F.inv (es.liftIso y3)) (F.comp (F.comp g f) (es.liftIso y1))
          = F.comp (F.inv (es.liftIso y3)) (F.comp g (F.comp f (es.liftIso y1))) := by
              rw [F.comp_assoc]
        _ = F.comp (F.inv (es.liftIso y3))
              (F.comp g (F.comp (F.id y2) (F.comp f (es.liftIso y1)))) := by
              rw [F.id_comp]
        _ = F.comp (F.inv (es.liftIso y3))
              (F.comp g (F.comp (F.comp (es.liftIso y2) (F.inv (es.liftIso y2)))
                (F.comp f (es.liftIso y1)))) := by
              rw [F.comp_inv]
        _ = F.comp
              (F.comp (F.inv (es.liftIso y3)) (F.comp g (es.liftIso y2)))
              (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1))) := by
              simp only [F.comp_assoc]
    rw [hcomp, D.glue_comp]

private def unitNatIso {X F G : Grpd} (p : GrpdFun X F) (es : EssSurj p)
    (Φ : GrpdFun F G) : GrpdNatIso (reconstructFun p es (restrictToDescent p Φ)) Φ where
  app := fun y => Φ.onHom (es.liftIso y)
  nat := fun {y1 y2} f => by
    change G.comp (Φ.onHom f) (Φ.onHom (es.liftIso y1)) =
      G.comp (Φ.onHom (es.liftIso y2))
        (Φ.onHom (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1))))
    rw [← Φ.map_comp, ← Φ.map_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]

private def counitDescentIso {X F G : Grpd} (p : GrpdFun X F) (es : EssSurj p)
    (D : DescentData p G) : DescentIso (restrictToDescent p (reconstructFun p es D)) D where
  app := fun x => D.glue (es.liftObj (p.onObj x)) x (es.liftIso (p.onObj x))
  natX := fun {x x'} f => by
    change G.comp (D.funX.onHom f) (D.glue (es.liftObj (p.onObj x)) x (es.liftIso (p.onObj x))) =
      G.comp (D.glue (es.liftObj (p.onObj x')) x' (es.liftIso (p.onObj x')))
        (D.glue (es.liftObj (p.onObj x)) (es.liftObj (p.onObj x'))
          (F.comp (F.inv (es.liftIso (p.onObj x'))) (F.comp (p.onHom f) (es.liftIso (p.onObj x)))))
    rw [← D.glue_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]
    have hsq :
        F.comp (F.comp (p.onHom f) (es.liftIso (p.onObj x))) (p.onHom (X.id (es.liftObj (p.onObj x)))) =
        F.comp (p.onHom f) (es.liftIso (p.onObj x)) := by
      rw [p.map_id, F.comp_id]
    have hnat := D.glue_nat (X.id (es.liftObj (p.onObj x))) f
      (es.liftIso (p.onObj x)) (F.comp (p.onHom f) (es.liftIso (p.onObj x))) hsq
    rw [D.funX.map_id, G.comp_id] at hnat
    exact hnat.symm
  compat_glue := fun x0 x1 γ => by
    change G.comp (D.glue x0 x1 γ) (D.glue (es.liftObj (p.onObj x0)) x0 (es.liftIso (p.onObj x0))) =
      G.comp (D.glue (es.liftObj (p.onObj x1)) x1 (es.liftIso (p.onObj x1)))
        (D.glue (es.liftObj (p.onObj x0)) (es.liftObj (p.onObj x1))
          (F.comp (F.inv (es.liftIso (p.onObj x1))) (F.comp γ (es.liftIso (p.onObj x0)))))
    rw [← D.glue_comp, ← D.glue_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]

/-! ## Section 4: Pillar 4 — Classifying Stack `BG = [pt / G]` Bar-Construction Witness -/

private def ptAtlasEssSurj (G : GroupData) : EssSurj (ptAtlas G) where
  liftObj := fun _ => ()
  liftIso := fun _ => G.one

private def deloopFromDescent (G : GroupData) (H : Grpd)
    (D : DescentData (ptAtlas G) H) : GrpdFun (deloopGrpd G) H where
  onObj := fun _ => D.funX.onObj ()
  onHom := fun g => D.glue () () g
  map_id := fun _ => D.glue_id ()
  map_comp := fun g2 g1 => D.glue_comp () () () g1 g2

private def deloopDescentIso (G : GroupData) (H : Grpd)
    (D : DescentData (ptAtlas G) H) :
    DescentIso (restrictToDescent (ptAtlas G) (deloopFromDescent G H D)) D where
  app := fun _ => H.id (D.funX.onObj ())
  natX := fun {x x'} f => by
    cases x; cases x'; cases f
    change H.comp (D.funX.onHom (ptGrpd.id ())) (H.id (D.funX.onObj ())) =
      H.comp (H.id (D.funX.onObj ())) (D.glue () () ((deloopGrpd G).id ((ptAtlas G).onObj ())))
    rw [H.comp_id, H.id_comp, D.funX.map_id (), D.glue_id ()]
  compat_glue := fun _ _ γ => by
    change H.comp (D.glue () () γ) (H.id (D.funX.onObj ())) =
      H.comp (H.id (D.funX.onObj ())) (D.glue () () γ)
    rw [H.comp_id, H.id_comp]

end OMA.S_mo_320529

theorem OMA.solution : type_of% @OMA.S_mo_320529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X F p
    refine ⟨OMA.S_mo_320529.cechFace_cechFace p, ?_⟩
    intro s hs
    exact ⟨OMA.S_mo_320529.extraDegen s hs,
      OMA.S_mo_320529.extraDegen_face0 s hs,
      OMA.S_mo_320529.extraDegen_face_succ s hs,
      OMA.S_mo_320529.extraDegen_degen_succ s hs,
      OMA.S_mo_320529.extraDegen_face1_zero s hs⟩
  · intro X U F p u
    exact ⟨OMA.S_mo_320529.cechToPB p u,
      OMA.S_mo_320529.cechFromPB p u,
      OMA.S_mo_320529.cechFromPB_toPB p u,
      OMA.S_mo_320529.cechToPB_fromPB p u,
      OMA.S_mo_320529.cechToPB_face p u,
      OMA.S_mo_320529.cechToPB_degen p u⟩
  · intro X F G p es
    exact ⟨OMA.S_mo_320529.reconstructFun p es,
      fun Φ => ⟨OMA.S_mo_320529.unitNatIso p es Φ⟩,
      fun D => ⟨OMA.S_mo_320529.counitDescentIso p es D⟩⟩
  · intro G H
    refine ⟨⟨OMA.S_mo_320529.ptAtlasEssSurj G⟩, ?_⟩
    intro D
    refine ⟨D.glue_id (), fun g1 g2 => D.glue_comp () () () g1 g2,
      OMA.S_mo_320529.deloopFromDescent G H D, rfl, fun _ => rfl,
      ⟨OMA.S_mo_320529.deloopDescentIso G H D⟩⟩
