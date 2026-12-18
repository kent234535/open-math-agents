import OMAStatements.S_mo_342924

open OMA.S_mo_342924

/-! ### Private proof helpers -/

private theorem grpdHom_ext {X : Type} {G H : Grpd X} {Φ Ψ : GrpdHom G H}
    (h : ∀ {x y} (f : G.Hom x y), Φ.map f = Ψ.map f) : Φ = Ψ := by
  cases Φ; cases Ψ
  congr
  funext x y f
  exact h f

private theorem locHom_ext {X : Type} {L₁ L₂ : LocGrpd X} {f g : LocHom L₁ L₂}
    (h : ∀ {x y} (a : L₁.Hom x y), f.map a = g.map a) : f = g := by
  cases f; cases g
  congr
  funext x y a
  exact h a

private theorem locGermHom_ext {X : Type} {L₁ L₂ : LocGerm X} {f g : LocGermHom L₁ L₂}
    (h : ∀ x, f.stalkEquiv x = g.stalkEquiv x) : f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

private theorem germGrpdHom_ext {X : Type} {G₁ G₂ : GermGrpd X} {Φ Ψ : GermGrpdHom G₁ G₂}
    (h1 : Φ.grpdMap = Ψ.grpdMap) (h2 : ∀ x, Φ.stalkEquiv x = Ψ.stalkEquiv x) : Φ = Ψ := by
  cases Φ; cases Ψ
  cases h1
  congr
  funext x
  exact h2 x

private def pathAppend {X : Type} {L : LocGrpd X} {x y z : X} :
    LocPath L x y → LocPath L y z → LocPath L x z
  | .nil _, q => q
  | .cons a p, q => .cons a (pathAppend p q)

private def pathReverse {X : Type} {L : LocGrpd X} {x y : X} :
    LocPath L x y → LocPath L y x
  | .nil x => .nil x
  | .cons a p => pathAppend (pathReverse p) (.cons (L.inv a) (.nil _))

private def pathMap {X : Type} {L₁ L₂ : LocGrpd X} (f : LocHom L₁ L₂) {x y : X} :
    LocPath L₁ x y → LocPath L₂ x y
  | .nil x => .nil x
  | .cons a p => .cons (f.map a) (pathMap f p)

private theorem pathAppend_nil {X : Type} {L : LocGrpd X} {x y : X} (p : LocPath L x y) :
    pathAppend p (.nil y) = p := by
  induction p with
  | nil _ => rfl
  | cons a p ih => simp [pathAppend, ih]

private theorem pathAppend_assoc {X : Type} {L : LocGrpd X} {w x y z : X}
    (p : LocPath L w x) (q : LocPath L x y) (r : LocPath L y z) :
    pathAppend (pathAppend p q) r = pathAppend p (pathAppend q r) := by
  induction p with
  | nil _ => rfl
  | cons a p ih => simp [pathAppend, ih]

private theorem pathMap_append {X : Type} {L₁ L₂ : LocGrpd X} (f : LocHom L₁ L₂) {x y z : X}
    (p : LocPath L₁ x y) (q : LocPath L₁ y z) :
    pathMap f (pathAppend p q) = pathAppend (pathMap f p) (pathMap f q) := by
  induction p with
  | nil _ => rfl
  | cons a p ih => simp [pathAppend, pathMap, ih]

private theorem monRel_append_left {X : Type} {L : LocGrpd X} {x y z : X}
    {p₁ p₂ : LocPath L x y} (h : MonRel L p₁ p₂) (q : LocPath L y z) :
    MonRel L (pathAppend p₁ q) (pathAppend p₂ q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm (ih q)
  | trans _ _ ih1 ih2 => exact .trans (ih1 q) (ih2 q)
  | cons_congr a _ ih => exact .cons_congr a (ih q)
  | id_step p => exact .id_step (pathAppend p q)
  | mul_step hm p => exact .mul_step hm (pathAppend p q)

private theorem monRel_append_right {X : Type} {L : LocGrpd X} {x y z : X}
    (p : LocPath L x y) {q₁ q₂ : LocPath L y z} (h : MonRel L q₁ q₂) :
    MonRel L (pathAppend p q₁) (pathAppend p q₂) := by
  induction p with
  | nil _ => exact h
  | cons a p ih => exact .cons_congr a (ih h)

private theorem monRel_comp_rev {X : Type} {L : LocGrpd X} {x y : X} (p : LocPath L x y) :
    MonRel L (pathAppend p (pathReverse p)) (.nil x) := by
  induction p with
  | nil x => exact .refl _
  | cons a p ih =>
    change MonRel L (.cons a (pathAppend p (pathAppend (pathReverse p) (.cons (L.inv a) (.nil _))))) (.nil _)
    rw [← pathAppend_assoc]
    have h1 : MonRel L (pathAppend (pathAppend p (pathReverse p)) (.cons (L.inv a) (.nil _)))
        (.cons (L.inv a) (.nil _)) := monRel_append_left ih (.cons (L.inv a) (.nil _))
    exact .trans (.cons_congr a h1)
      (.trans (.mul_step (L.pmul_inv_right a) (.nil _)) (.id_step (.nil _)))

private theorem monRel_rev_comp {X : Type} {L : LocGrpd X} {x y : X} (p : LocPath L x y) :
    MonRel L (pathAppend (pathReverse p) p) (.nil y) := by
  induction p with
  | nil x => exact .refl _
  | cons a p ih =>
    change MonRel L (pathAppend (pathAppend (pathReverse p) (.cons (L.inv a) (.nil _))) (.cons a p)) (.nil _)
    rw [pathAppend_assoc]
    have hmid : MonRel L (.cons (L.inv a) (.cons a p)) p :=
      .trans (.mul_step (L.pmul_inv_left a) p) (.id_step p)
    exact .trans (monRel_append_right (pathReverse p) hmid) ih

private theorem monRel_reverse {X : Type} {L : LocGrpd X} {x y : X}
    {p q : LocPath L x y} (h : MonRel L p q) :
    MonRel L (pathReverse p) (pathReverse q) := by
  have h1 : MonRel L (pathReverse p) (pathAppend (pathReverse p) (pathAppend q (pathReverse q))) := by
    have hr := monRel_append_right (pathReverse p) (.symm (monRel_comp_rev q))
    rw [pathAppend_nil] at hr
    exact hr
  have h2 : MonRel L (pathAppend (pathReverse p) (pathAppend q (pathReverse q)))
      (pathAppend (pathAppend (pathReverse p) p) (pathReverse q)) := by
    rw [← pathAppend_assoc]
    exact monRel_append_left (monRel_append_right (pathReverse p) (.symm h)) (pathReverse q)
  have h3 : MonRel L (pathAppend (pathAppend (pathReverse p) p) (pathReverse q)) (pathReverse q) :=
    monRel_append_left (monRel_rev_comp p) (pathReverse q)
  exact .trans h1 (.trans h2 h3)

private theorem monRel_map {X : Type} {L₁ L₂ : LocGrpd X} (f : LocHom L₁ L₂) {x y : X}
    {p q : LocPath L₁ x y} (h : MonRel L₁ p q) :
    MonRel L₂ (pathMap f p) (pathMap f q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cons_congr a _ ih => exact .cons_congr (f.map a) ih
  | id_step p =>
    change MonRel L₂ (.cons (f.map (L₁.id _)) (pathMap f p)) (pathMap f p)
    rw [f.map_id]
    exact .id_step _
  | mul_step hm p =>
    exact .mul_step (f.map_pmul hm) (pathMap f p)

private def monComp {X : Type} {L : LocGrpd X} {x y z : X} :
    MonHom L x y → MonHom L y z → MonHom L x z :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk (@MonRel X L x z) (pathAppend p q))
      (fun _ _ hq => Quot.sound (monRel_append_right p hq)))
    (fun _ _ hp => funext fun u => by
      induction u using Quot.ind with
      | _ q => exact Quot.sound (monRel_append_left hp q))

private def monInv {X : Type} {L : LocGrpd X} {x y : X} :
    MonHom L x y → MonHom L y x :=
  Quot.lift (fun p => Quot.mk (@MonRel X L y x) (pathReverse p))
    (fun _ _ h => Quot.sound (monRel_reverse h))

private def monodromyGrpd {X : Type} (L : LocGrpd X) : Grpd X where
  Hom := MonHom L
  id x := Quot.mk (@MonRel X L x x) (.nil x)
  comp := monComp
  inv := monInv
  id_comp f := by
    induction f using Quot.ind with
    | _ p => rfl
  comp_id f := by
    induction f using Quot.ind with
    | _ p => exact congrArg (Quot.mk (@MonRel X L _ _)) (pathAppend_nil p)
  comp_assoc f g h := by
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        induction h using Quot.ind with
        | _ r => exact congrArg (Quot.mk (@MonRel X L _ _)) (pathAppend_assoc p q r)
  inv_comp f := by
    induction f using Quot.ind with
    | _ p => exact Quot.sound (monRel_rev_comp p)
  comp_inv f := by
    induction f using Quot.ind with
    | _ p => exact Quot.sound (monRel_comp_rev p)

private def monodromyMap {X : Type} {L₁ L₂ : LocGrpd X} (f : LocHom L₁ L₂) :
    GrpdHom (monodromyGrpd L₁) (monodromyGrpd L₂) where
  map := fun {x y} (u : MonHom L₁ x y) =>
    Quot.lift (fun p => Quot.mk (@MonRel X L₂ x y) (pathMap f p))
      (fun _ _ h => Quot.sound (monRel_map f h)) u
  map_id _ := rfl
  map_comp u v := by
    induction u using Quot.ind with
    | _ p =>
      induction v using Quot.ind with
      | _ q => exact congrArg (Quot.mk (@MonRel X L₂ _ _)) (pathMap_append f p q)

private theorem evalLocPath_append {X : Type} {L : LocGrpd X} {H : Grpd X}
    (f : LocHom L (forgetGrpd H)) {x y z : X} (p : LocPath L x y) (q : LocPath L y z) :
    evalLocPath f (pathAppend p q) = H.comp (evalLocPath f p) (evalLocPath f q) := by
  induction p with
  | nil _ => exact (H.id_comp _).symm
  | cons a p ih =>
    simp only [pathAppend, evalLocPath, ih]
    exact (H.comp_assoc (f.map a) (evalLocPath f p) (evalLocPath f q)).symm

private theorem evalLocPath_reverse {X : Type} {L : LocGrpd X} {H : Grpd X}
    (f : LocHom L (forgetGrpd H)) {x y : X} (p : LocPath L x y) :
    evalLocPath f (pathReverse p) = H.inv (evalLocPath f p) := by
  induction p with
  | nil x =>
    have h1 := H.comp_inv (H.id x)
    rw [H.id_comp] at h1
    exact h1.symm
  | cons a p ih =>
    simp only [pathReverse, evalLocPath_append, ih, evalLocPath]
    let fa : H.Hom _ _ := f.map a
    have hinv : f.map (L.inv a) = H.inv fa := f.map_inv a
    change H.comp (H.inv (evalLocPath f p)) (H.comp (f.map (L.inv a)) (H.id _)) =
      H.inv (H.comp fa (evalLocPath f p))
    rw [hinv, H.comp_id]
    have hmul : H.comp (H.comp (H.inv (evalLocPath f p)) (H.inv fa))
        (H.comp fa (evalLocPath f p)) = H.id _ := by
      rw [H.comp_assoc, ← H.comp_assoc (H.inv fa), H.inv_comp, H.id_comp, H.inv_comp]
    have hmul2 := congrArg (fun u => H.comp u (H.inv (H.comp fa (evalLocPath f p)))) hmul
    rw [H.comp_assoc, H.comp_inv, H.comp_id, H.id_comp] at hmul2
    exact hmul2

private theorem evalLocPath_monRel {X : Type} {L : LocGrpd X} {H : Grpd X}
    (f : LocHom L (forgetGrpd H)) {x y : X} {p q : LocPath L x y} (h : MonRel L p q) :
    evalLocPath f p = evalLocPath f q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons_congr a _ ih => exact congrArg (H.comp (f.map a)) ih
  | @id_step x' y' p =>
    change H.comp (f.map (L.id x')) (evalLocPath f p) = evalLocPath f p
    have hid : f.map (L.id x') = H.id x' := f.map_id x'
    rw [hid, H.id_comp]
  | mul_step hm p =>
    rename_i a b c
    let fa : H.Hom _ _ := f.map a
    let fb : H.Hom _ _ := f.map b
    let fc : H.Hom _ _ := f.map c
    change H.comp fa (H.comp fb (evalLocPath f p)) = H.comp fc (evalLocPath f p)
    have hpm : some (H.comp fa fb) = some fc := f.map_pmul hm
    injection hpm with hpm
    rw [← H.comp_assoc, hpm]

private def monAdjTo {X : Type} (L : LocGrpd X) (H : Grpd X)
    (Φ : GrpdHom (monodromyGrpd L) H) : LocHom L (forgetGrpd H) where
  map := fun {x y} a => Φ.map (Quot.mk (@MonRel X L x y) (LocPath.cons a (LocPath.nil y)))
  map_id x := by
    have h : Quot.mk (@MonRel X L x x) (LocPath.cons (L.id x) (LocPath.nil x)) =
        Quot.mk (@MonRel X L x x) (LocPath.nil x) :=
      Quot.sound (MonRel.id_step (LocPath.nil x))
    change Φ.map (Quot.mk (@MonRel X L x x) (LocPath.cons (L.id x) (LocPath.nil x))) = H.id x
    rw [h]
    exact Φ.map_id x
  map_inv := fun {x y} a => by
    let qa : (monodromyGrpd L).Hom x y := Quot.mk (@MonRel X L x y) (LocPath.cons a (LocPath.nil y))
    let qai : (monodromyGrpd L).Hom y x := Quot.mk (@MonRel X L y x) (LocPath.cons (L.inv a) (LocPath.nil x))
    change Φ.map qai = H.inv (Φ.map qa)
    have h1 : (monodromyGrpd L).comp qai qa = (monodromyGrpd L).id y :=
      Quot.sound (MonRel.trans (MonRel.mul_step (L.pmul_inv_left a) (LocPath.nil y))
        (MonRel.id_step (LocPath.nil y)))
    have h2 : H.comp (Φ.map qai) (Φ.map qa) = H.id y := by
      rw [← Φ.map_comp, h1, Φ.map_id]
    have h3 := congrArg (fun u => H.comp u (H.inv (Φ.map qa))) h2
    rw [H.comp_assoc, H.comp_inv, H.comp_id, H.id_comp] at h3
    exact h3
  map_pmul := fun {x y z} {a b c} hm => by
    let qa : (monodromyGrpd L).Hom x y := Quot.mk (@MonRel X L x y) (LocPath.cons a (LocPath.nil y))
    let qb : (monodromyGrpd L).Hom y z := Quot.mk (@MonRel X L y z) (LocPath.cons b (LocPath.nil z))
    let qc : (monodromyGrpd L).Hom x z := Quot.mk (@MonRel X L x z) (LocPath.cons c (LocPath.nil z))
    change some (H.comp (Φ.map qa) (Φ.map qb)) = some (Φ.map qc)
    have h1 : (monodromyGrpd L).comp qa qb = qc :=
      Quot.sound (MonRel.mul_step hm (LocPath.nil z))
    apply congrArg some
    rw [← Φ.map_comp, h1]

private def monAdjFrom {X : Type} (L : LocGrpd X) (H : Grpd X)
    (f : LocHom L (forgetGrpd H)) : GrpdHom (monodromyGrpd L) H where
  map := fun {x y} (u : MonHom L x y) =>
    Quot.lift (evalLocPath f) (fun _ _ h => evalLocPath_monRel f h) u
  map_id _ := rfl
  map_comp u v := by
    induction u using Quot.ind with
    | _ p =>
      induction v using Quot.ind with
      | _ q => exact evalLocPath_append f p q

private theorem monAdj_left_inv {X : Type} (L : LocGrpd X) (H : Grpd X)
    (Φ : GrpdHom (monodromyGrpd L) H) :
    monAdjFrom L H (monAdjTo L H Φ) = Φ := by
  apply grpdHom_ext
  intro x y u
  induction u using Quot.ind with
  | _ p =>
    induction p with
    | nil x => exact (Φ.map_id x).symm
    | @cons x y z a p ih =>
      let qa : (monodromyGrpd L).Hom x y := Quot.mk (@MonRel X L x y) (LocPath.cons a (LocPath.nil y))
      let qp : (monodromyGrpd L).Hom y z := Quot.mk (@MonRel X L y z) p
      change H.comp (Φ.map qa) ((monAdjFrom L H (monAdjTo L H Φ)).map qp) = Φ.map ((monodromyGrpd L).comp qa qp)
      have ih' : (monAdjFrom L H (monAdjTo L H Φ)).map qp = Φ.map qp := ih
      rw [ih', ← Φ.map_comp]

private theorem monAdj_right_inv {X : Type} (L : LocGrpd X) (H : Grpd X)
    (f : LocHom L (forgetGrpd H)) :
    monAdjTo L H (monAdjFrom L H f) = f := by
  apply locHom_ext
  intro x y a
  change H.comp (f.map a) (H.id y) = f.map a
  exact H.comp_id (f.map a)

private theorem monAdj_natural {X : Type} {L₁ L₂ : LocGrpd X} (u : LocHom L₁ L₂)
    {H₁ H₂ : Grpd X} (v : GrpdHom H₁ H₂) (Φ : GrpdHom (monodromyGrpd L₂) H₁) :
    monAdjTo L₁ H₂ (GrpdHom.comp (GrpdHom.comp (monodromyMap u) Φ) v) =
      LocHom.comp (LocHom.comp u (monAdjTo L₂ H₁ Φ)) (forgetGrpdMap v) := by
  apply locHom_ext
  intro x y a
  rfl

/-! ### Holonomy as a right adjoint (`J ⊣ Hol`) -/

private theorem bij_conj_id {α β : Type} (e : Bij α β) :
    Bij.trans (Bij.symm e) (Bij.trans (Bij.id α) e) = Bij.id β := by
  cases e with
  | mk toF invF li ri =>
    change Bij.mk (fun b => toF (invF b)) (fun b => toF (invF b)) _ _ = Bij.id β
    simp only [Bij.id]
    congr 1 <;> exact funext ri

private theorem bij_conj_trans {α β γ α' β' γ' : Type}
    (e1 : Bij α α') (e2 : Bij β β') (e3 : Bij γ γ')
    (f : Bij α β) (g : Bij β γ) :
    Bij.trans (Bij.trans (Bij.symm e1) (Bij.trans f e2))
      (Bij.trans (Bij.symm e2) (Bij.trans g e3)) =
    Bij.trans (Bij.symm e1) (Bij.trans (Bij.trans f g) e3) := by
  cases e1 with | mk to1 inv1 l1 r1 =>
  cases e2 with | mk to2 inv2 l2 r2 =>
  cases e3 with | mk to3 inv3 l3 r3 =>
  cases f with | mk tof invf lf rf =>
  cases g with | mk tog invg lg rg =>
  change Bij.mk (fun a' => to3 (tog (inv2 (to2 (tof (inv1 a'))))))
    (fun c' => to1 (invf (inv2 (to2 (invg (inv3 c')))))) _ _ =
    Bij.mk (fun a' => to3 (tog (tof (inv1 a'))))
    (fun c' => to1 (invf (invg (inv3 c')))) _ _
  congr 1
  · exact funext fun a' => by rw [l2]
  · exact funext fun c' => by rw [l2]

private theorem holReach_id {X : Type} (L : LocGerm X) (x : X) :
    HolReach L (Bij.id (L.stalk x)) :=
  ⟨.nil x, rfl⟩

private theorem holReach_trans {X : Type} {L : LocGerm X} {x y z : X}
    {f : Bij (L.stalk x) (L.stalk y)} {g : Bij (L.stalk y) (L.stalk z)}
    (hf : HolReach L f) (hg : HolReach L g) :
    HolReach L (Bij.trans f g) := by
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  exact ⟨pathAppend p q, evalLocPath_append L.rep p q⟩

private theorem holReach_symm {X : Type} {L : LocGerm X} {x y : X}
    {f : Bij (L.stalk x) (L.stalk y)} (hf : HolReach L f) :
    HolReach L (Bij.symm f) := by
  rcases hf with ⟨p, rfl⟩
  exact ⟨pathReverse p, evalLocPath_reverse L.rep p⟩

private theorem holReach_transport {X : Type} {L₁ L₂ : LocGerm X}
    (u : LocGermHom L₁ L₂) {x y : X} {g : Bij (L₁.stalk x) (L₁.stalk y)}
    (hg : HolReach L₁ g) :
    HolReach L₂ (Bij.trans (Bij.symm (u.stalkEquiv x)) (Bij.trans g (u.stalkEquiv y))) := by
  rcases hg with ⟨p, rfl⟩
  induction p with
  | nil x =>
    rw [show evalLocPath L₁.rep (.nil x) = Bij.id (L₁.stalk x) from rfl, bij_conj_id]
    exact holReach_id L₂ x
  | cons a p ih =>
    change HolReach L₂ (Bij.trans (Bij.symm (u.stalkEquiv _))
      (Bij.trans (Bij.trans (L₁.rep.map a) (evalLocPath L₁.rep p)) (u.stalkEquiv _)))
    rw [← bij_conj_trans (u.stalkEquiv _) (u.stalkEquiv _) (u.stalkEquiv _)
      (L₁.rep.map a) (evalLocPath L₁.rep p)]
    exact holReach_trans (u.germ_compat a) ih

private def locGermComp {X : Type} {L₁ L₂ L₃ : LocGerm X}
    (u : LocGermHom L₁ L₂) (v : LocGermHom L₂ L₃) : LocGermHom L₁ L₃ where
  stalkEquiv x := Bij.trans (u.stalkEquiv x) (v.stalkEquiv x)
  germ_compat a := by
    have h1 := holReach_transport v (u.germ_compat a)
    have h2 : Bij.trans (Bij.symm (v.stalkEquiv _))
        (Bij.trans (Bij.trans (Bij.symm (u.stalkEquiv _))
          (Bij.trans (L₁.rep.map a) (u.stalkEquiv _))) (v.stalkEquiv _)) =
        Bij.trans (Bij.symm (Bij.trans (u.stalkEquiv _) (v.stalkEquiv _)))
          (Bij.trans (L₁.rep.map a) (Bij.trans (u.stalkEquiv _) (v.stalkEquiv _))) := by
      cases u.stalkEquiv _; cases v.stalkEquiv _
      cases u.stalkEquiv _; cases v.stalkEquiv _
      cases L₁.rep.map a
      rfl
    rw [← h2]
    exact h1

private def holGrpd {X : Type} (L : LocGerm X) : Grpd X where
  Hom x y := { g : Bij (L.stalk x) (L.stalk y) // HolReach L g }
  id x := ⟨Bij.id (L.stalk x), holReach_id L x⟩
  comp f g := ⟨Bij.trans f.1 g.1, holReach_trans f.2 g.2⟩
  inv f := ⟨Bij.symm f.1, holReach_symm f.2⟩
  id_comp f := Subtype.ext ((isoGrpd L.stalk).id_comp f.1)
  comp_id f := Subtype.ext ((isoGrpd L.stalk).comp_id f.1)
  comp_assoc f g h := Subtype.ext ((isoGrpd L.stalk).comp_assoc f.1 g.1 h.1)
  inv_comp f := Subtype.ext ((isoGrpd L.stalk).inv_comp f.1)
  comp_inv f := Subtype.ext ((isoGrpd L.stalk).comp_inv f.1)

private def holonomyGrpd {X : Type} (L : LocGerm X) : GermGrpd X where
  grpd := holGrpd L
  stalk := L.stalk
  act := {
    map := Subtype.val
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }

private def holonomyMap {X : Type} {L₁ L₂ : LocGerm X} (u : LocGermHom L₁ L₂) :
    GermGrpdHom (holonomyGrpd L₁) (holonomyGrpd L₂) where
  grpdMap := {
    map := fun f =>
      ⟨Bij.trans (Bij.symm (u.stalkEquiv _)) (Bij.trans f.1 (u.stalkEquiv _)),
       holReach_transport u f.2⟩
    map_id := fun x => Subtype.ext (bij_conj_id (u.stalkEquiv x))
    map_comp := fun f g => Subtype.ext
      (bij_conj_trans (u.stalkEquiv _) (u.stalkEquiv _) (u.stalkEquiv _) f.1 g.1).symm
  }
  stalkEquiv := u.stalkEquiv
  intertwine _ := rfl

private def holAdjTo {X : Type} (G : GermGrpd X) (L : LocGerm X)
    (Φ : GermGrpdHom G (holonomyGrpd L)) : LocGermHom (embedGerm G) L where
  stalkEquiv := Φ.stalkEquiv
  germ_compat := fun {x y} (a : G.grpd.Hom x y) =>
    Eq.mp (congrArg (HolReach L) (Φ.intertwine a)) (Φ.grpdMap.map a).2

private def holAdjFrom {X : Type} (G : GermGrpd X) (L : LocGerm X)
    (f : LocGermHom (embedGerm G) L) : GermGrpdHom G (holonomyGrpd L) where
  grpdMap := {
    map := fun a =>
      ⟨Bij.trans (Bij.symm (f.stalkEquiv _)) (Bij.trans (G.act.map a) (f.stalkEquiv _)),
       f.germ_compat a⟩
    map_id := fun x => Subtype.ext (by
      change Bij.trans (Bij.symm (f.stalkEquiv x))
        (Bij.trans (G.act.map (G.grpd.id x)) (f.stalkEquiv x)) = Bij.id (L.stalk x)
      rw [G.act.map_id]
      exact bij_conj_id (f.stalkEquiv x))
    map_comp := fun {x y z} a b => Subtype.ext (by
      change Bij.trans (Bij.symm (f.stalkEquiv x))
        (Bij.trans (G.act.map (G.grpd.comp a b)) (f.stalkEquiv z)) =
        Bij.trans (Bij.trans (Bij.symm (f.stalkEquiv x)) (Bij.trans (G.act.map a) (f.stalkEquiv y)))
          (Bij.trans (Bij.symm (f.stalkEquiv y)) (Bij.trans (G.act.map b) (f.stalkEquiv z)))
      rw [G.act.map_comp]
      exact (bij_conj_trans (f.stalkEquiv x) (f.stalkEquiv y) (f.stalkEquiv z)
        (G.act.map a) (G.act.map b)).symm)
  }
  stalkEquiv := f.stalkEquiv
  intertwine _ := rfl

private theorem holAdj_left_inv {X : Type} (G : GermGrpd X) (L : LocGerm X)
    (Φ : GermGrpdHom G (holonomyGrpd L)) :
    holAdjFrom G L (holAdjTo G L Φ) = Φ := by
  apply germGrpdHom_ext
  · apply grpdHom_ext
    intro x y a
    apply Subtype.ext
    exact (Φ.intertwine a).symm
  · intro _; rfl

private theorem holAdj_right_inv {X : Type} (G : GermGrpd X) (L : LocGerm X)
    (f : LocGermHom (embedGerm G) L) :
    holAdjTo G L (holAdjFrom G L f) = f := by
  apply locGermHom_ext
  intro _; rfl

private theorem holAdj_natural {X : Type} {G₁ G₂ : GermGrpd X} (u : GermGrpdHom G₁ G₂)
    {L₁ L₂ : LocGerm X} (v : LocGermHom L₁ L₂) (Φ : GermGrpdHom G₂ (holonomyGrpd L₁)) :
    holAdjTo G₁ L₂ (GermGrpdHom.comp (GermGrpdHom.comp u Φ) (holonomyMap v)) =
      locGermComp (locGermComp (embedGermMap u) (holAdjTo G₂ L₁ Φ)) v := by
  apply locGermHom_ext
  intro _; rfl

/-! ### Canonical quotient `Mon(L) ->> Hol(L)` and 3-cycle separation -/

private def monToHol {X : Type} (L : LocGerm X) :
    GrpdHom (monodromyGrpd L.loc) (holonomyGrpd L).grpd where
  map := fun {x y} (u : MonHom L.loc x y) =>
    Quot.lift (fun p => (⟨evalLocPath L.rep p, ⟨p, rfl⟩⟩ : { g : Bij (L.stalk x) (L.stalk y) // HolReach L g }))
      (fun _ _ h => Subtype.ext (evalLocPath_monRel L.rep h)) u
  map_id _ := rfl
  map_comp u v := by
    induction u using Quot.ind with
    | _ p =>
      induction v using Quot.ind with
      | _ q => exact Subtype.ext (evalLocPath_append L.rep p q)

private theorem monToHol_surj {X : Type} (L : LocGerm X) {x y : X}
    (h : (holonomyGrpd L).grpd.Hom x y) :
    ∃ m : (monodromyGrpd L.loc).Hom x y, (monToHol L).map m = h := by
  rcases h with ⟨g, ⟨p, rfl⟩⟩
  exact ⟨Quot.mk (@MonRel X L.loc x y) p, rfl⟩

private theorem monToHol_kernel {X : Type} (L : LocGerm X) {x y : X}
    (m₁ m₂ : (monodromyGrpd L.loc).Hom x y) :
    (monToHol L).map m₁ = (monToHol L).map m₂ ↔
      (monAdjFrom L.loc (isoGrpd L.stalk) L.rep).map m₁ =
      (monAdjFrom L.loc (isoGrpd L.stalk) L.rep).map m₂ := by
  induction m₁ using Quot.ind with
  | _ p₁ =>
    induction m₂ using Quot.ind with
    | _ p₂ =>
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h

/-- Winding-number groupoid over `Fin 3` with hom-set `Int`. -/
private def intGrpd : Grpd (Fin 3) where
  Hom _ _ := Int
  id _ := 0
  comp a b := a + b
  inv a := -a
  id_comp a := Int.zero_add a
  comp_id a := Int.add_zero a
  comp_assoc a b c := Int.add_assoc a b c
  inv_comp a := Int.add_left_neg a
  comp_inv a := Int.add_right_neg a

private def cycleWind : ∀ {x y : Fin 3}, CycleHom x y → Int
  | _, _, .id _ => 0
  | _, _, .step01 => 1
  | _, _, .step10 => -1
  | _, _, .step12 => 1
  | _, _, .step21 => -1
  | _, _, .step20 => 1
  | _, _, .step02 => -1

private def cycleWindLocHom : LocHom cycleLocGrpd (forgetGrpd intGrpd) where
  map := cycleWind
  map_id _ := rfl
  map_inv a := by cases a <;> rfl
  map_pmul {x y z a b c} h := by
    cases a <;> cases b <;> simp [cycleLocGrpd, CycleHom.pmul] at h <;> injection h with h <;> subst h <;> rfl

private def cycleLoop : (monodromyGrpd cycleLocGerm.loc).Hom 0 0 :=
  Quot.mk (@MonRel (Fin 3) cycleLocGrpd 0 0)
    (LocPath.cons CycleHom.step01
      (LocPath.cons CycleHom.step12
        (LocPath.cons CycleHom.step20 (LocPath.nil 0))))

private theorem cycleLoop_ne_id :
    cycleLoop ≠ (monodromyGrpd cycleLocGerm.loc).id 0 := by
  intro h
  have hw := congrArg (monAdjFrom cycleLocGrpd intGrpd cycleWindLocHom).map h
  change (1 : Int) + (1 + (1 + 0)) = 0 at hw
  omega

private theorem cycleLoop_hol_eq_id :
    (monToHol cycleLocGerm).map cycleLoop =
      (monToHol cycleLocGerm).map ((monodromyGrpd cycleLocGerm.loc).id 0) := by
  apply Subtype.ext
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_342924.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    refine ⟨monodromyGrpd, @monodromyMap X, @monAdjTo X, @monAdjFrom X,
      fun _ _ _ => rfl, @monAdj_left_inv X, @monAdj_right_inv X, @monAdj_natural X⟩
  · intro X
    refine ⟨holonomyGrpd, @holonomyMap X, @locGermComp X, @holAdjTo X, @holAdjFrom X,
      fun _ _ _ => rfl, @holAdj_left_inv X, @holAdj_right_inv X, @holAdj_natural X, ?_⟩
    intro L
    refine ⟨monodromyGrpd L.loc, monToHol L, monAdjFrom L.loc (isoGrpd L.stalk) L.rep,
      fun _ _ => rfl, @monToHol_surj X L, @monToHol_kernel X L, ?_⟩
    intro hfaith x y m₁ m₂ hq
    exact hfaith m₁ m₂ ((monToHol_kernel L m₁ m₂).mp hq)
  · exact ⟨monodromyGrpd cycleLocGerm.loc, holonomyGrpd cycleLocGerm,
      monToHol cycleLocGerm, cycleLoop,
      fun _ _ => rfl, fun _ _ => rfl, cycleLoop_ne_id, cycleLoop_hol_eq_id⟩

