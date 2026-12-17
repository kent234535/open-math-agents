import OMAStatements.S_mo_247609

open OMA.S_mo_247609

private theorem functor_ext {C D : SmallCat} {F G : Functor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk fo fm _ _ =>
  cases G with | mk go gm _ _ =>
  simp only at hobj hmap
  subst hobj
  have hmeq : @fm = @gm := by
    funext X Y f
    exact eq_of_heq (hmap f)
  subst hmeq
  rfl

private theorem relFunctor_ext {A B : RelCat} {F G : RelFunctor A B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  simp only at h
  subst h
  rfl

private def relFunctor_id (A : RelCat) : RelFunctor A A where
  toFunctor := Functor.id A.cat
  map_W hf := hf

private theorem isIso_inv_unique {C : SmallCat} {X Y : C.Obj} {f : C.Hom X Y}
    {g₁ g₂ : C.Hom Y X}
    (h₁ : C.comp f g₁ = C.id X ∧ C.comp g₁ f = C.id Y)
    (h₂ : C.comp f g₂ = C.id X ∧ C.comp g₂ f = C.id Y) : g₁ = g₂ := by
  calc
    g₁ = C.comp g₁ (C.id X) := (C.comp_id g₁).symm
    _ = C.comp g₁ (C.comp f g₂) := by rw [h₂.1]
    _ = C.comp (C.comp g₁ f) g₂ := (C.comp_assoc g₁ f g₂).symm
    _ = C.comp (C.id Y) g₂ := by rw [h₁.2]
    _ = g₂ := C.id_comp g₂

private theorem functor_map_isIso {C D : SmallCat} (F : Functor C D)
    {X Y : C.Obj} {f : C.Hom X Y} (hf : IsIso f) : IsIso (F.map f) := by
  rcases hf with ⟨g, h1, h2⟩
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, h1, F.map_id]
  · rw [← F.map_comp, h2, F.map_id]

private def natIso_refl {C D : SmallCat} (F : Functor C D) : NatIso F F where
  hom X := D.id (F.obj X)
  inv X := D.id (F.obj X)
  hom_inv_id X := D.id_comp _
  inv_hom_id X := D.id_comp _
  naturality f := by rw [D.comp_id, D.id_comp]

private def natIso_trans {C D : SmallCat} {F G H : Functor C D}
    (α : NatIso F G) (β : NatIso G H) : NatIso F H where
  hom X := D.comp (α.hom X) (β.hom X)
  inv X := D.comp (β.inv X) (α.inv X)
  hom_inv_id X := by
    rw [D.comp_assoc, ← D.comp_assoc (β.hom X), β.hom_inv_id, D.id_comp, α.hom_inv_id]
  inv_hom_id X := by
    rw [D.comp_assoc, ← D.comp_assoc (α.inv X), α.inv_hom_id, D.id_comp, β.inv_hom_id]
  naturality f := by
    rw [← D.comp_assoc, α.naturality, D.comp_assoc, β.naturality, ← D.comp_assoc]

private def natIso_whiskerLeft {C D E : SmallCat} (F : Functor C D)
    {G H : Functor D E} (α : NatIso G H) :
    NatIso (Functor.comp F G) (Functor.comp F H) where
  hom X := α.hom (F.obj X)
  inv X := α.inv (F.obj X)
  hom_inv_id X := α.hom_inv_id (F.obj X)
  inv_hom_id X := α.inv_hom_id (F.obj X)
  naturality f := α.naturality (F.map f)

private def natIso_whiskerRight {C D E : SmallCat} {F G : Functor C D}
    (α : NatIso F G) (H : Functor D E) :
    NatIso (Functor.comp F H) (Functor.comp G H) where
  hom X := H.map (α.hom X)
  inv X := H.map (α.inv X)
  hom_inv_id X :=
    (H.map_comp (α.hom X) (α.inv X)).symm.trans ((congrArg H.map (α.hom_inv_id X)).trans (H.map_id _))
  inv_hom_id X :=
    (H.map_comp (α.inv X) (α.hom X)).symm.trans ((congrArg H.map (α.inv_hom_id X)).trans (H.map_id _))
  naturality f :=
    (H.map_comp (F.map f) (α.hom _)).symm.trans
      ((congrArg H.map (α.naturality f)).trans (H.map_comp (α.hom _) (G.map f)))

private theorem functor_comp_assoc {C D E F : SmallCat}
    (f : Functor C D) (g : Functor D E) (h : Functor E F) :
    Functor.comp (Functor.comp f g) h = Functor.comp f (Functor.comp g h) := by
  apply functor_ext rfl
  intro X Y m
  exact HEq.rfl

private theorem functor_comp_id {C D : SmallCat} (F : Functor C D) :
    Functor.comp F (Functor.id D) = F := by
  apply functor_ext rfl
  intro X Y m
  exact HEq.rfl

private theorem functor_id_comp {C D : SmallCat} (F : Functor C D) :
    Functor.comp (Functor.id C) F = F := by
  apply functor_ext rfl
  intro X Y m
  exact HEq.rfl

private theorem isEquiv_id (C : SmallCat) : IsEquiv (Functor.id C) :=
  ⟨Functor.id C, ⟨natIso_refl (Functor.id C)⟩, ⟨natIso_refl (Functor.id C)⟩⟩

private theorem isEquiv_of_iso {C D : SmallCat} (F : Functor C D) (G : Functor D C)
    (hFG : Functor.comp F G = Functor.id C) (hGF : Functor.comp G F = Functor.id D) :
    IsEquiv F := by
  refine ⟨G, ⟨?_⟩, ⟨?_⟩⟩
  · rw [hFG]
    exact natIso_refl (Functor.id C)
  · rw [hGF]
    exact natIso_refl (Functor.id D)

private theorem isEquiv_comp {C D E : SmallCat} {F : Functor C D} {G : Functor D E}
    (hF : IsEquiv F) (hG : IsEquiv G) : IsEquiv (Functor.comp F G) := by
  rcases hF with ⟨F', ⟨ηF⟩, ⟨εF⟩⟩
  rcases hG with ⟨G', ⟨ηG⟩, ⟨εG⟩⟩
  refine ⟨Functor.comp G' F', ⟨?_⟩, ⟨?_⟩⟩
  · have h1 : NatIso (Functor.comp F F') (Functor.comp (Functor.comp F G) (Functor.comp G' F')) := by
      have h2 := natIso_whiskerLeft F (natIso_whiskerRight ηG F')
      simpa only [functor_id_comp, functor_comp_assoc] using h2
    exact natIso_trans ηF h1
  · have h1 : NatIso (Functor.comp (Functor.comp G' F') (Functor.comp F G)) (Functor.comp G' G) := by
      have h2 := natIso_whiskerLeft G' (natIso_whiskerRight εF G)
      simpa only [functor_id_comp, functor_comp_assoc] using h2
    exact natIso_trans h1 εG

private theorem isEquiv_iff_of_comp_iso {C D E : SmallCat}
    (F : Functor C D) (G : Functor D E) (H : Functor E D)
    (hGH : Functor.comp G H = Functor.id D) (hHG : Functor.comp H G = Functor.id E) :
    IsEquiv (Functor.comp F G) ↔ IsEquiv F := by
  constructor
  · intro hFG
    have hH : IsEquiv H := isEquiv_of_iso H G hHG hGH
    have hcomp := isEquiv_comp hFG hH
    rw [functor_comp_assoc, hGH, functor_comp_id] at hcomp
    exact hcomp
  · intro hF
    exact isEquiv_comp hF (isEquiv_of_iso G H hGH hHG)

private noncomputable def evalZigZag {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) {X Y : R.cat.Obj} :
    ZigZag R X Y → C.Hom (f.toFunctor.obj X) (f.toFunctor.obj Y)
  | .nil X => C.id (f.toFunctor.obj X)
  | .fwd m p => C.comp (f.toFunctor.map m) (evalZigZag f p)
  | .bwd _ hw p => C.comp (Classical.choose (f.map_W hw)) (evalZigZag f p)

private theorem evalZigZag_append {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) {X Y Z : R.cat.Obj}
    (p : ZigZag R X Y) (q : ZigZag R Y Z) :
    evalZigZag f (p.append q) = C.comp (evalZigZag f p) (evalZigZag f q) := by
  induction p with
  | nil _ => exact (C.id_comp _).symm
  | fwd m p ih =>
    exact (congrArg (C.comp (f.toFunctor.map m)) (ih q)).trans (C.comp_assoc _ _ _).symm
  | bwd _ hw p ih =>
    exact (congrArg (C.comp (Classical.choose (f.map_W hw))) (ih q)).trans (C.comp_assoc _ _ _).symm

private theorem evalZigZag_locStep {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) {X Y : R.cat.Obj}
    {p q : ZigZag R X Y} (h : LocStep R p q) :
    evalZigZag f p = evalZigZag f q := by
  induction h with
  | id_fwd p =>
    exact (congrArg (fun k => C.comp k (evalZigZag f p)) (f.toFunctor.map_id _)).trans
      (C.id_comp _)
  | comp_fwd m n p =>
    exact (congrArg (fun k => C.comp k (evalZigZag f p)) (f.toFunctor.map_comp m n)).trans
      (C.comp_assoc _ _ _)
  | fwd_bwd w hw p =>
    exact (C.comp_assoc _ _ _).symm.trans
      ((congrArg (fun k => C.comp k (evalZigZag f p)) (Classical.choose_spec (f.map_W hw)).1).trans
        (C.id_comp _))
  | bwd_fwd w hw p =>
    exact (C.comp_assoc _ _ _).symm.trans
      ((congrArg (fun k => C.comp k (evalZigZag f p)) (Classical.choose_spec (f.map_W hw)).2).trans
        (C.id_comp _))
  | fwd_congr m _ ih =>
    exact congrArg (C.comp (f.toFunctor.map m)) ih
  | bwd_congr w hw _ ih =>
    exact congrArg (C.comp (Classical.choose (f.map_W hw))) ih

private noncomputable def hoLift {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) : Functor (hoCat R) C where
  obj := f.toFunctor.obj
  map {X Y} := Quot.lift (evalZigZag f) (fun _ _ h => evalZigZag_locStep f h)
  map_id _ := rfl
  map_comp {X Y Z} m n := by
    induction m using Quot.ind with
    | _ p =>
      induction n using Quot.ind with
      | _ q =>
        exact evalZigZag_append f p q

private theorem functor_map_heq_of_eq {C D : SmallCat} {F G : Functor C D}
    (h : F = G) {X Y : C.Obj} (m : C.Hom X Y) : HEq (F.map m) (G.map m) := by
  cases h
  exact HEq.rfl

private theorem hoLift_spec {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    RelFunctor.comp (unitRel R) (isoRelMap (hoLift f)) = f := by
  apply relFunctor_ext
  refine functor_ext rfl ?_
  intro X Y m
  exact heq_of_eq (C.comp_id (f.toFunctor.map m))

private theorem hoLift_unique {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) (g : Functor (hoCat R) C)
    (hg : RelFunctor.comp (unitRel R) (isoRelMap g) = f) :
    g = hoLift f := by
  have hto : Functor.comp (locFunctor R) g = f.toFunctor :=
    congrArg RelFunctor.toFunctor hg
  have hobj : g.obj = f.toFunctor.obj := by
    funext X
    exact congrArg (fun K => K.obj X) hto
  apply functor_ext hobj
  cases g with | mk go gm gmid gmcomp =>
  simp only at hobj hto
  subst hobj
  have hloc : ∀ {X Y : R.cat.Obj} (m : R.cat.Hom X Y),
      gm (Quot.mk _ (.fwd m (.nil Y))) = f.toFunctor.map m :=
    fun m => eq_of_heq (functor_map_heq_of_eq hto m)
  intro X Y q
  apply heq_of_eq
  induction q using Quot.ind with
  | _ p =>
    change gm (Quot.mk (LocStep R) p) = evalZigZag f p
    induction p with
    | nil Z => exact gmid Z
    | fwd m p ih =>
      have h1 : gm ((hoCat R).comp (Quot.mk _ (.fwd m (.nil _))) (Quot.mk _ p)) =
          C.comp (gm (Quot.mk _ (.fwd m (.nil _)))) (gm (Quot.mk _ p)) := gmcomp _ _
      exact h1.trans (by rw [hloc m, ih]; rfl)
    | bwd w hw p ih =>
      have h1 : gm ((hoCat R).comp (Quot.mk _ (.bwd w hw (.nil _))) (Quot.mk _ p)) =
          C.comp (gm (Quot.mk _ (.bwd w hw (.nil _)))) (gm (Quot.mk _ p)) := gmcomp _ _
      have hinv1 : C.comp (f.toFunctor.map w) (gm (Quot.mk _ (.bwd w hw (.nil _)))) = C.id _ := by
        have hq : (hoCat R).comp (Quot.mk _ (.fwd w (.nil _))) (Quot.mk _ (.bwd w hw (.nil _))) =
            (hoCat R).id _ := Quot.sound (LocStep.fwd_bwd w hw (.nil _))
        have hc := gmcomp (Quot.mk (LocStep R) (.fwd w (.nil _))) (Quot.mk _ (.bwd w hw (.nil _)))
        exact (congrArg (fun k => C.comp k _) (hloc w).symm).trans
          (hc.symm.trans ((congrArg gm hq).trans (gmid _)))
      have hinv2 : C.comp (gm (Quot.mk _ (.bwd w hw (.nil _)))) (f.toFunctor.map w) = C.id _ := by
        have hq : (hoCat R).comp (Quot.mk _ (.bwd w hw (.nil _))) (Quot.mk _ (.fwd w (.nil _))) =
            (hoCat R).id _ := Quot.sound (LocStep.bwd_fwd w hw (.nil _))
        have hc := gmcomp (Quot.mk (LocStep R) (.bwd w hw (.nil _))) (Quot.mk _ (.fwd w (.nil _)))
        exact (congrArg (C.comp _) (hloc w).symm).trans
          (hc.symm.trans ((congrArg gm hq).trans (gmid _)))
      have heq := isIso_inv_unique ⟨hinv1, hinv2⟩ (Classical.choose_spec (f.map_W hw))
      exact h1.trans ((congrArg (fun k => C.comp k _) heq).trans (congrArg (C.comp _) ih))

private noncomputable def counit (C : SmallCat) : Functor (hoCat (isoRel C)) C :=
  hoLift (relFunctor_id (isoRel C))

private theorem loc_comp_counit (C : SmallCat) :
    Functor.comp (locFunctor (isoRel C)) (counit C) = Functor.id C :=
  congrArg RelFunctor.toFunctor (hoLift_spec (relFunctor_id (isoRel C)))

private theorem counit_comp_loc (C : SmallCat) :
    Functor.comp (counit C) (locFunctor (isoRel C)) = Functor.id (hoCat (isoRel C)) := by
  have h1 : RelFunctor.comp (unitRel (isoRel C))
      (isoRelMap (Functor.comp (counit C) (locFunctor (isoRel C)))) = unitRel (isoRel C) := by
    apply relFunctor_ext
    exact (functor_comp_assoc (locFunctor (isoRel C)) (counit C) (locFunctor (isoRel C))).symm.trans
      ((congrArg (fun K => Functor.comp K (locFunctor (isoRel C))) (loc_comp_counit C)).trans
        (functor_id_comp (locFunctor (isoRel C))))
  have h2 : RelFunctor.comp (unitRel (isoRel C))
      (isoRelMap (Functor.id (hoCat (isoRel C)))) = unitRel (isoRel C) := by
    apply relFunctor_ext
    exact functor_comp_id (locFunctor (isoRel C))
  exact (hoLift_unique (unitRel (isoRel C)) _ h1).trans
    (hoLift_unique (unitRel (isoRel C)) _ h2).symm

private theorem hoMap_comp_loc {A B : RelCat} (F : RelFunctor A B) :
    Functor.comp (locFunctor A) (hoMap F) = Functor.comp F.toFunctor (locFunctor B) := by
  apply functor_ext rfl
  intro X Y m
  exact HEq.rfl

private theorem hoMap_comp_counit {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    Functor.comp (hoMap f) (counit C) = hoLift f := by
  apply hoLift_unique f
  apply relFunctor_ext
  change Functor.comp (locFunctor R) (Functor.comp (hoMap f) (counit C)) = f.toFunctor
  rw [← functor_comp_assoc, hoMap_comp_loc, functor_comp_assoc, loc_comp_counit]
  exact functor_comp_id f.toFunctor

private theorem part1 (R : RelCat) (C : SmallCat) (f : RelFunctor R (isoRel C)) :
    ∃ (g : Functor (hoCat R) C),
      RelFunctor.comp (unitRel R) (isoRelMap g) = f ∧
      (∀ (g' : Functor (hoCat R) C),
        RelFunctor.comp (unitRel R) (isoRelMap g') = f → g' = g) ∧
      (IsWeakEquiv f ↔ IsEquiv g) := by
  refine ⟨hoLift f, hoLift_spec f, fun g' hg' => hoLift_unique f g' hg', ?_⟩
  unfold IsWeakEquiv
  rw [← hoMap_comp_counit f]
  exact (isEquiv_iff_of_comp_iso (hoMap f) (counit C) (locFunctor (isoRel C))
    (counit_comp_loc C) (loc_comp_counit C)).symm

private theorem part2 (R : RelCat) : IsWeakEquiv (unitRel R) := by
  rcases part1 R (hoCat R) (unitRel R) with ⟨g, _, huniq, hiff⟩
  have hgid : Functor.id (hoCat R) = g := by
    apply huniq
    apply relFunctor_ext
    exact functor_comp_id (locFunctor R)
  rw [hiff, ← hgid]
  exact isEquiv_id (hoCat R)

private theorem isEquiv_faithful {C D : SmallCat} {F : Functor C D} (hF : IsEquiv F)
    {X Y : C.Obj} {u v : C.Hom X Y} (huv : F.map u = F.map v) : u = v := by
  rcases hF with ⟨G, ⟨η⟩, _⟩
  let ηX : C.Hom X (G.obj (F.obj X)) := η.hom X
  let ηY : C.Hom Y (G.obj (F.obj Y)) := η.hom Y
  let ηYi : C.Hom (G.obj (F.obj Y)) Y := η.inv Y
  have hYi : C.comp ηY ηYi = C.id Y := η.hom_inv_id Y
  have h1 : C.comp u ηY = C.comp v ηY := by
    have hu : C.comp u ηY = C.comp ηX (G.map (F.map u)) := η.naturality u
    have hv : C.comp v ηY = C.comp ηX (G.map (F.map v)) := η.naturality v
    rw [hu, hv, huv]
  calc
    u = C.comp u (C.id Y) := (C.comp_id u).symm
    _ = C.comp u (C.comp ηY ηYi) := by rw [hYi]
    _ = C.comp (C.comp u ηY) ηYi := (C.comp_assoc u ηY ηYi).symm
    _ = C.comp (C.comp v ηY) ηYi := by rw [h1]
    _ = C.comp v (C.comp ηY ηYi) := C.comp_assoc v ηY ηYi
    _ = C.comp v (C.id Y) := by rw [hYi]
    _ = v := C.comp_id v

private theorem isEquiv_full {C D : SmallCat} {F : Functor C D} (hF : IsEquiv F)
    {X Y : C.Obj} (h : D.Hom (F.obj X) (F.obj Y)) :
    ∃ u : C.Hom X Y, F.map u = h := by
  rcases hF with ⟨G, ⟨η⟩, ⟨ε⟩⟩
  have hGfaithful : ∀ {A B : D.Obj} {p q : D.Hom A B}, G.map p = G.map q → p = q := by
    intro A B p q hpq
    let εA : D.Hom (F.obj (G.obj A)) A := ε.hom A
    let εAi : D.Hom A (F.obj (G.obj A)) := ε.inv A
    let εB : D.Hom (F.obj (G.obj B)) B := ε.hom B
    have hAi : D.comp εAi εA = D.id A := ε.inv_hom_id A
    have h1 : D.comp εA p = D.comp εA q := by
      have hp : D.comp (F.map (G.map p)) εB = D.comp εA p := ε.naturality p
      have hq : D.comp (F.map (G.map q)) εB = D.comp εA q := ε.naturality q
      rw [← hp, ← hq, hpq]
    calc
      p = D.comp (D.id A) p := (D.id_comp p).symm
      _ = D.comp (D.comp εAi εA) p := by rw [hAi]
      _ = D.comp εAi (D.comp εA p) := D.comp_assoc εAi εA p
      _ = D.comp εAi (D.comp εA q) := by rw [h1]
      _ = D.comp (D.comp εAi εA) q := (D.comp_assoc εAi εA q).symm
      _ = D.comp (D.id A) q := by rw [hAi]
      _ = q := D.id_comp q
  let ηX : C.Hom X (G.obj (F.obj X)) := η.hom X
  let ηXi : C.Hom (G.obj (F.obj X)) X := η.inv X
  let ηY : C.Hom Y (G.obj (F.obj Y)) := η.hom Y
  let ηYi : C.Hom (G.obj (F.obj Y)) Y := η.inv Y
  let u : C.Hom X Y := C.comp ηX (C.comp (G.map h) ηYi)
  refine ⟨u, hGfaithful ?_⟩
  have hnat : C.comp u ηY = C.comp ηX (G.map (F.map u)) := η.naturality u
  have hinvY : C.comp ηYi ηY = C.id (G.obj (F.obj Y)) := η.inv_hom_id Y
  have hinvX : C.comp ηXi ηX = C.id (G.obj (F.obj X)) := η.inv_hom_id X
  have hlhs : C.comp u ηY = C.comp ηX (G.map h) := by
    dsimp only [u]
    rw [C.comp_assoc, C.comp_assoc, hinvY, C.comp_id]
  have heq : C.comp ηX (G.map (F.map u)) = C.comp ηX (G.map h) :=
    hnat.symm.trans hlhs
  calc
    G.map (F.map u) = C.comp (C.id (G.obj (F.obj X))) (G.map (F.map u)) := (C.id_comp _).symm
    _ = C.comp (C.comp ηXi ηX) (G.map (F.map u)) := by rw [hinvX]
    _ = C.comp ηXi (C.comp ηX (G.map (F.map u))) := C.comp_assoc ηXi ηX (G.map (F.map u))
    _ = C.comp ηXi (C.comp ηX (G.map h)) := by rw [heq]
    _ = C.comp (C.comp ηXi ηX) (G.map h) := (C.comp_assoc ηXi ηX (G.map h)).symm
    _ = C.comp (C.id (G.obj (F.obj X))) (G.map h) := by rw [hinvX]
    _ = G.map h := C.id_comp _

private structure RetractObj {C D : SmallCat} (H : Functor C D) (d : D.Obj) where
  obj : C.Obj
  hom : D.Hom (H.obj obj) d
  inv : D.Hom d (H.obj obj)
  hom_inv : D.comp hom inv = D.id (H.obj obj)
  inv_hom : D.comp inv hom = D.id d

private def retractObj_of_eq {C D : SmallCat} {H : Functor C D} {c : C.Obj} {d : D.Obj}
    (hc : H.obj c = d) : RetractObj H d := by
  cases hc
  exact ⟨c, D.id (H.obj c), D.id (H.obj c), D.id_comp _, D.id_comp _⟩

private theorem retractObj_of_eq_obj {C D : SmallCat} {H : Functor C D} {c : C.Obj} {d : D.Obj}
    (hc : H.obj c = d) : (retractObj_of_eq (H := H) hc).obj = c := by
  cases hc
  rfl

private theorem retractObj_of_eq_heq {C D : SmallCat} {H : Functor C D} {c₁ c₂ : C.Obj}
    (heq : c₁ = c₂) (hc : H.obj c₁ = H.obj c₂) :
    HEq (retractObj_of_eq (H := H) hc).hom (D.id (H.obj c₂)) ∧
    HEq (retractObj_of_eq (H := H) hc).inv (D.id (H.obj c₂)) := by
  cases heq
  exact ⟨HEq.rfl, HEq.rfl⟩

private def homCast {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (m : C.Hom a₂ b₂) : C.Hom a₁ b₁ := by
  cases ha
  cases hb
  exact m

private theorem eq_rec_hom_map {C D : SmallCat} (H : Functor C D)
    {x₁ c₁ x₂ c₂ : C.Obj} (he1 : x₁ = c₁) (he2 : x₂ = c₂)
    (h1 : D.Hom (H.obj x₁) (H.obj c₁)) (h2 : D.Hom (H.obj c₂) (H.obj x₂))
    (hh1 : HEq h1 (D.id (H.obj c₁))) (hh2 : HEq h2 (D.id (H.obj c₂)))
    (m : C.Hom c₁ c₂) :
    D.comp h1 (D.comp (H.map m) h2) = H.map (homCast he1 he2 m) := by
  cases he1
  cases he2
  rw [eq_of_heq hh1, eq_of_heq hh2, D.id_comp, D.comp_id]
  rfl

private theorem eq_rec_hom_heq {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (m : C.Hom a₂ b₂) (u : C.Hom a₁ b₁)
    (hu : u = homCast ha hb m) : HEq u m := by
  cases ha
  cases hb
  rw [hu]
  exact HEq.rfl

private theorem injective_equiv_has_retraction {C D : SmallCat} (H : Functor C D)
    (hinj : Function.Injective H.obj) (heq : IsEquiv H) :
    ∃ R : Functor D C, Functor.comp H R = Functor.id C := by
  have hfaith := fun {X Y} {u v} => isEquiv_faithful heq (X := X) (Y := Y) (u := u) (v := v)
  have hfull := fun {X Y} h => isEquiv_full heq (X := X) (Y := Y) h
  rcases heq with ⟨K, _, ⟨ε⟩⟩
  classical
  let data : (d : D.Obj) → RetractObj H d := fun d =>
    if h : ∃ c : C.Obj, H.obj c = d then
      retractObj_of_eq (H := H) (Classical.choose_spec h)
    else
      { obj := K.obj d
        hom := ε.hom d
        inv := ε.inv d
        hom_inv := ε.hom_inv_id d
        inv_hom := ε.inv_hom_id d }
  have hdata_obj : ∀ c : C.Obj, (data (H.obj c)).obj = c := by
    intro c
    have hex : ∃ c' : C.Obj, H.obj c' = H.obj c := ⟨c, rfl⟩
    dsimp only [data]
    rw [dif_pos hex, retractObj_of_eq_obj]
    exact hinj (Classical.choose_spec hex)
  have hdata_hom_inv : ∀ c : C.Obj,
      ∃ (he : (data (H.obj c)).obj = c),
        HEq (data (H.obj c)).hom (D.id (H.obj c)) ∧
        HEq (data (H.obj c)).inv (D.id (H.obj c)) := by
    intro c
    have hex : ∃ c' : C.Obj, H.obj c' = H.obj c := ⟨c, rfl⟩
    have hc : Classical.choose hex = c := hinj (Classical.choose_spec hex)
    have hhi := retractObj_of_eq_heq (H := H) hc (Classical.choose_spec hex)
    refine ⟨hdata_obj c, ?_, ?_⟩
    · dsimp only [data]
      rw [dif_pos hex]
      exact hhi.1
    · dsimp only [data]
      rw [dif_pos hex]
      exact hhi.2
  let Rmap : {d₁ d₂ : D.Obj} → D.Hom d₁ d₂ → C.Hom (data d₁).obj (data d₂).obj :=
    fun {d₁ d₂} u =>
      Classical.choose (hfull (D.comp (data d₁).hom (D.comp u (data d₂).inv)))
  have hRmap : ∀ {d₁ d₂ : D.Obj} (u : D.Hom d₁ d₂),
      H.map (Rmap u) = D.comp (data d₁).hom (D.comp u (data d₂).inv) :=
    fun u => Classical.choose_spec (hfull (D.comp (data _).hom (D.comp u (data _).inv)))
  let R : Functor D C :=
    { obj := fun d => (data d).obj
      map := fun u => Rmap u
      map_id := fun d => by
        apply hfaith
        rw [hRmap, H.map_id, D.id_comp, (data d).hom_inv]
      map_comp := fun {d₁ d₂ d₃} u v => by
        apply hfaith
        rw [H.map_comp, hRmap, hRmap, hRmap]
        calc
          D.comp (data d₁).hom (D.comp (D.comp u v) (data d₃).inv)
              = D.comp (data d₁).hom (D.comp u (D.comp (D.id d₂) (D.comp v (data d₃).inv))) := by
                rw [D.id_comp, D.comp_assoc]
          _ = D.comp (data d₁).hom
                (D.comp u (D.comp (D.comp (data d₂).inv (data d₂).hom) (D.comp v (data d₃).inv))) := by
                rw [(data d₂).inv_hom]
          _ = D.comp (D.comp (data d₁).hom (D.comp u (data d₂).inv))
                (D.comp (data d₂).hom (D.comp v (data d₃).inv)) := by
                simp only [D.comp_assoc] }
  refine ⟨R, ?_⟩
  apply functor_ext (funext hdata_obj)
  intro c₁ c₂ m
  rcases hdata_hom_inv c₁ with ⟨he1, hhom1, _⟩
  rcases hdata_hom_inv c₂ with ⟨he2, _, hinv2⟩
  have hconj : D.comp (data (H.obj c₁)).hom (D.comp (H.map m) (data (H.obj c₂)).inv) =
      H.map (homCast he1 he2 m) :=
    eq_rec_hom_map H he1 he2 (data (H.obj c₁)).hom (data (H.obj c₂)).inv hhom1 hinv2 m
  have hm : R.map (H.map m) = homCast he1 he2 m :=
    hfaith ((hRmap (H.map m)).trans hconj)
  change HEq (R.map (H.map m)) m
  exact eq_rec_hom_heq he1 he2 m (R.map (H.map m)) hm

private theorem fibrant_of_W_iff_isIso (X : RelCat)
    (hW : ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f) :
    IsFibrant X := by
  intro A B j ⟨hcof, hweq⟩ f
  let f' : RelFunctor A (isoRel X.cat) :=
    { toFunctor := f.toFunctor
      map_W := fun hw => (hW _).mp (f.map_W hw) }
  rcases injective_equiv_has_retraction (hoMap j) hcof hweq with ⟨R, hR⟩
  let lFun : Functor B.cat X.cat :=
    Functor.comp (locFunctor B) (Functor.comp R (hoLift f'))
  refine ⟨⟨lFun, fun hw => (hW _).mpr ?_⟩, ?_⟩
  · exact functor_map_isIso (Functor.comp R (hoLift f')) ((unitRel B).map_W hw)
  · apply relFunctor_ext
    change Functor.comp j.toFunctor (Functor.comp (locFunctor B) (Functor.comp R (hoLift f'))) =
      f.toFunctor
    rw [← functor_comp_assoc, ← hoMap_comp_loc j, functor_comp_assoc,
      ← functor_comp_assoc (hoMap j) R (hoLift f'), hR, functor_id_comp]
    exact congrArg RelFunctor.toFunctor (hoLift_spec f')

private def walkingArrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = b ∨ (a = false ∧ b = true))
  id _ := ⟨Or.inl rfl⟩
  comp {a b c} f g := ⟨by
    rcases f.down with rfl | ⟨rfl, rfl⟩
    · exact g.down
    · rcases g.down with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def walkingIsoCat : SmallCat where
  Obj := Bool
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def walkingWE : RelCat where
  cat := walkingArrowCat
  W _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

private def walkingIsoAll : RelCat where
  cat := walkingIsoCat
  W _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

private def walkingIsoId : RelCat where
  cat := walkingIsoCat
  W {a b} _ := a = b
  id_mem _ := rfl
  comp_mem h1 h2 := h1.trans h2

private def jWEtoIso : RelFunctor walkingWE walkingIsoAll where
  toFunctor :=
    { obj := fun b => b
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W _ := trivial

private def jIsoIdToAll : RelFunctor walkingIsoId walkingIsoAll where
  toFunctor := Functor.id walkingIsoCat
  map_W _ := trivial

private theorem jWEtoIso_acyclicCofib : IsAcyclicCofib jWEtoIso := by
  refine ⟨fun _ _ h => h, ?_⟩
  let arr : walkingArrowCat.Hom false true := ⟨Or.inr ⟨rfl, rfl⟩⟩
  let G : Functor walkingIsoCat (hoCat walkingWE) :=
    { obj := fun b => b
      map := fun {a b} _ =>
        match a, b with
        | false, false => (hoCat walkingWE).id false
        | true, true => (hoCat walkingWE).id true
        | false, true => Quot.mk (LocStep walkingWE) (ZigZag.fwd arr (ZigZag.nil (R := walkingWE) true))
        | true, false => Quot.mk (LocStep walkingWE) (ZigZag.bwd arr trivial (ZigZag.nil (R := walkingWE) false))
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a b c} _ _ => by
        cases a <;> cases b <;> cases c
        · rfl
        · rfl
        · exact (Quot.sound (LocStep.fwd_bwd arr trivial (ZigZag.nil (R := walkingWE) false))).symm
        · exact ((hoCat walkingWE).comp_id _).symm
        · exact ((hoCat walkingWE).comp_id _).symm
        · exact (Quot.sound (LocStep.bwd_fwd arr trivial (ZigZag.nil (R := walkingWE) true))).symm
        · rfl
        · rfl }
  let Grel : RelFunctor walkingIsoAll (isoRel (hoCat walkingWE)) :=
    { toFunctor := G
      map_W := fun {a b} _ _ => by
        refine functor_map_isIso G (f := PUnit.unit) ⟨PUnit.unit, rfl, rfl⟩ }
  let H : Functor (hoCat walkingIsoAll) (hoCat walkingWE) := hoLift Grel
  apply isEquiv_of_iso (hoMap jWEtoIso) H
  · have h1 : RelFunctor.comp (unitRel walkingWE) (isoRelMap (Functor.comp (hoMap jWEtoIso) H)) =
        unitRel walkingWE := by
      apply relFunctor_ext
      refine functor_ext rfl ?_
      intro a b m
      apply heq_of_eq
      change (hoCat walkingWE).comp (G.map PUnit.unit) ((hoCat walkingWE).id b) =
        Quot.mk _ (.fwd m (.nil b))
      rw [(hoCat walkingWE).comp_id]
      cases a <;> cases b
      · exact (Quot.sound (LocStep.id_fwd (R := walkingWE) (ZigZag.nil false))).symm
      · rfl
      · rcases m.down with h | ⟨h, _⟩ <;> cases h
      · exact (Quot.sound (LocStep.id_fwd (R := walkingWE) (ZigZag.nil true))).symm
    have h2 : RelFunctor.comp (unitRel walkingWE) (isoRelMap (Functor.id (hoCat walkingWE))) =
        unitRel walkingWE := by
      apply relFunctor_ext
      exact functor_comp_id (locFunctor walkingWE)
    exact (hoLift_unique (unitRel walkingWE) _ h1).trans
      (hoLift_unique (unitRel walkingWE) _ h2).symm
  · have h1 : RelFunctor.comp (unitRel walkingIsoAll)
        (isoRelMap (Functor.comp H (hoMap jWEtoIso))) = unitRel walkingIsoAll := by
      apply relFunctor_ext
      refine functor_ext rfl ?_
      intro a b _
      apply heq_of_eq
      change (hoMap jWEtoIso).map ((hoCat walkingWE).comp (G.map PUnit.unit) ((hoCat walkingWE).id b)) =
        Quot.mk _ (.fwd PUnit.unit (.nil b))
      rw [(hoCat walkingWE).comp_id]
      cases a <;> cases b
      · exact (Quot.sound (LocStep.id_fwd (R := walkingIsoAll) (ZigZag.nil false))).symm
      · rfl
      · let uFT : walkingIsoAll.cat.Hom false true := PUnit.unit
        let uTF : walkingIsoAll.cat.Hom true false := PUnit.unit
        have hfwd : (hoCat walkingIsoAll).comp
            ((locFunctor walkingIsoAll).map uTF)
            ((locFunctor walkingIsoAll).map uFT) =
            (hoCat walkingIsoAll).id true :=
          ((locFunctor walkingIsoAll).map_comp uTF uFT).symm.trans
            ((locFunctor walkingIsoAll).map_id true)
        have hinv1 : (hoCat walkingIsoAll).comp
            ((locFunctor walkingIsoAll).map uFT)
            ((locFunctor walkingIsoAll).map uTF) =
            (hoCat walkingIsoAll).id false :=
          ((locFunctor walkingIsoAll).map_comp uFT uTF).symm.trans
            ((locFunctor walkingIsoAll).map_id false)
        have hbwd : (hoCat walkingIsoAll).comp
            ((locFunctor walkingIsoAll).map uFT)
            (Quot.mk (LocStep walkingIsoAll)
              (ZigZag.bwd uFT trivial (ZigZag.nil (R := walkingIsoAll) (false : walkingIsoAll.cat.Obj)))) =
            (hoCat walkingIsoAll).id false :=
          Quot.sound (LocStep.fwd_bwd (R := walkingIsoAll) uFT trivial
            (ZigZag.nil (R := walkingIsoAll) (false : walkingIsoAll.cat.Obj)))
        have hinv2 : (hoCat walkingIsoAll).comp
            (Quot.mk (LocStep walkingIsoAll)
              (ZigZag.bwd uFT trivial (ZigZag.nil (R := walkingIsoAll) (false : walkingIsoAll.cat.Obj))))
            ((locFunctor walkingIsoAll).map uFT) =
            (hoCat walkingIsoAll).id true :=
          Quot.sound (LocStep.bwd_fwd (R := walkingIsoAll) uFT trivial
            (ZigZag.nil (R := walkingIsoAll) (true : walkingIsoAll.cat.Obj)))
        exact isIso_inv_unique (C := hoCat walkingIsoAll) ⟨hbwd, hinv2⟩ ⟨hinv1, hfwd⟩
      · exact (Quot.sound (LocStep.id_fwd (R := walkingIsoAll) (ZigZag.nil true))).symm
    have h2 : RelFunctor.comp (unitRel walkingIsoAll)
        (isoRelMap (Functor.id (hoCat walkingIsoAll))) = unitRel walkingIsoAll := by
      apply relFunctor_ext
      exact functor_comp_id (locFunctor walkingIsoAll)
    exact (hoLift_unique (unitRel walkingIsoAll) _ h1).trans
      (hoLift_unique (unitRel walkingIsoAll) _ h2).symm

private theorem jIsoIdToAll_acyclicCofib : IsAcyclicCofib jIsoIdToAll := by
  refine ⟨fun _ _ h => h, ?_⟩
  let F1 : RelFunctor walkingIsoId (isoRel walkingIsoCat) :=
    { toFunctor := Functor.id walkingIsoCat
      map_W := fun _ => ⟨PUnit.unit, rfl, rfl⟩ }
  let L1 : Functor (hoCat walkingIsoId) walkingIsoCat := hoLift F1
  have h1 : Functor.comp (locFunctor walkingIsoId) L1 = Functor.id walkingIsoCat :=
    congrArg RelFunctor.toFunctor (hoLift_spec F1)
  have h2 : Functor.comp L1 (locFunctor walkingIsoId) = Functor.id (hoCat walkingIsoId) := by
    have ha : RelFunctor.comp (unitRel walkingIsoId)
        (isoRelMap (Functor.comp L1 (locFunctor walkingIsoId))) = unitRel walkingIsoId := by
      apply relFunctor_ext
      exact (functor_comp_assoc (locFunctor walkingIsoId) L1 (locFunctor walkingIsoId)).symm.trans
        ((congrArg (fun K => Functor.comp K (locFunctor walkingIsoId)) h1).trans
          (functor_id_comp (locFunctor walkingIsoId)))
    have hb : RelFunctor.comp (unitRel walkingIsoId)
        (isoRelMap (Functor.id (hoCat walkingIsoId))) = unitRel walkingIsoId := by
      apply relFunctor_ext
      exact functor_comp_id (locFunctor walkingIsoId)
    exact (hoLift_unique (unitRel walkingIsoId) _ ha).trans
      (hoLift_unique (unitRel walkingIsoId) _ hb).symm
  let F2 : RelFunctor walkingIsoAll (isoRel walkingIsoCat) :=
    { toFunctor := Functor.id walkingIsoCat
      map_W := fun _ => ⟨PUnit.unit, rfl, rfl⟩ }
  let L2 : Functor (hoCat walkingIsoAll) walkingIsoCat := hoLift F2
  have h3 : Functor.comp (locFunctor walkingIsoAll) L2 = Functor.id walkingIsoCat :=
    congrArg RelFunctor.toFunctor (hoLift_spec F2)
  have h4 : Functor.comp L2 (locFunctor walkingIsoAll) = Functor.id (hoCat walkingIsoAll) := by
    have ha : RelFunctor.comp (unitRel walkingIsoAll)
        (isoRelMap (Functor.comp L2 (locFunctor walkingIsoAll))) = unitRel walkingIsoAll := by
      apply relFunctor_ext
      exact (functor_comp_assoc (locFunctor walkingIsoAll) L2 (locFunctor walkingIsoAll)).symm.trans
        ((congrArg (fun K => Functor.comp K (locFunctor walkingIsoAll)) h3).trans
          (functor_id_comp (locFunctor walkingIsoAll)))
    have hb : RelFunctor.comp (unitRel walkingIsoAll)
        (isoRelMap (Functor.id (hoCat walkingIsoAll))) = unitRel walkingIsoAll := by
      apply relFunctor_ext
      exact functor_comp_id (locFunctor walkingIsoAll)
    exact (hoLift_unique (unitRel walkingIsoAll) _ ha).trans
      (hoLift_unique (unitRel walkingIsoAll) _ hb).symm
  have hcomp : Functor.comp (hoMap jIsoIdToAll) L2 = L1 := by
    apply hoLift_unique F1
    apply relFunctor_ext
    change Functor.comp (locFunctor walkingIsoId) (Functor.comp (hoMap jIsoIdToAll) L2) =
      Functor.id walkingIsoCat
    rw [← functor_comp_assoc, hoMap_comp_loc, functor_comp_assoc]
    exact h3
  unfold IsWeakEquiv
  rw [← isEquiv_iff_of_comp_iso (hoMap jIsoIdToAll) L2 (locFunctor walkingIsoAll) h4 h3, hcomp]
  exact isEquiv_of_iso L1 (locFunctor walkingIsoId) h2 h1

private theorem W_iff_isIso_of_fibrant (X : RelCat) (hfib : IsFibrant X) :
    ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f := by
  intro x y f
  constructor
  · intro hf
    let F : RelFunctor walkingWE X :=
      { toFunctor :=
          { obj := fun b => match b with | false => x | true => y
            map := fun {a b} m =>
              match a, b, m with
              | false, false, _ => X.cat.id x
              | true, true, _ => X.cat.id y
              | false, true, _ => f
              | true, false, m => False.elim (by rcases m.down with h | ⟨h, _⟩ <;> cases h)
            map_id := fun a => by cases a <;> rfl
            map_comp := fun {a b c} m n => by
              cases a <;> cases b <;> cases c
              · exact (X.cat.id_comp _).symm
              · exact (X.cat.id_comp _).symm
              · rcases n.down with h | ⟨h, _⟩ <;> cases h
              · exact (X.cat.comp_id _).symm
              · rcases m.down with h | ⟨h, _⟩ <;> cases h
              · rcases m.down with h | ⟨h, _⟩ <;> cases h
              · rcases n.down with h | ⟨h, _⟩ <;> cases h
              · exact (X.cat.id_comp _).symm }
        map_W := fun {a b} {m} _ => by
          cases a <;> cases b
          · exact X.id_mem x
          · exact hf
          · rcases m.down with h | ⟨h, _⟩ <;> cases h
          · exact X.id_mem y }
    rcases hfib jWEtoIso jWEtoIso_acyclicCofib F with ⟨L, hL⟩
    have hto : Functor.comp jWEtoIso.toFunctor L.toFunctor = F.toFunctor :=
      congrArg RelFunctor.toFunctor hL
    have hiso : IsIso ((Functor.comp jWEtoIso.toFunctor L.toFunctor).map
        (X := false) (Y := true) (⟨Or.inr ⟨rfl, rfl⟩⟩ : walkingArrowCat.Hom false true)) :=
      functor_map_isIso L.toFunctor (X := false) (Y := true) (f := PUnit.unit)
        ⟨PUnit.unit, rfl, rfl⟩
    rw [hto] at hiso
    exact hiso
  · rintro ⟨g, hfg, hgf⟩
    let F : RelFunctor walkingIsoId X :=
      { toFunctor :=
          { obj := fun b => match b with | false => x | true => y
            map := fun {a b} _ =>
              match a, b with
              | false, false => X.cat.id x
              | true, true => X.cat.id y
              | false, true => f
              | true, false => g
            map_id := fun a => by cases a <;> rfl
            map_comp := fun {a b c} _ _ => by
              cases a <;> cases b <;> cases c
              · exact (X.cat.id_comp _).symm
              · exact (X.cat.id_comp _).symm
              · exact hfg.symm
              · exact (X.cat.comp_id _).symm
              · exact (X.cat.comp_id _).symm
              · exact hgf.symm
              · exact (X.cat.id_comp _).symm
              · exact (X.cat.id_comp _).symm }
        map_W := fun {a b} _ hab => by
          cases a <;> cases b
          · exact X.id_mem x
          · cases hab
          · cases hab
          · exact X.id_mem y }
    rcases hfib jIsoIdToAll jIsoIdToAll_acyclicCofib F with ⟨L, hL⟩
    have hto : L.toFunctor = F.toFunctor :=
      (functor_id_comp L.toFunctor).symm.trans (congrArg RelFunctor.toFunctor hL)
    have hWft : X.W (L.toFunctor.map (X := false) (Y := true) PUnit.unit) :=
      L.map_W (X := false) (Y := true) (f := PUnit.unit) trivial
    rw [hto] at hWft
    exact hWft

private theorem part3 (X : RelCat) :
    IsFibrant X ↔ (∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f) :=
  ⟨W_iff_isIso_of_fibrant X, fibrant_of_W_iff_isIso X⟩

private theorem part4_imp (X : RelCat) (hfib : IsFibrant X) : IsSaturated X := by
  intro x y f hf
  let idRel : RelFunctor X (isoRel X.cat) :=
    { toFunctor := Functor.id X.cat
      map_W := fun {a b} {m} hw => (W_iff_isIso_of_fibrant X hfib m).mp hw }
  have hspec : Functor.comp (locFunctor X) (hoLift idRel) = Functor.id X.cat :=
    congrArg RelFunctor.toFunctor (hoLift_spec idRel)
  have hiso : IsIso ((Functor.comp (locFunctor X) (hoLift idRel)).map f) :=
    functor_map_isIso (hoLift idRel) hf
  rw [hspec] at hiso
  exact (W_iff_isIso_of_fibrant X hfib f).mpr hiso

private theorem part4_counterexample : ∃ (X : RelCat), IsSaturated X ∧ ¬ IsFibrant X := by
  refine ⟨walkingWE, fun _ _ => trivial, fun hfib => ?_⟩
  rcases (W_iff_isIso_of_fibrant walkingWE hfib
    (x := false) (y := true) ⟨Or.inr ⟨rfl, rfl⟩⟩).mp trivial with ⟨g, _, _⟩
  rcases g.down with h | ⟨h, _⟩ <;> cases h

theorem OMA.solution : type_of% @OMA.S_mo_247609.main :=
  ⟨part1, part2, part3, part4_imp, part4_counterexample⟩
