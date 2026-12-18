import OMAStatements.S_mo_459374

open OMA.S_mo_459374

/-!
# Proof of MathOverflow 459374: Choice-Free Ind-Completion and Special Adjoint Functor Theorem

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice`.
-/

namespace OMA.P_mo_459374

/-! ### Common Helper Lemmas -/

private theorem pshHom_ext {C : SmallCat} {X Y : PSh C} {α β : PShHom X Y}
    (h : ∀ (A : C.Obj) (x : X.obj A), α.app A x = β.app A x) : α = β := by
  cases α with
  | mk f hf =>
    cases β with
    | mk g hg =>
      have hfg : f = g := funext (fun A => funext (fun x => h A x))
      subst hfg
      rfl

private def yonedaElem {C : SmallCat} (X : PSh C) {c : C.Obj} (x : X.obj c) :
    PShHom (yonedaObj C c) X where
  app _ f := X.map f x
  nat g f := X.map_comp f g x

private theorem yoneda_eval_elem {C : SmallCat} (X : PSh C) {c : C.Obj} (x : X.obj c) :
    (yonedaElem X x).app c (C.id c) = x :=
  X.map_id c x

private theorem yoneda_elem_eval {C : SmallCat} {X : PSh C} {c : C.Obj}
    (α : PShHom (yonedaObj C c) X) :
    yonedaElem X (α.app c (C.id c)) = α := by
  apply pshHom_ext
  intro A f
  change X.map f (α.app c (C.id c)) = α.app A f
  rw [← α.nat f (C.id c)]
  exact congrArg (α.app A) (C.id_comp f)

private theorem pshFiltRel_refl {C I : SmallCat} (D : SmallToLargeFunctor I (PShCat C))
    (c : C.Obj) (a : Σ i : I.Obj, (D.obj i).obj c) : PShFiltRel D c a a :=
  ⟨a.1, I.id a.1, I.id a.1, rfl⟩

private theorem pshFiltRel_symm {C I : SmallCat} {D : SmallToLargeFunctor I (PShCat C)}
    {c : C.Obj} {a b : Σ i : I.Obj, (D.obj i).obj c} (h : PShFiltRel D c a b) :
    PShFiltRel D c b a :=
  let ⟨k, u, v, huv⟩ := h
  ⟨k, v, u, huv.symm⟩

private theorem pshFiltRel_trans {C I : SmallCat} (hI : IsFiltered I)
    {D : SmallToLargeFunctor I (PShCat C)} {c : C.Obj}
    {a b e : Σ i : I.Obj, (D.obj i).obj c}
    (h1 : PShFiltRel D c a b) (h2 : PShFiltRel D c b e) :
    PShFiltRel D c a e := by
  rcases h1 with ⟨k₁, u₁, v₁, huv₁⟩
  rcases h2 with ⟨k₂, u₂, v₂, huv₂⟩
  rcases hI.2.1 k₁ k₂ with ⟨k₃, p₁, p₂, _⟩
  rcases hI.2.2 (I.comp p₁ v₁) (I.comp p₂ u₂) with ⟨k₄, w, hw⟩
  refine ⟨k₄, I.comp w (I.comp p₁ u₁), I.comp w (I.comp p₂ v₂), ?_⟩
  have hL : (D.map (I.comp w (I.comp p₁ u₁))).app c a.2 =
      (D.map (I.comp w (I.comp p₁ v₁))).app c b.2 := by
    rw [D.map_comp, D.map_comp, D.map_comp, D.map_comp]
    change (D.map w).app c ((D.map p₁).app c ((D.map u₁).app c a.2)) =
      (D.map w).app c ((D.map p₁).app c ((D.map v₁).app c b.2))
    rw [huv₁]
  have hR : (D.map (I.comp w (I.comp p₂ u₂))).app c b.2 =
      (D.map (I.comp w (I.comp p₂ v₂))).app c e.2 := by
    rw [D.map_comp, D.map_comp, D.map_comp, D.map_comp]
    change (D.map w).app c ((D.map p₂).app c ((D.map u₂).app c b.2)) =
      (D.map w).app c ((D.map p₂).app c ((D.map v₂).app c e.2))
    rw [huv₂]
  rw [hL, hw, hR]

private theorem pshFiltRel_exact {C I : SmallCat} (hI : IsFiltered I)
    {D : SmallToLargeFunctor I (PShCat C)} {c : C.Obj}
    {a b : Σ i : I.Obj, (D.obj i).obj c}
    (h : Quot.mk (PShFiltRel D c) a = Quot.mk (PShFiltRel D c) b) :
    PShFiltRel D c a b := by
  let P : Quot (PShFiltRel D c) → Prop :=
    Quot.lift (fun x => PShFiltRel D c a x) (fun x y hxy =>
      propext ⟨fun hax => pshFiltRel_trans hI hax hxy,
               fun hay => pshFiltRel_trans hI hay (pshFiltRel_symm hxy)⟩)
  have ha : P (Quot.mk (PShFiltRel D c) a) := pshFiltRel_refl D c a
  rw [h] at ha
  exact ha

private theorem pshFiltColim_isColimit {C I : SmallCat}
    (D : SmallToLargeFunctor I (PShCat C)) :
    IsColimit (PShCat C) D (pshFiltColim D) (pshFiltCocone D) := by
  constructor
  · intro i j u
    apply pshHom_ext
    intro c x
    apply Quot.sound
    refine ⟨j, I.id j, u, ?_⟩
    rw [D.map_id]
    rfl
  · intro Z h hh
    let u : PShHom (pshFiltColim D) Z :=
      { app := fun c => Quot.lift (fun a => (h a.1).app c a.2) (by
          intro a b ⟨k, u₁, v₁, huv⟩
          have ha : (h a.1).app c a.2 = (h k).app c ((D.map u₁).app c a.2) := by
            rw [← hh u₁]
            rfl
          have hb : (h b.1).app c b.2 = (h k).app c ((D.map v₁).app c b.2) := by
            rw [← hh v₁]
            rfl
          rw [ha, hb, huv])
        nat := fun {A B} f q => Quot.inductionOn q (fun a => (h a.1).nat f a.2) }
    refine ⟨u, ?_, ?_⟩
    · intro i
      apply pshHom_ext
      intro c x
      rfl
    · intro u' hu'
      apply pshHom_ext
      intro c q
      refine Quot.inductionOn q (fun a => ?_)
      exact congrArg (fun α => α.app c a.2) (hu' a.1)

/-! ### Part 1: Yoneda Lemma and Finite Presentability of Representables -/

private theorem yoneda_bijective (C : SmallCat) (c : C.Obj) (X : PSh C) :
    IsBijective (fun (α : (PShCat C).Hom (yonedaObj C c) X) => α.app c (C.id c)) := by
  refine ⟨?_, ?_⟩
  · intro α β h
    exact (yoneda_elem_eval α).symm.trans ((congrArg (yonedaElem X) h).trans (yoneda_elem_eval β))
  · intro x
    exact ⟨yonedaElem X x, yoneda_eval_elem X x⟩

private theorem yoneda_finPresentable (C : SmallCat) (c : C.Obj) :
    IsFinPresentable (PShCat C) (yonedaObj C c) := by
  intro I hI D L cocone hcolim
  have hstd := pshFiltColim_isColimit D
  rcases hstd.2 L cocone hcolim.1 with ⟨toL, htoL, _⟩
  rcases hcolim.2 (pshFiltColim D) (pshFiltCocone D) hstd.1 with ⟨fromL, hfromL, _⟩
  have hcomp_L : (PShCat C).comp toL fromL = (PShCat C).id L := by
    rcases hcolim.2 L cocone hcolim.1 with ⟨_, _, h1⟩
    have hid : ∀ i : I.Obj, (PShCat C).comp ((PShCat C).id L) (cocone i) = cocone i := fun _ => rfl
    have hlf : ∀ i : I.Obj, (PShCat C).comp ((PShCat C).comp toL fromL) (cocone i) = cocone i := by
      intro i
      exact ((PShCat C).assoc toL fromL (cocone i)).trans
        ((congrArg ((PShCat C).comp toL) (hfromL i)).trans (htoL i))
    exact (h1 _ hlf).trans (h1 _ hid).symm
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quot.inductionOn q₁ (fun a => ?_) hq
    refine Quot.inductionOn q₂ (fun b => ?_)
    intro hab
    have h1 : (PShCat C).comp fromL (homFiltMap D (yonedaObj C c) L cocone hcolim.1 (Quot.mk _ a)) =
        (PShCat C).comp fromL (homFiltMap D (yonedaObj C c) L cocone hcolim.1 (Quot.mk _ b)) :=
      congrArg ((PShCat C).comp fromL) hab
    have ha : ((PShCat C).comp fromL (homFiltMap D (yonedaObj C c) L cocone hcolim.1 (Quot.mk _ a))).app c (C.id c) =
        Quot.mk (PShFiltRel D c) ⟨a.1, a.2.app c (C.id c)⟩ := by
      change (fromL.app c ((cocone a.1).app c (a.2.app c (C.id c)))) = _
      exact congrArg (fun α => α.app c (a.2.app c (C.id c))) (hfromL a.1)
    have hb : ((PShCat C).comp fromL (homFiltMap D (yonedaObj C c) L cocone hcolim.1 (Quot.mk _ b))).app c (C.id c) =
        Quot.mk (PShFiltRel D c) ⟨b.1, b.2.app c (C.id c)⟩ := by
      change (fromL.app c ((cocone b.1).app c (b.2.app c (C.id c)))) = _
      exact congrArg (fun α => α.app c (b.2.app c (C.id c))) (hfromL b.1)
    have hmk : Quot.mk (PShFiltRel D c) ⟨a.1, a.2.app c (C.id c)⟩ =
        Quot.mk (PShFiltRel D c) ⟨b.1, b.2.app c (C.id c)⟩ :=
      ha.symm.trans ((congrArg (fun α => α.app c (C.id c)) h1).trans hb)
    rcases pshFiltRel_exact hI hmk with ⟨k, u, v, huv⟩
    apply Quot.sound
    refine ⟨k, u, v, ?_⟩
    apply (yoneda_bijective C c (D.obj k)).1
    exact huv
  · intro β
    let q : (pshFiltColim D).obj c := fromL.app c (β.app c (C.id c))
    have hq_surj : ∃ a : Σ i : I.Obj, (D.obj i).obj c, Quot.mk (PShFiltRel D c) a = q :=
      Quot.inductionOn q (fun a => ⟨a, rfl⟩)
    rcases hq_surj with ⟨⟨i, x⟩, hix⟩
    refine ⟨Quot.mk (HomFiltRel D (yonedaObj C c)) ⟨i, yonedaElem (D.obj i) x⟩, ?_⟩
    apply (yoneda_bijective C c L).1
    have hstep0 : (cocone i).app c ((yonedaElem (D.obj i) x).app c (C.id c)) = (cocone i).app c x :=
      congrArg ((cocone i).app c) (yoneda_eval_elem (D.obj i) x)
    have hstep1 : (cocone i).app c x = toL.app c (Quot.mk (PShFiltRel D c) ⟨i, x⟩) :=
      (congrArg (fun α => α.app c x) (htoL i)).symm
    have hstep2 : toL.app c (Quot.mk (PShFiltRel D c) ⟨i, x⟩) = toL.app c q :=
      congrArg (toL.app c) hix
    have hstep3 : toL.app c q = β.app c (C.id c) :=
      congrArg (fun α => α.app c (β.app c (C.id c))) hcomp_L
    exact hstep0.trans (hstep1.trans (hstep2.trans hstep3))

/-! ### Part 2: Canonical Filtered Colimit Presentation of `X ∈ Ind(C)` -/

private theorem elem_colimit (C : SmallCat) (X : (IndCat C).Obj) :
    IsFiltered (ElemCat C X.1) ∧
    IsColimit (IndCat C) (elemDiagram C X) X (elemCocone C X) := by
  refine ⟨X.2, ?_, ?_⟩
  · intro a b f
    apply pshHom_ext
    intro d g
    exact (X.1.map_comp f.1 g b.2).trans (congrArg (X.1.map g) f.2)
  · intro Z h hh
    let u : PShHom X.1 Z.1 :=
      { app := fun c x => (h ⟨c, x⟩).app c (C.id c)
        nat := fun {A B} f x => by
          let mor : (ElemCat C X.1).Hom ⟨A, X.1.map f x⟩ ⟨B, x⟩ := ⟨f, rfl⟩
          have h1 : (h ⟨B, x⟩).app A (C.comp f (C.id A)) = (h ⟨A, X.1.map f x⟩).app A (C.id A) :=
            congrArg (fun α => α.app A (C.id A)) (hh mor)
          rw [C.comp_id] at h1
          rw [← h1, ← (h ⟨B, x⟩).nat f (C.id B)]
          exact congrArg ((h ⟨B, x⟩).app A) (C.id_comp f).symm }
    refine ⟨u, ?_, ?_⟩
    · intro a
      apply pshHom_ext
      intro d g
      change (h ⟨d, X.1.map g a.2⟩).app d (C.id d) = (h a).app d g
      let mor : (ElemCat C X.1).Hom ⟨d, X.1.map g a.2⟩ a := ⟨g, rfl⟩
      have h1 : (h a).app d (C.comp g (C.id d)) = (h ⟨d, X.1.map g a.2⟩).app d (C.id d) :=
        congrArg (fun α => α.app d (C.id d)) (hh mor)
      exact (h1.symm.trans (congrArg ((h a).app d) (C.comp_id g)))
    · intro u' hu'
      apply pshHom_ext
      intro c x
      have h1 := congrArg (fun α => α.app c (C.id c)) (hu' ⟨c, x⟩)
      change u'.app c (X.1.map (C.id c) x) = (h ⟨c, x⟩).app c (C.id c) at h1
      rw [X.1.map_id] at h1
      exact h1

/-! ### Part 3: Closure of `Ind(C)` under Filtered Colimits -/

private theorem pshFiltColim_flat {C I : SmallCat} (hI : IsFiltered I)
    (D : SmallToLargeFunctor I (IndCat C)) :
    IsFlat C (pshFiltColim (compSL D (indIncl C))) := by
  let D' := compSL D (indIncl C)
  refine ⟨?_, ?_, ?_⟩
  · rcases hI.1 with ⟨i₀, _⟩
    rcases (D.obj i₀).2.1 with ⟨⟨c₀, x₀⟩, _⟩
    exact ⟨⟨c₀, Quot.mk (PShFiltRel D' c₀) ⟨i₀, x₀⟩⟩, trivial⟩
  · intro a b
    rcases a with ⟨c₁, q₁⟩
    rcases b with ⟨c₂, q₂⟩
    refine Quot.inductionOn q₁ (fun p₁ => ?_)
    refine Quot.inductionOn q₂ (fun p₂ => ?_)
    rcases p₁ with ⟨i₁, x₁⟩
    rcases p₂ with ⟨i₂, x₂⟩
    rcases hI.2.1 i₁ i₂ with ⟨k, u₁, u₂, _⟩
    let y₁ : (D.obj k).1.obj c₁ := (D.map u₁).app c₁ x₁
    let y₂ : (D.obj k).1.obj c₂ := (D.map u₂).app c₂ x₂
    rcases (D.obj k).2.2.1 ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ with ⟨⟨c₃, x₃⟩, f₁, f₂, _⟩
    refine ⟨⟨c₃, Quot.mk (PShFiltRel D' c₃) ⟨k, x₃⟩⟩, ⟨f₁.1, ?_⟩, ⟨f₂.1, ?_⟩, trivial⟩
    · change Quot.mk (PShFiltRel D' c₁) ⟨k, (D.obj k).1.map f₁.1 x₃⟩ =
        Quot.mk (PShFiltRel D' c₁) ⟨i₁, x₁⟩
      rw [f₁.2]
      apply Quot.sound
      refine ⟨k, I.id k, u₁, ?_⟩
      rw [D'.map_id]
      rfl
    · change Quot.mk (PShFiltRel D' c₂) ⟨k, (D.obj k).1.map f₂.1 x₃⟩ =
        Quot.mk (PShFiltRel D' c₂) ⟨i₂, x₂⟩
      rw [f₂.2]
      apply Quot.sound
      refine ⟨k, I.id k, u₂, ?_⟩
      rw [D'.map_id]
      rfl
  · intro a b u v
    rcases a with ⟨c₁, q₁⟩
    rcases b with ⟨c₂, q₂⟩
    refine Quot.inductionOn q₂ (fun p₂ => ?_) u v
    rcases p₂ with ⟨i, x⟩
    intro u v
    have heq_q : Quot.mk (PShFiltRel D' c₁) ⟨i, (D.obj i).1.map u.1 x⟩ =
        Quot.mk (PShFiltRel D' c₁) ⟨i, (D.obj i).1.map v.1 x⟩ :=
      u.2.trans v.2.symm
    rcases pshFiltRel_exact hI heq_q with ⟨k, p₁, p₂, hp⟩
    rcases hI.2.2 p₁ p₂ with ⟨k', w, hw⟩
    let t : I.Hom i k' := I.comp w p₁
    let x' : (D.obj k').1.obj c₂ := (D.map t).app c₂ x
    have hux : (D.obj k').1.map u.1 x' = (D.obj k').1.map v.1 x' := by
      have hL : (D.obj k').1.map u.1 x' = (D.map t).app c₁ ((D.obj i).1.map u.1 x) :=
        ((D.map t).nat u.1 x).symm
      have hR : (D.obj k').1.map v.1 x' = (D.map (I.comp w p₂)).app c₁ ((D.obj i).1.map v.1 x) := by
        dsimp only [x', t]
        rw [hw]
        exact ((D.map (I.comp w p₂)).nat v.1 x).symm
      rw [hL, hR]
      dsimp only [t]
      rw [D.map_comp, D.map_comp]
      exact congrArg ((D.map w).app c₁) hp
    let a' : (ElemCat C (D.obj k').1).Obj := ⟨c₁, (D.obj k').1.map u.1 x'⟩
    let b' : (ElemCat C (D.obj k').1).Obj := ⟨c₂, x'⟩
    let u' : (ElemCat C (D.obj k').1).Hom a' b' := ⟨u.1, rfl⟩
    let v' : (ElemCat C (D.obj k').1).Hom a' b' := ⟨v.1, hux.symm⟩
    rcases (D.obj k').2.2.2 u' v' with ⟨⟨c₃, x₃⟩, h, hh⟩
    refine ⟨⟨c₃, Quot.mk (PShFiltRel D' c₃) ⟨k', x₃⟩⟩, ⟨h.1, ?_⟩, Subtype.ext (show C.comp h.1 u.1 = C.comp h.1 v.1 from congrArg Subtype.val hh)⟩
    change Quot.mk (PShFiltRel D' c₂) ⟨k', (D.obj k').1.map h.1 x₃⟩ =
      Quot.mk (PShFiltRel D' c₂) ⟨i, x⟩
    rw [h.2]
    apply Quot.sound
    refine ⟨k', I.id k', t, ?_⟩
    rw [D'.map_id]
    rfl

private theorem ind_filtered_colim (C I : SmallCat) (hI : IsFiltered I)
    (D : SmallToLargeFunctor I (IndCat C)) :
    ∃ (hflat : IsFlat C (pshFiltColim (compSL D (indIncl C)))),
      IsColimit (IndCat C) D ⟨pshFiltColim (compSL D (indIncl C)), hflat⟩
        (pshFiltCocone (compSL D (indIncl C))) ∧
      IsColimit (PShCat C) (compSL D (indIncl C)) (pshFiltColim (compSL D (indIncl C)))
        (pshFiltCocone (compSL D (indIncl C))) := by
  have hflat := pshFiltColim_flat hI D
  have hpsh := pshFiltColim_isColimit (compSL D (indIncl C))
  exact ⟨hflat, ⟨hpsh.1, fun Z h hh => hpsh.2 Z.1 h hh⟩, hpsh⟩

/-! ### Part 4: Constructive Special Adjoint Functor Theorem for `Ind(C)` -/

private def rightAdjPSh {C : SmallCat} {E : LargeCat}
    (F : LargeFunctor (IndCat C) E) (e : E.Obj) : PSh C where
  obj c := E.Hom (F.obj ((yonedaInd C).obj c)) e
  map f h := E.comp h (F.map ((yonedaInd C).map f))
  map_id c h := by rw [(yonedaInd C).map_id, F.map_id, E.comp_id]
  map_comp g f h := by rw [(yonedaInd C).map_comp, F.map_comp, E.assoc]

private theorem rightAdjPSh_flat {C : SmallCat} (hC : HasFiniteColimits C) {E : LargeCat}
    (F : LargeFunctor (IndCat C) E)
    (hFin : PreservesFiniteColimits hC (compSL (yonedaInd C) F))
    (e : E.Obj) : IsFlat C (rightAdjPSh F e) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hFin.1 e with ⟨u, _⟩
    exact ⟨⟨hC.init, u⟩, trivial⟩
  · intro a b
    rcases hFin.2.1 a.1 b.1 e a.2 b.2 with ⟨h, hl, hr, _⟩
    exact ⟨⟨(hC.coprod a.1 b.1).P, h⟩, ⟨(hC.coprod a.1 b.1).inl, hl⟩,
      ⟨(hC.coprod a.1 b.1).inr, hr⟩, trivial⟩
  · intro a b u v
    have hcomm : E.comp b.2 (F.map ((yonedaInd C).map u.1)) =
        E.comp b.2 (F.map ((yonedaInd C).map v.1)) :=
      u.2.trans v.2.symm
    rcases hFin.2.2 u.1 v.1 e b.2 hcomm with ⟨w, hw, _⟩
    exact ⟨⟨(hC.coeq u.1 v.1).Q, w⟩, ⟨(hC.coeq u.1 v.1).q, hw⟩,
      Subtype.ext (hC.coeq u.1 v.1).comm⟩

private def rightAdjFunctor {C : SmallCat} (hC : HasFiniteColimits C) {E : LargeCat}
    (F : LargeFunctor (IndCat C) E)
    (hFin : PreservesFiniteColimits hC (compSL (yonedaInd C) F)) :
    LargeFunctor E (IndCat C) where
  obj e := ⟨rightAdjPSh F e, rightAdjPSh_flat hC F hFin e⟩
  map g :=
    { app := fun _ h => E.comp g h
      nat := fun f h => (E.assoc g h (F.map ((yonedaInd C).map f))).symm }
  map_id _ := pshHom_ext (fun _ h => E.id_comp h)
  map_comp g f := pshHom_ext (fun _ h => E.assoc g f h)

private theorem saft_ind (C : SmallCat) (hC : HasFiniteColimits C) (E : LargeCat)
    (F : LargeFunctor (IndCat C) E)
    (hFilt : PreservesFilteredColimits F)
    (hFin : PreservesFiniteColimits hC (compSL (yonedaInd C) F)) :
    ∃ R : LargeFunctor E (IndCat C), IsAdjunction F R := by
  let R := rightAdjFunctor hC F hFin
  let phi : ∀ (X : (IndCat C).Obj) (e : E.Obj), E.Hom (F.obj X) e → (IndCat C).Hom X (R.obj e) :=
    fun X e f =>
      { app := fun c x => E.comp f (F.map (elemCocone C X ⟨c, x⟩))
        nat := fun {A B} g x => by
          have h1 : (IndCat C).comp (elemCocone C X ⟨B, x⟩) ((yonedaInd C).map g) =
              elemCocone C X ⟨A, X.1.map g x⟩ := by
            apply pshHom_ext
            intro d h
            change X.1.map (C.comp g h) x = X.1.map h (X.1.map g x)
            exact X.1.map_comp g h x
          exact ((congrArg (fun α => E.comp f (F.map α)) h1.symm).trans
            ((congrArg (E.comp f) (F.map_comp (elemCocone C X ⟨B, x⟩) ((yonedaInd C).map g))).trans
              (E.assoc f (F.map (elemCocone C X ⟨B, x⟩)) (F.map ((yonedaInd C).map g))).symm)) }
  refine ⟨R, phi, ?_, ?_, ?_⟩
  · intro X e
    have hX := elem_colimit C X
    have hFX := hFilt (ElemCat C X.1) hX.1 (elemDiagram C X) X (elemCocone C X) hX.2
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hf
      have hcoc : ∀ a : (ElemCat C X.1).Obj,
          E.comp f₁ (F.map (elemCocone C X a)) = E.comp f₂ (F.map (elemCocone C X a)) :=
        fun a => congrArg (fun α => α.app a.1 a.2) hf
      rcases hFX.2 e (fun a => E.comp f₂ (F.map (elemCocone C X a))) (by
        intro a b u
        exact (E.assoc f₂ (F.map (elemCocone C X b)) (F.map ((elemDiagram C X).map u))).trans
          ((congrArg (E.comp f₂) (F.map_comp (elemCocone C X b) ((elemDiagram C X).map u)).symm).trans
            (congrArg (fun α => E.comp f₂ (F.map α)) (hX.2.1 u)))) with ⟨_, _, huniq⟩
      exact (huniq f₁ hcoc).trans (huniq f₂ (fun _ => rfl)).symm
    · intro α
      have hcomm : ∀ {a b : (ElemCat C X.1).Obj} (u : (ElemCat C X.1).Hom a b),
          E.comp (α.app b.1 b.2) (F.map ((elemDiagram C X).map u)) = α.app a.1 a.2 := by
        intro a b u
        have hnat := α.nat u.1 b.2
        rw [u.2] at hnat
        exact hnat.symm
      rcases hFX.2 e (fun a => α.app a.1 a.2) hcomm with ⟨f, hf, _⟩
      exact ⟨f, pshHom_ext (fun c x => hf ⟨c, x⟩)⟩
  · intro X Y e α f
    apply pshHom_ext
    intro c x
    have hcomp : (IndCat C).comp α (elemCocone C X ⟨c, x⟩) =
        elemCocone C Y ⟨c, α.app c x⟩ := by
      apply pshHom_ext
      intro d g
      change α.app d (X.1.map g x) = Y.1.map g (α.app c x)
      exact α.nat g x
    change E.comp (E.comp f (F.map α)) (F.map (elemCocone C X ⟨c, x⟩)) =
      E.comp f (F.map (elemCocone C Y ⟨c, α.app c x⟩))
    rw [E.assoc, ← F.map_comp, hcomp]
    rfl
  · intro X e₁ e₂ g f
    apply pshHom_ext
    intro c x
    exact E.assoc g f (F.map (elemCocone C X ⟨c, x⟩))

/-! ### Part 5: Non-Vacuous Concrete Instantiation (`BoolCat`) -/

private def BoolCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by
    cases a
    · exact Or.inl rfl
    · cases b
      · cases f.down with
        | inl h => cases h
        | inr h => cases h
      · cases g.down with
        | inl h => cases h
        | inr h => exact Or.inr h⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def boolCoprod (a b : Bool) : CoprodData BoolCat a b where
  P := a || b
  inl := ⟨by cases a <;> simp⟩
  inr := ⟨by cases a <;> cases b <;> simp⟩
  desc {z} u v := ⟨by
    cases a <;> cases b
    · exact Or.inl rfl
    · exact v.down
    · exact u.down
    · exact u.down⟩
  desc_inl _ _ := rfl
  desc_inr _ _ := rfl
  uniq {z h₁ h₂} _ _ := by cases h₁; cases h₂; rfl

private def boolHasFinColim : HasFiniteColimits BoolCat where
  init := false
  fromInit _ := ⟨Or.inl rfl⟩
  fromInit_uniq _ := rfl
  coprod := boolCoprod
  coeq {_ Y} _ _ :=
    { Q := Y
      q := BoolCat.id Y
      comm := rfl
      desc := fun h _ => h
      desc_q := fun _ _ => rfl
      uniq := fun h => h }

private theorem boolFlat_subsingleton (X : (IndCat BoolCat).Obj) (c : Bool)
    (x y : X.1.obj c) : x = y := by
  rcases X.2.2.1 ⟨c, x⟩ ⟨c, y⟩ with ⟨⟨d, z⟩, f₁, f₂, _⟩
  have hfeq : f₁.1 = f₂.1 := by cases f₁.1; cases f₂.1; rfl
  exact f₁.2.symm.trans ((congrArg (fun f => X.1.map f z) hfeq).trans f₂.2)

private theorem boolFlat_false_nonempty (X : (IndCat BoolCat).Obj) :
    ∃ _ : X.1.obj false, True := by
  rcases X.2.1 with ⟨⟨c, x⟩, _⟩
  exact ⟨X.1.map ⟨Or.inl rfl⟩ x, trivial⟩

private def idIndBool : LargeFunctor (IndCat BoolCat) (IndCat BoolCat) where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem part5_nonvacuous :
    ∃ (C : SmallCat) (hC : HasFiniteColimits C) (c₀ c₁ : C.Obj)
      (F : LargeFunctor (IndCat C) (IndCat C)),
      (yonedaInd C).obj c₀ ≠ (yonedaInd C).obj c₁ ∧
      PreservesFilteredColimits F ∧
      PreservesFiniteColimits hC (compSL (yonedaInd C) F) := by
  refine ⟨BoolCat, boolHasFinColim, false, true, idIndBool, ?_, ?_, ?_⟩
  · intro heq
    have hobj : ((yonedaInd BoolCat).obj false).1.obj true =
        ((yonedaInd BoolCat).obj true).1.obj true :=
      congrArg (fun X => X.1.obj true) heq
    have hmem : ((yonedaInd BoolCat).obj false).1.obj true :=
      hobj.symm ▸ (BoolCat.id true : ((yonedaInd BoolCat).obj true).1.obj true)
    cases hmem.down with
    | inl h => cases h
    | inr h => cases h
  · intro I _ D L cocone hcolim
    exact hcolim
  · refine ⟨?_, ?_, ?_⟩
    · intro Z
      rcases boolFlat_false_nonempty Z with ⟨z0, _⟩
      refine ⟨yonedaElem Z.1 z0, ?_⟩
      intro u'
      apply (yoneda_bijective BoolCat false Z.1).1
      exact boolFlat_subsingleton Z false _ _
    · intro a b W u v
      have hex : ∃ w : W.1.obj (a || b), True := by
        cases a <;> cases b
        · exact ⟨u.app false (BoolCat.id false), trivial⟩
        · exact ⟨v.app true (BoolCat.id true), trivial⟩
        · exact ⟨u.app true (BoolCat.id true), trivial⟩
        · exact ⟨u.app true (BoolCat.id true), trivial⟩
      rcases hex with ⟨w, _⟩
      refine ⟨yonedaElem W.1 (c := (boolHasFinColim.coprod a b).P) w, ?_, ?_, ?_⟩
      · apply (yoneda_bijective BoolCat a W.1).1
        exact boolFlat_subsingleton W a _ _
      · apply (yoneda_bijective BoolCat b W.1).1
        exact boolFlat_subsingleton W b _ _
      · intro h' _ _
        apply (yoneda_bijective BoolCat (a || b) W.1).1
        exact boolFlat_subsingleton W (a || b) _ _
    · intro X Y f g W h _
      refine ⟨h, ?_, ?_⟩
      · exact (congrArg ((IndCat BoolCat).comp h) ((yonedaInd BoolCat).map_id Y)).trans
          ((IndCat BoolCat).comp_id h)
      · intro u' hu'
        have h1 : (IndCat BoolCat).comp u' ((IndCat BoolCat).id ((yonedaInd BoolCat).obj Y)) = h :=
          (congrArg ((IndCat BoolCat).comp u') ((yonedaInd BoolCat).map_id Y)).symm.trans hu'
        exact ((IndCat BoolCat).comp_id u').symm.trans h1

end OMA.P_mo_459374

theorem OMA.solution : type_of% @OMA.S_mo_459374.main :=
  ⟨fun C c => ⟨OMA.P_mo_459374.yoneda_finPresentable C c, OMA.P_mo_459374.yoneda_bijective C c⟩,
   OMA.P_mo_459374.elem_colimit,
   OMA.P_mo_459374.ind_filtered_colim,
   OMA.P_mo_459374.saft_ind,
   OMA.P_mo_459374.part5_nonvacuous⟩
