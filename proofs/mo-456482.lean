import OMAStatements.S_mo_456482

/-!
# Proof of MathOverflow 456482: Inheritance of Vopěnka's Principle by Grothendieck Topoi

All helper declarations are `private` and reachable from `OMA.solution`.
-/

open OMA.S_mo_456482

/-! ### Part 1: Reflective Inheritance of `VP_Sub` -/

private def fcomp.{u₁, u₂, u₃} {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u₃}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

private def weakenDirected {R : RegSystem} {κ μ : R.Level} (hle : R.le κ μ)
    (P : DirectedPoset R μ) : DirectedPoset R κ where
  P := P.P
  le := P.le
  refl := P.refl
  trans := P.trans
  directed := fun I hI f => P.directed I (R.le_small hle I hI) f

private lemma preserves_mono_level {R : RegSystem} {κ μ : R.Level} (hle : R.le κ μ)
    {A B : Cat.{1}} {F : Functor A B}
    (hF : PreservesDirectedColimits R κ F) :
    PreservesDirectedColimits R μ F := by
  intro P D L c hc
  exact hF (weakenDirected hle P) D L c hc

private lemma preserves_comp {R : RegSystem} {A B C : Cat.{1}}
    {F : Functor A B} {G : Functor B C}
    (hF : IsAccessible R F) (hG : IsAccessible R G) :
    IsAccessible R (fcomp G F) := by
  rcases hF with ⟨κ, hκ⟩
  rcases hG with ⟨μ, hμ⟩
  rcases R.upper κ μ with ⟨ν, hκν, hμν⟩
  refine ⟨ν, ?_⟩
  intro P D L c hc
  have hcF : IsColimit (mapCocone F c) := preserves_mono_level hκν hκ P D L c hc
  exact preserves_mono_level hμν hμ P (mapDiagram F D) (F.obj L) (mapCocone F c) hcF

private lemma right_adjoint_preserves_mono {C D : Cat.{1}}
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {X Y : D.Obj} {m : D.Hom X Y} (hm : IsMono D m) :
    IsMono C (R.map m) := by
  intro W u v huv
  have h1 : D.comp m (adj.toLeft u) = D.comp m (adj.toLeft v) := by
    have h2 : adj.toRight (D.comp m (adj.toLeft u)) = adj.toRight (D.comp m (adj.toLeft v)) := by
      rw [adj.nat_right, adj.nat_right, adj.right_inv, adj.right_inv]
      exact huv
    exact (adj.left_inv _).symm.trans ((congrArg adj.toLeft h2).trans (adj.left_inv _))
  have h4 := hm (adj.toLeft u) (adj.toLeft v) h1
  exact (adj.right_inv u).symm.trans ((congrArg adj.toRight h4).trans (adj.right_inv v))

private lemma left_adjoint_preserves_colimit {C D : Cat.{1}}
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {P : Type 0} {le : P → P → Prop} {X : Diagram le C} {Apex : C.Obj} {c : Cocone X Apex}
    (hc : IsColimit c) : IsColimit (mapCocone L c) := by
  intro Z c'
  let d' : Cocone X (R.obj Z) :=
    { leg := fun p => adj.toRight (c'.leg p)
      comm := fun {p q} h =>
        (adj.nat_left (X.map h) (c'.leg q)).symm.trans (congrArg adj.toRight (c'.comm h)) }
  rcases hc (R.obj Z) d' with ⟨v, hv_fac, hv_uniq⟩
  refine ⟨adj.toLeft v, ?_, ?_⟩
  · intro p
    have h1 : adj.toRight (D.comp (adj.toLeft v) (L.map (c.leg p))) = adj.toRight (c'.leg p) := by
      rw [adj.nat_left, adj.right_inv]
      exact hv_fac p
    exact (adj.left_inv _).symm.trans ((congrArg adj.toLeft h1).trans (adj.left_inv _))
  · intro u' hu'
    have hv' : ∀ p : P, C.comp (adj.toRight u') (c.leg p) = d'.leg p := by
      intro p
      dsimp only [d']
      exact (adj.nat_left (c.leg p) u').symm.trans (congrArg adj.toRight (hu' p))
    have heq := hv_uniq (adj.toRight u') hv'
    exact (adj.left_inv u').symm.trans (congrArg adj.toLeft heq)

private lemma counit_iso_of_reflective {E B : Cat.{1}} (S : ReflectiveSubcat E B) :
    ∃ (ε : ∀ X : E.Obj, E.Hom (S.refl.obj (S.incl.obj X)) X)
      (εInv : ∀ X : E.Obj, E.Hom X (S.refl.obj (S.incl.obj X))),
      (∀ X, E.comp (ε X) (εInv X) = E.id X) ∧
      (∀ X, E.comp (εInv X) (ε X) = E.id (S.refl.obj (S.incl.obj X))) ∧
      (∀ {X Y : E.Obj} (f : E.Hom X Y),
        E.comp f (ε X) = E.comp (ε Y) (S.refl.map (S.incl.map f))) := by
  let ε : ∀ X : E.Obj, E.Hom (S.refl.obj (S.incl.obj X)) X :=
    fun X => S.adj.toLeft (B.id (S.incl.obj X))
  have hη : ∀ X : E.Obj,
      ∃ g : E.Hom X (S.refl.obj (S.incl.obj X)),
        S.incl.map g = S.adj.toRight (E.id (S.refl.obj (S.incl.obj X))) :=
    fun X => S.full (S.adj.toRight (E.id (S.refl.obj (S.incl.obj X))))
  let εInv : ∀ X : E.Obj, E.Hom X (S.refl.obj (S.incl.obj X)) :=
    fun X => Classical.choose (hη X)
  have hεInv_map : ∀ X : E.Obj,
      S.incl.map (εInv X) = S.adj.toRight (E.id (S.refl.obj (S.incl.obj X))) :=
    fun X => Classical.choose_spec (hη X)
  have hε_right : ∀ X : E.Obj, S.adj.toRight (ε X) = B.id (S.incl.obj X) :=
    fun X => S.adj.right_inv (B.id (S.incl.obj X))
  have h1 : ∀ X, E.comp (ε X) (εInv X) = E.id X := by
    intro X
    apply S.faithful
    rw [S.incl.map_comp, S.incl.map_id, hεInv_map X, ← S.adj.nat_right, E.comp_id, hε_right X]
  have h2 : ∀ X, E.comp (εInv X) (ε X) = E.id (S.refl.obj (S.incl.obj X)) := by
    intro X
    have hr : S.adj.toRight (E.comp (εInv X) (ε X)) =
        S.adj.toRight (E.id (S.refl.obj (S.incl.obj X))) := by
      rw [S.adj.nat_right, hε_right X, B.comp_id, hεInv_map X]
    exact (S.adj.left_inv _).symm.trans ((congrArg S.adj.toLeft hr).trans (S.adj.left_inv _))
  have hnat : ∀ {X Y : E.Obj} (f : E.Hom X Y),
      E.comp f (ε X) = E.comp (ε Y) (S.refl.map (S.incl.map f)) := by
    intro X Y f
    have hr : S.adj.toRight (E.comp f (ε X)) =
        S.adj.toRight (E.comp (ε Y) (S.refl.map (S.incl.map f))) := by
      rw [S.adj.nat_right, S.adj.nat_left, hε_right X, hε_right Y, B.comp_id, B.id_comp]
    exact (S.adj.left_inv _).symm.trans ((congrArg S.adj.toLeft hr).trans (S.adj.left_inv _))
  exact ⟨ε, εInv, h1, h2, hnat⟩

private lemma colimit_of_nat_iso {P : Type 0} {le : P → P → Prop} {A B : Cat.{1}}
    {F G : Functor A B}
    (α : ∀ X : A.Obj, B.Hom (F.obj X) (G.obj X))
    (β : ∀ X : A.Obj, B.Hom (G.obj X) (F.obj X))
    (hαβ : ∀ X, B.comp (α X) (β X) = B.id (G.obj X))
    (hβα : ∀ X, B.comp (β X) (α X) = B.id (F.obj X))
    (hnat : ∀ {X Y : A.Obj} (f : A.Hom X Y),
      B.comp (G.map f) (α X) = B.comp (α Y) (F.map f))
    {D : Diagram le A} {L : A.Obj} {c : Cocone D L}
    (hc : IsColimit (mapCocone F c)) :
    IsColimit (mapCocone G c) := by
  intro Z c'
  let d' : Cocone (mapDiagram F D) Z :=
    { leg := fun p => B.comp (c'.leg p) (α (D.obj p))
      comm := fun {p q} h =>
        (B.assoc _ _ _).trans
          ((congrArg (B.comp (c'.leg q)) (hnat (D.map h)).symm).trans
            ((B.assoc _ _ _).symm.trans
              (congrArg (fun k => B.comp k (α (D.obj p))) (c'.comm h)))) }
  rcases hc Z d' with ⟨v, hv_fac, hv_uniq⟩
  refine ⟨B.comp v (β L), ?_, ?_⟩
  · intro p
    have hfv : B.comp v (F.map (c.leg p)) = B.comp (c'.leg p) (α (D.obj p)) := hv_fac p
    dsimp only [mapCocone]
    have hstep1 : B.comp (β L) (G.map (c.leg p)) = B.comp (F.map (c.leg p)) (β (D.obj p)) := by
      calc B.comp (β L) (G.map (c.leg p))
          = B.comp (B.comp (β L) (G.map (c.leg p))) (B.id (G.obj (D.obj p))) := (B.comp_id _).symm
        _ = B.comp (B.comp (β L) (G.map (c.leg p))) (B.comp (α (D.obj p)) (β (D.obj p))) := by
              rw [hαβ (D.obj p)]
        _ = B.comp (B.comp (B.comp (β L) (G.map (c.leg p))) (α (D.obj p))) (β (D.obj p)) :=
              (B.assoc _ _ _).symm
        _ = B.comp (B.comp (β L) (B.comp (G.map (c.leg p)) (α (D.obj p)))) (β (D.obj p)) := by
              rw [B.assoc (β L)]
        _ = B.comp (B.comp (β L) (B.comp (α L) (F.map (c.leg p)))) (β (D.obj p)) := by
              rw [hnat (c.leg p)]
        _ = B.comp (B.comp (B.comp (β L) (α L)) (F.map (c.leg p))) (β (D.obj p)) := by
              rw [B.assoc (β L) (α L)]
        _ = B.comp (B.comp (B.id (F.obj L)) (F.map (c.leg p))) (β (D.obj p)) := by
              rw [hβα L]
        _ = B.comp (F.map (c.leg p)) (β (D.obj p)) := by rw [B.id_comp]
    let cp : B.Hom (G.obj (D.obj p)) Z := c'.leg p
    calc B.comp (B.comp v (β L)) (G.map (c.leg p))
        = B.comp v (B.comp (β L) (G.map (c.leg p))) := B.assoc _ _ _
      _ = B.comp v (B.comp (F.map (c.leg p)) (β (D.obj p))) := congrArg (B.comp v) hstep1
      _ = B.comp (B.comp v (F.map (c.leg p))) (β (D.obj p)) := (B.assoc _ _ _).symm
      _ = B.comp (B.comp cp (α (D.obj p))) (β (D.obj p)) :=
            congrArg (fun k => B.comp k (β (D.obj p))) hfv
      _ = B.comp cp (B.comp (α (D.obj p)) (β (D.obj p))) := B.assoc _ _ _
      _ = B.comp cp (B.id (G.obj (D.obj p))) := congrArg (B.comp cp) (hαβ (D.obj p))
      _ = cp := B.comp_id cp
  · intro u' hu'
    have hv' : ∀ p : P, B.comp (B.comp u' (α L)) ((mapCocone F c).leg p) = d'.leg p := fun p =>
      (B.assoc _ _ _).trans
        ((congrArg (B.comp u') (hnat (c.leg p)).symm).trans
          ((B.assoc _ _ _).symm.trans
            (congrArg (fun k => B.comp k (α (D.obj p))) (hu' p))))
    have heq := hv_uniq (B.comp u' (α L)) hv'
    calc u' = B.comp u' (B.id (G.obj L)) := (B.comp_id _).symm
      _ = B.comp u' (B.comp (α L) (β L)) := by rw [hαβ L]
      _ = B.comp (B.comp u' (α L)) (β L) := (B.assoc _ _ _).symm
      _ = B.comp v (β L) := congrArg (fun k => B.comp k (β L)) heq

private lemma reflective_inherits_vp_sub (R : RegSystem) (E B : Cat.{1})
    (S : ReflectiveSubcat E B) (hAcc : IsAccessible R S.incl) (hVP : VP_Sub R B) :
    VP_Sub R E := by
  intro A F hF sub
  have hIF : IsAccessible R (fcomp S.incl F) := preserves_comp hF hAcc
  let subB : Subfunctor (fcomp S.incl F) :=
    { functor := fcomp S.incl sub.functor
      incl :=
        { app := fun X => S.incl.map (sub.incl.app X)
          naturality := fun f => by
            dsimp only [fcomp]
            rw [← S.incl.map_comp, ← S.incl.map_comp, sub.incl.naturality f] }
      mono := fun X => right_adjoint_preserves_mono S.adj (sub.mono X) }
  rcases hVP A (fcomp S.incl F) hIF subB with ⟨ν, hν⟩
  refine ⟨ν, ?_⟩
  rcases counit_iso_of_reflective S with ⟨ε, εInv, h1, h2, hnat⟩
  intro P D L c hc
  have hcB : IsColimit (mapCocone (fcomp S.incl sub.functor) c) := hν P D L c hc
  have hcE : IsColimit (mapCocone (fcomp S.refl (fcomp S.incl sub.functor)) c) :=
    left_adjoint_preserves_colimit S.adj hcB
  exact colimit_of_nat_iso
    (fun X => ε (sub.functor.obj X))
    (fun X => εInv (sub.functor.obj X))
    (fun X => h1 (sub.functor.obj X))
    (fun X => h2 (sub.functor.obj X))
    (fun f => hnat (sub.functor.map f))
    hcE

/-! ### Part 2: Presheaf Topoi — Yoneda Mono, Pointwise Colimits, and `VP_Sub` Inheritance -/

private lemma pshHom_ext {C : Cat.{0}} {P Q : Presheaf C} {α β : PShHom P Q}
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have hab : a = b := funext (fun X => funext (fun x => h X x))
      subst hab
      rfl

private def yonedaPSh (C : Cat.{0}) (c : C.Obj) : Presheaf C where
  obj := fun d => C.Hom d c
  map := fun g f => C.comp f g
  map_id := fun _ f => C.comp_id f
  map_comp := fun g f h => (C.assoc h g f).symm

private lemma psh_mono_iff (C : Cat.{0}) {P Q : Presheaf C} (α : PShHom P Q) :
    IsMono (PShCat C) α ↔ ∀ c : C.Obj, IsMono SetCat (α.app c) := by
  constructor
  · intro hmono c W u v huv
    funext w
    let yu : PShHom (yonedaPSh C c) P :=
      { app := fun _ f => P.map f (u w)
        naturality := fun g f => (P.map_comp f g (u w)).symm }
    let yv : PShHom (yonedaPSh C c) P :=
      { app := fun _ f => P.map f (v w)
        naturality := fun g f => (P.map_comp f g (v w)).symm }
    have hcomp : (PShCat C).comp α yu = (PShCat C).comp α yv := by
      apply pshHom_ext
      intro d f
      dsimp only [PShCat, yu, yv]
      rw [← α.naturality f (u w), ← α.naturality f (v w)]
      exact congrArg (Q.map f) (congrFun huv w)
    have hy := hmono yu yv hcomp
    have hval := congrArg (fun k => k.app c (C.id c)) hy
    dsimp only [yu, yv] at hval
    rw [P.map_id c (u w), P.map_id c (v w)] at hval
    exact hval
  · intro hpt W u v huv
    apply pshHom_ext
    intro c w
    have hc : SetCat.comp (α.app c) (u.app c) = SetCat.comp (α.app c) (v.app c) :=
      funext (fun x => congrArg (fun k => k.app c x) huv)
    exact congrFun (hpt c (u.app c) (v.app c) hc) w

private def evalFunctor (C : Cat.{0}) (c : C.Obj) : Functor (PShCat C) SetCat where
  obj := fun P => P.obj c
  map := fun α => α.app c
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- One-step relation generating the colimit quotient in `SetCat`. -/
private def ColimGen {P : Type 0} {le : P → P → Prop} (D : Diagram le SetCat) :
    (Σ p : P, D.obj p) → (Σ p : P, D.obj p) → Prop :=
  fun a b => ∃ h : le a.1 b.1, D.map h a.2 = b.2

private def setColimObj {P : Type 0} {le : P → P → Prop} (D : Diagram le SetCat) : Type 0 :=
  Quot (ColimGen D)

private def setColimCocone {P : Type 0} {le : P → P → Prop} (D : Diagram le SetCat) :
    Cocone D (setColimObj D) where
  leg := fun p x => Quot.mk (ColimGen D) ⟨p, x⟩
  comm := fun {p q} h =>
    funext (fun x => (Quot.sound (⟨h, rfl⟩ : ColimGen D ⟨p, x⟩ ⟨q, D.map h x⟩)).symm)

private lemma setColim_isColimit {P : Type 0} {le : P → P → Prop} (D : Diagram le SetCat) :
    IsColimit (setColimCocone D) := by
  intro Z c'
  let u : setColimObj D → Z :=
    Quot.lift (fun s => c'.leg s.1 s.2) (by
      intro a b ⟨h, hab⟩
      have hcomm := congrFun (c'.comm h) a.2
      dsimp only [SetCat] at hcomm
      rw [← hab, ← hcomm])
  refine ⟨u, fun _ => rfl, ?_⟩
  intro u' hu'
  funext q
  refine Quot.inductionOn q (fun s => ?_)
  exact congrFun (hu' s.1) s.2

private def pshColimObj {C : Cat.{0}} {P : Type 0} {le : P → P → Prop}
    (D : Diagram le (PShCat C)) : Presheaf C where
  obj := fun c => setColimObj (mapDiagram (evalFunctor C c) D)
  map := fun {X Y} f =>
    Quot.lift
      (fun (s : Σ p : P, (D.obj p).obj Y) =>
        Quot.mk (ColimGen (mapDiagram (evalFunctor C X) D)) ⟨s.1, (D.obj s.1).map f s.2⟩)
      (by
        intro a b ⟨h, hab⟩
        apply Quot.sound
        refine ⟨h, ?_⟩
        dsimp only [mapDiagram, evalFunctor] at hab ⊢
        rw [← (D.map h).naturality f a.2, hab])
  map_id := fun X q => Quot.inductionOn q (fun s => by
    change Quot.mk (ColimGen (mapDiagram (evalFunctor C X) D)) ⟨s.1, (D.obj s.1).map (C.id X) s.2⟩ =
      Quot.mk (ColimGen (mapDiagram (evalFunctor C X) D)) s
    rw [(D.obj s.1).map_id X s.2])
  map_comp := fun {X Y Z} g f q => Quot.inductionOn q (fun s => by
    change Quot.mk (ColimGen (mapDiagram (evalFunctor C X) D)) ⟨s.1, (D.obj s.1).map (C.comp g f) s.2⟩ =
      Quot.mk (ColimGen (mapDiagram (evalFunctor C X) D)) ⟨s.1, (D.obj s.1).map f ((D.obj s.1).map g s.2)⟩
    rw [(D.obj s.1).map_comp g f s.2])

private def pshColimCocone {C : Cat.{0}} {P : Type 0} {le : P → P → Prop}
    (D : Diagram le (PShCat C)) : Cocone D (pshColimObj D) where
  leg := fun p =>
    { app := fun c x => Quot.mk (ColimGen (mapDiagram (evalFunctor C c) D)) ⟨p, x⟩
      naturality := fun _ _ => rfl }
  comm := fun {p q} h => by
    apply pshHom_ext
    intro c x
    exact (Quot.sound (⟨h, rfl⟩ : ColimGen (mapDiagram (evalFunctor C c) D)
      ⟨p, x⟩ ⟨q, (D.map h).app c x⟩)).symm

private lemma pshColim_isColimit {C : Cat.{0}} {P : Type 0} {le : P → P → Prop}
    (D : Diagram le (PShCat C)) : IsColimit (pshColimCocone D) := by
  intro Z c'
  let u : PShHom (pshColimObj D) Z :=
    { app := fun c =>
        Quot.lift (fun (s : Σ p : P, (D.obj p).obj c) => (c'.leg s.1).app c s.2) (by
          intro a b ⟨h, hab⟩
          have hcomm := congrArg (fun k => k.app c a.2) (c'.comm h)
          dsimp only [PShCat, mapDiagram, evalFunctor] at hcomm hab
          rw [← hab, ← hcomm])
      naturality := fun {X Y} f q => Quot.inductionOn q (fun s => by
        exact (c'.leg s.1).naturality f s.2) }
  refine ⟨u, fun p => pshHom_ext (fun _ _ => rfl), ?_⟩
  intro u' hu'
  apply pshHom_ext
  intro c q
  refine Quot.inductionOn q (fun s => ?_)
  exact congrArg (fun k => k.app c s.2) (hu' s.1)

private lemma colimit_of_cocone_iso {C : Cat.{1}} {P : Type 0} {le : P → P → Prop}
    {D : Diagram le C} {L₁ L₂ : C.Obj} {c₁ : Cocone D L₁} {c₂ : Cocone D L₂}
    (f : C.Hom L₁ L₂) (g : C.Hom L₂ L₁)
    (hfg : C.comp f g = C.id L₂) (hgf : C.comp g f = C.id L₁)
    (hf : ∀ p, C.comp f (c₁.leg p) = c₂.leg p)
    (hc₁ : IsColimit c₁) : IsColimit c₂ := by
  intro Z c'
  rcases hc₁ Z c' with ⟨u, hu_fac, hu_uniq⟩
  refine ⟨C.comp u g, ?_, ?_⟩
  · intro p
    rw [← hf p, ← C.assoc, C.assoc u g f, hgf, C.comp_id, hu_fac p]
  · intro u' hu'
    have h1 : ∀ p, C.comp (C.comp u' f) (c₁.leg p) = c'.leg p := by
      intro p
      rw [C.assoc, hf p, hu' p]
    have heq := hu_uniq (C.comp u' f) h1
    calc u' = C.comp u' (C.id L₂) := (C.comp_id _).symm
      _ = C.comp u' (C.comp f g) := by rw [hfg]
      _ = C.comp (C.comp u' f) g := (C.assoc _ _ _).symm
      _ = C.comp u g := congrArg (fun k => C.comp k g) heq

private lemma eval_preserves_colimit {C : Cat.{0}} (c : C.Obj)
    {P : Type 0} {le : P → P → Prop} {D : Diagram le (PShCat C)}
    {L : Presheaf C} {coc : Cocone D L}
    (hcoc : IsColimit coc) : IsColimit (mapCocone (evalFunctor C c) coc) := by
  rcases pshColim_isColimit D L coc with ⟨f, hf, _⟩
  rcases hcoc (pshColimObj D) (pshColimCocone D) with ⟨g, hg, _⟩
  have hfg : (PShCat C).comp f g = (PShCat C).id L := by
    rcases hcoc L coc with ⟨idL, _, hid_uniq⟩
    have h1 : (PShCat C).comp f g = idL := hid_uniq _ (fun p => by
      have hstep : (PShCat C).comp ((PShCat C).comp f g) (coc.leg p) =
          (PShCat C).comp f ((PShCat C).comp g (coc.leg p)) := rfl
      rw [hstep, hg p, hf p])
    have h2 : (PShCat C).id L = idL := hid_uniq _ (fun p => (PShCat C).id_comp _)
    exact h1.trans h2.symm
  have hgf : (PShCat C).comp g f = (PShCat C).id (pshColimObj D) := by
    rcases pshColim_isColimit D (pshColimObj D) (pshColimCocone D) with ⟨idC, _, hid_uniq⟩
    have h1 : (PShCat C).comp g f = idC := hid_uniq _ (fun p => by
      have hstep : (PShCat C).comp ((PShCat C).comp g f) ((pshColimCocone D).leg p) =
          (PShCat C).comp g ((PShCat C).comp f ((pshColimCocone D).leg p)) := rfl
      rw [hstep, hf p, hg p])
    have h2 : (PShCat C).id (pshColimObj D) = idC := hid_uniq _ (fun p => (PShCat C).id_comp _)
    exact h1.trans h2.symm
  exact colimit_of_cocone_iso
    (f.app c) (g.app c)
    (funext (fun x => congrArg (fun k => k.app c x) hfg))
    (funext (fun x => congrArg (fun k => k.app c x) hgf))
    (fun p => funext (fun x => congrArg (fun k => k.app c x) (hf p)))
    (setColim_isColimit (mapDiagram (evalFunctor C c) D))

private lemma psh_colimit_of_pointwise {C : Cat.{0}}
    {P : Type 0} {le : P → P → Prop} {D : Diagram le (PShCat C)}
    {L : Presheaf C} {coc : Cocone D L}
    (hpt : ∀ c : C.Obj, IsColimit (mapCocone (evalFunctor C c) coc)) :
    IsColimit coc := by
  intro Z coc'
  have hEx : ∀ c : C.Obj,
      ∃ u : L.obj c → Z.obj c,
        (∀ p : P, SetCat.comp u ((coc.leg p).app c) = (coc'.leg p).app c) ∧
        (∀ u' : L.obj c → Z.obj c,
          (∀ p : P, SetCat.comp u' ((coc.leg p).app c) = (coc'.leg p).app c) → u' = u) :=
    fun c => hpt c (Z.obj c) (mapCocone (evalFunctor C c) coc')
  let uApp : ∀ c : C.Obj, L.obj c → Z.obj c := fun c => Classical.choose (hEx c)
  have huFac : ∀ (c : C.Obj) (p : P),
      SetCat.comp (uApp c) ((coc.leg p).app c) = (coc'.leg p).app c :=
    fun c => (Classical.choose_spec (hEx c)).1
  have huUniq : ∀ (c : C.Obj) (u' : L.obj c → Z.obj c),
      (∀ p : P, SetCat.comp u' ((coc.leg p).app c) = (coc'.leg p).app c) → u' = uApp c :=
    fun c => (Classical.choose_spec (hEx c)).2
  let u : PShHom L Z :=
    { app := uApp
      naturality := fun {X Y} f => by
        have hnat : SetCat.comp (Z.map f) (uApp Y) = SetCat.comp (uApp X) (L.map f) := by
          let dY : Cocone (mapDiagram (evalFunctor C Y) D) (Z.obj X) :=
            { leg := fun p => SetCat.comp (Z.map f) ((coc'.leg p).app Y)
              comm := fun {p q} h => by
                dsimp only [mapDiagram, evalFunctor]
                funext y
                have hc := congrArg (fun k => k.app Y y) (coc'.comm h)
                exact congrArg (Z.map f) hc }
          rcases hpt Y (Z.obj X) dY with ⟨w, _, hw_uniq⟩
          have h1 : SetCat.comp (Z.map f) (uApp Y) = w := hw_uniq _ (fun p => by
            funext y
            dsimp only [SetCat, mapCocone, evalFunctor, dY]
            exact congrArg (Z.map f) (congrFun (huFac Y p) y))
          have h2 : SetCat.comp (uApp X) (L.map f) = w := hw_uniq _ (fun p => by
            funext y
            dsimp only [SetCat, mapCocone, evalFunctor, dY]
            have hfx : uApp X ((coc.leg p).app X ((D.obj p).map f y)) =
                (coc'.leg p).app X ((D.obj p).map f y) := congrFun (huFac X p) ((D.obj p).map f y)
            rw [(coc.leg p).naturality f y, hfx, ← (coc'.leg p).naturality f y])
          exact h1.trans h2.symm
        exact fun y => congrFun hnat y }
  refine ⟨u, fun p => pshHom_ext (fun c x => congrFun (huFac c p) x), ?_⟩
  intro u' hu'
  apply pshHom_ext
  intro c x
  have h1 := huUniq c (u'.app c) (fun p => funext (fun y => congrArg (fun k => k.app c y) (hu' p)))
  exact congrFun h1 x

private lemma upper_list_nonempty {R : RegSystem} {α : Type 0} (P : α → R.Level → Prop) :
    ∀ (a : α) (rest : List α), (∀ c ∈ a :: rest, ∃ κ, P c κ) →
      ∃ μ : R.Level, ∀ c ∈ a :: rest, ∃ κ, P c κ ∧ R.le κ μ
  | a, [], h => by
      rcases h a List.mem_cons_self with ⟨κ, hκ⟩
      exact ⟨κ, fun c hc => by
        cases hc with
        | head => exact ⟨κ, hκ, R.le_refl κ⟩
        | tail _ ht => cases ht⟩
  | a, b :: rest, h => by
      rcases h a List.mem_cons_self with ⟨κa, hκa⟩
      rcases upper_list_nonempty P b rest (fun c hc => h c (List.mem_cons_of_mem a hc)) with ⟨μ, hμ⟩
      rcases R.upper κa μ with ⟨ν, h1, h2⟩
      refine ⟨ν, fun c hc => ?_⟩
      cases hc with
      | head => exact ⟨κa, hκa, h1⟩
      | tail _ ht =>
        rcases hμ c ht with ⟨κ, hκ, hκμ⟩
        exact ⟨κ, hκ, R.le_trans hκμ h2⟩

private lemma presheaf_vp_sub_from_bound {R : RegSystem} {C : Cat.{0}}
    {A : Cat.{1}} {F : Functor A (PShCat C)} (hF : IsAccessible R F)
    (sub : Subfunctor F)
    (hBound : ∀ (P : C.Obj → R.Level → Prop),
      (∀ c : C.Obj, ∃ κ : R.Level, P c κ) →
      ∃ μ : R.Level, ∀ c : C.Obj, ∃ κ : R.Level, P c κ ∧ R.le κ μ)
    (hVP : VP_Sub R SetCat) :
    IsAccessible R sub.functor := by
  rcases hF with ⟨κF, hκF⟩
  have hEach : ∀ c : C.Obj, ∃ ν : R.Level,
      PreservesDirectedColimits R ν (fcomp (evalFunctor C c) sub.functor) := by
    intro c
    have hFc : IsAccessible R (fcomp (evalFunctor C c) F) :=
      ⟨κF, fun P D L coc hcoc => eval_preserves_colimit c (hκF P D L coc hcoc)⟩
    let subc : Subfunctor (fcomp (evalFunctor C c) F) :=
      { functor := fcomp (evalFunctor C c) sub.functor
        incl :=
          { app := fun X => (sub.incl.app X).app c
            naturality := fun f => funext (fun x =>
              congrArg (fun k => k.app c x) (sub.incl.naturality f)) }
        mono := fun X => (psh_mono_iff C (sub.incl.app X)).1 (sub.mono X) c }
    exact hVP A (fcomp (evalFunctor C c) F) hFc subc
  rcases hBound (fun c ν => PreservesDirectedColimits R ν (fcomp (evalFunctor C c) sub.functor))
    hEach with ⟨μ, hμ⟩
  refine ⟨μ, ?_⟩
  intro P D L coc hcoc
  apply psh_colimit_of_pointwise
  intro c
  rcases hμ c with ⟨ν, hν, hνμ⟩
  exact preserves_mono_level hνμ hν P D L coc hcoc

private lemma finite_psh_inherits_vp_sub (R : RegSystem) (C : Cat.{0})
    (hFin : HasFiniteObjects C) (hVP : VP_Sub R SetCat) :
    VP_Sub R (PShCat C) := by
  intro A F hF sub
  rcases hFin with ⟨objs, hobjs⟩
  cases objs with
  | nil =>
      rcases hF with ⟨κF, _⟩
      refine ⟨κF, fun P D L coc _ => ?_⟩
      apply psh_colimit_of_pointwise
      intro c
      exact False.elim (List.not_mem_nil (hobjs c))
  | cons a rest =>
      refine presheaf_vp_sub_from_bound hF sub ?_ hVP
      intro Q hQ
      rcases upper_list_nonempty Q a rest (fun c _ => hQ c) with ⟨μ, hμ⟩
      exact ⟨μ, fun c => hμ c (hobjs c)⟩

private lemma collection_psh_inherits_vp_sub (R : RegSystem) (C : Cat.{0})
    (hColl : HasCollection R) (hVP : VP_Sub R SetCat) :
    VP_Sub R (PShCat C) := by
  intro A F hF sub
  exact presheaf_vp_sub_from_bound hF sub (fun Q hQ => hColl C.Obj Q hQ) hVP

/-! ### Part 3: Finitary Grothendieck Topos Accessibility & Full Inheritance -/

private lemma directed_upper_list {R : RegSystem} {κ : R.Level}
    (hFin : IsFinitaryLevel R κ) (P : DirectedPoset R κ) :
    ∀ l : List P.P, ∃ u : P.P, ∀ p ∈ l, P.le p u := by
  intro l
  rcases P.directed (Fin l.length) (hFin l.length) (fun i => l.get i) with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  intro p hp
  rcases List.mem_iff_get.1 hp with ⟨i, rfl⟩
  exact hu i

private lemma directed_nonempty {R : RegSystem} {κ : R.Level}
    (hFin : IsFinitaryLevel R κ) (P : DirectedPoset R κ) :
    Nonempty P.P := by
  rcases P.directed (Fin 0) (hFin 0) (fun i => Fin.elim0 i) with ⟨u, _⟩
  exact ⟨u⟩

private lemma directed_upper_two {R : RegSystem} {κ : R.Level}
    (hFin : IsFinitaryLevel R κ) (P : DirectedPoset R κ) (p q : P.P) :
    ∃ r : P.P, P.le p r ∧ P.le q r := by
  rcases directed_upper_list hFin P [p, q] with ⟨r, hr⟩
  exact ⟨r, hr p List.mem_cons_self, hr q (List.mem_cons_of_mem p List.mem_cons_self)⟩

private def DirRel {R : RegSystem} {κ : R.Level} (P : DirectedPoset R κ)
    (D : Diagram P.le SetCat) (a b : Σ p : P.P, D.obj p) : Prop :=
  ∃ r : P.P, ∃ (ha : P.le a.1 r) (hb : P.le b.1 r), D.map ha a.2 = D.map hb b.2

private lemma dirRel_trans {R : RegSystem} {κ : R.Level}
    (hFin : IsFinitaryLevel R κ) (P : DirectedPoset R κ)
    (D : Diagram P.le SetCat) {x y z : Σ p : P.P, D.obj p}
    (h1 : DirRel P D x y) (h2 : DirRel P D y z) : DirRel P D x z := by
  rcases h1 with ⟨r1, hx1, hy1, he1⟩
  rcases h2 with ⟨r2, hy2, hz2, he2⟩
  rcases directed_upper_two hFin P r1 r2 with ⟨r, hr1, hr2⟩
  refine ⟨r, P.trans hx1 hr1, P.trans hz2 hr2, ?_⟩
  have hL : D.map (P.trans hx1 hr1) x.2 = D.map hr1 (D.map hx1 x.2) :=
    (congrFun (D.map_trans hx1 hr1 (P.trans hx1 hr1)) x.2).symm
  have hR : D.map (P.trans hz2 hr2) z.2 = D.map hr2 (D.map hz2 z.2) :=
    (congrFun (D.map_trans hz2 hr2 (P.trans hz2 hr2)) z.2).symm
  have hM1 : D.map hr1 (D.map hy1 y.2) = D.map (P.trans hy1 hr1) y.2 :=
    congrFun (D.map_trans hy1 hr1 (P.trans hy1 hr1)) y.2
  have hM2 : D.map hr2 (D.map hy2 y.2) = D.map (P.trans hy2 hr2) y.2 :=
    congrFun (D.map_trans hy2 hr2 (P.trans hy2 hr2)) y.2
  rw [hL, he1, hM1, hR, ← he2, hM2]

private lemma dirRel_eq_quot {R : RegSystem} {κ : R.Level}
    (hFin : IsFinitaryLevel R κ) (P : DirectedPoset R κ)
    (D : Diagram P.le SetCat) {a b : Σ p : P.P, D.obj p}
    (h : Quot.mk (ColimGen D) a = Quot.mk (ColimGen D) b) :
    DirRel P D a b := by
  let pred : setColimObj D → Prop :=
    Quot.lift (fun x => DirRel P D a x) (by
      intro x y ⟨hle, hmap⟩
      have hxy : DirRel P D x y :=
        ⟨y.1, hle, P.refl y.1, by rw [D.map_refl y.1 (P.refl y.1)]; exact hmap⟩
      have hyx : DirRel P D y x := by
        rcases hxy with ⟨r, hx, hy, he⟩
        exact ⟨r, hy, hx, he.symm⟩
      exact propext ⟨fun hax => dirRel_trans hFin P D hax hxy,
                     fun hay => dirRel_trans hFin P D hay hyx⟩)
  have ha : pred (Quot.mk (ColimGen D) a) :=
    ⟨a.1, P.refl a.1, P.refl a.1, rfl⟩
  rw [h] at ha
  exact ha

private lemma list_upper_exists {R : RegSystem} {κ : R.Level}
    (hFin : IsFinitaryLevel R κ) (P : DirectedPoset R κ)
    {I : Type 0} (PropAt : I → P.P → Prop)
    (hMono : ∀ (i : I) {p q : P.P}, P.le p q → PropAt i p → PropAt i q) :
    ∀ l : List I, (∀ i ∈ l, ∃ p : P.P, PropAt i p) →
      ∃ u : P.P, ∀ i ∈ l, PropAt i u
  | [], _ => by
      rcases directed_nonempty hFin P with ⟨u⟩
      exact ⟨u, fun _ hi => False.elim (List.not_mem_nil hi)⟩
  | a :: rest, h => by
      rcases h a List.mem_cons_self with ⟨pa, hpa⟩
      rcases list_upper_exists hFin P PropAt hMono rest
        (fun i hi => h i (List.mem_cons_of_mem a hi)) with ⟨pr, hpr⟩
      rcases directed_upper_two hFin P pa pr with ⟨u, h1, h2⟩
      refine ⟨u, fun i hi => ?_⟩
      cases hi with
      | head => exact hMono a h1 hpa
      | tail _ ht => exact hMono i h2 (hpr i ht)

private lemma pshColim_of_sheaves_isSheaf {R : RegSystem} {κ : R.Level}
    {C : Cat.{0}} {J : GrothendieckTopology C}
    (hFin : IsFinitaryLevel R κ) (hSite : IsFinitarySite J)
    (P : DirectedPoset R κ) (D : Diagram P.le (ShCat J)) :
    IsSheaf J (pshColimObj (mapDiagram (shIncl J) D)) := by
  let DP := mapDiagram (shIncl J) D
  let L := pshColimObj DP
  intro c S hS x
  rcases hSite c S hS with ⟨⟨arrows, harrows⟩, ⟨pairs, hpairs⟩⟩
  let Arrow := Σ d : C.Obj, { f : C.Hom d c // S.mem f }
  have hLift : ∀ a : Arrow, a ∈ arrows →
      ∃ p : P.P, ∃ y : (D.obj p).1.obj a.1,
        Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨p, y⟩ = x.elem a.2.1 a.2.2 := by
    intro a _
    refine Quot.inductionOn
      (motive := fun q => ∃ p : P.P, ∃ y : (D.obj p).1.obj a.1,
        Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨p, y⟩ = q)
      (x.elem a.2.1 a.2.2) (fun s => ⟨s.1, s.2, rfl⟩)
  have hLiftMono : ∀ (a : Arrow) {p q : P.P}, P.le p q →
      (∃ y : (D.obj p).1.obj a.1,
        Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨p, y⟩ = x.elem a.2.1 a.2.2) →
      (∃ y : (D.obj q).1.obj a.1,
        Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨q, y⟩ = x.elem a.2.1 a.2.2) := by
    intro a p q hpq ⟨y, hy⟩
    refine ⟨(D.map hpq).app a.1 y, ?_⟩
    have hq : Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨p, y⟩ =
        Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨q, (D.map hpq).app a.1 y⟩ :=
      Quot.sound ⟨hpq, rfl⟩
    exact hq.symm.trans hy
  rcases list_upper_exists hFin P
    (fun (a : Arrow) (p : P.P) => ∃ y : (D.obj p).1.obj a.1,
      Quot.mk (ColimGen (mapDiagram (evalFunctor C a.1) DP)) ⟨p, y⟩ = x.elem a.2.1 a.2.2)
    hLiftMono arrows hLift with ⟨p0, hp0⟩
  let z0 : ∀ {d : C.Obj} (f : C.Hom d c) (hf : S.mem f), (D.obj p0).1.obj d :=
    fun {d} f hf => Classical.choose (hp0 ⟨d, ⟨f, hf⟩⟩ (harrows f hf))
  have hz0_eq : ∀ {d : C.Obj} (f : C.Hom d c) (hf : S.mem f),
      Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p0, z0 f hf⟩ = x.elem f hf :=
    fun {d} f hf => Classical.choose_spec (hp0 ⟨d, ⟨f, hf⟩⟩ (harrows f hf))
  let Pair := Σ d : C.Obj, Σ e : C.Obj, { f : C.Hom d c // S.mem f } × C.Hom e d
  have hPair : ∀ pr : Pair, pr ∈ pairs →
      ∃ p : P.P, ∃ hp : P.le p0 p,
        (D.obj p).1.map pr.2.2.2 ((D.map hp).app pr.1 (z0 pr.2.2.1.1 pr.2.2.1.2)) =
        (D.map hp).app pr.2.1 (z0 (C.comp pr.2.2.1.1 pr.2.2.2) (S.precomp pr.2.2.2 pr.2.2.1.2)) := by
    intro pr _
    rcases pr with ⟨d, e, ⟨f, hf⟩, g⟩
    have hqEq : Quot.mk (ColimGen (mapDiagram (evalFunctor C e) DP))
          ⟨p0, (D.obj p0).1.map g (z0 f hf)⟩ =
        Quot.mk (ColimGen (mapDiagram (evalFunctor C e) DP))
          ⟨p0, z0 (C.comp f g) (S.precomp g hf)⟩ := by
      have h1 : L.map g (Quot.mk _ ⟨p0, z0 f hf⟩) = L.map g (x.elem f hf) :=
        congrArg (L.map g) (hz0_eq f hf)
      have h2 : L.map g (x.elem f hf) = x.elem (C.comp f g) (S.precomp g hf) :=
        x.compat f hf g
      exact h1.trans (h2.trans (hz0_eq (C.comp f g) (S.precomp g hf)).symm)
    rcases dirRel_eq_quot hFin P (mapDiagram (evalFunctor C e) DP) hqEq with ⟨r, hr1, _, heq⟩
    refine ⟨r, hr1, ?_⟩
    dsimp only [mapDiagram, evalFunctor, DP, shIncl] at heq
    rw [(D.map hr1).naturality g (z0 f hf)]
    exact heq
  have hPairMono : ∀ (pr : Pair) {p q : P.P}, P.le p q →
      (∃ hp : P.le p0 p,
        (D.obj p).1.map pr.2.2.2 ((D.map hp).app pr.1 (z0 pr.2.2.1.1 pr.2.2.1.2)) =
        (D.map hp).app pr.2.1 (z0 (C.comp pr.2.2.1.1 pr.2.2.2) (S.precomp pr.2.2.2 pr.2.2.1.2))) →
      (∃ hq : P.le p0 q,
        (D.obj q).1.map pr.2.2.2 ((D.map hq).app pr.1 (z0 pr.2.2.1.1 pr.2.2.1.2)) =
        (D.map hq).app pr.2.1 (z0 (C.comp pr.2.2.1.1 pr.2.2.2) (S.precomp pr.2.2.2 pr.2.2.1.2))) := by
    intro pr p q hpq ⟨hp, hcompat⟩
    rcases pr with ⟨d, e, ⟨f, hf⟩, g⟩
    refine ⟨P.trans hp hpq, ?_⟩
    have htr1 := congrArg (fun k => k.app d (z0 f hf)) (D.map_trans hp hpq (P.trans hp hpq))
    have htr2 := congrArg (fun k => k.app e (z0 (C.comp f g) (S.precomp g hf)))
      (D.map_trans hp hpq (P.trans hp hpq))
    dsimp only [ShCat] at htr1 htr2
    rw [← htr1, ← htr2, (D.map hpq).naturality g, hcompat]
  rcases list_upper_exists hFin P
    (fun (pr : Pair) (p : P.P) => ∃ hp : P.le p0 p,
      (D.obj p).1.map pr.2.2.2 ((D.map hp).app pr.1 (z0 pr.2.2.1.1 pr.2.2.1.2)) =
      (D.map hp).app pr.2.1 (z0 (C.comp pr.2.2.1.1 pr.2.2.2) (S.precomp pr.2.2.2 pr.2.2.1.2)))
    hPairMono pairs hPair with ⟨p1, hp1⟩
  rcases directed_upper_two hFin P p0 p1 with ⟨p2, hp02, hp12⟩
  let mf : MatchingFamily S (D.obj p2).1 :=
    { elem := fun {d} f hf => (D.map hp02).app d (z0 f hf)
      compat := fun {d e} f hf g => by
        rcases hp1 ⟨d, e, ⟨f, hf⟩, g⟩ (hpairs f hf g) with ⟨hp01, hcompat⟩
        have htr1 := congrArg (fun k => k.app d (z0 f hf)) (D.map_trans hp01 hp12 hp02)
        have htr2 := congrArg (fun k => k.app e (z0 (C.comp f g) (S.precomp g hf)))
          (D.map_trans hp01 hp12 hp02)
        dsimp only [ShCat] at htr1 htr2
        rw [← htr1, ← htr2, (D.map hp12).naturality g, hcompat] }
  rcases (D.obj p2).2 c S hS mf with ⟨a2, ha2_fac, _⟩
  refine ⟨Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨p2, a2⟩, ?_, ?_⟩
  · intro d f hf
    change Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p2, (D.obj p2).1.map f a2⟩ =
      x.elem f hf
    rw [ha2_fac f hf]
    have hstep : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p0, z0 f hf⟩ =
        Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p2, (D.map hp02).app d (z0 f hf)⟩ :=
      Quot.sound ⟨hp02, rfl⟩
    exact hstep.symm.trans (hz0_eq f hf)
  · intro a'
    refine Quot.inductionOn
      (motive := fun q =>
        (∀ {d : C.Obj} (f : C.Hom d c) (hf : S.mem f), L.map f q = x.elem f hf) →
        q = Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨p2, a2⟩)
      a' (fun s ha' => ?_)
    rcases directed_upper_two hFin P s.1 p2 with ⟨q0, hsq0, hp2q0⟩
    let b1 : (D.obj q0).1.obj c := (D.map hsq0).app c s.2
    let b2 : (D.obj q0).1.obj c := (D.map hp2q0).app c a2
    have hArrowEq : ∀ ar : Arrow, ar ∈ arrows →
        ∃ q : P.P, ∃ hq : P.le q0 q,
          (D.obj q).1.map ar.2.1 ((D.map hq).app c b1) =
          (D.obj q).1.map ar.2.1 ((D.map hq).app c b2) := by
      intro ar _
      rcases ar with ⟨d, ⟨f, hf⟩⟩
      have hq1 : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨q0, (D.obj q0).1.map f b1⟩ =
          x.elem f hf := by
        have h1 : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨s.1, (D.obj s.1).1.map f s.2⟩ =
            Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨q0, (D.obj q0).1.map f b1⟩ := by
          apply Quot.sound
          refine ⟨hsq0, ?_⟩
          exact ((D.map hsq0).naturality f s.2).symm
        exact h1.symm.trans (ha' f hf)
      have hq2 : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨q0, (D.obj q0).1.map f b2⟩ =
          x.elem f hf := by
        have h2 : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p2, (D.obj p2).1.map f a2⟩ =
            Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨q0, (D.obj q0).1.map f b2⟩ := by
          apply Quot.sound
          refine ⟨hp2q0, ?_⟩
          exact ((D.map hp2q0).naturality f a2).symm
        have h3 : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p2, (D.obj p2).1.map f a2⟩ =
            x.elem f hf := by
          rw [ha2_fac f hf]
          have hstep : Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p0, z0 f hf⟩ =
              Quot.mk (ColimGen (mapDiagram (evalFunctor C d) DP)) ⟨p2, (D.map hp02).app d (z0 f hf)⟩ :=
            Quot.sound ⟨hp02, rfl⟩
          exact hstep.symm.trans (hz0_eq f hf)
        exact h2.symm.trans h3
      rcases dirRel_eq_quot hFin P (mapDiagram (evalFunctor C d) DP) (hq1.trans hq2.symm) with
        ⟨r, hr1, _, heq⟩
      refine ⟨r, hr1, ?_⟩
      dsimp only [mapDiagram, evalFunctor, DP, shIncl] at heq
      rw [(D.map hr1).naturality f b1, (D.map hr1).naturality f b2]
      exact heq
    have hArrowMono : ∀ (ar : Arrow) {p q : P.P}, P.le p q →
        (∃ hp : P.le q0 p,
          (D.obj p).1.map ar.2.1 ((D.map hp).app c b1) =
          (D.obj p).1.map ar.2.1 ((D.map hp).app c b2)) →
        (∃ hq : P.le q0 q,
          (D.obj q).1.map ar.2.1 ((D.map hq).app c b1) =
          (D.obj q).1.map ar.2.1 ((D.map hq).app c b2)) := by
      intro ar p q hpq ⟨hp, heq⟩
      rcases ar with ⟨d, ⟨f, hf⟩⟩
      refine ⟨P.trans hp hpq, ?_⟩
      have ht1 := congrArg (fun k => k.app c b1) (D.map_trans hp hpq (P.trans hp hpq))
      have ht2 := congrArg (fun k => k.app c b2) (D.map_trans hp hpq (P.trans hp hpq))
      dsimp only [ShCat] at ht1 ht2
      rw [← ht1, ← ht2, (D.map hpq).naturality f, (D.map hpq).naturality f, heq]
    rcases list_upper_exists hFin P
      (fun (ar : Arrow) (p : P.P) => ∃ hp : P.le q0 p,
        (D.obj p).1.map ar.2.1 ((D.map hp).app c b1) =
        (D.obj p).1.map ar.2.1 ((D.map hp).app c b2))
      hArrowMono arrows hArrowEq with ⟨q1, hq1⟩
    rcases directed_upper_two hFin P q0 q1 with ⟨q2, hq02, hq12⟩
    let c1 : (D.obj q2).1.obj c := (D.map hq02).app c b1
    let c2 : (D.obj q2).1.obj c := (D.map hq02).app c b2
    let mf2 : MatchingFamily S (D.obj q2).1 :=
      { elem := fun {d} f _ => (D.obj q2).1.map f c2
        compat := fun {d e} f _ g => ((D.obj q2).1.map_comp f g c2).symm }
    rcases (D.obj q2).2 c S hS mf2 with ⟨am, _, ham_uniq⟩
    have hc2_am : c2 = am := ham_uniq c2 (fun _ _ => rfl)
    have hc1_am : c1 = am := ham_uniq c1 (fun {d} f hf => by
      rcases hq1 ⟨d, ⟨f, hf⟩⟩ (harrows f hf) with ⟨hq01, heq⟩
      have ht1 := congrArg (fun k => k.app c b1) (D.map_trans hq01 hq12 hq02)
      have ht2 := congrArg (fun k => k.app c b2) (D.map_trans hq01 hq12 hq02)
      dsimp only [ShCat] at ht1 ht2
      dsimp only [c1, c2, mf2]
      rw [← ht1, ← ht2, (D.map hq12).naturality f, (D.map hq12).naturality f, heq])
    have hc12 : c1 = c2 := hc1_am.trans hc2_am.symm
    have hq_s : Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) s =
        Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q2, c1⟩ := by
      have h1 : Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) s =
          Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q0, b1⟩ :=
        Quot.sound ⟨hsq0, rfl⟩
      have h2 : Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q0, b1⟩ =
          Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q2, c1⟩ :=
        Quot.sound ⟨hq02, rfl⟩
      exact h1.trans h2
    have hq_a2 : Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨p2, a2⟩ =
        Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q2, c2⟩ := by
      have h1 : Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨p2, a2⟩ =
          Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q0, b2⟩ :=
        Quot.sound ⟨hp2q0, rfl⟩
      have h2 : Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q0, b2⟩ =
          Quot.mk (ColimGen (mapDiagram (evalFunctor C c) DP)) ⟨q2, c2⟩ :=
        Quot.sound ⟨hq02, rfl⟩
      exact h1.trans h2
    rw [hq_s, hc12, ← hq_a2]

private lemma finitary_shIncl_preserves_directed
    (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
    (hFin : IsFinitaryLevel R κ) (hSite : IsFinitarySite J) :
    PreservesDirectedColimits R κ (shIncl J) := by
  intro P D L coc hcoc
  let DP := mapDiagram (shIncl J) D
  let Lsh : (ShCat J).Obj := ⟨pshColimObj DP, pshColim_of_sheaves_isSheaf hFin hSite P D⟩
  let cocSh : Cocone D Lsh :=
    { leg := fun p => (pshColimCocone DP).leg p
      comm := fun h => (pshColimCocone DP).comm h }
  have hcocSh : IsColimit cocSh := fun Z c' =>
    pshColim_isColimit DP Z.1 (mapCocone (shIncl J) c')
  rcases hcocSh L coc with ⟨f, hf, _⟩
  rcases hcoc Lsh cocSh with ⟨g, hg, _⟩
  have hfg : (PShCat C).comp f g = (PShCat C).id L.1 := by
    rcases hcoc L coc with ⟨idL, _, hid_uniq⟩
    have h1 : (ShCat J).comp f g = idL := hid_uniq _ (fun p => by
      have hstep : (ShCat J).comp ((ShCat J).comp f g) (coc.leg p) =
          (ShCat J).comp f ((ShCat J).comp g (coc.leg p)) := rfl
      rw [hstep, hg p, hf p])
    have h2 : (ShCat J).id L = idL := hid_uniq _ (fun p => (ShCat J).id_comp _)
    exact h1.trans h2.symm
  have hgf : (PShCat C).comp g f = (PShCat C).id (pshColimObj DP) := by
    rcases hcocSh Lsh cocSh with ⟨idC, _, hid_uniq⟩
    have h1 : (ShCat J).comp g f = idC := hid_uniq _ (fun p => by
      have hstep : (ShCat J).comp ((ShCat J).comp g f) (cocSh.leg p) =
          (ShCat J).comp g ((ShCat J).comp f (cocSh.leg p)) := rfl
      rw [hstep, hf p, hg p])
    have h2 : (ShCat J).id Lsh = idC := hid_uniq _ (fun p => (ShCat J).id_comp _)
    exact h1.trans h2.symm
  exact colimit_of_cocone_iso (c₁ := pshColimCocone DP) f g hfg hgf (fun p => hf p) (pshColim_isColimit DP)

private lemma finitary_topos_inherits_vp_sub
    (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
    (a : Functor (PShCat C) (ShCat J))
    (hFin : IsFinitaryLevel R κ) (hSite : IsFinitarySite J)
    (adj : Adjunction a (shIncl J))
    (hExt : HasFiniteObjects C ∨ HasCollection R)
    (hVP : VP_Sub R SetCat) :
    VP_Sub R (ShCat J) := by
  have hPSh : VP_Sub R (PShCat C) := by
    cases hExt with
    | inl hFinObj => exact finite_psh_inherits_vp_sub R C hFinObj hVP
    | inr hColl => exact collection_psh_inherits_vp_sub R C hColl hVP
  let reflSub : ReflectiveSubcat (ShCat J) (PShCat C) :=
    { refl := a
      incl := shIncl J
      adj := adj
      full := fun g => ⟨g, rfl⟩
      faithful := fun _ _ h => h }
  exact reflective_inherits_vp_sub R (ShCat J) (PShCat C) reflSub
    ⟨κ, finitary_shIncl_preserves_directed R κ C J hFin hSite⟩ hPSh

/-! ### Part 4: Classical Rigid-Family VP Inheritance -/

private lemma full_inherits_vp_rig (E B : Cat.{1}) (i : Functor E B) (I : Type 1)
    (hFull : IsFull i) (hVP : VP_Rig_For B I) :
    VP_Rig_For E I := by
  intro X hRig
  apply hVP (fun k => i.obj (X k))
  intro k₁ k₂ hne g
  rcases hFull g with ⟨f, _⟩
  exact hRig k₁ k₂ hne f

/-! ### Part 5: Non-Vacuity & Sharpness (`FinRegSystem` and `Sh(ArrowCat, DenseTop)`) -/

private def FinRegSystem : RegSystem where
  Level := PUnit.{2}
  le := fun _ _ => True
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  Small := fun _ I => ∃ l : List I, ∀ i : I, i ∈ l
  le_small := fun _ _ h => h
  upper := fun _ _ => ⟨PUnit.unit, trivial, trivial⟩

private lemma finReg_isFinitary : IsFinitaryLevel FinRegSystem PUnit.unit :=
  fun n => ⟨List.finRange n, fun i => List.mem_finRange i⟩

private def ArrowHom (a b : Bool) : Type 0 :=
  PLift (a = false ∨ b = true)

private lemma arrowHom_ext {a b : Bool} (f g : ArrowHom a b) : f = g := by
  cases f; cases g; rfl

private def ArrowCat : Cat.{0} where
  Obj := Bool
  Hom := ArrowHom
  id := fun b => match b with
    | false => ⟨Or.inl rfl⟩
    | true => ⟨Or.inr rfl⟩
  comp := fun {a b c} g f =>
    match a, b, c with
    | false, _, _ => ⟨Or.inl rfl⟩
    | true, _, true => ⟨Or.inr rfl⟩
    | true, false, false => False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
    | true, true, false => False.elim (by cases g.down with | inl h => cases h | inr h => cases h)
  id_comp := fun _ => arrowHom_ext _ _
  comp_id := fun _ => arrowHom_ext _ _
  assoc := fun _ _ _ => arrowHom_ext _ _

private def arrFromFalse (c : Bool) : ArrowCat.Hom false c :=
  ⟨Or.inl rfl⟩

private def DenseTop : GrothendieckTopology ArrowCat where
  covers := fun c S => S.mem (arrFromFalse c)
  max_covers := fun _ => trivial
  stable := fun {c d} S h hS => by
    have heq : ArrowCat.comp h (arrFromFalse d) = arrFromFalse c := arrowHom_ext _ _
    change S.mem (ArrowCat.comp h (arrFromFalse d))
    rw [heq]
    exact hS
  trans := fun {c} S T hS hT => by
    have h1 := hT (arrFromFalse c) hS
    have heq : ArrowCat.comp (arrFromFalse c) (arrFromFalse false) = arrFromFalse c :=
      arrowHom_ext _ _
    change T.mem (ArrowCat.comp (arrFromFalse c) (arrFromFalse false)) at h1
    rw [heq] at h1
    exact h1

private lemma arrowCat_finiteObjects : HasFiniteObjects ArrowCat :=
  ⟨[false, true], fun b => by
    cases b with
    | false => exact List.mem_cons_self
    | true => exact List.mem_cons_of_mem false List.mem_cons_self⟩

private lemma denseTop_isFinitary : IsFinitarySite DenseTop := by
  intro c S hS
  let f0 : { f : ArrowCat.Hom false c // S.mem f } := ⟨arrFromFalse c, hS⟩
  constructor
  · cases c with
    | false =>
        refine ⟨[⟨false, f0⟩], fun {d} f hf => ?_⟩
        cases d with
        | false =>
            have heq : f = arrFromFalse false := arrowHom_ext _ _
            subst heq
            exact List.mem_cons_self
        | true =>
            exact False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
    | true =>
        by_cases ht : S.mem (ArrowCat.id true)
        · refine ⟨[⟨false, f0⟩, ⟨true, ⟨ArrowCat.id true, ht⟩⟩], fun {d} f hf => ?_⟩
          cases d with
          | false =>
              have heq : f = arrFromFalse true := arrowHom_ext _ _
              subst heq
              exact List.mem_cons_self
          | true =>
              have heq : f = ArrowCat.id true := arrowHom_ext _ _
              subst heq
              exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine ⟨[⟨false, f0⟩], fun {d} f hf => ?_⟩
          cases d with
          | false =>
              have heq : f = arrFromFalse true := arrowHom_ext _ _
              subst heq
              exact List.mem_cons_self
          | true =>
              have heq : f = ArrowCat.id true := arrowHom_ext _ _
              subst heq
              exact False.elim (ht hf)
  · cases c with
    | false =>
        refine ⟨[⟨false, false, f0, ArrowCat.id false⟩], fun {d e} f hf g => ?_⟩
        cases d with
        | true => exact False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
        | false =>
          cases e with
          | true => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h)
          | false =>
            have hf' : f = arrFromFalse false := arrowHom_ext _ _
            have hg' : g = ArrowCat.id false := arrowHom_ext _ _
            subst hf'; subst hg'
            exact List.mem_cons_self
    | true =>
        by_cases ht : S.mem (ArrowCat.id true)
        · let f1 : { f : ArrowCat.Hom true true // S.mem f } := ⟨ArrowCat.id true, ht⟩
          refine ⟨[⟨false, false, f0, ArrowCat.id false⟩,
                   ⟨true, false, f1, arrFromFalse true⟩,
                   ⟨true, true, f1, ArrowCat.id true⟩], fun {d e} f hf g => ?_⟩
          cases d with
          | false =>
            cases e with
            | true => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h)
            | false =>
              have hf' : f = arrFromFalse true := arrowHom_ext _ _
              have hg' : g = ArrowCat.id false := arrowHom_ext _ _
              subst hf'; subst hg'
              exact List.mem_cons_self
          | true =>
            have hf' : f = ArrowCat.id true := arrowHom_ext _ _
            subst hf'
            cases e with
            | false =>
              have hg' : g = arrFromFalse true := arrowHom_ext _ _
              subst hg'
              exact List.mem_cons_of_mem _ List.mem_cons_self
            | true =>
              have hg' : g = ArrowCat.id true := arrowHom_ext _ _
              subst hg'
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · refine ⟨[⟨false, false, f0, ArrowCat.id false⟩], fun {d e} f hf g => ?_⟩
          cases d with
          | true =>
            have hf' : f = ArrowCat.id true := arrowHom_ext _ _
            subst hf'
            exact False.elim (ht hf)
          | false =>
            cases e with
            | true => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h)
            | false =>
              have hf' : f = arrFromFalse true := arrowHom_ext _ _
              have hg' : g = ArrowCat.id false := arrowHom_ext _ _
              subst hf'; subst hg'
              exact List.mem_cons_self

private def constArrowPSh (X : Type 0) : Presheaf ArrowCat where
  obj := fun _ => X
  map := fun _ x => x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

private lemma constArrowPSh_isSheaf (X : Type 0) : IsSheaf DenseTop (constArrowPSh X) := by
  intro c S hS x
  refine ⟨x.elem (d := false) (arrFromFalse c) hS, ?_, ?_⟩
  · intro d f hf
    have hcomp := x.compat f hf (arrFromFalse d)
    have heq : ArrowCat.comp f (arrFromFalse d) = arrFromFalse c := arrowHom_ext _ _
    dsimp only [constArrowPSh] at hcomp ⊢
    rw [hcomp]
    cases heq
    rfl
  · intro a' ha'
    exact ha' (d := false) (arrFromFalse c) hS

private def denseSheafify : Functor (PShCat ArrowCat) (ShCat DenseTop) where
  obj := fun P => ⟨constArrowPSh (P.obj false), constArrowPSh_isSheaf (P.obj false)⟩
  map := fun α =>
    { app := fun _ x => α.app false x
      naturality := fun _ _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def denseMinSieve : Sieve ArrowCat true where
  mem := fun {d} _ => d = false
  precomp := fun {d e} {f} g hd => by
    cases d with
    | true => cases hd
    | false =>
      cases e with
      | false => rfl
      | true => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h)

private lemma denseSheaf_bijective (Q : (ShCat DenseTop).Obj) :
    ∀ x : Q.1.obj false,
      ∃ y : Q.1.obj true,
        Q.1.map (arrFromFalse true) y = x ∧
        ∀ y' : Q.1.obj true, Q.1.map (arrFromFalse true) y' = x → y' = y := by
  intro x
  let mf : MatchingFamily denseMinSieve Q.1 :=
    { elem := fun {d} =>
        match d with
        | false => fun _ _ => x
        | true => fun _ hd => False.elim (Bool.noConfusion hd)
      compat := fun {d e} _ hd g => by
        cases d with
        | true => cases hd
        | false =>
          cases e with
          | true => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h)
          | false =>
            have hg : g = ArrowCat.id false := arrowHom_ext _ _
            subst hg
            exact Q.1.map_id false x }
  rcases Q.2 true denseMinSieve rfl mf with ⟨y, hy_fac, hy_uniq⟩
  refine ⟨y, hy_fac (arrFromFalse true) rfl, ?_⟩
  intro y' hy'
  apply hy_uniq y'
  intro d f hd
  cases d with
  | true => cases hd
  | false =>
    have hf : f = arrFromFalse true := arrowHom_ext _ _
    subst hf
    exact hy'

private noncomputable def denseSheafAdj : Adjunction denseSheafify (shIncl DenseTop) where
  toRight := fun {P Q} α =>
    { app := fun c =>
        match c with
        | false => fun x => α.app false x
        | true => fun y => α.app true (P.map (arrFromFalse true) y)
      naturality := fun {X Y} f y => by
        dsimp only [shIncl]
        cases X with
        | false =>
          cases Y with
          | false =>
            have hf : f = ArrowCat.id false := arrowHom_ext _ _
            subst hf
            exact (Q.1.map_id false (α.app false y)).trans (congrArg (α.app false) (P.map_id false y).symm)
          | true =>
            have hf : f = arrFromFalse true := arrowHom_ext _ _
            subst hf
            exact α.naturality (arrFromFalse true) (P.map (arrFromFalse true) y)
        | true =>
          cases Y with
          | false =>
            exact False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
          | true =>
            have hf : f = ArrowCat.id true := arrowHom_ext _ _
            subst hf
            exact (Q.1.map_id true (α.app true (P.map (arrFromFalse true) y))).trans
              (congrArg (fun z => α.app true (P.map (arrFromFalse true) z)) (P.map_id true y).symm) }
  toLeft := fun {P Q} β =>
    { app := fun c =>
        match c with
        | false => fun x => β.app false x
        | true => fun x => Classical.choose (denseSheaf_bijective Q (β.app false x))
      naturality := fun {X Y} f y => by
        cases X with
        | false =>
          cases Y with
          | false =>
            have hf : f = ArrowCat.id false := arrowHom_ext _ _
            subst hf
            exact Q.1.map_id false (β.app false y)
          | true =>
            have hf : f = arrFromFalse true := arrowHom_ext _ _
            subst hf
            exact (Classical.choose_spec (denseSheaf_bijective Q (β.app false y))).1
        | true =>
          cases Y with
          | false =>
            exact False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
          | true =>
            have hf : f = ArrowCat.id true := arrowHom_ext _ _
            subst hf
            exact Q.1.map_id true _ }
  left_inv := fun {P Q} α => by
    apply pshHom_ext
    intro c x
    cases c with
    | false => rfl
    | true =>
      have hspec := Classical.choose_spec (denseSheaf_bijective Q (α.app false x))
      have hnat : Q.1.map (arrFromFalse true) (α.app true x) = α.app false x :=
        α.naturality (arrFromFalse true) x
      exact (hspec.2 (α.app true x) hnat).symm
  right_inv := fun {P Q} β => by
    apply pshHom_ext
    intro c y
    cases c with
    | false => rfl
    | true =>
      have hspec := Classical.choose_spec (denseSheaf_bijective Q (β.app false (P.map (arrFromFalse true) y)))
      have hnat : Q.1.map (arrFromFalse true) (β.app true y) =
          β.app false (P.map (arrFromFalse true) y) :=
        β.naturality (arrFromFalse true) y
      exact (hspec.2 (β.app true y) hnat).symm
  nat_right := fun {P Q Q'} k α => by
    apply pshHom_ext
    intro c y
    cases c <;> rfl
  nat_left := fun {P P' Q} h α => by
    apply pshHom_ext
    intro c y
    cases c with
    | false => rfl
    | true =>
      dsimp only [PShCat, denseSheafify]
      exact congrArg (α.app true) (h.naturality (arrFromFalse true) y).symm

private def nonSheafArrow : Presheaf ArrowCat where
  obj := fun c => match c with | false => PUnit | true => Bool
  map := fun {X Y} f y =>
    match X, Y with
    | false, _ => PUnit.unit
    | true, true => y
    | true, false => False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
  map_id := fun X y => by cases X <;> rfl
  map_comp := fun {X Y Z} g f z => by
    cases X with
    | false => rfl
    | true =>
      cases Y with
      | false => exact False.elim (by cases f.down with | inl h => cases h | inr h => cases h)
      | true =>
        cases Z with
        | false => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h)
        | true => rfl

private lemma nonSheafArrow_not_sheaf : ¬ IsSheaf DenseTop nonSheafArrow := by
  intro hsh
  let mf : MatchingFamily denseMinSieve nonSheafArrow :=
    { elem := fun {d} =>
        match d with
        | false => fun _ _ => PUnit.unit
        | true => fun _ hd => False.elim (Bool.noConfusion hd)
      compat := fun {d e} _ hd g => by
        cases d with
        | true => cases hd
        | false =>
          cases e with
          | false => rfl
          | true => exact False.elim (by cases g.down with | inl h => cases h | inr h => cases h) }
  rcases hsh true denseMinSieve rfl mf with ⟨a, _, ha_uniq⟩
  have ht : true = a := ha_uniq true (fun {d} _ hd => by cases d with | true => cases hd | false => rfl)
  have hf : false = a := ha_uniq false (fun {d} _ hd => by cases d with | true => cases hd | false => rfl)
  have htf : true = false := ht.trans hf.symm
  cases htf

theorem OMA.solution : type_of% @OMA.S_mo_456482.main := by
  refine ⟨reflective_inherits_vp_sub,
          ⟨psh_mono_iff, finite_psh_inherits_vp_sub, collection_psh_inherits_vp_sub⟩,
          ⟨finitary_shIncl_preserves_directed, finitary_topos_inherits_vp_sub⟩,
          full_inherits_vp_rig, ?_⟩
  exact ⟨FinRegSystem, PUnit.unit, ArrowCat, DenseTop, denseSheafify,
         finReg_isFinitary, arrowCat_finiteObjects, denseTop_isFinitary,
         ⟨denseSheafAdj, finitary_shIncl_preserves_directed FinRegSystem PUnit.unit ArrowCat
           DenseTop finReg_isFinitary denseTop_isFinitary⟩,
         nonSheafArrow, nonSheafArrow_not_sheaf⟩
