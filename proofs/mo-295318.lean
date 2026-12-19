import OMAStatements.S_mo_295318

/-!
# Proof of MathOverflow 295318: Double-categorical refinement of the twisted arrow category

We construct the lifting property and all six nerve clauses of `OMA.S_mo_295318.main` constructively (pure
`Mathlib.Init`, zero `Classical.choice`):
1. General combinators for `TypeEquiv`, `SimplicialIso`, `BisimplicialIso`, and
   the diagonal functor `diagIso`.
2. Extensionality lemmas for `Simplex`, `RelCell`, `TTwVHom`, `TTwHHom`, and
   `DoubleGrid (TTwDoubleCat F G)`.
3. The bisimplicial isomorphism `NN(TTw(F, G)) ~= N_rel(F, G)`.
4. The bisimplicial isomorphism `N_rel(Id_C, Id_C) ~= N_join(C)`.
5. The simplicial isomorphism `d(N_rel(F, G)) ~= N(Tw(F, G))`.
6. The constructive threshold bijection `Simplex WalkingArrowCat N ~= Fin (N + 2)`,
   yielding `|NN(TTw(2))([m], [n])| = m + n + 3` and `|N(Tw(2))_k| = 2k + 3`.
-/


open OMA.S_mo_295318

/-! ## Section 1: Equivalence & Isomorphism Combinators -/

private def equivSymm {α β : Type} (e : TypeEquiv α β) : TypeEquiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def equivComp {α β γ : Type} (e₁ : TypeEquiv α β) (e₂ : TypeEquiv β γ) :
    TypeEquiv α γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by rw [e₁.right_inv, e₂.right_inv]

private def simpIsoSymm {X Y : SimplicialSet} (e : SimplicialIso X Y) :
    SimplicialIso Y X where
  level n := equivSymm (e.level n)
  natural α y := by
    have h := e.natural α ((e.level _).invFun y)
    rw [(e.level _).right_inv] at h
    calc (e.level _).invFun (Y.map α y)
        = (e.level _).invFun ((e.level _).toFun (X.map α ((e.level _).invFun y))) := by
            rw [h]
      _ = X.map α ((e.level _).invFun y) := (e.level _).left_inv _

private def simpIsoComp {X Y Z : SimplicialSet}
    (e₁ : SimplicialIso X Y) (e₂ : SimplicialIso Y Z) : SimplicialIso X Z where
  level n := equivComp (e₁.level n) (e₂.level n)
  natural α x := by
    dsimp only [equivComp]
    rw [e₁.natural, e₂.natural]

private def bisimpIsoComp {X Y Z : BisimplicialSet}
    (e₁ : BisimplicialIso X Y) (e₂ : BisimplicialIso Y Z) : BisimplicialIso X Z where
  level m n := equivComp (e₁.level m n) (e₂.level m n)
  natural α β x := by
    dsimp only [equivComp]
    rw [e₁.natural, e₂.natural]

private def diagIso {X Y : BisimplicialSet} (e : BisimplicialIso X Y) :
    SimplicialIso (diagBisimp X) (diagBisimp Y) where
  level k := e.level k k
  natural α x := e.natural α α x

/-! ## Section 2: Extensionality Helpers -/

private theorem simplex_ext {C : SmallCat} {n : Nat} {s₁ s₂ : Simplex C n}
    (hobj : ∀ i, s₁.obj i = s₂.obj i)
    (hhom : ∀ i j hij, s₁.hom i j hij ≍ s₂.hom i j hij) : s₁ = s₂ := by
  cases s₁ with | mk obj₁ hom₁ id₁ comp₁ =>
  cases s₂ with | mk obj₂ hom₂ id₂ comp₂ =>
  have hobj_fn : obj₁ = obj₂ := funext hobj
  subst hobj_fn
  have hhom_fn : hom₁ = hom₂ := by
    funext i j hij
    exact eq_of_heq (hhom i j hij)
  subst hhom_fn
  rfl

private theorem relCell_ext {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} {c₁ c₂ : RelCell F G m n}
    (hl : c₁.left = c₂.left) (hr : c₁.right = c₂.right)
    (hb : c₁.bridge ≍ c₂.bridge) : c₁ = c₂ := by
  cases c₁; cases c₂
  dsimp only at hl hr hb
  subst hl; subst hr
  cases eq_of_heq hb
  rfl

private theorem twObj_ext {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x y : TwObj F G} (hd : x.d = y.d) (he : x.e = y.e) (hh : x.hom ≍ y.hom) :
    x = y := by
  cases x; cases y
  dsimp only at hd he hh
  subst hd; subst he
  cases eq_of_heq hh
  rfl

private theorem twHom_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₁ y₁ x₂ y₂ : TwObj F G} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f₁ : TwHom F G x₁ y₁) (f₂ : TwHom F G x₂ y₂)
    (hu : f₁.u ≍ f₂.u) (hv : f₁.v ≍ f₂.v) : f₁ ≍ f₂ := by
  cases hx; cases hy; cases f₁; cases f₂
  dsimp only at hu hv
  cases eq_of_heq hu; cases eq_of_heq hv
  exact HEq.rfl

private theorem twHom_eq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x y : TwObj F G} {f₁ f₂ : TwHom F G x y} (hu : f₁.u = f₂.u) (hv : f₁.v = f₂.v) :
    f₁ = f₂ := by
  cases f₁; cases f₂; dsimp only at hu hv; subst hu; subst hv; rfl

private theorem simplex_hom_heq {C : SmallCat} {n : Nat} (s : Simplex C n)
    {a₁ b₁ a₂ b₂ : Fin (n + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val) :
    s.hom a₁ b₁ h₁ ≍ s.hom a₂ b₂ h₂ := by
  cases ha; cases hb; exact HEq.rfl

private theorem cat_id_bridge {C : SmallCat} {a b : C.Obj} (f : C.Hom a b) :
    C.comp (C.id b) (C.comp f (C.id a)) = f := by
  rw [C.comp_id, C.id_comp]

private theorem cat_assoc_four {C : SmallCat} {a₀ a₁ b c d e : C.Obj}
    (g₂ : C.Hom d e) (g₁ : C.Hom c d) (f : C.Hom b c)
    (u₁ : C.Hom a₁ b) (u₂ : C.Hom a₀ a₁) :
    C.comp g₂ (C.comp (C.comp g₁ (C.comp f u₁)) u₂) =
    C.comp (C.comp g₂ g₁) (C.comp f (C.comp u₁ u₂)) := by
  rw [C.assoc, C.assoc, C.assoc]

private theorem ttwVHom_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₁ y₁ x₂ y₂ : TwObj F G}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (u₁ : TTwVHom F G x₁ y₁) (u₂ : TTwVHom F G x₂ y₂)
    (hu : u₁.u ≍ u₂.u) : u₁ ≍ u₂ := by
  cases hx; cases hy
  cases u₁; cases u₂
  dsimp only at hu
  cases eq_of_heq hu
  exact HEq.rfl

private theorem ttwHHom_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₁ y₁ x₂ y₂ : TwObj F G}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (v₁ : TTwHHom F G x₁ y₁) (v₂ : TTwHHom F G x₂ y₂)
    (hv : v₁.v ≍ v₂.v) : v₁ ≍ v₂ := by
  cases hx; cases hy
  cases v₁; cases v₂
  dsimp only at hv
  cases eq_of_heq hv
  exact HEq.rfl

private theorem ttwGrid_ext {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} {g₁ g₂ : DoubleGrid (TTwDoubleCat F G) m n}
    (hobj : ∀ i j, g₁.obj i j = g₂.obj i j)
    (hv : ∀ i₁ i₂ j hi, g₁.vHom i₁ i₂ j hi ≍ g₂.vHom i₁ i₂ j hi)
    (hh : ∀ i j₁ j₂ hj, g₁.hHom i j₁ j₂ hj ≍ g₂.hHom i j₁ j₂ hj) :
    g₁ = g₂ := by
  cases g₁ with | mk obj₁ v₁ vid₁ vcomp₁ h₁ hid₁ hcomp₁ sq₁ _ _ _ _ =>
  cases g₂ with | mk obj₂ v₂ vid₂ vcomp₂ h₂ hid₂ hcomp₂ sq₂ _ _ _ _ =>
  have hobj_fn : obj₁ = obj₂ := funext fun i => funext fun j => hobj i j
  subst hobj_fn
  have hv_fn : v₁ = v₂ := by
    funext i₁ i₂ j hi
    exact eq_of_heq (hv i₁ i₂ j hi)
  subst hv_fn
  have hh_fn : h₁ = h₂ := by
    funext i j₁ j₂ hj
    exact eq_of_heq (hh i j₁ j₂ hj)
  subst hh_fn
  have hsq_fn : sq₁ = sq₂ := by
    funext i₁ i₂ j₁ j₂ hi hj
    cases sq₁ i₁ i₂ j₁ j₂ hi hj
    cases sq₂ i₁ i₂ j₁ j₂ hi hj
    rfl
  subst hsq_fn
  rfl

private theorem castCod_heq {C : SmallCat} {a b₁ b₂ : C.Obj} (h : b₁ = b₂) (f : C.Hom a b₁) :
    castCod h f ≍ f := by
  cases h; exact HEq.rfl

private theorem castDom_heq {C : SmallCat} {a₁ a₂ b : C.Obj} (h : a₁ = a₂) (f : C.Hom a₁ b) :
    castDom h f ≍ f := by
  cases h; exact HEq.rfl

private theorem ttwSquare_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
    {t₁ t₂ : TTwHHom F G x₀₀ x₀₁} {b₁ b₂ : TTwHHom F G x₁₀ x₁₁}
    {l₁ l₂ : TTwVHom F G x₀₀ x₁₀} {r₁ r₂ : TTwVHom F G x₀₁ x₁₁}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (s₁ : TTwSquare t₁ b₁ l₁ r₁) (s₂ : TTwSquare t₂ b₂ l₂ r₂) : s₁ ≍ s₂ := by
  cases ht; cases hb; cases hl; cases hr; cases s₁; cases s₂; exact HEq.rfl

private theorem functor_map_heq {C D : SmallCat} (F : SmallFunctor C D)
    {a₁ b₁ a₂ b₂ : C.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f₁ : C.Hom a₁ b₁) (f₂ : C.Hom a₂ b₂) (hf : f₁ ≍ f₂) :
    F.map f₁ ≍ F.map f₂ := by
  cases ha; cases hb; cases eq_of_heq hf; exact HEq.rfl

private theorem comp_heq_of_heq {C : SmallCat} {a₁ b₁ c₁ a₂ b₂ c₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (g₁ : C.Hom b₁ c₁) (g₂ : C.Hom b₂ c₂) (f₁ : C.Hom a₁ b₁) (f₂ : C.Hom a₂ b₂)
    (hg : g₁ ≍ g₂) (hf : f₁ ≍ f₂) :
    C.comp g₁ f₁ ≍ C.comp g₂ f₂ := by
  cases ha; cases hb; cases hc; cases eq_of_heq hg; cases eq_of_heq hf; exact HEq.rfl

/-! ## Section 3: Bisimplicial Isomorphism `NN(TTw(F, G)) ~= N_rel(F, G)` -/

private def gridToRel {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (g : DoubleGrid (TTwDoubleCat F G) m n) : RelCell F G m n where
  left :=
    { obj i := (g.obj i ⟨0, Nat.zero_lt_succ n⟩).d
      hom i₁ i₂ hi := (g.vHom i₁ i₂ ⟨0, Nat.zero_lt_succ n⟩ hi).u
      hom_id i := congrArg TTwVHom.u (g.vHom_id i ⟨0, Nat.zero_lt_succ n⟩)
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ :=
        congrArg TTwVHom.u (g.vHom_comp i₁ i₂ i₃ ⟨0, Nat.zero_lt_succ n⟩ h₁₂ h₂₃) }
  right :=
    { obj j := (g.obj ⟨0, Nat.zero_lt_succ m⟩ j).e
      hom j₁ j₂ hj := (g.hHom ⟨0, Nat.zero_lt_succ m⟩ j₁ j₂ hj).v
      hom_id j := congrArg TTwHHom.v (g.hHom_id ⟨0, Nat.zero_lt_succ m⟩ j)
      hom_comp j₁ j₂ j₃ h₁₂ h₂₃ :=
        congrArg TTwHHom.v (g.hHom_comp ⟨0, Nat.zero_lt_succ m⟩ j₁ j₂ j₃ h₁₂ h₂₃) }
  bridge := (g.obj ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ n⟩).hom

private def relToGridObj {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (c : RelCell F G m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    TwObj F G where
  d := c.left.obj i
  e := c.right.obj j
  hom := C.comp (G.map (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)))
    (C.comp c.bridge (F.map (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ i (Nat.zero_le _))))

private def relToGrid {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (c : RelCell F G m n) : DoubleGrid (TTwDoubleCat F G) m n where
  obj := relToGridObj c
  vHom i₁ i₂ j hi :=
    { u := c.left.hom i₁ i₂ hi
      he := rfl
      comm := by
        dsimp only [relToGridObj, castCod]
        have hL := c.left.hom_comp ⟨0, Nat.zero_lt_succ m⟩ i₁ i₂ (Nat.zero_le _) hi
        have hF := F.map_comp
          (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ i₁ (Nat.zero_le _))
          (c.left.hom i₁ i₂ hi)
        rw [C.assoc, C.assoc]
        change C.comp (G.map _) (C.comp c.bridge (C.comp (F.map _) (F.map _))) = _
        rw [← hF]
        exact congrArg (fun u => C.comp (G.map _) (C.comp c.bridge (F.map u))) hL.symm }
  vHom_id i j := by
    simp only [TTwDoubleCat]; congr 1; exact c.left.hom_id i
  vHom_comp i₁ i₂ i₃ j h₁₂ h₂₃ := by
    simp only [TTwDoubleCat]; congr 1; exact c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃
  hHom i j₁ j₂ hj :=
    { v := c.right.hom j₁ j₂ hj
      hd := rfl
      comm := by
        dsimp only [relToGridObj, castDom]
        have hR := c.right.hom_comp ⟨0, Nat.zero_lt_succ n⟩ j₁ j₂ (Nat.zero_le _) hj
        have hG := G.map_comp
          (c.right.hom j₁ j₂ hj)
          (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ j₁ (Nat.zero_le _))
        rw [← C.assoc, ← hG, ← hR] }
  hHom_id i j := by
    simp only [TTwDoubleCat]; congr 1; exact c.right.hom_id j
  hHom_comp i j₁ j₂ j₃ h₁₂ h₂₃ := by
    simp only [TTwDoubleCat]; congr 1; exact c.right.hom_comp j₁ j₂ j₃ h₁₂ h₂₃
  sq i₁ i₂ j₁ j₂ hi hj := { hu := rfl, hv := rfl }
  sq_vId i j₁ j₂ hj :=
    ttwSquare_heq rfl rfl
      (by simp only [TTwDoubleCat]; congr 1; exact c.left.hom_id i)
      (by simp only [TTwDoubleCat]; congr 1; exact c.left.hom_id i) _ _
  sq_hId i₁ i₂ j hi :=
    ttwSquare_heq
      (by simp only [TTwDoubleCat]; congr 1; exact c.right.hom_id j)
      (by simp only [TTwDoubleCat]; congr 1; exact c.right.hom_id j) rfl rfl _ _
  sq_vComp i₁ i₂ i₃ j₁ j₂ h₁₂ h₂₃ hj :=
    ttwSquare_heq rfl rfl
      (by simp only [TTwDoubleCat]; congr 1; exact c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃)
      (by simp only [TTwDoubleCat]; congr 1; exact c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) _ _
  sq_hComp i₁ i₂ j₁ j₂ j₃ hi h₁₂ h₂₃ :=
    ttwSquare_heq
      (by simp only [TTwDoubleCat]; congr 1; exact c.right.hom_comp j₁ j₂ j₃ h₁₂ h₂₃)
      (by simp only [TTwDoubleCat]; congr 1; exact c.right.hom_comp j₁ j₂ j₃ h₁₂ h₂₃) rfl rfl _ _

/-- In a `TTw(F, G)` grid, `(i, j)`-entry equals the composite from `(0, 0)`. -/
private theorem grid_obj_eq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (g : DoubleGrid (TTwDoubleCat F G) m n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    relToGridObj (gridToRel g) i j = g.obj i j := by
  let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let w0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hsq := g.sq z0 i w0 j (Nat.zero_le i.val) (Nat.zero_le j.val)
  have hhd : (g.obj i j).d = (g.obj i w0).d := (g.hHom i w0 j (Nat.zero_le j.val)).hd
  have hhe : (g.obj i j).e = (g.obj z0 j).e := (g.vHom z0 i j (Nat.zero_le i.val)).he
  have hhe0 : (g.obj i w0).e = (g.obj z0 w0).e := (g.vHom z0 i w0 (Nat.zero_le i.val)).he
  have hhd0 : (g.obj z0 j).d = (g.obj z0 w0).d := (g.hHom z0 w0 j (Nat.zero_le j.val)).hd
  apply twObj_ext
  · exact hhd.symm
  · exact hhe.symm
  have hv_comm := (g.vHom z0 i w0 (Nat.zero_le i.val)).comm
  have hh_comm := (g.hHom i w0 j (Nat.zero_le j.val)).comm
  have hhv : (g.hHom i w0 j (Nat.zero_le j.val)).v ≍
      (g.hHom z0 w0 j (Nat.zero_le j.val)).v := by
    have h1 := hsq.hv
    have h2 := castDom_heq hhe0 (castCod hhe (g.hHom i w0 j (Nat.zero_le j.val)).v)
    have h3 := castCod_heq hhe (g.hHom i w0 j (Nat.zero_le j.val)).v
    exact h3.symm.trans (h2.symm.trans (heq_of_eq h1))
  have hv_heq : C.comp (g.obj z0 w0).hom (F.map (g.vHom z0 i w0 (Nat.zero_le i.val)).u) ≍
      (g.obj i w0).hom :=
    (heq_of_eq hv_comm).trans (castCod_heq (congrArg G.obj hhe0) (g.obj i w0).hom)
  have hh_heq : C.comp (G.map (g.hHom i w0 j (Nat.zero_le j.val)).v) (g.obj i w0).hom ≍
      (g.obj i j).hom :=
    (heq_of_eq hh_comm).trans (castDom_heq (congrArg F.obj hhd) (g.obj i j).hom)
  dsimp only [relToGridObj, gridToRel]
  have hGv : G.map (g.hHom z0 w0 j (Nat.zero_le j.val)).v ≍
      G.map (g.hHom i w0 j (Nat.zero_le j.val)).v :=
    functor_map_heq G hhe0.symm hhe.symm _ _ hhv.symm
  exact (comp_heq_of_heq rfl (congrArg G.obj hhe0.symm) (congrArg G.obj hhe.symm)
    _ _ _ _ hGv hv_heq).trans hh_heq

private theorem grid_rel_left_inv {C D E : SmallCat}
    {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (g : DoubleGrid (TTwDoubleCat F G) m n) :
    relToGrid (gridToRel g) = g := by
  let w0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  apply ttwGrid_ext
  · intro i j
    exact grid_obj_eq g i j
  · intro i₁ i₂ j hi
    apply ttwVHom_heq (grid_obj_eq g i₁ j) (grid_obj_eq g i₂ j)
    dsimp only [relToGrid, gridToRel]
    have hsq := g.sq i₁ i₂ w0 j hi (Nat.zero_le j.val)
    have h1 := hsq.hu
    have h2 := castDom_heq (g.hHom i₂ w0 j (Nat.zero_le j.val)).hd
      (castCod (g.hHom i₁ w0 j (Nat.zero_le j.val)).hd (g.vHom i₁ i₂ j hi).u)
    have h3 := castCod_heq (g.hHom i₁ w0 j (Nat.zero_le j.val)).hd (g.vHom i₁ i₂ j hi).u
    exact (heq_of_eq h1.symm).trans (h2.trans h3)
  · intro i j₁ j₂ hj
    apply ttwHHom_heq (grid_obj_eq g i j₁) (grid_obj_eq g i j₂)
    dsimp only [relToGrid, gridToRel]
    have hsq := g.sq z0 i j₁ j₂ (Nat.zero_le i.val) hj
    have h1 := hsq.hv
    have h2 := castDom_heq (g.vHom z0 i j₁ (Nat.zero_le i.val)).he
      (castCod (g.vHom z0 i j₂ (Nat.zero_le i.val)).he (g.hHom i j₁ j₂ hj).v)
    have h3 := castCod_heq (g.vHom z0 i j₂ (Nat.zero_le i.val)).he (g.hHom i j₁ j₂ hj).v
    exact (heq_of_eq h1.symm).trans (h2.trans h3)

private theorem grid_rel_right_inv {C D E : SmallCat}
    {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (c : RelCell F G m n) :
    gridToRel (relToGrid c) = c := by
  apply relCell_ext
  · apply simplex_ext
    · intro i; rfl
    · intro i₁ i₂ hi; exact HEq.rfl
  · apply simplex_ext
    · intro j; rfl
    · intro j₁ j₂ hj; exact HEq.rfl
  · dsimp only [gridToRel, relToGrid, relToGridObj]
    rw [c.left.hom_id, c.right.hom_id]
    have hFid : F.map (D.id (c.left.obj ⟨0, Nat.zero_lt_succ m⟩)) =
        C.id (F.obj (c.left.obj ⟨0, Nat.zero_lt_succ m⟩)) :=
      F.map_id (c.left.obj ⟨0, Nat.zero_lt_succ m⟩)
    have hGid : G.map (E.id (c.right.obj ⟨0, Nat.zero_lt_succ n⟩)) =
        C.id (G.obj (c.right.obj ⟨0, Nat.zero_lt_succ n⟩)) :=
      G.map_id (c.right.obj ⟨0, Nat.zero_lt_succ n⟩)
    change C.comp (G.map (E.id (c.right.obj ⟨0, Nat.zero_lt_succ n⟩)))
      (C.comp c.bridge (F.map (D.id (c.left.obj ⟨0, Nat.zero_lt_succ m⟩)))) ≍ c.bridge
    rw [hFid, hGid, C.comp_id, C.id_comp]

private theorem grid_rel_natural {C D E : SmallCat}
    {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m' m n' n : Nat} (α : FinMono m' m) (β : FinMono n' n)
    (g : DoubleGrid (TTwDoubleCat F G) m n) :
    gridToRel ((doubleNerve (TTwDoubleCat F G)).map α β g) =
    (relNerve F G).map α β (gridToRel g) := by
  let w0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let w0' : Fin (n' + 1) := ⟨0, Nat.zero_lt_succ n'⟩
  let z0' : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
  apply relCell_ext
  · apply simplex_ext
    · intro i
      exact (g.hHom (α.fn i) w0 (β.fn w0') (Nat.zero_le _)).hd
    · intro i₁ i₂ hi
      have hsq := g.sq (α.fn i₁) (α.fn i₂) w0 (β.fn w0') (α.mono hi) (Nat.zero_le _)
      have h1 := hsq.hu
      have h2 := castDom_heq (g.hHom (α.fn i₂) w0 (β.fn w0') (Nat.zero_le _)).hd
        (castCod (g.hHom (α.fn i₁) w0 (β.fn w0') (Nat.zero_le _)).hd
          (g.vHom (α.fn i₁) (α.fn i₂) (β.fn w0') (α.mono hi)).u)
      have h3 := castCod_heq (g.hHom (α.fn i₁) w0 (β.fn w0') (Nat.zero_le _)).hd
        (g.vHom (α.fn i₁) (α.fn i₂) (β.fn w0') (α.mono hi)).u
      exact h3.symm.trans (h2.symm.trans (heq_of_eq h1))
  · apply simplex_ext
    · intro j
      exact (g.vHom z0 (α.fn z0') (β.fn j) (Nat.zero_le _)).he
    · intro j₁ j₂ hj
      have hsq := g.sq z0 (α.fn z0') (β.fn j₁) (β.fn j₂) (Nat.zero_le _) (β.mono hj)
      have h1 := hsq.hv
      have h2 := castDom_heq (g.vHom z0 (α.fn z0') (β.fn j₁) (Nat.zero_le _)).he
        (castCod (g.vHom z0 (α.fn z0') (β.fn j₂) (Nat.zero_le _)).he
          (g.hHom (α.fn z0') (β.fn j₁) (β.fn j₂) (β.mono hj)).v)
      have h3 := castCod_heq (g.vHom z0 (α.fn z0') (β.fn j₂) (Nat.zero_le _)).he
        (g.hHom (α.fn z0') (β.fn j₁) (β.fn j₂) (β.mono hj)).v
      exact h3.symm.trans (h2.symm.trans (heq_of_eq h1))
  · have hhom : ∀ {x y : TwObj F G}, x = y → x.hom ≍ y.hom := fun h => by cases h; exact HEq.rfl
    exact hhom (grid_obj_eq g (α.fn z0') (β.fn w0')).symm

private def doubleNerveRelIso {C D E : SmallCat}
    (F : SmallFunctor D C) (G : SmallFunctor E C) :
    BisimplicialIso (doubleNerve (TTwDoubleCat F G)) (relNerve F G) where
  level _ _ :=
    { toFun := gridToRel
      invFun := relToGrid
      left_inv := grid_rel_left_inv
      right_inv := grid_rel_right_inv }
  natural := grid_rel_natural

/-! ## Section 4: Bisimplicial Isomorphism `N_rel(Id_C, Id_C) ~= N_join(C)` -/

private def relLeftObj {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n) (i : Fin (m + 1)) : C.Obj :=
  c.left.obj i

private def relToJoinObj {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k : Fin (m + n + 2)) : C.Obj :=
  if hk : k.val ≤ m then
    relLeftObj c ⟨m - k.val, Nat.lt_succ_of_le (Nat.sub_le m k.val)⟩
  else
    c.right.obj ⟨k.val - (m + 1), by omega⟩

private theorem relToJoinObj_le {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k : Fin (m + n + 2)) (hk : k.val ≤ m) :
    relToJoinObj c k = c.left.obj ⟨m - k.val, Nat.lt_succ_of_le (Nat.sub_le m k.val)⟩ := by
  unfold relToJoinObj
  rw [dif_pos hk]
  rfl

private theorem relToJoinObj_gt {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k : Fin (m + n + 2)) (hk : ¬ k.val ≤ m) :
    relToJoinObj c k = c.right.obj ⟨k.val - (m + 1), by omega⟩ := by
  unfold relToJoinObj
  rw [dif_neg hk]

private def relToJoinHom {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val) :
    C.Hom (relToJoinObj c k₁) (relToJoinObj c k₂) :=
  if h1 : k₁.val ≤ m then
    if h2 : k₂.val ≤ m then
      castDom (relToJoinObj_le c k₁ h1).symm (castCod (relToJoinObj_le c k₂ h2).symm
        (c.left.hom
          ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩
          ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩
          (Nat.sub_le_sub_left h m)))
    else
      castDom (relToJoinObj_le c k₁ h1).symm (castCod (relToJoinObj_gt c k₂ h2).symm
        (C.comp
          (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
          (C.comp c.bridge
            (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
              ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.zero_le _)))))
  else
    have h2 : ¬ k₂.val ≤ m := by omega
    castDom (relToJoinObj_gt c k₁ h1).symm (castCod (relToJoinObj_gt c k₂ h2).symm
      (c.right.hom
        ⟨k₁.val - (m + 1), by omega⟩
        ⟨k₂.val - (m + 1), by omega⟩
        (by dsimp only; omega)))

private theorem cast_hom_heq {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : C.Hom a₁ b₁) :
    castDom ha (castCod hb f) ≍ f := by
  cases ha; cases hb; exact HEq.rfl

private theorem relToJoinHom_le_le {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val)
    (h1 : k₁.val ≤ m) (h2 : k₂.val ≤ m) :
    relToJoinHom c k₁ k₂ h ≍
    c.left.hom
      ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩
      ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩
      (Nat.sub_le_sub_left h m) := by
  unfold relToJoinHom
  rw [dif_pos h1, dif_pos h2]
  exact cast_hom_heq _ _ _

private theorem relToJoinHom_gt_gt {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val)
    (h1 : ¬ k₁.val ≤ m) (h2 : ¬ k₂.val ≤ m) :
    relToJoinHom c k₁ k₂ h ≍
    c.right.hom
      ⟨k₁.val - (m + 1), by omega⟩
      ⟨k₂.val - (m + 1), by omega⟩
      (by dsimp only; omega) := by
  unfold relToJoinHom
  rw [dif_neg h1]
  exact cast_hom_heq _ _ _

private theorem relToJoinHom_le_gt {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val)
    (h1 : k₁.val ≤ m) (h2 : ¬ k₂.val ≤ m) :
    relToJoinHom c k₁ k₂ h ≍
    C.comp
      (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
      (C.comp c.bridge
        (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
          ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.zero_le _))) := by
  unfold relToJoinHom
  rw [dif_pos h1, dif_neg h2]
  exact cast_hom_heq _ _ _

private def relToJoin {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n) :
    Simplex C (m + n + 1) where
  obj := relToJoinObj c
  hom := relToJoinHom c
  hom_id k := by
    apply eq_of_heq
    by_cases hk : k.val ≤ m
    · refine (relToJoinHom_le_le c k k (Nat.le_refl _) hk hk).trans ?_
      refine (heq_of_eq (c.left.hom_id ⟨m - k.val, Nat.lt_succ_of_le (Nat.sub_le m k.val)⟩)).trans ?_
      have h : ∀ {a b : C.Obj}, a = b → C.id a ≍ C.id b := fun h => by cases h; exact HEq.rfl
      exact h (relToJoinObj_le c k hk).symm
    · refine (relToJoinHom_gt_gt c k k (Nat.le_refl _) hk hk).trans ?_
      refine (heq_of_eq (c.right.hom_id ⟨k.val - (m + 1), by omega⟩)).trans ?_
      have h : ∀ {a b : C.Obj}, a = b → C.id a ≍ C.id b := fun h => by cases h; exact HEq.rfl
      exact h (relToJoinObj_gt c k hk).symm
  hom_comp k₁ k₂ k₃ h₁₂ h₂₃ := by
    apply eq_of_heq
    by_cases h1 : k₁.val ≤ m
    · by_cases h2 : k₂.val ≤ m
      · by_cases h3 : k₃.val ≤ m
        · refine (relToJoinHom_le_le c k₁ k₃ (Nat.le_trans h₁₂ h₂₃) h1 h3).trans ?_
          refine (heq_of_eq (c.left.hom_comp
            ⟨m - k₃.val, Nat.lt_succ_of_le (Nat.sub_le m k₃.val)⟩
            ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩
            ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩
            (Nat.sub_le_sub_left h₂₃ m) (Nat.sub_le_sub_left h₁₂ m))).trans ?_
          exact (comp_heq_of_heq (relToJoinObj_le c k₁ h1) (relToJoinObj_le c k₂ h2) (relToJoinObj_le c k₃ h3)
            _ _ _ _ (relToJoinHom_le_le c k₂ k₃ h₂₃ h2 h3) (relToJoinHom_le_le c k₁ k₂ h₁₂ h1 h2)).symm
        · refine (relToJoinHom_le_gt c k₁ k₃ (Nat.le_trans h₁₂ h₂₃) h1 h3).trans ?_
          have hL := c.left.hom_comp
            ⟨0, Nat.zero_lt_succ m⟩
            ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩
            ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩
            (Nat.zero_le _) (Nat.sub_le_sub_left h₁₂ m)
          have hstep : C.comp (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₃.val - (m + 1), by omega⟩ (Nat.zero_le _))
              (C.comp c.bridge (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
                ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.zero_le _))) =
              C.comp (C.comp (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₃.val - (m + 1), by omega⟩ (Nat.zero_le _))
                (C.comp c.bridge (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
                  ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩ (Nat.zero_le _))))
                (c.left.hom ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩
                  ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.sub_le_sub_left h₁₂ m)) := by
            rw [hL]
            exact (congrArg (C.comp _) (C.assoc c.bridge _ _).symm).trans (C.assoc _ _ _).symm
          refine (heq_of_eq hstep).trans ?_
          exact (comp_heq_of_heq (relToJoinObj_le c k₁ h1) (relToJoinObj_le c k₂ h2) (relToJoinObj_gt c k₃ h3)
            _ _ _ _ (relToJoinHom_le_gt c k₂ k₃ h₂₃ h2 h3) (relToJoinHom_le_le c k₁ k₂ h₁₂ h1 h2)).symm
      · have h3 : ¬ k₃.val ≤ m := by omega
        refine (relToJoinHom_le_gt c k₁ k₃ (Nat.le_trans h₁₂ h₂₃) h1 h3).trans ?_
        have hR := c.right.hom_comp
          ⟨0, Nat.zero_lt_succ n⟩
          ⟨k₂.val - (m + 1), by omega⟩
          ⟨k₃.val - (m + 1), by omega⟩
          (Nat.zero_le _) (by dsimp only; omega)
        have hstep : C.comp (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₃.val - (m + 1), by omega⟩ (Nat.zero_le _))
            (C.comp c.bridge (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
              ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.zero_le _))) =
            C.comp (c.right.hom ⟨k₂.val - (m + 1), by omega⟩ ⟨k₃.val - (m + 1), by omega⟩ (by dsimp only; omega))
              (C.comp (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
                (C.comp c.bridge (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
                  ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.zero_le _)))) := by
          rw [hR]; exact C.assoc _ _ _
        refine (heq_of_eq hstep).trans ?_
        exact (comp_heq_of_heq (relToJoinObj_le c k₁ h1) (relToJoinObj_gt c k₂ h2) (relToJoinObj_gt c k₃ h3)
          _ _ _ _ (relToJoinHom_gt_gt c k₂ k₃ h₂₃ h2 h3) (relToJoinHom_le_gt c k₁ k₂ h₁₂ h1 h2)).symm
    · have h2 : ¬ k₂.val ≤ m := by omega
      have h3 : ¬ k₃.val ≤ m := by omega
      refine (relToJoinHom_gt_gt c k₁ k₃ (Nat.le_trans h₁₂ h₂₃) h1 h3).trans ?_
      refine (heq_of_eq (c.right.hom_comp
        ⟨k₁.val - (m + 1), by omega⟩
        ⟨k₂.val - (m + 1), by omega⟩
        ⟨k₃.val - (m + 1), by omega⟩
        (by dsimp only; omega) (by dsimp only; omega))).trans ?_
      exact (comp_heq_of_heq (relToJoinObj_gt c k₁ h1) (relToJoinObj_gt c k₂ h2) (relToJoinObj_gt c k₃ h3)
        _ _ _ _ (relToJoinHom_gt_gt c k₂ k₃ h₂₃ h2 h3) (relToJoinHom_gt_gt c k₁ k₂ h₁₂ h1 h2)).symm

private theorem relToJoin_hom_le_le {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val)
    (h1 : k₁.val ≤ m) (h2 : k₂.val ≤ m) :
    (relToJoin c).hom k₁ k₂ h ≍
    c.left.hom
      ⟨m - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m k₂.val)⟩
      ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩
      (Nat.sub_le_sub_left h m) :=
  relToJoinHom_le_le c k₁ k₂ h h1 h2

private theorem relToJoin_hom_gt_gt {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val)
    (h1 : ¬ k₁.val ≤ m) (h2 : ¬ k₂.val ≤ m) :
    (relToJoin c).hom k₁ k₂ h ≍
    c.right.hom
      ⟨k₁.val - (m + 1), by omega⟩
      ⟨k₂.val - (m + 1), by omega⟩
      (by dsimp only; omega) :=
  relToJoinHom_gt_gt c k₁ k₂ h h1 h2

private theorem relToJoin_hom_le_gt {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val)
    (h1 : k₁.val ≤ m) (h2 : ¬ k₂.val ≤ m) :
    (relToJoin c).hom k₁ k₂ h ≍
    C.comp
      (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
      (C.comp c.bridge
        (c.left.hom ⟨0, Nat.zero_lt_succ m⟩
          ⟨m - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m k₁.val)⟩ (Nat.zero_le _))) :=
  relToJoinHom_le_gt c k₁ k₂ h h1 h2

private def joinToRel {C : SmallCat} {m n : Nat} (s : Simplex C (m + n + 1)) :
    RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n where
  left :=
    { obj i := s.obj ⟨m - i.val, by omega⟩
      hom i₁ i₂ hi := s.hom ⟨m - i₂.val, by omega⟩ ⟨m - i₁.val, by omega⟩
        (Nat.sub_le_sub_left hi m)
      hom_id i := s.hom_id ⟨m - i.val, by omega⟩
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ :=
        s.hom_comp ⟨m - i₃.val, by omega⟩ ⟨m - i₂.val, by omega⟩ ⟨m - i₁.val, by omega⟩
          (Nat.sub_le_sub_left h₂₃ m) (Nat.sub_le_sub_left h₁₂ m) }
  right :=
    { obj j := s.obj ⟨m + 1 + j.val, by omega⟩
      hom j₁ j₂ hj := s.hom ⟨m + 1 + j₁.val, by omega⟩ ⟨m + 1 + j₂.val, by omega⟩
        (by dsimp only; omega)
      hom_id j := s.hom_id ⟨m + 1 + j.val, by omega⟩
      hom_comp j₁ j₂ j₃ h₁₂ h₂₃ :=
        s.hom_comp ⟨m + 1 + j₁.val, by omega⟩ ⟨m + 1 + j₂.val, by omega⟩
          ⟨m + 1 + j₃.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) }
  bridge := s.hom ⟨m - 0, by omega⟩ ⟨m + 1 + 0, by omega⟩ (by dsimp only; omega)

private theorem rel_join_left_inv {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n) :
    joinToRel (relToJoin c) = c := by
  apply relCell_ext
  · apply simplex_ext
    · intro i
      have hle : m - i.val ≤ m := Nat.sub_le m i.val
      refine (relToJoinObj_le c ⟨m - i.val, by omega⟩ hle).trans ?_
      congr 1; apply Fin.ext; dsimp only; omega
    · intro i₁ i₂ hi
      have hle1 : m - i₁.val ≤ m := Nat.sub_le m i₁.val
      have hle2 : m - i₂.val ≤ m := Nat.sub_le m i₂.val
      refine (relToJoin_hom_le_le c ⟨m - i₂.val, by omega⟩ ⟨m - i₁.val, by omega⟩
        (Nat.sub_le_sub_left hi m) hle2 hle1).trans ?_
      exact simplex_hom_heq c.left
        (by apply Fin.ext; dsimp only; omega)
        (by apply Fin.ext; dsimp only; omega) _ _
  · apply simplex_ext
    · intro j
      have hgt : ¬ (m + 1 + j.val ≤ m) := by omega
      refine (relToJoinObj_gt c ⟨m + 1 + j.val, by omega⟩ hgt).trans ?_
      congr 1; apply Fin.ext; dsimp only; omega
    · intro j₁ j₂ hj
      have hgt1 : ¬ (m + 1 + j₁.val ≤ m) := by omega
      have hgt2 : ¬ (m + 1 + j₂.val ≤ m) := by omega
      refine (relToJoin_hom_gt_gt c ⟨m + 1 + j₁.val, by omega⟩ ⟨m + 1 + j₂.val, by omega⟩
        (by dsimp only; omega) hgt1 hgt2).trans ?_
      exact simplex_hom_heq c.right
        (by apply Fin.ext; dsimp only; omega)
        (by apply Fin.ext; dsimp only; omega) _ _
  · have hle : m - 0 ≤ m := Nat.sub_le m 0
    have hgt : ¬ (m + 1 + 0 ≤ m) := by omega
    refine (relToJoin_hom_le_gt c ⟨m - 0, by omega⟩ ⟨m + 1 + 0, by omega⟩
      (by dsimp only; omega) hle hgt).trans ?_
    have ha : (⟨m - (m - 0), Nat.lt_succ_of_le (Nat.sub_le m (m - 0))⟩ : Fin (m + 1)) =
        ⟨0, Nat.zero_lt_succ m⟩ := by apply Fin.ext; dsimp only; omega
    have hb : (⟨m + 1 + 0 - (m + 1), by omega⟩ : Fin (n + 1)) =
        ⟨0, Nat.zero_lt_succ n⟩ := by apply Fin.ext; dsimp only; omega
    have hL : c.left.hom ⟨0, Nat.zero_lt_succ m⟩
        ⟨m - (m - 0), Nat.lt_succ_of_le (Nat.sub_le m (m - 0))⟩ (Nat.zero_le _) ≍
        C.id (c.left.obj ⟨0, Nat.zero_lt_succ m⟩) :=
      (simplex_hom_heq c.left rfl ha _ _).trans (heq_of_eq (c.left.hom_id ⟨0, Nat.zero_lt_succ m⟩))
    have hR : c.right.hom ⟨0, Nat.zero_lt_succ n⟩
        ⟨m + 1 + 0 - (m + 1), by omega⟩ (Nat.zero_le _) ≍
        C.id (c.right.obj ⟨0, Nat.zero_lt_succ n⟩) :=
      (simplex_hom_heq c.right rfl hb _ _).trans (heq_of_eq (c.right.hom_id ⟨0, Nat.zero_lt_succ n⟩))
    generalize hfa : (⟨m - (m - 0), Nat.lt_succ_of_le (Nat.sub_le m (m - 0))⟩ : Fin (m + 1)) = fa at ha hL ⊢
    generalize hfb : (⟨m + 1 + 0 - (m + 1), by omega⟩ : Fin (n + 1)) = fb at hb hR ⊢
    cases ha; cases hb
    rw [eq_of_heq hL, eq_of_heq hR]; exact heq_of_eq (cat_id_bridge c.bridge)

private theorem rel_join_right_inv {C : SmallCat} {m n : Nat} (s : Simplex C (m + n + 1)) :
    relToJoin (joinToRel s) = s := by
  apply simplex_ext
  · intro k
    by_cases hk : k.val ≤ m
    · refine (relToJoinObj_le (joinToRel s) k hk).trans ?_
      dsimp only [joinToRel]
      congr 1; apply Fin.ext; dsimp only; omega
    · refine (relToJoinObj_gt (joinToRel s) k hk).trans ?_
      dsimp only [joinToRel]
      congr 1; apply Fin.ext; dsimp only; omega
  · intro k₁ k₂ h
    by_cases h1 : k₁.val ≤ m
    · by_cases h2 : k₂.val ≤ m
      · refine (relToJoin_hom_le_le (joinToRel s) k₁ k₂ h h1 h2).trans ?_
        dsimp only [joinToRel]
        exact simplex_hom_heq s
          (by apply Fin.ext; dsimp only; omega)
          (by apply Fin.ext; dsimp only; omega) _ _
      · refine (relToJoin_hom_le_gt (joinToRel s) k₁ k₂ h h1 h2).trans ?_
        dsimp only [joinToRel]
        have haux : ∀ (a b c₀ c₁ : Fin (m + n + 2))
            (_ha : a = k₁) (_hb : b = k₂)
            (_hc0 : c₀ = ⟨m, by omega⟩) (_hc1 : c₁ = ⟨m + 1, by omega⟩)
            (h1' : a.val ≤ c₀.val) (h2' : c₀.val ≤ c₁.val) (h3' : c₁.val ≤ b.val),
            C.comp (s.hom c₁ b h3') (C.comp (s.hom c₀ c₁ h2') (s.hom a c₀ h1')) ≍ s.hom k₁ k₂ h := by
          intro a b c₀ c₁ ha hb hc0 hc1 h1' h2' h3'
          cases ha; cases hb; cases hc0; cases hc1
          rw [← s.hom_comp k₁ ⟨m, by omega⟩ ⟨m + 1, by omega⟩ h1' h2',
            ← s.hom_comp k₁ ⟨m + 1, by omega⟩ k₂ (Nat.le_trans h1' h2') h3']
        exact haux
          ⟨m - (m - k₁.val), by omega⟩ ⟨m + 1 + (k₂.val - (m + 1)), by omega⟩
          ⟨m - 0, by omega⟩ ⟨m + 1 + 0, by omega⟩
          (by apply Fin.ext; dsimp only; omega)
          (by apply Fin.ext; dsimp only; omega)
          (by apply Fin.ext; rfl)
          (by apply Fin.ext; rfl) _ _ _
    · have h2 : ¬ k₂.val ≤ m := by omega
      refine (relToJoin_hom_gt_gt (joinToRel s) k₁ k₂ h h1 h2).trans ?_
      dsimp only [joinToRel]
      exact simplex_hom_heq s
        (by apply Fin.ext; dsimp only; omega)
        (by apply Fin.ext; dsimp only; omega) _ _

private theorem rel_join_natural {C : SmallCat} {m' m n' n : Nat}
    (α : FinMono m' m) (β : FinMono n' n)
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n) :
    relToJoin ((relNerve (SmallFunctor.id C) (SmallFunctor.id C)).map α β c) =
    (joinNerve C).map α β (relToJoin c) := by
  apply simplex_ext
  · intro k
    by_cases hk : k.val ≤ m'
    · have hle : ((FinMono.join α β).fn k).val ≤ m := by
        dsimp only [FinMono.join, FinMono.op]; rw [dif_pos hk]; exact Nat.sub_le m _
      refine (relToJoinObj_le ((relNerve (SmallFunctor.id C) (SmallFunctor.id C)).map α β c) k hk).trans ?_
      refine Eq.trans ?_ (relToJoinObj_le c ((FinMono.join α β).fn k) hle).symm
      dsimp only [relNerve, nerve]
      congr 1; apply Fin.ext; dsimp only [FinMono.join, FinMono.op]; rw [dif_pos hk]; dsimp only
      have hlt := (α.fn ⟨m' - k.val, Nat.lt_succ_of_le (Nat.sub_le m' k.val)⟩).isLt
      omega
    · have hgt : ¬ ((FinMono.join α β).fn k).val ≤ m := by
        dsimp only [FinMono.join]; rw [dif_neg hk]; dsimp only; omega
      refine (relToJoinObj_gt ((relNerve (SmallFunctor.id C) (SmallFunctor.id C)).map α β c) k hk).trans ?_
      refine Eq.trans ?_ (relToJoinObj_gt c ((FinMono.join α β).fn k) hgt).symm
      dsimp only [relNerve, nerve]
      congr 1; apply Fin.ext; dsimp only [FinMono.join]; rw [dif_neg hk]; dsimp only; omega
  · intro k₁ k₂ h
    by_cases h1 : k₁.val ≤ m'
    · by_cases h2 : k₂.val ≤ m'
      · have hle1 : ((FinMono.join α β).fn k₁).val ≤ m := by
          dsimp only [FinMono.join, FinMono.op]; rw [dif_pos h1]; exact Nat.sub_le m _
        have hle2 : ((FinMono.join α β).fn k₂).val ≤ m := by
          dsimp only [FinMono.join, FinMono.op]; rw [dif_pos h2]; exact Nat.sub_le m _
        refine (relToJoin_hom_le_le _ k₁ k₂ h h1 h2).trans ?_
        refine HEq.trans ?_ (relToJoin_hom_le_le c ((FinMono.join α β).fn k₁)
          ((FinMono.join α β).fn k₂) ((FinMono.join α β).mono h) hle1 hle2).symm
        dsimp only [relNerve, nerve]
        exact simplex_hom_heq c.left
          (by
            apply Fin.ext; dsimp only [FinMono.join, FinMono.op]; rw [dif_pos h2]; dsimp only
            have hlt := (α.fn ⟨m' - k₂.val, Nat.lt_succ_of_le (Nat.sub_le m' k₂.val)⟩).isLt; omega)
          (by
            apply Fin.ext; dsimp only [FinMono.join, FinMono.op]; rw [dif_pos h1]; dsimp only
            have hlt := (α.fn ⟨m' - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m' k₁.val)⟩).isLt; omega)
          _ _
      · have hle1 : ((FinMono.join α β).fn k₁).val ≤ m := by
          dsimp only [FinMono.join, FinMono.op]; rw [dif_pos h1]; exact Nat.sub_le m _
        have hgt2 : ¬ ((FinMono.join α β).fn k₂).val ≤ m := by
          dsimp only [FinMono.join]; rw [dif_neg h2]; dsimp only; omega
        refine (relToJoin_hom_le_gt _ k₁ k₂ h h1 h2).trans ?_
        refine HEq.trans ?_ (relToJoin_hom_le_gt c ((FinMono.join α β).fn k₁)
          ((FinMono.join α β).fn k₂) ((FinMono.join α β).mono h) hle1 hgt2).symm
        dsimp only [relNerve, nerve]
        have ha : (⟨m - ((FinMono.join α β).fn k₁).val,
            Nat.lt_succ_of_le (Nat.sub_le m _)⟩ : Fin (m + 1)) =
            α.fn ⟨m' - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m' k₁.val)⟩ := by
          apply Fin.ext; dsimp only [FinMono.join, FinMono.op]; rw [dif_pos h1]; dsimp only
          have hlt := (α.fn ⟨m' - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m' k₁.val)⟩).isLt; omega
        have hb : (⟨((FinMono.join α β).fn k₂).val - (m + 1), by omega⟩ : Fin (n + 1)) =
            β.fn ⟨k₂.val - (m' + 1), by omega⟩ := by
          apply Fin.ext; dsimp only [FinMono.join]; rw [dif_neg h2]; dsimp only; omega
        have hL := c.left.hom_comp ⟨0, Nat.zero_lt_succ m⟩ (α.fn ⟨0, Nat.zero_lt_succ m'⟩)
          (α.fn ⟨m' - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m' k₁.val)⟩)
          (Nat.zero_le _) (α.mono (Nat.zero_le _))
        have hR := c.right.hom_comp ⟨0, Nat.zero_lt_succ n⟩ (β.fn ⟨0, Nat.zero_lt_succ n'⟩)
          (β.fn ⟨k₂.val - (m' + 1), by omega⟩)
          (Nat.zero_le _) (β.mono (Nat.zero_le _))
        generalize hfa : (⟨m - ((FinMono.join α β).fn k₁).val,
            Nat.lt_succ_of_le (Nat.sub_le m _)⟩ : Fin (m + 1)) = fa at ha ⊢
        generalize hfb : (⟨((FinMono.join α β).fn k₂).val - (m + 1), by omega⟩ : Fin (n + 1)) = fb at hb ⊢
        cases ha; cases hb
        rw [hL, hR]
        exact heq_of_eq (cat_assoc_four
          (c.right.hom (β.fn ⟨0, Nat.zero_lt_succ n'⟩) (β.fn ⟨k₂.val - (m' + 1), by omega⟩) (β.mono (Nat.zero_le _)))
          (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ (β.fn ⟨0, Nat.zero_lt_succ n'⟩) (Nat.zero_le _))
          c.bridge
          (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ (α.fn ⟨0, Nat.zero_lt_succ m'⟩) (Nat.zero_le _))
          (c.left.hom (α.fn ⟨0, Nat.zero_lt_succ m'⟩)
            (α.fn ⟨m' - k₁.val, Nat.lt_succ_of_le (Nat.sub_le m' k₁.val)⟩) (α.mono (Nat.zero_le _))))
    · have h2 : ¬ k₂.val ≤ m' := by omega
      have hgt1 : ¬ ((FinMono.join α β).fn k₁).val ≤ m := by
        dsimp only [FinMono.join]; rw [dif_neg h1]; dsimp only; omega
      have hgt2 : ¬ ((FinMono.join α β).fn k₂).val ≤ m := by
        dsimp only [FinMono.join]; rw [dif_neg h2]; dsimp only; omega
      refine (relToJoin_hom_gt_gt _ k₁ k₂ h h1 h2).trans ?_
      refine HEq.trans ?_ (relToJoin_hom_gt_gt c ((FinMono.join α β).fn k₁)
        ((FinMono.join α β).fn k₂) ((FinMono.join α β).mono h) hgt1 hgt2).symm
      dsimp only [relNerve, nerve]
      exact simplex_hom_heq c.right
        (by apply Fin.ext; dsimp only [FinMono.join]; rw [dif_neg h1]; dsimp only; omega)
        (by apply Fin.ext; dsimp only [FinMono.join]; rw [dif_neg h2]; dsimp only; omega) _ _

private def relNerveIdJoinIso (C : SmallCat) :
    BisimplicialIso (relNerve (SmallFunctor.id C) (SmallFunctor.id C)) (joinNerve C) where
  level _ _ :=
    { toFun := relToJoin
      invFun := joinToRel
      left_inv := rel_join_left_inv
      right_inv := rel_join_right_inv }
  natural := rel_join_natural

/-! ## Section 5: Diagonal Simplicial Isomorphism `d(N_rel(F, G)) ~= N(Tw(F, G))` -/

private def diagRelToTw {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {k : Nat} (c : RelCell F G k k) : Simplex (TwCat F G) k where
  obj i := relToGridObj c i i
  hom i₁ i₂ hi :=
    { u := c.left.hom i₁ i₂ hi
      v := c.right.hom i₁ i₂ hi
      comm := by
        dsimp only [relToGridObj]
        have hL := c.left.hom_comp ⟨0, Nat.zero_lt_succ k⟩ i₁ i₂ (Nat.zero_le _) hi
        have hR := c.right.hom_comp ⟨0, Nat.zero_lt_succ k⟩ i₁ i₂ (Nat.zero_le _) hi
        have hF := F.map_comp
          (c.left.hom ⟨0, Nat.zero_lt_succ k⟩ i₁ (Nat.zero_le _))
          (c.left.hom i₁ i₂ hi)
        have hG := G.map_comp
          (c.right.hom i₁ i₂ hi)
          (c.right.hom ⟨0, Nat.zero_lt_succ k⟩ i₁ (Nat.zero_le _))
        rw [C.assoc (G.map (c.right.hom ⟨0, _⟩ i₁ _)), C.assoc c.bridge, ← C.assoc (G.map (c.right.hom i₁ i₂ hi))]
        change C.comp (C.comp (G.map _) (G.map _)) (C.comp c.bridge (C.comp (F.map _) (F.map _))) = _
        rw [← hG, ← hF, ← hR]
        exact congrArg (fun u => C.comp (G.map _) (C.comp c.bridge (F.map u))) hL.symm }
  hom_id i := twHom_eq (c.left.hom_id i) (c.right.hom_id i)
  hom_comp i₁ i₂ i₃ h₁₂ h₂₃ :=
    twHom_eq (c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) (c.right.hom_comp i₁ i₂ i₃ h₁₂ h₂₃)

private def twToDiagRel {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {k : Nat} (t : Simplex (TwCat F G) k) : RelCell F G k k where
  left :=
    { obj i := (t.obj i).d
      hom i₁ i₂ hi := (t.hom i₁ i₂ hi).u
      hom_id i := congrArg TwHom.u (t.hom_id i)
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ := congrArg TwHom.u (t.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) }
  right :=
    { obj i := (t.obj i).e
      hom i₁ i₂ hi := (t.hom i₁ i₂ hi).v
      hom_id i := congrArg TwHom.v (t.hom_id i)
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ := congrArg TwHom.v (t.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) }
  bridge := (t.obj ⟨0, Nat.zero_lt_succ k⟩).hom

private theorem diagRel_tw_left_inv {C D E : SmallCat}
    {F : SmallFunctor D C} {G : SmallFunctor E C} {k : Nat} (c : RelCell F G k k) :
    twToDiagRel (diagRelToTw c) = c := by
  apply relCell_ext
  · apply simplex_ext
    · intro i; rfl
    · intro i₁ i₂ hi; exact HEq.rfl
  · apply simplex_ext
    · intro i; rfl
    · intro i₁ i₂ hi; exact HEq.rfl
  · dsimp only [twToDiagRel, diagRelToTw, relToGridObj]
    rw [c.left.hom_id, c.right.hom_id]
    have hFid : F.map (D.id (c.left.obj ⟨0, Nat.zero_lt_succ k⟩)) =
        C.id (F.obj (c.left.obj ⟨0, Nat.zero_lt_succ k⟩)) :=
      F.map_id (c.left.obj ⟨0, Nat.zero_lt_succ k⟩)
    have hGid : G.map (E.id (c.right.obj ⟨0, Nat.zero_lt_succ k⟩)) =
        C.id (G.obj (c.right.obj ⟨0, Nat.zero_lt_succ k⟩)) :=
      G.map_id (c.right.obj ⟨0, Nat.zero_lt_succ k⟩)
    change C.comp (G.map (E.id (c.right.obj ⟨0, Nat.zero_lt_succ k⟩)))
      (C.comp c.bridge (F.map (D.id (c.left.obj ⟨0, Nat.zero_lt_succ k⟩)))) ≍ c.bridge
    rw [hFid, hGid, C.comp_id, C.id_comp]

private theorem diagRel_tw_right_inv {C D E : SmallCat}
    {F : SmallFunctor D C} {G : SmallFunctor E C} {k : Nat} (t : Simplex (TwCat F G) k) :
    diagRelToTw (twToDiagRel t) = t := by
  have hobj : ∀ i, (diagRelToTw (twToDiagRel t)).obj i = t.obj i := by
    intro i
    apply twObj_ext
    · rfl
    · rfl
    · exact heq_of_eq (t.hom ⟨0, Nat.zero_lt_succ k⟩ i (Nat.zero_le _)).comm
  apply simplex_ext hobj
  intro i₁ i₂ hi
  exact twHom_heq (hobj i₁) (hobj i₂) _ _ HEq.rfl HEq.rfl

private theorem diagRel_tw_natural {C D E : SmallCat}
    {F : SmallFunctor D C} {G : SmallFunctor E C} {k' k : Nat}
    (α : FinMono k' k) (c : RelCell F G k k) :
    diagRelToTw ((diagBisimp (relNerve F G)).map α c) =
    (nerve (TwCat F G)).map α (diagRelToTw c) := by
  have hobj : ∀ i, (diagRelToTw ((diagBisimp (relNerve F G)).map α c)).obj i =
      ((nerve (TwCat F G)).map α (diagRelToTw c)).obj i := by
    intro i
    apply twObj_ext
    · rfl
    · rfl
    · dsimp only [diagRelToTw, diagBisimp, relNerve, nerve, relToGridObj]
      have hL := c.left.hom_comp ⟨0, Nat.zero_lt_succ k⟩ (α.fn ⟨0, Nat.zero_lt_succ k'⟩)
        (α.fn i) (Nat.zero_le _) (α.mono (Nat.zero_le _))
      have hR := c.right.hom_comp ⟨0, Nat.zero_lt_succ k⟩ (α.fn ⟨0, Nat.zero_lt_succ k'⟩)
        (α.fn i) (Nat.zero_le _) (α.mono (Nat.zero_le _))
      have hF := F.map_comp
        (c.left.hom ⟨0, Nat.zero_lt_succ k⟩ (α.fn ⟨0, Nat.zero_lt_succ k'⟩) (Nat.zero_le _))
        (c.left.hom (α.fn ⟨0, Nat.zero_lt_succ k'⟩) (α.fn i) (α.mono (Nat.zero_le _)))
      have hG := G.map_comp
        (c.right.hom (α.fn ⟨0, Nat.zero_lt_succ k'⟩) (α.fn i) (α.mono (Nat.zero_le _)))
        (c.right.hom ⟨0, Nat.zero_lt_succ k⟩ (α.fn ⟨0, Nat.zero_lt_succ k'⟩) (Nat.zero_le _))
      rw [C.assoc (G.map (c.right.hom ⟨0, _⟩ (α.fn ⟨0, _⟩) _)), C.assoc c.bridge,
        ← C.assoc (G.map (c.right.hom (α.fn ⟨0, _⟩) (α.fn i) _))]
      change C.comp (C.comp (G.map _) (G.map _)) (C.comp c.bridge (C.comp (F.map _) (F.map _))) ≍ _
      rw [← hG, ← hF, ← hR]
      exact heq_of_eq (congrArg (fun u => C.comp (G.map _) (C.comp c.bridge (F.map u))) hL.symm)
  apply simplex_ext hobj
  intro i₁ i₂ hi
  exact twHom_heq (hobj i₁) (hobj i₂) _ _ HEq.rfl HEq.rfl

private def diagRelTwIso {C D E : SmallCat}
    (F : SmallFunctor D C) (G : SmallFunctor E C) :
    SimplicialIso (diagBisimp (relNerve F G)) (nerve (TwCat F G)) where
  level _ :=
    { toFun := diagRelToTw
      invFun := twToDiagRel
      left_inv := diagRel_tw_left_inv
      right_inv := diagRel_tw_right_inv }
  natural := diagRel_tw_natural

/-! ## Section 6: Concrete Witness on the Walking Arrow Category `2` -/

private def thresholdFn (N : Nat) (c : Fin (N + 2)) (i : Fin (N + 1)) : Fin 2 :=
  if i.val < c.val then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- Count the number of zeros among `{0, ..., r - 1}` of `f : Fin (N + 1) -> Fin 2`. -/
private def countZerosPrefix {N : Nat} (f : Fin (N + 1) → Fin 2) : (r : Nat) → r ≤ N + 1 → Nat
  | 0, _ => 0
  | r + 1, hr =>
    countZerosPrefix f r (Nat.le_of_succ_le hr) +
    if (f ⟨r, hr⟩).val = 0 then 1 else 0

private theorem countZerosPrefix_le {N : Nat} (f : Fin (N + 1) → Fin 2) :
    ∀ (r : Nat) (hr : r ≤ N + 1), countZerosPrefix f r hr ≤ r
  | 0, _ => Nat.le_refl 0
  | r + 1, hr => by
    unfold countZerosPrefix
    have ih := countZerosPrefix_le f r (Nat.le_of_succ_le hr)
    by_cases h0 : (f ⟨r, hr⟩).val = 0
    · simp only [if_pos h0]; omega
    · simp only [if_neg h0]; omega

private theorem countZerosPrefix_threshold {N : Nat} (c : Fin (N + 2)) :
    ∀ (r : Nat) (hr : r ≤ N + 1),
      countZerosPrefix (thresholdFn N c) r hr = if r ≤ c.val then r else c.val
  | 0, _ => by simp only [countZerosPrefix, Nat.zero_le, ite_true]
  | r + 1, hr => by
    unfold countZerosPrefix
    rw [countZerosPrefix_threshold c r (Nat.le_of_succ_le hr)]
    by_cases hlt : r < c.val
    · have h1 : r ≤ c.val := Nat.le_of_lt hlt
      have h2 : r + 1 ≤ c.val := hlt
      have hv : (thresholdFn N c ⟨r, hr⟩).val = 0 := by
        unfold thresholdFn; simp only [if_pos hlt]
      simp only [if_pos h1, if_pos h2, if_pos hv]
    · have h2 : ¬ r + 1 ≤ c.val := by omega
      have hv : ¬ (thresholdFn N c ⟨r, hr⟩).val = 0 := by
        unfold thresholdFn; simp only [if_neg hlt]; omega
      simp only [if_neg h2, if_neg hv, Nat.add_zero]
      by_cases h1 : r ≤ c.val
      · simp only [if_pos h1]; omega
      · simp only [if_neg h1]

private theorem countZerosPrefix_mono_eq {N : Nat} (f : Fin (N + 1) → Fin 2)
    (hmono : ∀ (i j : Fin (N + 1)), i.val ≤ j.val → (f i).val ≤ (f j).val) :
    ∀ (r : Nat) (hr : r ≤ N + 1) (i : Fin (N + 1)), i.val < r →
      ((f i).val = 0 ↔ i.val < countZerosPrefix f r hr)
  | 0, _, i, hi => by omega
  | r + 1, hr, i, hi => by
    unfold countZerosPrefix
    by_cases h0 : (f ⟨r, hr⟩).val = 0
    · have hpre : ∀ (j : Fin (N + 1)), j.val < r → (f j).val = 0 := by
        intro j hj
        have hle := hmono j ⟨r, hr⟩ (Nat.le_of_lt hj)
        omega
      have hall : countZerosPrefix f r (Nat.le_of_succ_le hr) = r := by
        have aux : ∀ (k : Nat) (hk : k ≤ r),
            countZerosPrefix f k (Nat.le_trans hk (Nat.le_of_succ_le hr)) = k := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            unfold countZerosPrefix
            rw [ih (Nat.le_of_succ_le hk)]
            have hk0 : (f ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le hr)⟩).val = 0 :=
              hpre ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le hr)⟩ hk
            simp only [if_pos hk0]
        exact aux r (Nat.le_refl r)
      simp only [if_pos h0, hall]
      constructor
      · intro _; exact hi
      · intro _
        by_cases hir : i.val < r
        · exact hpre i hir
        · have heq : i = ⟨r, hr⟩ := by apply Fin.ext; dsimp only; omega
          rw [heq]; exact h0
    · simp only [if_neg h0, Nat.add_zero]
      by_cases hir : i.val < r
      · exact countZerosPrefix_mono_eq f hmono r (Nat.le_of_succ_le hr) i hir
      · have heq : i = ⟨r, hr⟩ := by apply Fin.ext; dsimp only; omega
        rw [heq]
        have hle := countZerosPrefix_le f r (Nat.le_of_succ_le hr)
        constructor
        · intro hcontr; exact False.elim (h0 hcontr)
        · intro hlt; omega

private def walkingArrowSimplexEquiv (N : Nat) :
    TypeEquiv (Simplex WalkingArrowCat N) (Fin (N + 2)) where
  toFun s := ⟨countZerosPrefix s.obj (N + 1) (Nat.le_refl _),
    Nat.lt_succ_of_le (countZerosPrefix_le s.obj (N + 1) (Nat.le_refl _))⟩
  invFun c :=
    { obj := thresholdFn N c
      hom i j hij := ⟨by
        unfold thresholdFn
        by_cases hi : i.val < c.val
        · by_cases hj : j.val < c.val
          · simp only [if_pos hi, if_pos hj]; exact Nat.le_refl 0
          · simp only [if_pos hi, if_neg hj]; exact Nat.zero_le 1
        · have hj : ¬ j.val < c.val := by omega
          simp only [if_neg hi, if_neg hj]; exact Nat.le_refl 1⟩
      hom_id _ := rfl
      hom_comp _ _ _ _ _ := rfl }
  left_inv s := by
    have hobj : ∀ i : Fin (N + 1),
        thresholdFn N ⟨countZerosPrefix s.obj (N + 1) (Nat.le_refl _),
          Nat.lt_succ_of_le (countZerosPrefix_le s.obj (N + 1) (Nat.le_refl _))⟩ i = s.obj i := by
      intro i
      unfold thresholdFn
      have hmono : ∀ (a b : Fin (N + 1)), a.val ≤ b.val → (s.obj a).val ≤ (s.obj b).val :=
        fun a b hab => (s.hom a b hab).down
      have hiff := countZerosPrefix_mono_eq s.obj hmono (N + 1) (Nat.le_refl _) i i.isLt
      by_cases hlt : i.val < countZerosPrefix s.obj (N + 1) (Nat.le_refl _)
      · simp only [if_pos hlt]
        apply Fin.ext; exact (hiff.mpr hlt).symm
      · simp only [if_neg hlt]
        have hne : (s.obj i).val ≠ 0 := fun h0 => hlt (hiff.mp h0)
        have hlt2 := (s.obj i).isLt
        apply Fin.ext
        change 1 = (s.obj i).val
        omega
    apply simplex_ext hobj
    intro i₁ i₂ hi
    have hplift : ∀ {a₁ b₁ a₂ b₂ : Fin 2} (_ha : a₁ = a₂) (_hb : b₁ = b₂)
        (p₁ : PLift (a₁.val ≤ b₁.val)) (p₂ : PLift (a₂.val ≤ b₂.val)), p₁ ≍ p₂ := by
      intro _ _ _ _ ha hb p₁ p₂; cases ha; cases hb; cases p₁; cases p₂; exact HEq.rfl
    exact hplift (hobj i₁) (hobj i₂) _ _
  right_inv c := by
    apply Fin.ext
    dsimp only
    rw [countZerosPrefix_threshold c (N + 1) (Nat.le_refl _)]
    have hc := c.isLt
    by_cases hle : N + 1 ≤ c.val
    · simp only [if_pos hle]; omega
    · simp only [if_neg hle]

/-! ## Section 7: Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_295318.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D E F G x d e u v
    refine ⟨C.comp (G.map v) (C.comp x.hom (F.map u)),
      ⟨C.assoc _ _ _, rfl, ⟨rfl, rfl⟩⟩, rfl, fun _ a => a.onRight.symm, ?_⟩
    rintro ⟨_, _, ⟨_, _⟩⟩
    rfl
  · intro C
    exact ⟨bisimpIsoComp
      (doubleNerveRelIso (SmallFunctor.id C) (SmallFunctor.id C))
      (relNerveIdJoinIso C)⟩
  · intro C D E F G
    exact ⟨doubleNerveRelIso F G⟩
  · intro C D E F G
    exact ⟨simpIsoComp (diagIso (doubleNerveRelIso F G)) (diagRelTwIso F G)⟩
  · intro C
    exact ⟨simpIsoComp
      (simpIsoSymm (diagIso (relNerveIdJoinIso C)))
      (diagRelTwIso (SmallFunctor.id C) (SmallFunctor.id C))⟩
  · intro m n
    let e1 := (bisimpIsoComp
      (doubleNerveRelIso (SmallFunctor.id WalkingArrowCat) (SmallFunctor.id WalkingArrowCat))
      (relNerveIdJoinIso WalkingArrowCat)).level m n
    exact ⟨equivComp e1 (walkingArrowSimplexEquiv (m + n + 1))⟩
  · intro k
    let e1 := (simpIsoComp
      (simpIsoSymm (diagIso (relNerveIdJoinIso WalkingArrowCat)))
      (diagRelTwIso (SmallFunctor.id WalkingArrowCat) (SmallFunctor.id WalkingArrowCat))).level k
    have hEq : k + k + 1 + 2 = 2 * k + 3 := by omega
    let eFin : TypeEquiv (Fin (k + k + 1 + 2)) (Fin (2 * k + 3)) :=
      { toFun x := ⟨x.val, by omega⟩
        invFun y := ⟨y.val, by omega⟩
        left_inv x := by apply Fin.ext; rfl
        right_inv y := by apply Fin.ext; rfl }
    exact ⟨equivComp (equivSymm e1) (equivComp (walkingArrowSimplexEquiv (k + k + 1)) eFin)⟩

