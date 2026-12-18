import OMAStatements.S_mo_178998

open OMA.S_mo_178998

/-! ## 1. Nerve Functoriality and Simplicial Homotopies from Natural Transformations -/

private theorem nerveSimplex_ext {C : SmallCat} {n : Nat} {σ τ : NerveSimplex C n}
    (hv : σ.vert = τ.vert)
    (he : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      HEq (σ.edge i j hij) (τ.edge i j hij)) : σ = τ := by
  cases σ with
  | mk v₁ e₁ id₁ cmp₁ =>
    cases τ with
    | mk v₂ e₂ id₂ cmp₂ =>
      simp only at hv he
      subst hv
      have hfun : e₁ = e₂ := by
        funext i j hij
        exact eq_of_heq (he i j hij)
      subst hfun
      rfl

private def nerveHomotopyVert {C D : SmallCat} (F G : CatFunctor C D)
    (b : Bool) (x : C.Obj) : D.Obj :=
  match b with
  | true => F.obj x
  | false => G.obj x

private def nerveHomotopyEdge {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G)
    {x y : C.Obj} (f : C.Hom x y) :
    ∀ (bi bj : Bool), (bi = false → bj = false) →
      D.Hom (nerveHomotopyVert F G bi x) (nerveHomotopyVert F G bj y)
  | true, true, _ => F.map f
  | true, false, _ => D.comp (η.app y) (F.map f)
  | false, false, _ => G.map f
  | false, true, h => False.elim (Bool.noConfusion (h rfl))

private theorem nerveHomotopyEdge_id {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G)
    (x : C.Obj) (b : Bool) (hb : b = false → b = false) :
    nerveHomotopyEdge η (C.id x) b b hb = D.id (nerveHomotopyVert F G b x) := by
  cases b
  · exact G.map_id x
  · exact F.map_id x

private theorem nerveHomotopyEdge_comp {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G)
    {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y)
    (bi bj bk : Bool)
    (hij : bi = false → bj = false) (hjk : bj = false → bk = false) :
    D.comp (nerveHomotopyEdge η g bj bk hjk) (nerveHomotopyEdge η f bi bj hij) =
      nerveHomotopyEdge η (C.comp g f) bi bk (fun h => hjk (hij h)) := by
  cases bi <;> cases bj <;> cases bk
  · exact (G.map_comp g f).symm
  · exact False.elim (Bool.noConfusion (hjk rfl))
  · exact False.elim (Bool.noConfusion (hij rfl))
  · exact False.elim (Bool.noConfusion (hij rfl))
  · dsimp only [nerveHomotopyEdge, nerveHomotopyVert]
    rw [← D.assoc, η.naturality g, D.assoc, ← F.map_comp]
  · exact False.elim (Bool.noConfusion (hjk rfl))
  · dsimp only [nerveHomotopyEdge, nerveHomotopyVert]
    rw [D.assoc, ← F.map_comp]
  · exact (F.map_comp g f).symm

private theorem mono_beq_false {n : Nat} (φ : MonoMap n 1) {i j : Fin (n + 1)}
    (hij : i.val ≤ j.val) (hi : ((φ.fn i).val == 0) = false) :
    ((φ.fn j).val == 0) = false := by
  have hle := φ.monotone i j hij
  have hne : (φ.fn i).val ≠ 0 := by
    intro h0
    rw [h0] at hi
    exact Bool.noConfusion hi
  have hne2 : (φ.fn j).val ≠ 0 := by omega
  exact beq_false_of_ne hne2

/-- A natural transformation `η : F ⇒ G` induces a simplicial homotopy `N(F) ≃ N(G)`. -/
private def nerveHomotopy {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G) :
    SimpHomotopy (nerveMap F) (nerveMap G) where
  hom :=
    { app := fun {n} p =>
        let σ : NerveSimplex C n := p.1
        let φ : MonoMap n 1 := p.2
        { vert := fun i => nerveHomotopyVert F G ((φ.fn i).val == 0) (σ.vert i)
          edge := fun i j hij =>
            nerveHomotopyEdge η (σ.edge i j hij)
              ((φ.fn i).val == 0) ((φ.fn j).val == 0) (mono_beq_false φ hij)
          edge_id := fun i => by
            rw [σ.edge_id i]
            exact nerveHomotopyEdge_id η (σ.vert i) ((φ.fn i).val == 0)
              (mono_beq_false φ (Nat.le_refl _))
          edge_comp := fun i j k hij hjk => by
            rw [nerveHomotopyEdge_comp, σ.edge_comp] }
      natural := fun f p => by
        apply nerveSimplex_ext
        · rfl
        · intro _ _ _
          exact HEq.rfl }
  at_zero := fun σ => by
    apply nerveSimplex_ext
    · rfl
    · intro _ _ _
      exact HEq.rfl
  at_one := fun σ => by
    apply nerveSimplex_ext
    · rfl
    · intro _ _ _
      exact HEq.rfl

private theorem nerveMap_id (C : SmallCat) :
    nerveMap (CatFunctor.id C) = SimpMap.id (nerve C) := by
  cases C
  rfl

private theorem nerveMap_comp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    nerveMap (CatFunctor.comp G F) = SimpMap.comp (nerveMap G) (nerveMap F) := by
  rfl

/-- An equivalence of small categories induces a simplicial homotopy equivalence on nerves. -/
private def catEquivToSimpEquiv {C D : SmallCat} (e : CatEquiv C D) :
    SimpHomotopyEquiv (nerve C) (nerve D) where
  toFun := nerveMap e.toFun
  invFun := nerveMap e.invFun
  left_inv := by
    rw [← nerveMap_comp, ← nerveMap_id]
    exact nerveHomotopy e.unitIso.inv
  right_inv := by
    rw [← nerveMap_comp, ← nerveMap_id]
    exact nerveHomotopy e.counitIso.hom

/-- Post-composition of a simplicial homotopy equivalence with a strict simplicial isomorphism. -/
private def simpHomotopyEquivCompIso {X Y Z : SimpSet}
    (e : SimpHomotopyEquiv X Y) (f : SimpMap Y Z) (g : SimpMap Z Y)
    (hgf : ∀ {n} (y : Y.obj n), g.app (f.app y) = y)
    (hfg : ∀ {n} (z : Z.obj n), f.app (g.app z) = z) :
    SimpHomotopyEquiv X Z where
  toFun := SimpMap.comp f e.toFun
  invFun := SimpMap.comp e.invFun g
  left_inv :=
    { hom := e.left_inv.hom
      at_zero := fun x => by
        rw [e.left_inv.at_zero]
        simp only [SimpMap.comp, hgf]
      at_one := fun x => e.left_inv.at_one x }
  right_inv :=
    { hom :=
        { app := fun p => f.app (e.right_inv.hom.app (g.app p.1, p.2))
          natural := fun φ p => by
            have hnat := e.right_inv.hom.natural φ (g.app p.1, p.2)
            simp only [SimpProd] at hnat ⊢
            rw [g.natural, hnat, f.natural] }
      at_zero := fun z => by
        dsimp only
        rw [e.right_inv.at_zero]
        rfl
      at_one := fun z => by
        dsimp only
        rw [e.right_inv.at_one]
        exact hfg z }

/-- Strict simplicial isomorphism `N(1) ≅ Δ⁰`. -/
private def nerveTerminalToDelta0 : SimpMap (nerve TerminalCat) Delta0 where
  app := fun _ => PUnit.unit
  natural := fun _ _ => rfl

private def delta0ToNerveTerminal : SimpMap Delta0 (nerve TerminalCat) where
  app := fun _ =>
    { vert := fun _ => PUnit.unit
      edge := fun _ _ _ => PUnit.unit
      edge_id := fun _ => rfl
      edge_comp := fun _ _ _ _ _ => rfl }
  natural := fun _ _ => rfl

private theorem nerveTerminal_left (σ : (nerve TerminalCat).obj n) :
    delta0ToNerveTerminal.app (nerveTerminalToDelta0.app σ) = σ := by
  apply nerveSimplex_ext
  · funext i
    rfl
  · intro i j hij
    exact HEq.rfl

/-- Strict simplicial isomorphism `N(C × D) ≅ N(C) × N(D)`. -/
private def nerveProdToSimpProd (C D : SmallCat) :
    SimpMap (nerve (ProdCat C D)) (SimpProd (nerve C) (nerve D)) where
  app := fun σ =>
    ( { vert := fun i => (σ.vert i).1
        edge := fun i j hij => (σ.edge i j hij).1
        edge_id := fun i => by
          have h := σ.edge_id i
          exact congrArg Prod.fst h
        edge_comp := fun i j k hij hjk => by
          have h := σ.edge_comp i j k hij hjk
          exact congrArg Prod.fst h },
      { vert := fun i => (σ.vert i).2
        edge := fun i j hij => (σ.edge i j hij).2
        edge_id := fun i => by
          have h := σ.edge_id i
          exact congrArg Prod.snd h
        edge_comp := fun i j k hij hjk => by
          have h := σ.edge_comp i j k hij hjk
          exact congrArg Prod.snd h } )
  natural := fun _ _ => rfl

private def simpProdToNerveProd (C D : SmallCat) :
    SimpMap (SimpProd (nerve C) (nerve D)) (nerve (ProdCat C D)) where
  app := fun p =>
    { vert := fun i => (p.1.vert i, p.2.vert i)
      edge := fun i j hij => (p.1.edge i j hij, p.2.edge i j hij)
      edge_id := fun i => by
        simp [ProdCat, p.1.edge_id, p.2.edge_id]
      edge_comp := fun i j k hij hjk => by
        simp [ProdCat, p.1.edge_comp, p.2.edge_comp] }
  natural := fun _ _ => rfl

private theorem nerveProd_left (C D : SmallCat) (σ : (nerve (ProdCat C D)).obj n) :
    (simpProdToNerveProd C D).app ((nerveProdToSimpProd C D).app σ) = σ := by
  apply nerveSimplex_ext
  · funext i
    rfl
  · intro i j hij
    exact HEq.rfl

private theorem nerveProd_right (C D : SmallCat) (p : (SimpProd (nerve C) (nerve D)).obj n) :
    (nerveProdToSimpProd C D).app ((simpProdToNerveProd C D).app p) = p := by
  cases p
  rfl

/-! ## 2. Part 1: Positive Preservation of Initial Objects and Binary Products -/

private theorem bicatInitial_implies_inftyInitial (C : Strict2Cat) (I : C.Obj)
    (hI : IsBicatInitial C I) : IsInftyInitial C I := by
  intro X
  obtain ⟨e⟩ := hI X
  exact ⟨simpHomotopyEquivCompIso (catEquivToSimpEquiv e)
    nerveTerminalToDelta0 delta0ToNerveTerminal
    (fun y => nerveTerminal_left y) (fun _ => rfl)⟩

private theorem bicatProduct_implies_inftyProduct (C : Strict2Cat) (A B P : C.Obj)
    (π₁ : (C.Hom P A).Obj) (π₂ : (C.Hom P B).Obj)
    (hP : IsBicatProduct C A B P π₁ π₂) : IsInftyProduct C A B P := by
  intro X
  obtain ⟨e, _⟩ := hP X
  exact ⟨simpHomotopyEquivCompIso (catEquivToSimpEquiv e)
    (nerveProdToSimpProd (C.Hom X A) (C.Hom X B))
    (simpProdToNerveProd (C.Hom X A) (C.Hom X B))
    (fun y => nerveProd_left (C.Hom X A) (C.Hom X B) y)
    (fun z => nerveProd_right (C.Hom X A) (C.Hom X B) z)⟩

/-! ## 3. Auxiliary Finite Categories for Counterexamples -/

private def EmptyCat : SmallCat where
  Obj := PEmpty
  Hom := fun x _ => x.elim
  id := fun x => x.elim
  comp := fun {x} => x.elim
  id_comp := fun {x} => x.elim
  comp_id := fun {x} => x.elim
  assoc := fun {w} => w.elim

private inductive ArrowObj where
  | f
  | g
  deriving DecidableEq

private def arrowLe : ArrowObj → ArrowObj → Prop
  | .f, _ => True
  | .g, .g => True
  | .g, .f => False

private theorem arrowLe_refl : ∀ x : ArrowObj, arrowLe x x
  | .f => trivial
  | .g => trivial

private theorem arrowLe_trans : ∀ {x y z : ArrowObj}, arrowLe x y → arrowLe y z → arrowLe x z
  | .f, _, _, _, _ => trivial
  | .g, .g, .g, _, _ => trivial
  | .g, .f, _, h, _ => False.elim h
  | .g, .g, .f, _, h => False.elim h

/-- The walking arrow category `2 = (f → g)` with one non-invertible morphism `f → g`. -/
private def WalkingArrowCat : SmallCat where
  Obj := ArrowObj
  Hom := fun x y => PLift (arrowLe x y)
  id := fun x => ⟨arrowLe_refl x⟩
  comp := fun h₁ h₂ => ⟨arrowLe_trans h₂.down h₁.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private theorem walkingArrow_not_iso :
    ¬ Nonempty (CatIso WalkingArrowCat .f .g) := by
  rintro ⟨iso⟩
  exact iso.inv.down

private theorem walkingArrow_not_equiv_terminal :
    ¬ Nonempty (CatEquiv WalkingArrowCat TerminalCat) := by
  rintro ⟨e⟩
  have hfg : WalkingArrowCat.Hom .g .f :=
    WalkingArrowCat.comp
      (e.unitIso.inv.app .f)
      (WalkingArrowCat.comp
        (e.invFun.map PUnit.unit)
        (e.unitIso.hom.app .g))
  exact hfg.down

private theorem walkingArrowContractible : IsSimpContractible (nerve WalkingArrowCat) := by
  let p : CatFunctor WalkingArrowCat TerminalCat :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let i₀ : CatFunctor TerminalCat WalkingArrowCat :=
    { obj := fun _ => .f
      map := fun _ => ⟨trivial⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let η : NatTrans (CatFunctor.comp i₀ p) (CatFunctor.id WalkingArrowCat) :=
    { app := fun _ => ⟨trivial⟩
      naturality := fun _ => rfl }
  let ε : NatTrans (CatFunctor.comp p i₀) (CatFunctor.id TerminalCat) :=
    { app := fun _ => PUnit.unit
      naturality := fun _ => rfl }
  have e : SimpHomotopyEquiv (nerve WalkingArrowCat) (nerve TerminalCat) :=
    { toFun := nerveMap p
      invFun := nerveMap i₀
      left_inv := by
        rw [← nerveMap_comp, ← nerveMap_id]
        exact nerveHomotopy η
      right_inv := by
        rw [← nerveMap_comp, ← nerveMap_id]
        exact nerveHomotopy ε }
  exact ⟨simpHomotopyEquivCompIso e nerveTerminalToDelta0 delta0ToNerveTerminal
    (fun y => nerveTerminal_left y) (fun _ => rfl)⟩

private theorem terminalContractible : IsSimpContractible (nerve TerminalCat) := by
  let eId : CatEquiv TerminalCat TerminalCat :=
    { toFun := CatFunctor.id TerminalCat
      invFun := CatFunctor.id TerminalCat
      unitIso :=
        { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          hom_inv := fun _ => rfl
          inv_hom := fun _ => rfl }
      counitIso :=
        { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          hom_inv := fun _ => rfl
          inv_hom := fun _ => rfl } }
  exact ⟨simpHomotopyEquivCompIso (catEquivToSimpEquiv eId)
    nerveTerminalToDelta0 delta0ToNerveTerminal
    (fun y => nerveTerminal_left y) (fun _ => rfl)⟩

/-! ## 4. Part 2: Zhen Lin's Free 2-Cell Counterexample -/

private inductive TwoObj where
  | zero
  | one

private def free2Hom : TwoObj → TwoObj → SmallCat
  | .zero, .zero => TerminalCat
  | .one, .one => TerminalCat
  | .zero, .one => WalkingArrowCat
  | .one, .zero => EmptyCat

private def free2Id1 : ∀ x : TwoObj, (free2Hom x x).Obj
  | .zero => PUnit.unit
  | .one => PUnit.unit

private def free2HcompObj : ∀ {x y z : TwoObj},
    (free2Hom y z).Obj → (free2Hom x y).Obj → (free2Hom x z).Obj
  | .zero, .zero, .zero, _, _ => PUnit.unit
  | .one, .one, .one, _, _ => PUnit.unit
  | .zero, .zero, .one, v, _ => v
  | .zero, .one, .one, _, u => u
  | .zero, .one, .zero, g, _ => g.elim
  | .one, .zero, .zero, _, f => f.elim
  | .one, .zero, .one, _, f => f.elim
  | .one, .one, .zero, g, _ => g.elim

private def free2HcompMap : ∀ {x y z : TwoObj}
    {g₁ g₂ : (free2Hom y z).Obj} {f₁ f₂ : (free2Hom x y).Obj},
    (free2Hom y z).Hom g₁ g₂ → (free2Hom x y).Hom f₁ f₂ →
    (free2Hom x z).Hom (free2HcompObj g₁ f₁) (free2HcompObj g₂ f₂)
  | .zero, .zero, .zero, _, _, _, _, _, _ => PUnit.unit
  | .one, .one, .one, _, _, _, _, _, _ => PUnit.unit
  | .zero, .zero, .one, _, _, _, _, β, _ => β
  | .zero, .one, .one, _, _, _, _, _, α => α
  | .zero, .one, .zero, g₁, _, _, _, _, _ => g₁.elim
  | .one, .zero, .zero, _, _, f₁, _, _, _ => f₁.elim
  | .one, .zero, .one, _, _, f₁, _, _, _ => f₁.elim
  | .one, .one, .zero, g₁, _, _, _, _, _ => g₁.elim

/-- The free 2-cell strict 2-category `2₂`: two objects `0, 1`, parallel 1-cells `f, g : 0 → 1`,
and a single non-invertible 2-cell `α : f ⇒ g`. -/
private def Free2Cell : Strict2Cat where
  Obj := TwoObj
  Hom := free2Hom
  id1 := free2Id1
  hcompObj := free2HcompObj
  hcompMap := free2HcompMap
  hcomp_id := fun {x y z} g f => by
    cases x <;> cases y <;> cases z
    · rfl
    · rfl
    · exact g.elim
    · rfl
    · exact f.elim
    · exact f.elim
    · exact g.elim
    · rfl
  hcomp_comp := fun {x y z} {g₁ g₂ g₃ f₁ f₂ f₃} β₂ β₁ α₂ α₁ => by
    cases x <;> cases y <;> cases z
    · rfl
    · rfl
    · exact g₁.elim
    · rfl
    · exact f₁.elim
    · exact f₁.elim
    · exact g₁.elim
    · rfl
  id1_hcompObj := fun {x y} f => by
    cases x <;> cases y
    · rfl
    · rfl
    · exact f.elim
    · rfl
  hcompObj_id1 := fun {x y} f => by
    cases x <;> cases y
    · rfl
    · rfl
    · exact f.elim
    · rfl
  hcompObj_assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;> first
      | rfl
      | exact f.elim
      | exact g.elim
      | exact h.elim

private theorem free2Cell_not_twoOne : ¬ IsTwoOneCat Free2Cell := by
  intro h
  have hiso := h (x := TwoObj.zero) (y := TwoObj.one) (f := ArrowObj.f) (g := ArrowObj.g) ⟨trivial⟩
  exact walkingArrow_not_iso hiso

private theorem free2Cell_zero_inftyInitial : IsInftyInitial Free2Cell .zero := by
  intro X
  cases X
  · exact terminalContractible
  · exact walkingArrowContractible

private theorem free2Cell_no_bicatInitial : ∀ I : Free2Cell.Obj, ¬ IsBicatInitial Free2Cell I := by
  intro I hI
  cases I
  · exact walkingArrow_not_equiv_terminal (hI .one)
  · obtain ⟨e⟩ := hI .zero
    exact (e.invFun.obj PUnit.unit).elim

/-! ## 5. Part 3: Failure of Preservation for Bicategorical Pseudo-Equalizers -/

private inductive ThreeObj where
  | bot
  | zero
  | one

private def free2BotHom : ThreeObj → ThreeObj → SmallCat
  | .bot, _ => TerminalCat
  | .zero, .bot => EmptyCat
  | .one, .bot => EmptyCat
  | .zero, .zero => TerminalCat
  | .one, .one => TerminalCat
  | .zero, .one => WalkingArrowCat
  | .one, .zero => EmptyCat

private def free2BotId1 : ∀ x : ThreeObj, (free2BotHom x x).Obj
  | .bot => PUnit.unit
  | .zero => PUnit.unit
  | .one => PUnit.unit

private def free2BotHcompObj : ∀ {x y z : ThreeObj},
    (free2BotHom y z).Obj → (free2BotHom x y).Obj → (free2BotHom x z).Obj
  | .bot, _, _, _, _ => PUnit.unit
  | .zero, .bot, _, _, f => f.elim
  | .one, .bot, _, _, f => f.elim
  | .zero, .zero, .bot, g, _ => g.elim
  | .zero, .zero, .zero, _, _ => PUnit.unit
  | .zero, .zero, .one, v, _ => v
  | .zero, .one, .bot, g, _ => g.elim
  | .zero, .one, .zero, g, _ => g.elim
  | .zero, .one, .one, _, u => u
  | .one, .zero, .bot, _, f => f.elim
  | .one, .zero, .zero, _, f => f.elim
  | .one, .zero, .one, _, f => f.elim
  | .one, .one, .bot, g, _ => g.elim
  | .one, .one, .zero, g, _ => g.elim
  | .one, .one, .one, _, _ => PUnit.unit

private def free2BotHcompMap : ∀ {x y z : ThreeObj}
    {g₁ g₂ : (free2BotHom y z).Obj} {f₁ f₂ : (free2BotHom x y).Obj},
    (free2BotHom y z).Hom g₁ g₂ → (free2BotHom x y).Hom f₁ f₂ →
    (free2BotHom x z).Hom (free2BotHcompObj g₁ f₁) (free2BotHcompObj g₂ f₂)
  | .bot, _, _, _, _, _, _, _, _ => PUnit.unit
  | .zero, .bot, _, _, _, f₁, _, _, _ => f₁.elim
  | .one, .bot, _, _, _, f₁, _, _, _ => f₁.elim
  | .zero, .zero, .bot, g₁, _, _, _, _, _ => g₁.elim
  | .zero, .zero, .zero, _, _, _, _, _, _ => PUnit.unit
  | .zero, .zero, .one, _, _, _, _, β, _ => β
  | .zero, .one, .bot, g₁, _, _, _, _, _ => g₁.elim
  | .zero, .one, .zero, g₁, _, _, _, _, _ => g₁.elim
  | .zero, .one, .one, _, _, _, _, _, α => α
  | .one, .zero, .bot, _, _, f₁, _, _, _ => f₁.elim
  | .one, .zero, .zero, _, _, f₁, _, _, _ => f₁.elim
  | .one, .zero, .one, _, _, f₁, _, _, _ => f₁.elim
  | .one, .one, .bot, g₁, _, _, _, _, _ => g₁.elim
  | .one, .one, .zero, g₁, _, _, _, _, _ => g₁.elim
  | .one, .one, .one, _, _, _, _, _, _ => PUnit.unit

/-- The free 2-cell with a strict initial object `⊥` adjoined. -/
private def Free2CellBot : Strict2Cat where
  Obj := ThreeObj
  Hom := free2BotHom
  id1 := free2BotId1
  hcompObj := free2BotHcompObj
  hcompMap := free2BotHcompMap
  hcomp_id := fun {x y z} g f => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact f.elim | exact g.elim
  hcomp_comp := fun {x y z} {g₁ g₂ g₃ f₁ f₂ f₃} β₂ β₁ α₂ α₁ => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact f₁.elim | exact g₁.elim
  id1_hcompObj := fun {x y} f => by
    cases x <;> cases y <;> first | rfl | exact f.elim
  hcompObj_id1 := fun {x y} f => by
    cases x <;> cases y <;> first | rfl | exact f.elim
  hcompObj_assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;> first
      | rfl | exact f.elim | exact g.elim | exact h.elim

private theorem free2CellBot_not_twoOne : ¬ IsTwoOneCat Free2CellBot := by
  intro h
  have hiso := h (x := ThreeObj.zero) (y := ThreeObj.one) (f := ArrowObj.f) (g := ArrowObj.g) ⟨trivial⟩
  exact walkingArrow_not_iso hiso

private def emptyEquiv (D : SmallCat) (hEmpty : D.Obj → False) : CatEquiv EmptyCat D where
  toFun :=
    { obj := fun x => x.elim
      map := fun {x} => x.elim
      map_id := fun x => x.elim
      map_comp := fun {x} => x.elim }
  invFun :=
    { obj := fun y => False.elim (hEmpty y)
      map := fun {y} => False.elim (hEmpty y)
      map_id := fun y => False.elim (hEmpty y)
      map_comp := fun {y} => False.elim (hEmpty y) }
  unitIso :=
    { hom := { app := fun x => x.elim, naturality := fun {x} => x.elim }
      inv := { app := fun x => x.elim, naturality := fun {x} => x.elim }
      hom_inv := fun x => x.elim
      inv_hom := fun x => x.elim }
  counitIso :=
    { hom := { app := fun y => False.elim (hEmpty y), naturality := fun {y} => False.elim (hEmpty y) }
      inv := { app := fun y => False.elim (hEmpty y), naturality := fun {y} => False.elim (hEmpty y) }
      hom_inv := fun y => False.elim (hEmpty y)
      inv_hom := fun y => False.elim (hEmpty y) }

private theorem free2CellBot_bot_bicatPseudoEq :
    IsBicatPseudoEqualizer Free2CellBot (A := .zero) (B := .one) ArrowObj.f ArrowObj.g .bot := by
  intro X
  cases X
  · -- X = bot: both hom-category and PseudoEqCat are equivalent to TerminalCat
    let pt : PseudoEqObj Free2CellBot .bot (A := .zero) (B := .one) ArrowObj.f ArrowObj.g :=
      { mor := PUnit.unit
        iso :=
          { hom := PUnit.unit
            inv := PUnit.unit
            hom_inv := rfl
            inv_hom := rfl } }
    exact ⟨{
      toFun :=
        { obj := fun _ => pt
          map := fun _ => { cell := PUnit.unit, comm := rfl }
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      invFun :=
        { obj := fun _ => PUnit.unit
          map := fun _ => PUnit.unit
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      unitIso :=
        { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          hom_inv := fun _ => rfl
          inv_hom := fun _ => rfl }
      counitIso :=
        { hom := { app := fun _ => { cell := PUnit.unit, comm := rfl }, naturality := fun _ => rfl }
          inv := { app := fun _ => { cell := PUnit.unit, comm := rfl }, naturality := fun _ => rfl }
          hom_inv := fun _ => rfl
          inv_hom := fun _ => rfl } }⟩
  · -- X = zero: PseudoEqCat is empty because f ≇ g in WalkingArrowCat
    refine ⟨emptyEquiv _ (fun p => ?_)⟩
    exact walkingArrow_not_iso ⟨p.iso⟩
  · -- X = one: PseudoEqCat is empty because Hom(one, zero) = EmptyCat
    refine ⟨emptyEquiv _ (fun p => ?_)⟩
    exact p.mor.elim

private theorem free2CellBot_bot_not_inftyEq :
    ¬ IsInftyEqualizer Free2CellBot (A := .zero) (B := .one) ArrowObj.f ArrowObj.g .bot := by
  intro hEq
  obtain ⟨e⟩ := hEq .zero
  -- Construct a 0-simplex in the homotopy equalizer at X = zero using the non-invertible 2-cell f → g
  let base0 : (nerve (Free2CellBot.Hom .zero .zero)).obj 0 :=
    { vert := fun _ => PUnit.unit
      edge := fun _ _ _ => PUnit.unit
      edge_id := fun _ => rfl
      edge_comp := fun _ _ _ _ _ => rfl }
  let witness :
      (SimpHoEq
        (nerveMap (postcompFunctor Free2CellBot .zero (A := .zero) (B := .one) ArrowObj.f))
        (nerveMap (postcompFunctor Free2CellBot .zero (A := .zero) (B := .one) ArrowObj.g))).obj 0 :=
    { base := base0
      path := fun {m} _α β =>
        { vert := fun i => if (β.fn i).val = 0 then ArrowObj.f else ArrowObj.g
          edge := fun i j hij =>
            ⟨by
              by_cases hi : (β.fn i).val = 0
              · simp only [hi, ↓reduceIte]
                exact trivial
              · have hj : ¬ ((β.fn j).val = 0) := by
                  intro h0
                  have hle := β.monotone i j hij
                  omega
                simp only [hi, hj, ↓reduceIte]
                exact trivial⟩
          edge_id := fun _ => rfl
          edge_comp := fun _ _ _ _ _ => rfl }
      path_nat := fun _u _α _β => by
        apply nerveSimplex_ext
        · rfl
        · intro _ _ _
          exact HEq.rfl
      path_zero := fun {m} _α => by
        apply nerveSimplex_ext
        · funext i
          rfl
        · intro _ _ _
          exact HEq.rfl
      path_one := fun {m} _α => by
        apply nerveSimplex_ext
        · funext i
          rfl
        · intro _ _ _
          exact HEq.rfl }
  let emptySimplex := e.invFun.app witness
  exact (emptySimplex.vert ⟨0, Nat.zero_lt_one⟩).elim

/-! ## 6. Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_178998.main :=
  ⟨bicatInitial_implies_inftyInitial,
   bicatProduct_implies_inftyProduct,
   ⟨Free2Cell, free2Cell_not_twoOne, ⟨.zero, free2Cell_zero_inftyInitial⟩, free2Cell_no_bicatInitial⟩,
   ⟨Free2CellBot, .zero, .one, .bot, ArrowObj.f, ArrowObj.g,
     free2CellBot_not_twoOne, free2CellBot_bot_bicatPseudoEq, free2CellBot_bot_not_inftyEq⟩⟩
