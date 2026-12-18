import OMAStatements.S_mo_137055

/-!
# Proof of MathOverflow 137055: Refined Cofinality Theorem for Homotopy Limits of Spaces

All helper definitions and lemmas are `private` and reachable from `OMA.solution`.
Zero `Classical.choice` is used.
-/

namespace OMA.S_mo_137055

/-! ## 1. Extensionality Helpers -/

private theorem simpMap_ext {K L : SimpSet} {f g : SimpMap K L}
    (h : ∀ (n : Nat) (x : K.obj n), f.app n x = g.app n x) : f = g := by
  have happ : f.app = g.app := by
    funext n x
    exact h n x
  cases f
  cases g
  dsimp only at happ
  subst happ
  rfl

private theorem simpNatTrans_ext {J : SmallCat} {A B : SimpDiagram J}
    {α β : SimpNatTrans A B}
    (h : ∀ (j : J.Obj) (n : Nat) (a : (A.obj j).obj n), (α.app j).app n a = (β.app j).app n a) :
    α = β := by
  have happ : α.app = β.app := by
    funext j
    exact simpMap_ext (h j)
  cases α
  cases β
  dsimp only at happ
  subst happ
  rfl

private theorem nerveSimplex_comma_ext {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {n : Nat}
    {σ₁ σ₂ : NerveSimplex (CommaCat F j) n}
    (hob : ∀ a : Fin (n + 1), σ₁.ob a = σ₂.ob a)
    (hu : ∀ (a b : Fin (n + 1)) (hab : a.val ≤ b.val), HEq (σ₁.hom a b hab).u (σ₂.hom a b hab).u) :
    σ₁ = σ₂ := by
  cases σ₁ with
  | mk ob₁ h₁ r₁ c₁ =>
    cases σ₂ with
    | mk ob₂ h₂ r₂ c₂ =>
      have hobe : ob₁ = ob₂ := funext hob
      subst hobe
      have hhe : h₁ = h₂ := by
        funext a b hab
        have hu' := eq_of_heq (hu a b hab)
        dsimp only at hu'
        cases e1 : h₁ a b hab
        cases e2 : h₂ a b hab
        rw [e1, e2] at hu'
        congr 1
      subst hhe
      rfl

/-! ## 2. Part 1: Bousfield-Kan Cofinality Factorization -/

private def liftToLast {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {k : Nat}
    (σ : NerveSimplex (CommaCat F j) k) :
    NerveSimplex (CommaCat (CatFunctor.id I) (σ.ob ⟨k, Nat.lt_succ_self k⟩).src) k where
  ob := fun a => {
    src := (σ.ob a).src
    hom := (σ.hom a ⟨k, Nat.lt_succ_self k⟩ (Nat.le_of_lt_succ a.isLt)).u
  }
  hom := fun a b hab => {
    u := (σ.hom a b hab).u
    comm := by
      dsimp only [CatFunctor.id]
      have hc := σ.hom_comp a b ⟨k, Nat.lt_succ_self k⟩ hab (Nat.le_of_lt_succ b.isLt)
      exact congrArg CommaHom.u hc
  }
  hom_refl := fun a => by
    have hr := σ.hom_refl a
    dsimp only [CommaCat, CatFunctor.id] at hr ⊢
    congr 1
    exact congrArg CommaHom.u hr
  hom_comp := fun a b c hab hbc => by
    have hc := σ.hom_comp a b c hab hbc
    dsimp only [CommaCat, CatFunctor.id] at hc ⊢
    congr 1
    exact congrArg CommaHom.u hc

private def sliceToComma {I J : SmallCat} (F : CatFunctor I J) (i : I.Obj) {k : Nat}
    (β : NerveSimplex (CommaCat (CatFunctor.id I) i) k) :
    NerveSimplex (CommaCat F (F.obj i)) k where
  ob := fun a => {
    src := (β.ob a).src
    hom := F.map (β.ob a).hom
  }
  hom := fun a b hab => {
    u := (β.hom a b hab).u
    comm := Eq.trans (F.map_comp _ _).symm (congrArg F.map (β.hom a b hab).comm)
  }
  hom_refl := fun a => by
    have hr := β.hom_refl a
    dsimp only [CommaCat, CatFunctor.id] at hr ⊢
    congr 1
    exact congrArg CommaHom.u hr
  hom_comp := fun a b c hab hbc => by
    have hc := β.hom_comp a b c hab hbc
    dsimp only [CommaCat, CatFunctor.id] at hc ⊢
    congr 1
    exact congrArg CommaHom.u hc

private def bkToNat {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (holim I (diagramComp X F)) (natSimp (underNerveDiagram F) X) where
  app := fun _ ρ => SimpNatTrans.mk
    (fun j => SimpMap.mk
      (fun k p =>
        let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
        (X.map (p.1.ob last).hom).app k
          ((ρ.app (p.1.ob last).src).app k (liftToLast p.1, p.2)))
      (fun {m k} β p => by
        dsimp only [prodDiagram, simpProd, underNerveDiagram, nerve, stdSimplex]
        let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        let lastK : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
        let t : Fin (k + 1) := β.toFun lastM
        have htk : t.val ≤ k := Nat.le_of_lt_succ t.isLt
        let u : I.Hom (p.1.ob t).src (p.1.ob lastK).src := (p.1.hom t lastK htk).u
        have hcomm : J.comp (p.1.ob lastK).hom (F.map u) = (p.1.ob t).hom :=
          (p.1.hom t lastK htk).comm
        rw [← hcomm, X.map_comp]
        dsimp only [SimpMap.comp]
        have hstep1 : (X.map (F.map u)).app m
            ((ρ.app (p.1.ob t).src).app m
              (liftToLast ((nerve (CommaCat F j)).map β p.1), MonoMap.comp p.2 β)) =
            (ρ.app (p.1.ob lastK).src).app m
              (commaNervePush (CatFunctor.id I) u (liftToLast ((nerve (CommaCat F j)).map β p.1)),
               MonoMap.comp p.2 β) :=
          (ρ.nat u m (liftToLast ((nerve (CommaCat F j)).map β p.1), MonoMap.comp p.2 β)).symm
        have hnerve :
            commaNervePush (CatFunctor.id I) u (liftToLast ((nerve (CommaCat F j)).map β p.1)) =
            (nerve (CommaCat (CatFunctor.id I) (p.1.ob lastK).src)).map β (liftToLast p.1) := by
          apply nerveSimplex_comma_ext
          · intro a
            dsimp only [commaNervePush, liftToLast, nerve, CatFunctor.id]
            have hc := p.1.hom_comp (β.toFun a) t lastK (β.mono (Nat.le_of_lt_succ a.isLt)) htk
            exact congrArg (CommaObj.mk (p.1.ob (β.toFun a)).src) (congrArg CommaHom.u hc)
          · intro _ _ _
            exact HEq.rfl
        have hρsimp : (ρ.app (p.1.ob lastK).src).app m
            ((nerve (CommaCat (CatFunctor.id I) (p.1.ob lastK).src)).map β (liftToLast p.1),
             MonoMap.comp p.2 β) =
            (X.obj (F.obj (p.1.ob lastK).src)).map β
              ((ρ.app (p.1.ob lastK).src).app k (liftToLast p.1, p.2)) :=
          (ρ.app (p.1.ob lastK).src).nat β (liftToLast p.1, p.2)
        have hinner : (X.map (F.map u)).app m
            ((ρ.app (p.1.ob t).src).app m
              (liftToLast ((nerve (CommaCat F j)).map β p.1), MonoMap.comp p.2 β)) =
            (X.obj (F.obj (p.1.ob lastK).src)).map β
              ((ρ.app (p.1.ob lastK).src).app k (liftToLast p.1, p.2)) :=
          Eq.trans hstep1
            (Eq.trans (congrArg (fun x => (ρ.app (p.1.ob lastK).src).app m (x, MonoMap.comp p.2 β)) hnerve)
              hρsimp)
        exact Eq.trans (congrArg ((X.map (p.1.ob lastK).hom).app m) hinner)
          ((X.map (p.1.ob lastK).hom).nat β _)))
    (fun {_ _} g k p => by
      dsimp only [prodDiagram, underNerveDiagram]
      let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      have hlift : liftToLast (commaNervePush F g p.1) = liftToLast p.1 := by
        apply nerveSimplex_comma_ext
        · intro _
          rfl
        · intro _ _ _
          exact HEq.rfl
      change (X.map (J.comp g (p.1.ob last).hom)).app k
          ((ρ.app (p.1.ob last).src).app k (liftToLast (commaNervePush F g p.1), p.2)) =
        (X.map g).app k ((X.map (p.1.ob last).hom).app k ((ρ.app (p.1.ob last).src).app k (liftToLast p.1, p.2)))
      rw [hlift, X.map_comp]
      rfl)
  nat := fun _ _ => rfl

private def bkFromNat {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (natSimp (underNerveDiagram F) X) (holim I (diagramComp X F)) where
  app := fun _ τ => SimpNatTrans.mk
    (fun i => SimpMap.mk
      (fun k p => (τ.app (F.obj i)).app k (sliceToComma F i p.1, p.2))
      (fun β p => (τ.app (F.obj i)).nat β (sliceToComma F i p.1, p.2)))
    (fun {i₁ i₂} u k p => by
      have hnat := τ.nat (F.map u) k (sliceToComma F i₁ p.1, p.2)
      dsimp only [prodDiagram, diagramComp, underNerveDiagram] at hnat ⊢
      have heq :
          sliceToComma F i₂ (commaNervePush (CatFunctor.id I) u p.1) =
          commaNervePush F (F.map u) (sliceToComma F i₁ p.1) := by
        apply nerveSimplex_comma_ext
        · intro a
          dsimp only [sliceToComma, commaNervePush]
          exact congrArg (CommaObj.mk (p.1.ob a).src) (F.map_comp u (p.1.ob a).hom)
        · intro _ _ _
          exact HEq.rfl
      rw [heq]
      exact hnat)
  nat := fun _ _ => rfl

private theorem commaObj_mk_eq {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj}
    (x : CommaObj F j) : ∀ (h : J.Hom (F.obj x.src) j), h = x.hom →
    ({ src := x.src, hom := h } : CommaObj F j) = x := by
  cases x with
  | mk sx _ =>
    intro _ heq
    exact congrArg (CommaObj.mk sx) heq

private theorem bk_cofinality_factorization (I J : SmallCat) (F : CatFunctor I J)
    (X : SimpDiagram J) :
    ∃ (toNat : SimpMap (holim I (diagramComp X F)) (natSimp (underNerveDiagram F) X))
      (fromNat : SimpMap (natSimp (underNerveDiagram F) X) (holim I (diagramComp X F))),
      SimpMap.comp fromNat toNat = SimpMap.id (holim I (diagramComp X F)) ∧
      SimpMap.comp toNat fromNat = SimpMap.id (natSimp (underNerveDiagram F) X) ∧
      SimpMap.comp toNat (holimRestr F X) = natSimpPrecomp (commaComparison F) := by
  refine ⟨bkToNat F X, bkFromNat F X, ?_, ?_, ?_⟩
  · apply simpMap_ext
    intro n ρ
    apply simpNatTrans_ext
    intro i k p
    dsimp only [SimpMap.comp, SimpMap.id, bkFromNat, bkToNat]
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hpush : commaNervePush (CatFunctor.id I) (p.1.ob last).hom (liftToLast (sliceToComma F i p.1)) = p.1 := by
      apply nerveSimplex_comma_ext
      · intro a
        exact commaObj_mk_eq (p.1.ob a) _ (p.1.hom a last (Nat.le_of_lt_succ a.isLt)).comm
      · intro _ _ _
        exact HEq.rfl
    exact Eq.trans (ρ.nat (p.1.ob last).hom k (liftToLast (sliceToComma F i p.1), p.2)).symm
      (congrArg (fun x => (ρ.app i).app k (x, p.2)) hpush)
  · apply simpMap_ext
    intro n τ
    apply simpNatTrans_ext
    intro j k p
    dsimp only [SimpMap.comp, SimpMap.id, bkToNat, bkFromNat]
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hpush : commaNervePush F (p.1.ob last).hom (sliceToComma F (p.1.ob last).src (liftToLast p.1)) = p.1 := by
      apply nerveSimplex_comma_ext
      · intro a
        exact commaObj_mk_eq (p.1.ob a) _ (p.1.hom a last (Nat.le_of_lt_succ a.isLt)).comm
      · intro _ _ _
        exact HEq.rfl
    exact Eq.trans (τ.nat (p.1.ob last).hom k (sliceToComma F (p.1.ob last).src (liftToLast p.1), p.2)).symm
      (congrArg (fun x => (τ.app j).app k (x, p.2)) hpush)
  · apply simpMap_ext
    intro n τ
    apply simpNatTrans_ext
    intro j k p
    dsimp only [SimpMap.comp, bkToNat, holimRestr, natSimpPrecomp]
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hpush :
        commaNervePush (CatFunctor.id J) (p.1.ob last).hom
          (functorOnSliceNerve F (p.1.ob last).src (liftToLast p.1)) =
        ((commaComparison F).app j).app k p.1 := by
      apply nerveSimplex_comma_ext
      · intro a
        dsimp only [commaNervePush, functorOnSliceNerve, liftToLast, commaComparison]
        have hca := (p.1.hom a last (Nat.le_of_lt_succ a.isLt)).comm
        exact congrArg (CommaObj.mk (F.obj (p.1.ob a).src)) hca
      · intro _ _ _
        exact HEq.rfl
    exact Eq.trans (τ.nat (p.1.ob last).hom k (functorOnSliceNerve F (p.1.ob last).src (liftToLast p.1), p.2)).symm
      (congrArg (fun x => (τ.app j).app k (x, p.2)) hpush)

/-! ## 3. Part 2: Classical Cofinality Theorem -/

private theorem natSimpPrecomp_id {J : SmallCat} (A X : SimpDiagram J) :
    natSimpPrecomp (X := X) (SimpNatTrans.id A) = SimpMap.id (natSimp A X) := by
  apply simpMap_ext
  intro n τ
  apply simpNatTrans_ext
  intro j k p
  rfl

private theorem natSimpPrecomp_comp {J : SmallCat} {A B C X : SimpDiagram J}
    (β : SimpNatTrans B C) (α : SimpNatTrans A B) :
    natSimpPrecomp (X := X) (SimpNatTrans.comp β α) =
      SimpMap.comp (natSimpPrecomp α) (natSimpPrecomp β) := by
  apply simpMap_ext
  intro n τ
  apply simpNatTrans_ext
  intro j k p
  rfl

private def natSimp_homotopy {J : SmallCat} {A B X : SimpDiagram J}
    {α β : SimpNatTrans A B} (H : SimpNatHomotopy α β) :
    SimpHomotopy (natSimpPrecomp (X := X) α) (natSimpPrecomp (X := X) β) where
  hom := {
    app := fun _ q => SimpNatTrans.mk
      (fun j => SimpMap.mk
        (fun k p => (q.1.app j).app k ((H.hom.app j).app k (p.1, MonoMap.comp q.2 p.2), p.2))
        (fun γ p => by
          dsimp only [prodDiagram, simpProd, stdSimplex]
          have h1 := (H.hom.app j).nat γ (p.1, MonoMap.comp q.2 p.2)
          dsimp only [prodDiagram, simpProd, stdSimplex] at h1
          have h2 := (q.1.app j).nat γ ((H.hom.app j).app _ (p.1, MonoMap.comp q.2 p.2), p.2)
          dsimp only [prodDiagram, simpProd, stdSimplex] at h2
          have hcomp : MonoMap.comp q.2 (MonoMap.comp p.2 γ) = MonoMap.comp (MonoMap.comp q.2 p.2) γ := rfl
          rw [hcomp, h1]
          exact h2))
      (fun f k p => by
        dsimp only [prodDiagram]
        have h1 := H.hom.nat f k (p.1, MonoMap.comp q.2 p.2)
        dsimp only [prodDiagram] at h1
        have h2 := q.1.nat f k ((H.hom.app _).app k (p.1, MonoMap.comp q.2 p.2), p.2)
        dsimp only [prodDiagram] at h2
        rw [h1]
        exact h2)
    nat := fun _ _ => rfl
  }
  at0 := fun n τ => by
    apply simpNatTrans_ext
    intro j k p
    dsimp only [natSimpPrecomp]
    have h0 : MonoMap.comp (delta1Const0 n) p.2 = delta1Const0 k := rfl
    rw [h0, H.at0 j k p.1]
  at1 := fun n τ => by
    apply simpNatTrans_ext
    intro j k p
    dsimp only [natSimpPrecomp]
    have h1 : MonoMap.comp (delta1Const1 n) p.2 = delta1Const1 k := rfl
    rw [h1, H.at1 j k p.1]

private theorem classical_cofinality (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J)
    (hEquiv : Nonempty (SimpNatHomotopyEquiv (commaComparison F))) :
    Nonempty (SimpHomotopyEquiv (holimRestr F X)) := by
  rcases hEquiv with ⟨E⟩
  rcases bk_cofinality_factorization I J F X with ⟨toNat, fromNat, hFT, _, hFac⟩
  let g : SimpMap (holim I (diagramComp X F)) (holim J X) :=
    SimpMap.comp (natSimpPrecomp (X := X) E.inv) toNat
  have hLeft : SimpMap.comp g (holimRestr F X) =
      natSimpPrecomp (X := X) (SimpNatTrans.comp (commaComparison F) E.inv) := by
    apply simpMap_ext
    intro n τ
    have h1 : (SimpMap.comp toNat (holimRestr F X)).app n τ =
        (natSimpPrecomp (X := X) (commaComparison F)).app n τ :=
      congrArg (fun f : SimpMap _ _ => f.app n τ) hFac
    dsimp only [SimpMap.comp, g] at h1 ⊢
    rw [h1]
    exact (congrArg (fun f : SimpMap _ _ => f.app n τ)
      (natSimpPrecomp_comp (X := X) (commaComparison F) E.inv)).symm
  have hRight : SimpMap.comp (holimRestr F X) g =
      SimpMap.comp fromNat
        (SimpMap.comp (natSimpPrecomp (X := X) (SimpNatTrans.comp E.inv (commaComparison F))) toNat) := by
    apply simpMap_ext
    intro n ρ
    have h1 : (holimRestr F X).app n (g.app n ρ) =
        fromNat.app n (toNat.app n ((holimRestr F X).app n (g.app n ρ))) := by
      have hft := congrArg (fun f : SimpMap _ _ => f.app n ((holimRestr F X).app n (g.app n ρ))) hFT
      exact hft.symm
    have h2 : toNat.app n ((holimRestr F X).app n (g.app n ρ)) =
        (natSimpPrecomp (X := X) (commaComparison F)).app n (g.app n ρ) :=
      congrArg (fun f : SimpMap _ _ => f.app n (g.app n ρ)) hFac
    dsimp only [SimpMap.comp] at h1 h2 ⊢
    rw [h1, h2]
    have h3 := congrArg (fun f : SimpMap _ _ => f.app n (toNat.app n ρ))
      (natSimpPrecomp_comp (X := X) E.inv (commaComparison F))
    exact congrArg (fromNat.app n) h3.symm
  have hLHom : SimpHomotopy (SimpMap.comp g (holimRestr F X)) (SimpMap.id (holim J X)) := by
    have hid : SimpMap.id (holim J X) =
        natSimpPrecomp (X := X) (SimpNatTrans.id (underNerveDiagram (CatFunctor.id J))) :=
      (natSimpPrecomp_id (underNerveDiagram (CatFunctor.id J)) X).symm
    rw [hLeft, hid]
    exact natSimp_homotopy E.rightHom
  have hBaseR : SimpHomotopy
      (natSimpPrecomp (X := X) (SimpNatTrans.comp E.inv (commaComparison F)))
      (SimpMap.id (natSimp (underNerveDiagram F) X)) := by
    rw [← natSimpPrecomp_id (underNerveDiagram F) X]
    exact natSimp_homotopy E.leftHom
  have hRHom : SimpHomotopy (SimpMap.comp (holimRestr F X) g) (SimpMap.id (holim I (diagramComp X F))) := by
    rw [hRight]
    exact {
      hom := {
        app := fun n p => fromNat.app n (hBaseR.hom.app n (toNat.app n p.1, p.2))
        nat := fun α p => by
          dsimp only [simpProd]
          rw [toNat.nat α p.1]
          have hn := hBaseR.hom.nat α (toNat.app _ p.1, p.2)
          dsimp only [simpProd] at hn
          rw [hn, fromNat.nat α _]
      }
      at0 := fun n ρ => by
        dsimp only [SimpMap.comp]
        rw [hBaseR.at0 n (toNat.app n ρ)]
      at1 := fun n ρ => by
        dsimp only [SimpMap.id]
        rw [hBaseR.at1 n (toNat.app n ρ)]
        exact congrArg (fun f : SimpMap _ _ => f.app n ρ) hFT
    }
  exact ⟨{ inv := g, leftHom := hLHom, rightHom := hRHom }⟩

/-! ## 4. Part 3: Refined Connectivity Cofinality Theorem -/

private def findFlatStep {q : Nat} (s : Fin (q + 1) → Nat)
    (hmono : ∀ (i : Nat) (hi : i < q), s ⟨i, by omega⟩ ≤ s ⟨i + 1, by omega⟩) :
    (m : Nat) → (hm : m ≤ q) →
      PLift (m ≤ s ⟨m, by omega⟩) ⊕
        (Σ' (i : Nat) (hi : i < m), PLift (s ⟨i, by omega⟩ = s ⟨i + 1, by omega⟩))
  | 0, _ => Sum.inl ⟨Nat.zero_le _⟩
  | m + 1, hm =>
      match findFlatStep s hmono m (by omega) with
      | Sum.inr ⟨i, hi, ⟨heq⟩⟩ => Sum.inr ⟨i, by omega, ⟨heq⟩⟩
      | Sum.inl ⟨hle⟩ =>
          if hlt : s ⟨m, by omega⟩ < s ⟨m + 1, by omega⟩ then
            Sum.inl ⟨by omega⟩
          else
            Sum.inr ⟨m, by omega, ⟨by
              have hle' := hmono m (by omega)
              omega⟩⟩

private def degenMap (q' i : Nat) (hi : i ≤ q') : MonoMap (q' + 1) q' where
  toFun := fun t =>
    if h : t.val ≤ i then ⟨t.val, by omega⟩ else ⟨t.val - 1, by omega⟩
  mono := fun {a b} hab => by
    by_cases ha : a.val ≤ i <;> by_cases hb : b.val ≤ i <;>
      simp only [ha, hb, ↓reduceDIte] <;> omega

private def faceSkip (q' i : Nat) : MonoMap q' (q' + 1) where
  toFun := fun t =>
    if t.val ≤ i then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  mono := fun {a b} hab => by
    by_cases ha : a.val ≤ i <;> by_cases hb : b.val ≤ i <;>
      simp only [ha, hb, ↓reduceIte] <;> omega

private theorem monoMap_factors_degen {q' r i : Nat} (hi : i ≤ q') (α : MonoMap (q' + 1) r)
    (heq : α.toFun ⟨i, by omega⟩ = α.toFun ⟨i + 1, by omega⟩) :
    MonoMap.comp (MonoMap.comp α (faceSkip q' i)) (degenMap q' i hi) = α := by
  cases α with
  | mk f hf =>
    dsimp only [MonoMap.comp, faceSkip, degenMap] at heq ⊢
    congr 1
    funext t
    by_cases ht : t.val ≤ i
    · simp only [ht, ↓reduceDIte, ↓reduceIte]
    · by_cases ht1 : t.val = i + 1
      · have hle : t.val - 1 ≤ i := by omega
        simp only [ht, hle, ↓reduceDIte, ↓reduceIte]
        have h1 : (⟨t.val - 1, by omega⟩ : Fin (q' + 2)) = ⟨i, by omega⟩ := by
          apply Fin.ext
          dsimp only
          omega
        have h2 : (⟨i + 1, by omega⟩ : Fin (q' + 2)) = t := by
          apply Fin.ext
          dsimp only
          omega
        rw [h1, heq, h2]
      · have hgt : ¬ (t.val - 1 ≤ i) := by omega
        simp only [ht, hgt, ↓reduceDIte, ↓reduceIte]
        have h3 : (⟨t.val - 1 + 1, by omega⟩ : Fin (q' + 2)) = t := by
          apply Fin.ext
          dsimp only
          omega
        rw [h3]

private theorem monotone_pair_degen {q' r k : Nat} (α : MonoMap (q' + 1) r) (β : MonoMap (q' + 1) k)
    (hlt : r + k < q' + 1) :
    ∃ (i : Nat) (hi : i ≤ q'),
      MonoMap.comp (MonoMap.comp α (faceSkip q' i)) (degenMap q' i hi) = α ∧
      MonoMap.comp (MonoMap.comp β (faceSkip q' i)) (degenMap q' i hi) = β := by
  let s : Fin (q' + 2) → Nat := fun t => (α.toFun t).val + (β.toFun t).val
  have hmono : ∀ (i : Nat) (hi : i < q' + 1), s ⟨i, by omega⟩ ≤ s ⟨i + 1, by omega⟩ := by
    intro i hi
    have h1 := α.mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Nat.le_succ i)
    have h2 := β.mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Nat.le_succ i)
    dsimp only [s]
    omega
  match findFlatStep s hmono (q' + 1) (Nat.le_refl _) with
  | Sum.inl ⟨hge⟩ =>
      have ha : (α.toFun ⟨q' + 1, by omega⟩).val ≤ r := Nat.le_of_lt_succ (α.toFun _).isLt
      have hb : (β.toFun ⟨q' + 1, by omega⟩).val ≤ k := Nat.le_of_lt_succ (β.toFun _).isLt
      dsimp only [s] at hge
      omega
  | Sum.inr ⟨i, hi, ⟨hflat⟩⟩ =>
      have ha1 := α.mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Nat.le_succ i)
      have hb1 := β.mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Nat.le_succ i)
      dsimp only [s] at hflat
      have haEq : α.toFun ⟨i, by omega⟩ = α.toFun ⟨i + 1, by omega⟩ := by
        apply Fin.ext
        omega
      have hbEq : β.toFun ⟨i, by omega⟩ = β.toFun ⟨i + 1, by omega⟩ := by
        apply Fin.ext
        omega
      exact ⟨i, by omega,
        monoMap_factors_degen (by omega) α haEq,
        monoMap_factors_degen (by omega) β hbEq⟩

private theorem simpMap_eq_of_relDim {A B Y : SimpSet} {ι : SimpMap A B} {c d k : Nat}
    (hConn : IsStrictlyConnected Y c) (hRel : RelDimLe ι d) (hdk : d + k ≤ c)
    (f g : SimpMap (simpProd B (stdSimplex k)) Y)
    (hAgree : ∀ (q : Nat) (a : A.obj q) (β : MonoMap q k),
      f.app q (ι.app q a, β) = g.app q (ι.app q a, β)) :
    ∀ (q : Nat) (b : B.obj q) (β : MonoMap q k), f.app q (b, β) = g.app q (b, β) := by
  intro q
  induction q with
  | zero =>
      intro b β
      rcases hRel 0 b with ⟨a, ha⟩ | ⟨_, _, _, _, _⟩
      · rw [← ha]
        exact hAgree 0 a β
      · exact hConn 0 (by omega) _ _
  | succ q' ih =>
      intro b β
      rcases hRel (q' + 1) b with ⟨a, ha⟩ | ⟨r, hr, α, y, hy⟩
      · rw [← ha]
        exact hAgree (q' + 1) a β
      · by_cases hqc : q' + 1 ≤ c
        · exact hConn (q' + 1) hqc _ _
        · have hlt : r + k < q' + 1 := by omega
          rcases monotone_pair_degen α β hlt with ⟨i, hi, hα, hβ⟩
          have hb : b = B.map (degenMap q' i hi) (B.map (MonoMap.comp α (faceSkip q' i)) y) := by
            rw [← hy, ← B.map_comp, hα]
          have hpair : (b, β) =
              (simpProd B (stdSimplex k)).map (degenMap q' i hi)
                (B.map (MonoMap.comp α (faceSkip q' i)) y, MonoMap.comp β (faceSkip q' i)) := by
            dsimp only [simpProd, stdSimplex]
            rw [← hb, hβ]
          exact Eq.trans (congrArg (f.app (q' + 1)) hpair)
            (Eq.trans (f.nat (degenMap q' i hi) _)
              (Eq.trans (congrArg (Y.map (degenMap q' i hi)) (ih _ _))
                (Eq.trans (g.nat (degenMap q' i hi) _).symm
                  (congrArg (g.app (q' + 1)) hpair.symm))))

private def emptySimpSet : SimpSet where
  obj := fun _ => Empty
  map := fun _ e => Empty.elim e
  map_id := fun _ e => Empty.elim e
  map_comp := fun _ _ e => Empty.elim e

private def emptyToSimp (B : SimpSet) : SimpMap emptySimpSet B where
  app := fun _ e => Empty.elim e
  nat := fun _ e => Empty.elim e

private theorem simpMap_subsingleton_of_dimLe {B Y : SimpSet} {c d k : Nat}
    (hConn : IsStrictlyConnected Y c) (hDim : DimLe B d) (hdk : d + k ≤ c)
    (f g : SimpMap (simpProd B (stdSimplex k)) Y) :
    ∀ (q : Nat) (b : B.obj q) (β : MonoMap q k), f.app q (b, β) = g.app q (b, β) :=
  simpMap_eq_of_relDim (ι := emptyToSimp B) hConn
    (fun q x => Or.inr (hDim q x)) hdk f g (fun _ a _ => Empty.elim a)

private theorem refined_cofinality_inj (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J)
    (c d k : Nat)
    (hConn : ∀ j : J.Obj, IsStrictlyConnected (X.obj j) c)
    (hRel : ∀ j : J.Obj, RelDimLe ((commaComparison F).app j) d)
    (hdk : d + k ≤ c)
    (σ₁ σ₂ : (holim J X).obj k)
    (hEq : (holimRestr F X).app k σ₁ = (holimRestr F X).app k σ₂) : σ₁ = σ₂ := by
  rcases bk_cofinality_factorization I J F X with ⟨toNat, _, _, _, hFac⟩
  have hPre : (natSimpPrecomp (X := X) (commaComparison F)).app k σ₁ =
      (natSimpPrecomp (X := X) (commaComparison F)).app k σ₂ := by
    have h1 := congrArg (fun f : SimpMap _ _ => f.app k σ₁) hFac
    have h2 := congrArg (fun f : SimpMap _ _ => f.app k σ₂) hFac
    dsimp only [SimpMap.comp] at h1 h2
    rw [← h1, ← h2, hEq]
  apply simpNatTrans_ext
  intro j q p
  cases p with
  | mk b β =>
    exact simpMap_eq_of_relDim (hConn j) (hRel j) hdk (σ₁.app j) (σ₂.app j)
      (fun q' a β' => by
        have hp := congrArg (fun (τ : SimpNatTrans _ X) => (τ.app j).app q' (a, β')) hPre
        exact hp)
      q b β

private def basepointHolimSimplex {J : SmallCat} {X : SimpDiagram J}
    (pt : PointedDiagram X) (k : Nat) : (holim J X).obj k :=
  SimpNatTrans.mk
    (fun j => SimpMap.mk
      (fun q _ => (pt.pt j).app q ())
      (fun α _ => (pt.pt j).nat α ()))
    (fun f q _ => (pt.nat f q).symm)

private theorem refined_cofinality_bij (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J)
    (c d k : Nat)
    (hPt : Nonempty (PointedDiagram X))
    (hConn : ∀ j : J.Obj, IsStrictlyConnected (X.obj j) c)
    (hDimI : ∀ i : I.Obj, DimLe ((underNerveDiagram (CatFunctor.id I)).obj i) d)
    (hDimJ : ∀ j : J.Obj, DimLe ((underNerveDiagram (CatFunctor.id J)).obj j) d)
    (hdk : d + k ≤ c) :
    (∀ σ₁ σ₂ : (holim J X).obj k,
      (holimRestr F X).app k σ₁ = (holimRestr F X).app k σ₂ → σ₁ = σ₂) ∧
    (∀ τ : (holim I (diagramComp X F)).obj k,
      ∃ σ : (holim J X).obj k, (holimRestr F X).app k σ = τ) := by
  refine ⟨?_, ?_⟩
  · exact refined_cofinality_inj I J F X c d k hConn
      (fun j q x => Or.inr (hDimJ j q x)) hdk
  · rcases hPt with ⟨pt⟩
    intro τ
    refine ⟨basepointHolimSimplex pt k, ?_⟩
    apply simpNatTrans_ext
    intro i q p
    cases p with
    | mk b β =>
      exact simpMap_subsingleton_of_dimLe (hConn (F.obj i)) (hDimI i) hdk
        (((holimRestr F X).app k (basepointHolimSimplex pt k)).app i) (τ.app i) q b β

/-! ## 5. Part 4: Punctured-Cube Baby Example (`P_+(0) -> P_+(1)`) & Sharpness Separation -/

private theorem puncCube0_dimLe_1 (i : puncCube0.Obj) :
    DimLe ((underNerveDiagram (CatFunctor.id puncCube0)).obj i) 1 := by
  intro q σ
  let α : MonoMap q 0 := {
    toFun := fun _ => ⟨0, by omega⟩
    mono := fun _ => Nat.le_refl 0
  }
  let y : NerveSimplex (CommaCat (CatFunctor.id puncCube0) i) 0 := {
    ob := fun _ => { src := (), hom := () }
    hom := fun _ _ _ => { u := (), comm := rfl }
    hom_refl := fun _ => rfl
    hom_comp := fun _ _ _ _ _ => rfl
  }
  refine ⟨0, by omega, α, y, ?_⟩
  apply nerveSimplex_comma_ext
  · intro a
    cases σ.ob a
    rfl
  · intro a b hab
    cases (σ.hom a b hab).u
    exact HEq.rfl

private theorem punc1Hom_heq {a₁ b₁ a₂ b₂ : Punc1Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (u₁ : PLift (punc1Le a₁ b₁)) (u₂ : PLift (punc1Le a₂ b₂)) : HEq u₁ u₂ := by
  subst ha
  subst hb
  cases u₁
  cases u₂
  exact HEq.rfl

private theorem punc1CommaHom_eq {j : Punc1Obj} {x y : CommaObj (CatFunctor.id puncCube1) j}
    (h₁ h₂ : CommaHom x y) : h₁ = h₂ := by
  cases h₁ with
  | mk u₁ _ =>
    cases h₂ with
    | mk u₂ _ =>
      cases u₁
      cases u₂
      rfl

private theorem punc1CommaObj_eq {j : Punc1Obj} {x y : CommaObj (CatFunctor.id puncCube1) j}
    (h : x.src = y.src) : x = y := by
  cases x with
  | mk sx hx =>
    cases y with
    | mk sy hy =>
      dsimp only at h
      subst h
      cases hx
      cases hy
      rfl

private theorem puncCube1_dimLe_1 (j : Punc1Obj) :
    DimLe ((underNerveDiagram (CatFunctor.id puncCube1)).obj j) 1 := by
  intro q σ
  cases hvq : (σ.ob ⟨q, by omega⟩).src with
  | s0 =>
      let α : MonoMap q 0 := {
        toFun := fun _ => ⟨0, by omega⟩
        mono := fun _ => Nat.le_refl 0
      }
      let y : NerveSimplex (CommaCat (CatFunctor.id puncCube1) j) 0 := {
        ob := fun _ => σ.ob ⟨q, by omega⟩
        hom := fun _ _ _ => (CommaCat (CatFunctor.id puncCube1) j).id (σ.ob ⟨q, by omega⟩)
        hom_refl := fun _ => punc1CommaHom_eq _ _
        hom_comp := fun _ _ _ _ _ => punc1CommaHom_eq _ _
      }
      have hsrc : ∀ a : Fin (q + 1), (σ.ob a).src = Punc1Obj.s0 := by
        intro a
        have hle : punc1Le (σ.ob a).src (σ.ob ⟨q, by omega⟩).src :=
          (σ.hom a ⟨q, by omega⟩ (Nat.le_of_lt_succ a.isLt)).u.down
        rw [hvq] at hle
        cases h : (σ.ob a).src with
        | s0 => rfl
        | s1 => rw [h] at hle; exact False.elim hle
        | top => rw [h] at hle; exact False.elim hle
      refine ⟨0, by omega, α, y, ?_⟩
      apply nerveSimplex_comma_ext
      · intro a
        exact punc1CommaObj_eq (hvq.trans (hsrc a).symm)
      · intro a b _
        exact punc1Hom_heq (hvq.trans (hsrc a).symm) (hvq.trans (hsrc b).symm) _ _
  | s1 =>
      let α : MonoMap q 0 := {
        toFun := fun _ => ⟨0, by omega⟩
        mono := fun _ => Nat.le_refl 0
      }
      let y : NerveSimplex (CommaCat (CatFunctor.id puncCube1) j) 0 := {
        ob := fun _ => σ.ob ⟨q, by omega⟩
        hom := fun _ _ _ => (CommaCat (CatFunctor.id puncCube1) j).id (σ.ob ⟨q, by omega⟩)
        hom_refl := fun _ => punc1CommaHom_eq _ _
        hom_comp := fun _ _ _ _ _ => punc1CommaHom_eq _ _
      }
      have hsrc : ∀ a : Fin (q + 1), (σ.ob a).src = Punc1Obj.s1 := by
        intro a
        have hle : punc1Le (σ.ob a).src (σ.ob ⟨q, by omega⟩).src :=
          (σ.hom a ⟨q, by omega⟩ (Nat.le_of_lt_succ a.isLt)).u.down
        rw [hvq] at hle
        cases h : (σ.ob a).src with
        | s1 => rfl
        | s0 => rw [h] at hle; exact False.elim hle
        | top => rw [h] at hle; exact False.elim hle
      refine ⟨0, by omega, α, y, ?_⟩
      apply nerveSimplex_comma_ext
      · intro a
        exact punc1CommaObj_eq (hvq.trans (hsrc a).symm)
      · intro a b _
        exact punc1Hom_heq (hvq.trans (hsrc a).symm) (hvq.trans (hsrc b).symm) _ _
  | top =>
      let α : MonoMap q 1 := {
        toFun := fun a =>
          match (σ.ob a).src with
          | Punc1Obj.top => ⟨1, by omega⟩
          | _ => ⟨0, by omega⟩
        mono := fun {a b} hab => by
          have hle : punc1Le (σ.ob a).src (σ.ob b).src := (σ.hom a b hab).u.down
          cases ha : (σ.ob a).src <;> cases hb : (σ.ob b).src <;> simp only [ha, hb] at hle ⊢
          · exact Nat.le_refl 0
          · exact False.elim hle
          · exact Nat.zero_le 1
          · exact False.elim hle
          · exact Nat.le_refl 0
          · exact Nat.zero_le 1
          · exact False.elim hle
          · exact False.elim hle
          · exact Nat.le_refl 1
      }
      let y : NerveSimplex (CommaCat (CatFunctor.id puncCube1) j) 1 := {
        ob := fun t => if t.val = 0 then σ.ob ⟨0, by omega⟩ else σ.ob ⟨q, by omega⟩
        hom := fun a b hab =>
          if ha : a.val = 0 then
            if hb : b.val = 0 then
              by
                simp only [ha, hb, ↓reduceIte]
                exact (CommaCat (CatFunctor.id puncCube1) j).id (σ.ob ⟨0, by omega⟩)
            else
              by
                simp only [ha, hb, ↓reduceIte]
                exact σ.hom ⟨0, by omega⟩ ⟨q, by omega⟩ (Nat.zero_le q)
          else
            by
              have hb : b.val ≠ 0 := by omega
              simp only [ha, hb, ↓reduceIte]
              exact (CommaCat (CatFunctor.id puncCube1) j).id (σ.ob ⟨q, by omega⟩)
        hom_refl := fun _ => punc1CommaHom_eq _ _
        hom_comp := fun _ _ _ _ _ => punc1CommaHom_eq _ _
      }
      have hsrc : ∀ c : Fin (q + 1), (y.ob (α.toFun c)).src = (σ.ob c).src := by
        intro c
        have hle0 : punc1Le (σ.ob ⟨0, by omega⟩).src (σ.ob c).src :=
          (σ.hom ⟨0, by omega⟩ c (Nat.zero_le c.val)).u.down
        dsimp only [α, y]
        cases hc : (σ.ob c).src with
        | top =>
            dsimp only
            exact hvq
        | s0 =>
            dsimp only
            rw [hc] at hle0
            cases h0 : (σ.ob ⟨0, by omega⟩).src with
            | s0 => simp only [↓reduceIte]; exact h0
            | s1 => rw [h0] at hle0; exact False.elim hle0
            | top => rw [h0] at hle0; exact False.elim hle0
        | s1 =>
            dsimp only
            rw [hc] at hle0
            cases h0 : (σ.ob ⟨0, by omega⟩).src with
            | s1 => simp only [↓reduceIte]; exact h0
            | s0 => rw [h0] at hle0; exact False.elim hle0
            | top => rw [h0] at hle0; exact False.elim hle0
      refine ⟨1, Nat.le_refl 1, α, y, ?_⟩
      apply nerveSimplex_comma_ext
      · intro a
        exact punc1CommaObj_eq (hsrc a)
      · intro a b _
        exact punc1Hom_heq (hsrc a) (hsrc b) _ _

private theorem baby_connected_0 (j : Punc1Obj) :
    IsStrictlyConnected (babyDiagram.obj j) 0 := by
  intro q hq a b
  have hq0 : q = 0 := by omega
  subst hq0
  cases j with
  | s0 => rfl
  | s1 => rfl
  | top =>
      cases a with
      | mk ob1 h1 r1 c1 =>
        cases b with
        | mk ob2 h2 r2 c2 =>
          have hob : ob1 = ob2 := by
            funext t
            rfl
          subst hob
          have hh : h1 = h2 := by
            funext u v huv
            cases u with
            | mk uv huv =>
              cases v with
              | mk vv hvv =>
                have hu : uv = 0 := by omega
                have hv : vv = 0 := by omega
                subst hu
                subst hv
                exact (r1 ⟨0, by omega⟩).trans (r2 ⟨0, by omega⟩).symm
          subst hh
          rfl

private def babyTrivEdge (a b : Punc1Obj) : Bool :=
  match a, b with
  | Punc1Obj.s0, Punc1Obj.top => true
  | _, _ => false

private def babyHolim0 : (holim puncCube1 babyDiagram).obj 0 :=
  SimpNatTrans.mk
    (fun j =>
      match j with
      | Punc1Obj.s0 => SimpMap.mk (fun _ _ => ()) (fun _ _ => rfl)
      | Punc1Obj.s1 => SimpMap.mk (fun _ _ => ()) (fun _ _ => rfl)
      | Punc1Obj.top => SimpMap.mk
          (fun _ _ => {
            ob := fun _ => ()
            hom := fun _ _ _ => false
            hom_refl := fun _ => rfl
            hom_comp := fun _ _ _ _ _ => rfl
          })
          (fun _ _ => rfl))
    (fun {x y} _ _ _ => by
      cases x <;> cases y <;> rfl)

private def babyHolim1 : (holim puncCube1 babyDiagram).obj 0 :=
  SimpNatTrans.mk
    (fun j =>
      match j with
      | Punc1Obj.s0 => SimpMap.mk (fun _ _ => ()) (fun _ _ => rfl)
      | Punc1Obj.s1 => SimpMap.mk (fun _ _ => ()) (fun _ _ => rfl)
      | Punc1Obj.top => SimpMap.mk
          (fun _ p => {
            ob := fun _ => ()
            hom := fun a b _ => babyTrivEdge (p.1.ob a).src (p.1.ob b).src
            hom_refl := fun a => by
              cases (p.1.ob a).src <;> rfl
            hom_comp := fun a b c hab hbc => by
              have h1 : punc1Le (p.1.ob a).src (p.1.ob b).src := (p.1.hom a b hab).u.down
              have h2 : punc1Le (p.1.ob b).src (p.1.ob c).src := (p.1.hom b c hbc).u.down
              cases ha : (p.1.ob a).src <;> cases hb : (p.1.ob b).src <;> cases hc : (p.1.ob c).src <;>
                simp only [ha, hb, hc, babyTrivEdge, bz2Cat] at h1 h2 ⊢ <;>
                first | rfl | exact False.elim h1 | exact False.elim h2
          })
          (fun _ _ => rfl))
    (fun {x y} f k p => by
      cases x with
      | s0 =>
          cases y with
          | s0 => rfl
          | s1 => exact False.elim f.down
          | top =>
              dsimp only [babyDiagram, ptToBZ2, prodDiagram, underNerveDiagram, commaNervePush]
              congr 1
              funext a b hab
              have ha0 : (p.1.ob a).src = Punc1Obj.s0 := by
                have h := (p.1.ob a).hom.down
                cases hs : (p.1.ob a).src with
                | s0 => rfl
                | s1 => rw [hs] at h; exact False.elim h
                | top => rw [hs] at h; exact False.elim h
              have hb0 : (p.1.ob b).src = Punc1Obj.s0 := by
                have h := (p.1.ob b).hom.down
                cases hs : (p.1.ob b).src with
                | s0 => rfl
                | s1 => rw [hs] at h; exact False.elim h
                | top => rw [hs] at h; exact False.elim h
              rw [ha0, hb0]
              rfl
      | s1 =>
          cases y with
          | s0 => exact False.elim f.down
          | s1 => rfl
          | top =>
              dsimp only [babyDiagram, ptToBZ2, prodDiagram, underNerveDiagram, commaNervePush]
              congr 1
              funext a b hab
              have ha1 : (p.1.ob a).src = Punc1Obj.s1 := by
                have h := (p.1.ob a).hom.down
                cases hs : (p.1.ob a).src with
                | s1 => rfl
                | s0 => rw [hs] at h; exact False.elim h
                | top => rw [hs] at h; exact False.elim h
              have hb1 : (p.1.ob b).src = Punc1Obj.s1 := by
                have h := (p.1.ob b).hom.down
                cases hs : (p.1.ob b).src with
                | s1 => rfl
                | s0 => rw [hs] at h; exact False.elim h
                | top => rw [hs] at h; exact False.elim h
              rw [ha1, hb1]
              rfl
      | top =>
          cases y with
          | s0 => exact False.elim f.down
          | s1 => exact False.elim f.down
          | top => rfl)

private def edgeS0Top : NerveSimplex (CommaCat (CatFunctor.id puncCube1) Punc1Obj.top) 1 where
  ob := fun a =>
    if a.val = 0 then { src := Punc1Obj.s0, hom := ⟨trivial⟩ }
    else { src := Punc1Obj.top, hom := ⟨trivial⟩ }
  hom := fun a b hab => {
    u := ⟨by
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
        simp only [ha, hb, ↓reduceIte, punc1Le] <;> omega⟩
    comm := rfl
  }
  hom_refl := fun _ => rfl
  hom_comp := fun _ _ _ _ _ => rfl

private theorem baby_sharp_counterexample :
    ∃ σ₁ σ₂ : (holim puncCube1 babyDiagram).obj 0,
      σ₁ ≠ σ₂ ∧
      (holimRestr puncCubeIncl babyDiagram).app 0 σ₁ =
        (holimRestr puncCubeIncl babyDiagram).app 0 σ₂ := by
  refine ⟨babyHolim0, babyHolim1, ?_, ?_⟩
  · intro hEq
    let m0 : MonoMap 1 0 := {
      toFun := fun _ => ⟨0, by omega⟩
      mono := fun _ => Nat.le_refl 0
    }
    have hv := congrArg
      (fun (σ : (holim puncCube1 babyDiagram).obj 0) =>
        ((σ.app Punc1Obj.top).app 1 (edgeS0Top, m0)).hom ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
      hEq
    change false = true at hv
    exact Bool.noConfusion hv
  · apply simpNatTrans_ext
    intro i k p
    cases i
    dsimp only [holimRestr, babyHolim0, babyHolim1, puncCubeIncl, functorOnSliceNerve]
    rfl

end OMA.S_mo_137055

theorem OMA.solution : type_of% @OMA.S_mo_137055.main :=
  ⟨OMA.S_mo_137055.bk_cofinality_factorization,
   OMA.S_mo_137055.classical_cofinality,
   ⟨OMA.S_mo_137055.refined_cofinality_inj,
    OMA.S_mo_137055.refined_cofinality_bij⟩,
   ⟨fun X hPt hConn =>
      OMA.S_mo_137055.refined_cofinality_bij
        OMA.S_mo_137055.puncCube0 OMA.S_mo_137055.puncCube1 OMA.S_mo_137055.puncCubeIncl X 1 1 0
        hPt hConn OMA.S_mo_137055.puncCube0_dimLe_1 OMA.S_mo_137055.puncCube1_dimLe_1 (by omega),
    ⟨OMA.S_mo_137055.baby_connected_0,
     OMA.S_mo_137055.baby_sharp_counterexample⟩⟩⟩
