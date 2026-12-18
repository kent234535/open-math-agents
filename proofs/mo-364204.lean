import OMAStatements.S_mo_364204

open OMA.S_mo_364204

namespace OMA.P_mo_364204

/-! ## 1. Abelian Group and Extensionality Helpers -/

private lemma ab_neg_zero (M : AbGroup) : M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero
  rw [M.zero_add] at h
  exact h

private lemma ab_neg_add_cancel_left (M : AbGroup) (a : M.G) :
    M.add (M.neg a) a = M.zero := by
  rw [M.add_comm, M.add_neg]

private lemma ab_add_cancel_right (M : AbGroup) (a b : M.G) :
    M.add (M.add a b) (M.neg b) = a := by
  rw [M.add_assoc, M.add_neg, M.add_zero]

private lemma ab_eq_of_neg_add_eq_zero (M : AbGroup) {a b : M.G}
    (h : M.add (M.neg a) b = M.zero) : a = b := by
  have h1 := congrArg (M.add a) h
  rw [← M.add_assoc, M.add_neg, M.zero_add, M.add_zero] at h1
  exact h1.symm

private lemma ab_add_eq_iff_sub (M : AbGroup) {a b c : M.G}
    (h : M.add a b = c) : a = M.add c (M.neg b) := by
  rw [← h, ab_add_cancel_right]

private lemma ab_eq_of_eq_add_neg (M : AbGroup) {a b c : M.G}
    (h : a = M.add c (M.neg b)) : M.add a b = c := by
  rw [h, M.add_assoc, ab_neg_add_cancel_left, M.add_zero]

private lemma ab_neg_add (M : AbGroup) (a b : M.G) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have h1 : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a),
        M.add_assoc, M.add_neg, M.add_zero, M.add_neg]
  have h2 := congrArg (M.add (M.neg (M.add a b))) h1
  rw [← M.add_assoc, ab_neg_add_cancel_left, M.zero_add, M.add_zero] at h2
  exact h2.symm

private lemma ab_sub_add_sub (M : AbGroup) (a b c : M.G) :
    M.add (M.add a (M.neg b)) (M.add b (M.neg c)) = M.add a (M.neg c) := by
  rw [M.add_assoc, ← M.add_assoc (M.neg b), ab_neg_add_cancel_left, M.zero_add]

private lemma ab_sub_add_sub_comm (M : AbGroup) (a b c d : M.G) :
    M.add (M.add a (M.neg b)) (M.add c (M.neg d)) =
      M.add (M.add a c) (M.neg (M.add b d)) := by
  rw [ab_neg_add, M.add_assoc, ← M.add_assoc (M.neg b),
      M.add_comm (M.neg b) c, M.add_assoc, ← M.add_assoc]

private lemma abHom_ext {M N : AbGroup} {f g : AbHom M N}
    (h : ∀ x : M.G, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private lemma chainMap_ext {X Y : ChainComplex} {f g : ChainMap X Y}
    (h : ∀ (n : Nat) (x : (X.deg n).G), (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f
  cases g
  congr
  funext n
  exact abHom_ext (h n)

private lemma chainNullHomotopy_ext {X Y : ChainComplex} {f : ChainMap X Y}
    {h₁ h₂ : ChainNullHomotopy f}
    (heq : ∀ (n : Nat) (x : (X.deg n).G), (h₁.h n).toFun x = (h₂.h n).toFun x) : h₁ = h₂ := by
  cases h₁
  cases h₂
  congr
  funext n
  exact abHom_ext (heq n)

private lemma chainHomotopy_ext {X Y : ChainComplex} {f g : ChainMap X Y}
    {s₁ s₂ : ChainHomotopy f g}
    (heq : ∀ (n : Nat) (x : (X.deg n).G), (s₁.s n).toFun x = (s₂.s n).toFun x) : s₁ = s₂ := by
  cases s₁
  cases s₂
  congr
  funext n
  exact abHom_ext (heq n)

private lemma chainNatTrans_ext {C : SmallCat} {A B : ChainDiagram C}
    {u v : ChainNatTrans A B}
    (h : ∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
      ((u.app X).f n).toFun x = ((v.app X).f n).toFun x) : u = v := by
  cases u
  cases v
  congr
  funext X
  exact chainMap_ext (h X)

private lemma functorialNullHomotopy_ext {C : SmallCat} {A D : ChainDiagram C}
    {τ : ChainNatTrans A D} {h₁ h₂ : FunctorialNullHomotopy τ}
    (heq : ∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
      ((h₁.atObj X).h n).toFun x = ((h₂.atObj X).h n).toFun x) : h₁ = h₂ := by
  cases h₁
  cases h₂
  congr
  funext X
  exact chainNullHomotopy_ext (heq X)

private lemma functorialHomotopy_ext {C : SmallCat} {A B : ChainDiagram C}
    {α β : ChainNatTrans A B} {s₁ s₂ : FunctorialHomotopy α β}
    (heq : ∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
      ((s₁.atObj X).s n).toFun x = ((s₂.atObj X).s n).toFun x) : s₁ = s₂ := by
  cases s₁
  cases s₂
  congr
  funext X
  exact chainHomotopy_ext (heq X)

private lemma sigma_fh_ext {C : SmallCat} {A B C_ : ChainDiagram C}
    {u : ChainNatTrans B C_} {α : ChainNatTrans A C_}
    {β₁ β₂ : ChainNatTrans A B}
    {s₁ : FunctorialHomotopy α (ChainNatTrans.comp u β₁)}
    {s₂ : FunctorialHomotopy α (ChainNatTrans.comp u β₂)}
    (hβ : β₁ = β₂)
    (hs : ∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
      ((s₁.atObj X).s n).toFun x = ((s₂.atObj X).s n).toFun x) :
    (⟨β₁, s₁⟩ : Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) =
      ⟨β₂, s₂⟩ := by
  subst hβ
  congr 1
  exact functorialHomotopy_ext hs

/-! ## 2. Part 1: Mapping Cone Lifting Bijection -/

private def coneToLiftBeta {C : SmallCat} {A B C_ : ChainDiagram C}
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_)
    (h : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)) :
    ChainNatTrans A B where
  app := fun X => {
    f := fun n => {
      toFun := fun x => (((h.atObj X).h n).toFun x).2
      map_zero := congrArg Prod.snd ((h.atObj X).h n).map_zero
      map_add := fun a b => congrArg Prod.snd (((h.atObj X).h n).map_add a b)
      map_neg := fun a => congrArg Prod.snd (((h.atObj X).h n).map_neg a)
    }
    comm := fun n x => by
      have hsucc := congrArg Prod.snd ((h.atObj X).atSucc n x)
      dsimp only [ChainNatTrans.comp, ChainMap.comp, coneIncl, coneDiagram, mappingCone, abProd] at hsucc
      exact ab_eq_of_neg_add_eq_zero ((B.obj X).deg n) hsucc
  }
  nat := fun f n x => by
    have hnat := congrArg Prod.snd (h.nat f n x)
    dsimp only [coneDiagram] at hnat
    exact hnat

private def coneToLiftHomotopy {C : SmallCat} {A B C_ : ChainDiagram C}
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_)
    (h : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)) :
    FunctorialHomotopy α (ChainNatTrans.comp u (coneToLiftBeta u α h)) where
  atObj := fun X => {
    s := fun n => {
      toFun := fun x => (((h.atObj X).h n).toFun x).1
      map_zero := congrArg Prod.fst ((h.atObj X).h n).map_zero
      map_add := fun a b => congrArg Prod.fst (((h.atObj X).h n).map_add a b)
      map_neg := fun a => congrArg Prod.fst (((h.atObj X).h n).map_neg a)
    }
    at0 := fun x => by
      have h0 := (h.atObj X).at0 x
      dsimp only [ChainNatTrans.comp, ChainMap.comp, coneIncl, coneDiagram, mappingCone] at h0
      exact ab_add_eq_iff_sub ((C_.obj X).deg 0) h0
    atSucc := fun n x => by
      have hsucc := congrArg Prod.fst ((h.atObj X).atSucc n x)
      dsimp only [ChainNatTrans.comp, ChainMap.comp, coneIncl, coneDiagram, mappingCone, abProd] at hsucc
      have hrearr :
          ((C_.obj X).deg (n + 1)).add
            (((C_.obj X).deg (n + 1)).add
              (((C_.obj X).d (n + 1)).toFun ((((h.atObj X).h (n + 1)).toFun x).1))
              ((((h.atObj X).h n).toFun (((A.obj X).d n).toFun x)).1))
            (((u.app X).f (n + 1)).toFun ((((h.atObj X).h (n + 1)).toFun x).2)) =
          ((α.app X).f (n + 1)).toFun x := by
        rw [((C_.obj X).deg (n + 1)).add_assoc,
            ((C_.obj X).deg (n + 1)).add_comm ((((h.atObj X).h n).toFun (((A.obj X).d n).toFun x)).1),
            ← ((C_.obj X).deg (n + 1)).add_assoc]
        exact hsucc
      exact ab_add_eq_iff_sub ((C_.obj X).deg (n + 1)) hrearr
  }
  nat := fun f n x => by
    have hnat := congrArg Prod.fst (h.nat f n x)
    dsimp only [coneDiagram] at hnat
    exact hnat

private def coneFromLift {C : SmallCat} {A B C_ : ChainDiagram C}
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_)
    (p : Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) :
    FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) where
  atObj := fun X => {
    h := fun n => {
      toFun := fun x => (((p.2.atObj X).s n).toFun x, ((p.1.app X).f n).toFun x)
      map_zero := Prod.ext ((p.2.atObj X).s n).map_zero ((p.1.app X).f n).map_zero
      map_add := fun a b => Prod.ext (((p.2.atObj X).s n).map_add a b) (((p.1.app X).f n).map_add a b)
      map_neg := fun a => Prod.ext (((p.2.atObj X).s n).map_neg a) (((p.1.app X).f n).map_neg a)
    }
    at0 := fun x => by
      dsimp only [ChainNatTrans.comp, ChainMap.comp, coneIncl, coneDiagram, mappingCone]
      exact ab_eq_of_eq_add_neg ((C_.obj X).deg 0) ((p.2.atObj X).at0 x)
    atSucc := fun n x => by
      dsimp only [ChainNatTrans.comp, ChainMap.comp, coneIncl, coneDiagram, mappingCone, abProd]
      apply Prod.ext
      · have hs := ab_eq_of_eq_add_neg ((C_.obj X).deg (n + 1)) ((p.2.atObj X).atSucc n x)
        dsimp only [ChainNatTrans.comp, ChainMap.comp] at hs
        rw [((C_.obj X).deg (n + 1)).add_assoc,
            ((C_.obj X).deg (n + 1)).add_comm (((u.app X).f (n + 1)).toFun (((p.1.app X).f (n + 1)).toFun x)),
            ← ((C_.obj X).deg (n + 1)).add_assoc]
        exact hs
      · rw [(p.1.app X).comm n x, ab_neg_add_cancel_left]
  }
  nat := fun f n x => by
    dsimp only [coneDiagram]
    exact Prod.ext (p.2.nat f n x) (p.1.nat f n x)

private theorem cone_lift_bijection
    (C : SmallCat) (A B C_ : ChainDiagram C)
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_) :
    ∃ (toLift : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) →
          Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β))
      (fromLift : (Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) →
          FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)),
      (∀ h, fromLift (toLift h) = h) ∧
      (∀ p, toLift (fromLift p) = p) := by
  refine ⟨fun h => ⟨coneToLiftBeta u α h, coneToLiftHomotopy u α h⟩,
          coneFromLift u α, ?_, ?_⟩
  · intro h
    apply functorialNullHomotopy_ext
    intro X n x
    exact Prod.ext rfl rfl
  · intro p
    rcases p with ⟨β, s⟩
    apply sigma_fh_ext
    · apply chainNatTrans_ext
      intro X n x
      rfl
    · intro X n x
      rfl

/-! ## 3. Part 2: Obstruction 1-Cocycle and π₁-Vanishing Coherence -/

private def obstructionShift1Map {C : SmallCat} {A D : ChainDiagram C}
    (τ : ChainNatTrans A D) (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X))
    {X Y : C.Obj} (f : C.Hom X Y) : Shift1Map (A.obj X) (D.obj Y) where
  g := fun n => {
    toFun := fun x =>
      ((D.obj Y).deg (n + 1)).add
        (((D.map f).f (n + 1)).toFun (((h X).h n).toFun x))
        (((D.obj Y).deg (n + 1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))
    map_zero := by
      rw [((h X).h n).map_zero, ((D.map f).f (n + 1)).map_zero,
          ((A.map f).f n).map_zero, ((h Y).h n).map_zero,
          ab_neg_zero, ((D.obj Y).deg (n + 1)).add_zero]
    map_add := fun a b => by
      rw [((h X).h n).map_add, ((D.map f).f (n + 1)).map_add,
          ((A.map f).f n).map_add, ((h Y).h n).map_add]
      exact (ab_sub_add_sub_comm ((D.obj Y).deg (n + 1)) _ _ _ _).symm
    map_neg := fun a => by
      rw [((h X).h n).map_neg, ((D.map f).f (n + 1)).map_neg,
          ((A.map f).f n).map_neg, ((h Y).h n).map_neg]
      exact (ab_neg_add ((D.obj Y).deg (n + 1)) _ _).symm
  }
  at0 := fun x => by
    dsimp only
    rw [((D.obj Y).d 0).map_add, ((D.obj Y).d 0).map_neg,
        (D.map f).comm 0 (((h X).h 0).toFun x), (h X).at0 x,
        (h Y).at0 (((A.map f).f 0).toFun x), τ.nat f 0 x,
        ((D.obj Y).deg 0).add_neg]
  atSucc := fun n x => by
    dsimp only
    rw [((D.obj Y).d (n + 1)).map_add, ((D.obj Y).d (n + 1)).map_neg,
        (D.map f).comm (n + 1) (((h X).h (n + 1)).toFun x),
        ← (A.map f).comm n x,
        ab_sub_add_sub_comm ((D.obj Y).deg (n + 1)),
        ← ((D.map f).f (n + 1)).map_add,
        (h X).atSucc n x,
        (h Y).atSucc n (((A.map f).f (n + 1)).toFun x),
        τ.nat f (n + 1) x,
        ((D.obj Y).deg (n + 1)).add_neg]

private theorem obstruction_cocycle
    (C : SmallCat) (A D : ChainDiagram C) (τ : ChainNatTrans A D)
    (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)) :
    ∃ δ : ∀ {X Y : C.Obj}, C.Hom X Y → Shift1Map (A.obj X) (D.obj Y),
      (∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
        ((δ f).g n).toFun x =
          ((D.obj Y).deg (n + 1)).add
            (((D.map f).f (n + 1)).toFun (((h X).h n).toFun x))
            (((D.obj Y).deg (n + 1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))) ∧
      (∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
        ((δ (C.id X)).g n).toFun x = ((D.obj X).deg (n + 1)).zero) ∧
      (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
        ((δ (C.comp g f)).g n).toFun x =
          ((D.obj Z).deg (n + 1)).add
            (((D.map g).f (n + 1)).toFun (((δ f).g n).toFun x))
            (((δ g).g n).toFun (((A.map f).f n).toFun x))) := by
  refine ⟨fun f => obstructionShift1Map τ h f, ?_, ?_, ?_⟩
  · intro _ _ _ _ _
    rfl
  · intro X n x
    dsimp only [obstructionShift1Map]
    rw [D.map_id X (n + 1), A.map_id X n, ((D.obj X).deg (n + 1)).add_neg]
  · intro X Y Z g f n x
    dsimp only [obstructionShift1Map]
    rw [((D.map g).f (n + 1)).map_add, ((D.map g).f (n + 1)).map_neg,
        ab_sub_add_sub ((D.obj Z).deg (n + 1)),
        ← D.map_comp g f (n + 1), ← A.map_comp g f n]

private theorem pi1_vanishing_coherent
    (C : SmallCat) (A D : ChainDiagram C) (τ : ChainNatTrans A D)
    (hPt : ∀ X : C.Obj, Nonempty (ChainNullHomotopy (τ.app X)))
    (hPi1 : ∀ (X Y : C.Obj) (δ : Shift1Map (A.obj X) (D.obj Y)), Nonempty (Shift1NullHomotopy δ)) :
    Nonempty (CoherentNullHomotopy τ) := by
  let h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X) := fun X => Classical.choice (hPt X)
  refine ⟨{ atObj := h, coh := fun {X Y} f => ?_ }⟩
  rcases hPi1 X Y (obstructionShift1Map τ h f) with ⟨s⟩
  exact ⟨s.k, s.at0, s.atSucc⟩

/-! ## 4. Part 3: Concrete Counterexample on the Arrow Category -/

private theorem cex_pi0_zero :
    ∀ (x y : ArrowCat.Obj) (φ : ChainMap (cexA.obj x) (cexD.obj y)),
      Nonempty (ChainNullHomotopy φ) := by
  intro x y φ
  cases x <;> cases y
  · refine ⟨{
      h := fun _ => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      at0 := fun _ => rfl
      atSucc := fun _ _ => rfl
    }⟩
  · refine ⟨{
      h := fun n => match n with
        | 0 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        | _ + 1 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      at0 := fun _ => rfl
      atSucc := fun n u => by
        cases n with
        | zero =>
            dsimp only [cexA, cexD, zAt0, zAt1, intAb]
            exact ((φ.f 1).map_zero).symm
        | succ _ => rfl
    }⟩
  · refine ⟨{
      h := fun _ => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      at0 := fun _ => rfl
      atSucc := fun _ _ => rfl
    }⟩
  · refine ⟨{
      h := fun n => match n with
        | 0 => φ.f 1
        | _ + 1 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      at0 := fun _ => rfl
      atSucc := fun n u => by
        cases n with
        | zero =>
            dsimp only [cexA, cexD, coneIdZ, zAt1, intAb]
            exact Int.zero_add ((φ.f 1).toFun u)
        | succ _ => rfl
    }⟩

private theorem cex_no_coherent : ¬ Nonempty (CoherentNullHomotopy cexTau) := by
  rintro ⟨H⟩
  let v : Int := ((H.atObj true).h 0).toFun (1 : Int)
  have h1 : (0 : Int) + v = 1 := (H.atObj true).atSucc 0 (1 : Int)
  rw [Int.zero_add] at h1
  let f : ArrowCat.Hom false true := ⟨Or.inl rfl⟩
  rcases H.coh f with ⟨_, hk0, _⟩
  have h2 : (0 : Int) = (0 : Int) + -v := hk0 (1 : Int)
  rw [h1, Int.zero_add] at h2
  exact Int.noConfusion h2

private theorem cex_no_functorial : ¬ Nonempty (FunctorialNullHomotopy cexTau) := by
  rintro ⟨H⟩
  apply cex_no_coherent
  refine ⟨{
    atObj := H.atObj
    coh := fun {X Y} f => ⟨fun n => {
      toFun := fun _ => ((cexD.obj Y).deg (n + 2)).zero
      map_zero := rfl
      map_add := fun _ _ => (((cexD.obj Y).deg (n + 2)).zero_add _).symm
      map_neg := fun _ => (ab_neg_zero ((cexD.obj Y).deg (n + 2))).symm
    }, ?_, ?_⟩
  }⟩
  · intro x
    dsimp only
    rw [((cexD.obj Y).d 1).map_zero, H.nat f 0 x, ((cexD.obj Y).deg 1).add_neg]
  · intro n x
    dsimp only
    rw [((cexD.obj Y).d (n + 2)).map_zero, ab_neg_zero,
        ((cexD.obj Y).deg (n + 2)).add_zero, H.nat f (n + 1) x,
        ((cexD.obj Y).deg (n + 2)).add_neg]

private lemma zeroToCexD_comp_eq_zero (β : ChainNatTrans cexA zeroDiagram)
    (X : ArrowCat.Obj) (n : Nat) (x : ((cexA.obj X).deg n).G) :
    (((ChainNatTrans.comp zeroToCexD β).app X).f n).toFun x = ((cexD.obj X).deg n).zero := by
  cases X with
  | false => rfl
  | true =>
      cases n with
      | zero => rfl
      | succ k => cases k <;> rfl

private theorem cex_no_lift :
    ¬ ∃ β : ChainNatTrans cexA zeroDiagram,
        Nonempty (FunctorialHomotopy cexTau (ChainNatTrans.comp zeroToCexD β)) := by
  rintro ⟨β, ⟨s⟩⟩
  apply cex_no_functorial
  refine ⟨{
    atObj := fun X => {
      h := (s.atObj X).s
      at0 := fun x => by
        have h0 := (s.atObj X).at0 x
        rw [zeroToCexD_comp_eq_zero β X 0 x, ab_neg_zero, ((cexD.obj X).deg 0).add_zero] at h0
        exact h0
      atSucc := fun n x => by
        have hs := (s.atObj X).atSucc n x
        rw [zeroToCexD_comp_eq_zero β X (n + 1) x, ab_neg_zero,
            ((cexD.obj X).deg (n + 1)).add_zero] at hs
        exact hs
    }
    nat := s.nat
  }⟩

end OMA.P_mo_364204

theorem OMA.solution : type_of% @OMA.S_mo_364204.main :=
  ⟨OMA.P_mo_364204.cone_lift_bijection,
   ⟨OMA.P_mo_364204.obstruction_cocycle, OMA.P_mo_364204.pi1_vanishing_coherent⟩,
   OMA.P_mo_364204.cex_pi0_zero,
   OMA.P_mo_364204.cex_no_coherent,
   OMA.P_mo_364204.cex_no_functorial,
   OMA.P_mo_364204.cex_no_lift⟩
