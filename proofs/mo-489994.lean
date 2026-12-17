import OMAStatements.S_mo_489994

open OMA.S_mo_489994

namespace OMA.P_mo_489994

/-! ### 1. Basic abelian group, G-module, GHom, and Quotient helpers -/

private theorem ab_add_neg_cancel {A : Type} (aA : AbGroup A) (x : A) :
    aA.add x (aA.neg x) = aA.zero := by
  rw [aA.add_comm, aA.neg_add_cancel]

private theorem ab_neg_zero {A : Type} (aA : AbGroup A) :
    aA.neg aA.zero = aA.zero := by
  have h := aA.neg_add_cancel aA.zero
  rw [aA.add_zero] at h
  exact h

private theorem ab_neg_neg {A : Type} (aA : AbGroup A) (x : A) :
    aA.neg (aA.neg x) = x := by
  have h1 : aA.add (aA.neg (aA.neg x)) (aA.neg x) = aA.zero := aA.neg_add_cancel (aA.neg x)
  have h2 := congrArg (fun t => aA.add t x) h1
  rw [aA.add_assoc, aA.neg_add_cancel, aA.add_zero, aA.zero_add] at h2
  exact h2

private theorem ab_neg_add {A : Type} (aA : AbGroup A) (x y : A) :
    aA.neg (aA.add x y) = aA.add (aA.neg x) (aA.neg y) := by
  have h1 : aA.add (aA.add (aA.neg x) (aA.neg y)) (aA.add x y) = aA.zero := by
    calc aA.add (aA.add (aA.neg x) (aA.neg y)) (aA.add x y)
        = aA.add (aA.neg x) (aA.add (aA.neg y) (aA.add x y)) := aA.add_assoc _ _ _
      _ = aA.add (aA.neg x) (aA.add (aA.neg y) (aA.add y x)) := by rw [aA.add_comm x y]
      _ = aA.add (aA.neg x) (aA.add (aA.add (aA.neg y) y) x) := by rw [← aA.add_assoc (aA.neg y) y x]
      _ = aA.add (aA.neg x) (aA.add aA.zero x) := by rw [aA.neg_add_cancel]
      _ = aA.add (aA.neg x) x := by rw [aA.zero_add]
      _ = aA.zero := aA.neg_add_cancel x
  have h2 := congrArg (fun t => aA.add t (aA.neg (aA.add x y))) h1
  rw [aA.add_assoc, ab_add_neg_cancel, aA.add_zero, aA.zero_add] at h2
  exact h2.symm

private theorem ab_sub_eq_zero_iff {A : Type} (aA : AbGroup A) (x y : A) :
    aA.add x (aA.neg y) = aA.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => aA.add t y) h
    rw [aA.add_assoc, aA.neg_add_cancel, aA.add_zero, aA.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact ab_add_neg_cancel aA y

private theorem ab_neg_sub {A : Type} (aA : AbGroup A) (x y : A) :
    aA.neg (aA.add x (aA.neg y)) = aA.add y (aA.neg x) := by
  rw [ab_neg_add, ab_neg_neg, aA.add_comm]

private theorem ab_sub_trans {A : Type} (aA : AbGroup A) (x y z : A) :
    aA.add x (aA.neg z) = aA.add (aA.add x (aA.neg y)) (aA.add y (aA.neg z)) := by
  symm
  calc aA.add (aA.add x (aA.neg y)) (aA.add y (aA.neg z))
      = aA.add x (aA.add (aA.neg y) (aA.add y (aA.neg z))) := aA.add_assoc _ _ _
    _ = aA.add x (aA.add (aA.add (aA.neg y) y) (aA.neg z)) := by rw [← aA.add_assoc (aA.neg y)]
    _ = aA.add x (aA.add aA.zero (aA.neg z)) := by rw [aA.neg_add_cancel]
    _ = aA.add x (aA.neg z) := by rw [aA.zero_add]

private theorem ab_add4_rearr {A : Type} (aA : AbGroup A) (a b c d : A) :
    aA.add (aA.add a b) (aA.add c d) = aA.add (aA.add a c) (aA.add b d) := by
  calc aA.add (aA.add a b) (aA.add c d)
      = aA.add a (aA.add b (aA.add c d)) := aA.add_assoc _ _ _
    _ = aA.add a (aA.add (aA.add b c) d) := by rw [← aA.add_assoc b c d]
    _ = aA.add a (aA.add (aA.add c b) d) := by rw [aA.add_comm b c]
    _ = aA.add a (aA.add c (aA.add b d)) := by rw [aA.add_assoc c b d]
    _ = aA.add (aA.add a c) (aA.add b d) := (aA.add_assoc a c _).symm

private theorem gmod_act_zero {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (mA : GMod gG aA) (g : G) : mA.act g aA.zero = aA.zero := by
  have h : aA.add (mA.act g aA.zero) (mA.act g aA.zero) = mA.act g aA.zero := by
    rw [← mA.act_add, aA.zero_add]
  have h1 := congrArg (aA.add (aA.neg (mA.act g aA.zero))) h
  rw [← aA.add_assoc, aA.neg_add_cancel, aA.zero_add] at h1
  exact h1

private theorem gmod_act_neg {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (mA : GMod gG aA) (g : G) (x : A) : mA.act g (aA.neg x) = aA.neg (mA.act g x) := by
  have h : aA.add (mA.act g (aA.neg x)) (mA.act g x) = aA.zero := by
    rw [← mA.act_add, aA.neg_add_cancel, gmod_act_zero]
  have h1 := congrArg (fun t => aA.add t (aA.neg (mA.act g x))) h
  rw [aA.add_assoc, ab_add_neg_cancel, aA.add_zero, aA.zero_add] at h1
  exact h1

private theorem ghom_map_zero {G A B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aB : AbGroup B} {mA : GMod gG aA} {mB : GMod gG aB}
    (f : GHom mA mB) : f.toFun aA.zero = aB.zero := by
  have h : aB.add (f.toFun aA.zero) (f.toFun aA.zero) = f.toFun aA.zero := by
    rw [← f.map_add, aA.zero_add]
  have h1 := congrArg (aB.add (aB.neg (f.toFun aA.zero))) h
  rw [← aB.add_assoc, aB.neg_add_cancel, aB.zero_add] at h1
  exact h1

private theorem ghom_map_neg {G A B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aB : AbGroup B} {mA : GMod gG aA} {mB : GMod gG aB}
    (f : GHom mA mB) (x : A) : f.toFun (aA.neg x) = aB.neg (f.toFun x) := by
  have h : aB.add (f.toFun (aA.neg x)) (f.toFun x) = aB.zero := by
    rw [← f.map_add, aA.neg_add_cancel, ghom_map_zero]
  have h1 := congrArg (fun t => aB.add t (aB.neg (f.toFun x))) h
  rw [aB.add_assoc, ab_add_neg_cancel, aB.add_zero, aB.zero_add] at h1
  exact h1

private def ghom_zero {G A B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aB : AbGroup B} (mA : GMod gG aA) (mB : GMod gG aB) : GHom mA mB where
  toFun _ := aB.zero
  map_add _ _ := (aB.zero_add aB.zero).symm
  map_act g _ := (gmod_act_zero mB g).symm

private def ghom_add {G A B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aB : AbGroup B} {mA : GMod gG aA} {mB : GMod gG aB}
    (f₁ f₂ : GHom mA mB) : GHom mA mB where
  toFun x := aB.add (f₁.toFun x) (f₂.toFun x)
  map_add x y := by
    rw [f₁.map_add, f₂.map_add, ab_add4_rearr]
  map_act g x := by
    rw [f₁.map_act, f₂.map_act, mB.act_add]

private def ghom_neg {G A B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aB : AbGroup B} {mA : GMod gG aA} {mB : GMod gG aB}
    (f : GHom mA mB) : GHom mA mB where
  toFun x := aB.neg (f.toFun x)
  map_add x y := by
    rw [f.map_add, ab_neg_add]
  map_act g x := by
    rw [f.map_act, gmod_act_neg]

private def ghom_comp {G A B C : Type} {gG : GroupData G}
    {aA : AbGroup A} {aB : AbGroup B} {aC : AbGroup C}
    {mA : GMod gG aA} {mB : GMod gG aB} {mC : GMod gG aC}
    (g : GHom mB mC) (f : GHom mA mB) : GHom mA mC where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_act h x := by rw [f.map_act, g.map_act]

private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let P : Quot r → Prop :=
    Quot.lift (fun z => r x z) fun a b hab =>
      propext ⟨fun hxa => htrans x a b hxa hab, fun hxb => htrans x b a hxb (hsym a b hab)⟩
  have hx : P (Quot.mk r x) := hrefl x
  rw [h] at hx
  exact hx

private theorem cohomRel_refl {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}) : cohomRel C mA n f f := by
  cases n with
  | zero => intro _; rfl
  | succ k =>
    refine ⟨ghom_zero (C.mod k) mA, fun x => ?_⟩
    exact ab_add_neg_cancel aA (f.1.toFun x)

private theorem cohomRel_symm {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f₁ f₂ : {f : GHom (C.mod n) mA // isCocycle C mA n f})
    (h : cohomRel C mA n f₁ f₂) : cohomRel C mA n f₂ f₁ := by
  cases n with
  | zero => intro x; exact (h x).symm
  | succ k =>
    rcases h with ⟨g, hg⟩
    refine ⟨ghom_neg g, fun x => ?_⟩
    change aA.add (f₂.1.toFun x) (aA.neg (f₁.1.toFun x)) = aA.neg (g.toFun ((C.d k).toFun x))
    rw [← hg x, ab_neg_sub]

private theorem cohomRel_trans {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f₁ f₂ f₃ : {f : GHom (C.mod n) mA // isCocycle C mA n f})
    (h12 : cohomRel C mA n f₁ f₂) (h23 : cohomRel C mA n f₂ f₃) :
    cohomRel C mA n f₁ f₃ := by
  cases n with
  | zero => intro x; exact (h12 x).trans (h23 x)
  | succ k =>
    rcases h12 with ⟨g₁, hg₁⟩
    rcases h23 with ⟨g₂, hg₂⟩
    refine ⟨ghom_add g₁ g₂, fun x => ?_⟩
    change aA.add (f₁.1.toFun x) (aA.neg (f₃.1.toFun x)) =
      aA.add (g₁.toFun ((C.d k).toFun x)) (g₂.toFun ((C.d k).toFun x))
    rw [← hg₁ x, ← hg₂ x, ← ab_sub_trans]

private theorem isBijection_of_inv {α β : Type} (f : α → β) (g : β → α)
    (hleft : ∀ x, g (f x) = x) (hright : ∀ y, f (g y) = y) : IsBijection f :=
  ⟨fun x y h => by rw [← hleft x, ← hleft y, h], fun y => ⟨g y, hright y⟩⟩

/-! ### 2. Part 1: Twisted Eilenberg-MacLane Representability -/

private def cocycleToChainMap {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}) :
    GChainMap C (emComplex mA n) where
  f k :=
    { toFun := fun x h => f.1.toFun (h ▸ x)
      map_add := fun x y => funext fun h => by cases h; exact f.1.map_add x y
      map_act := fun g x => funext fun h => by cases h; exact f.1.map_act g x }
  comm k x := funext fun h => by
    cases h
    exact (f.2 x).symm

private def chainMapToCocycle {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (φ : GChainMap C (emComplex mA n)) :
    {f : GHom (C.mod n) mA // isCocycle C mA n f} :=
  ⟨{ toFun := fun x => (φ.f n).toFun x rfl
     map_add := fun x y => congrFun ((φ.f n).map_add x y) rfl
     map_act := fun g x => congrFun ((φ.f n).map_act g x) rfl },
   fun x => (congrFun (φ.comm n x) rfl).symm⟩

private theorem part1_representability {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat) :
    ∃ Φ : TwistedCohom C mA n → TwistedHomotopy C mA n,
      IsBijection Φ ∧
      ∀ (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}),
        ∃ φ : GChainMap C (emComplex mA n),
          Φ (Quot.mk _ f) = Quot.mk _ φ ∧
          ∀ x, (φ.f n).toFun x rfl = f.1.toFun x := by
  let Φ : TwistedCohom C mA n → TwistedHomotopy C mA n :=
    Quot.lift (fun f => Quot.mk _ (cocycleToChainMap C mA n f)) fun f₁ f₂ hrel => by
      apply Quot.sound
      cases n with
      | zero =>
        refine ⟨fun k => ghom_zero (C.mod k) ((emComplex mA 0).mod (k + 1)), ?_, ?_⟩
        · intro x
          funext h
          change aA.add (f₁.1.toFun x) (aA.neg (f₂.1.toFun x)) = aA.zero
          rw [hrel x]
          exact ab_add_neg_cancel aA (f₂.1.toFun x)
        · intro k x
          funext h
          exact False.elim (Nat.succ_ne_zero k h)
      | succ m =>
        rcases hrel with ⟨g, hg⟩
        let h : ∀ k, GHom (C.mod k) ((emComplex mA (m + 1)).mod (k + 1)) := fun k =>
          { toFun := fun x eq => g.toFun ((Nat.succ.inj eq) ▸ x)
            map_add := fun x y => funext fun eq => by
              have hkm : k = m := Nat.succ.inj eq
              cases hkm
              exact g.map_add x y
            map_act := fun γ x => funext fun eq => by
              have hkm : k = m := Nat.succ.inj eq
              cases hkm
              exact g.map_act γ x }
        refine ⟨h, ?_, ?_⟩
        · intro x
          funext eq
          exact False.elim (Nat.noConfusion eq)
        · intro k x
          funext eq
          have hkm : k = m := Nat.succ.inj eq
          cases hkm
          change aA.add (f₁.1.toFun x) (aA.neg (f₂.1.toFun x)) =
            aA.add aA.zero (g.toFun ((C.d m).toFun x))
          rw [aA.zero_add]
          exact hg x
  let Ψ : TwistedHomotopy C mA n → TwistedCohom C mA n :=
    Quot.lift (fun φ => Quot.mk _ (chainMapToCocycle C mA n φ)) fun φ ψ hhom => by
      apply Quot.sound
      rcases hhom with ⟨h, h0, hsucc⟩
      cases n with
      | zero =>
        intro x
        have hx := congrFun (h0 x) rfl
        exact (ab_sub_eq_zero_iff aA _ _).mp hx
      | succ m =>
        let g : GHom (C.mod m) mA :=
          { toFun := fun x => (h m).toFun x rfl
            map_add := fun x y => congrFun ((h m).map_add x y) rfl
            map_act := fun γ x => congrFun ((h m).map_act γ x) rfl }
        refine ⟨g, fun x => ?_⟩
        have hx := congrFun (hsucc m x) rfl
        change aA.add ((φ.f (m + 1)).toFun x rfl) (aA.neg ((ψ.f (m + 1)).toFun x rfl)) =
          aA.add aA.zero ((h m).toFun ((C.d m).toFun x) rfl) at hx
        rw [aA.zero_add] at hx
        exact hx
  refine ⟨Φ, isBijection_of_inv Φ Ψ ?_ ?_, fun f => ⟨cocycleToChainMap C mA n f, rfl, fun _ => rfl⟩⟩
  · intro q
    induction q using Quot.ind with
    | _ f => rfl
  · intro q
    induction q using Quot.ind with
    | _ φ =>
    change Quot.mk _ (cocycleToChainMap C mA n (chainMapToCocycle C mA n φ)) = Quot.mk _ φ
    have hEq : cocycleToChainMap C mA n (chainMapToCocycle C mA n φ) = φ := by
      cases φ with
      | mk f comm =>
        dsimp only [cocycleToChainMap, chainMapToCocycle]
        congr 1
        funext k
        cases hk : f k with
        | mk toFun map_add map_act =>
          congr 1
          funext x h
          cases h
          change (f n).toFun x rfl = toFun x rfl
          rw [hk]
    rw [hEq]

/-! ### 3. Part 2: Degree-1 Semidirect-Product Section Representability -/

private def crossedToSection {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (mA : GMod gG aA) (c : {c : G → A // isCrossedHom mA c}) : SemidirectSection mA where
  toFun g := (c.1 g, g)
  is_section _ := rfl
  map_mul g₁ g₂ := Prod.ext (c.2 g₁ g₂) rfl

private def sectionToCrossed {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (mA : GMod gG aA) (s : SemidirectSection mA) : {c : G → A // isCrossedHom mA c} :=
  ⟨fun g => (s.toFun g).1, fun g₁ g₂ => by
    have hm := congrArg Prod.fst (s.map_mul g₁ g₂)
    dsimp only [semidirectMul] at hm
    rw [s.is_section g₁] at hm
    exact hm⟩

private theorem part2_semidirect_sections {G A : Type} {gG : GroupData G} {aA : AbGroup A}
    (mA : GMod gG aA) :
    ∃ Ψ : GroupH1 mA → SemidirectSectionClasses mA,
      IsBijection Ψ ∧
      ∀ (c : {c : G → A // isCrossedHom mA c}),
        ∃ s : SemidirectSection mA,
          Ψ (Quot.mk _ c) = Quot.mk _ s ∧
          ∀ g, s.toFun g = (c.1 g, g) := by
  let Ψ : GroupH1 mA → SemidirectSectionClasses mA :=
    Quot.lift (fun c => Quot.mk _ (crossedToSection mA c)) fun c₁ c₂ hrel => by
      apply Quot.sound
      rcases hrel with ⟨a, ha⟩
      refine ⟨a, fun g => ?_⟩
      apply Prod.ext
      · dsimp only [crossedToSection, semidirectMul, semidirectInv]
        have hinv1 : gG.inv gG.one = gG.one := by
          have h := gG.inv_mul_cancel gG.one
          rw [gG.mul_one] at h
          exact h
        rw [mA.act_one, gG.one_mul, hinv1, mA.act_one]
        have h1 := ha g
        have h3 := congrArg (fun t => aA.add (aA.add a (aA.neg (mA.act g a))) t) h1
        rw [← ab_neg_sub aA a (mA.act g a), ab_add_neg_cancel] at h3
        have h4 : aA.add (aA.add (aA.add a (c₁.1 g)) (mA.act g (aA.neg a))) (aA.neg (c₂.1 g)) = aA.zero := by
          rw [gmod_act_neg]
          calc aA.add (aA.add (aA.add a (c₁.1 g)) (aA.neg (mA.act g a))) (aA.neg (c₂.1 g))
              = aA.add (aA.add a (aA.add (c₁.1 g) (aA.neg (mA.act g a)))) (aA.neg (c₂.1 g)) := by
                rw [aA.add_assoc a (c₁.1 g)]
            _ = aA.add (aA.add a (aA.add (aA.neg (mA.act g a)) (c₁.1 g))) (aA.neg (c₂.1 g)) := by
                rw [aA.add_comm (c₁.1 g)]
            _ = aA.add (aA.add (aA.add a (aA.neg (mA.act g a))) (c₁.1 g)) (aA.neg (c₂.1 g)) := by
                rw [← aA.add_assoc]
            _ = aA.add (aA.add a (aA.neg (mA.act g a))) (aA.add (c₁.1 g) (aA.neg (c₂.1 g))) := by
                rw [aA.add_assoc]
            _ = aA.zero := h3
        exact ((ab_sub_eq_zero_iff aA _ _).mp h4).symm
      · dsimp only [crossedToSection, semidirectMul, semidirectInv]
        have hinv1 : gG.inv gG.one = gG.one := by
          have h := gG.inv_mul_cancel gG.one
          rw [gG.mul_one] at h
          exact h
        rw [gG.one_mul, hinv1, gG.mul_one]
  let Φ : SemidirectSectionClasses mA → GroupH1 mA :=
    Quot.lift (fun s => Quot.mk _ (sectionToCrossed mA s)) fun s₁ s₂ hrel => by
      apply Quot.sound
      rcases hrel with ⟨a, ha⟩
      refine ⟨a, fun g => ?_⟩
      have hfst := congrArg Prod.fst (ha g)
      dsimp only [sectionToCrossed, semidirectMul, semidirectInv] at hfst ⊢
      have hinv1 : gG.inv gG.one = gG.one := by
        have h := gG.inv_mul_cancel gG.one
        rw [gG.mul_one] at h
        exact h
      rw [mA.act_one, gG.one_mul, s₁.is_section g, hinv1, mA.act_one, gmod_act_neg] at hfst
      rw [hfst]
      calc aA.add (s₁.toFun g).1 (aA.neg (aA.add (aA.add a (s₁.toFun g).1) (aA.neg (mA.act g a))))
          = aA.add (s₁.toFun g).1 (aA.add (aA.neg (aA.add a (s₁.toFun g).1)) (mA.act g a)) := by
            rw [ab_neg_add, ab_neg_neg]
        _ = aA.add (s₁.toFun g).1 (aA.add (aA.add (aA.neg a) (aA.neg (s₁.toFun g).1)) (mA.act g a)) := by
            rw [ab_neg_add]
        _ = aA.add (aA.add (s₁.toFun g).1 (aA.add (aA.neg (s₁.toFun g).1) (aA.neg a))) (mA.act g a) := by
            rw [aA.add_comm (aA.neg a), ← aA.add_assoc]
        _ = aA.add (aA.add (aA.add (s₁.toFun g).1 (aA.neg (s₁.toFun g).1)) (aA.neg a)) (mA.act g a) := by
            rw [← aA.add_assoc]
        _ = aA.add (aA.add aA.zero (aA.neg a)) (mA.act g a) := by
            rw [ab_add_neg_cancel]
        _ = aA.add (mA.act g a) (aA.neg a) := by
            rw [aA.zero_add, aA.add_comm]
  refine ⟨Ψ, isBijection_of_inv Ψ Φ ?_ ?_, fun c => ⟨crossedToSection mA c, rfl, fun _ => rfl⟩⟩
  · intro q
    induction q using Quot.ind with
    | _ c => rfl
  · intro q
    induction q using Quot.ind with
    | _ s =>
    change Quot.mk _ (crossedToSection mA (sectionToCrossed mA s)) = Quot.mk _ s
    have hEq : crossedToSection mA (sectionToCrossed mA s) = s := by
      cases s with
      | mk toFun is_section map_mul =>
        dsimp only [crossedToSection, sectionToCrossed]
        congr 1
        funext g
        exact Prod.ext rfl (is_section g).symm
    rw [hEq]

/-! ### 4. Part 3: Twisted Bockstein Connecting Isomorphism -/

private noncomputable def bocksteinPullback {G A E B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aE : AbGroup E} {aB : AbGroup B}
    {mA : GMod gG aA} {mE : GMod gG aE} {mB : GMod gG aB}
    (ses : ShortExactGMod mA mE mB)
    {M : Type} {aM : AbGroup M} {mM : GMod gG aM}
    (f : GHom mM mE) (hf : ∀ x, ses.q.toFun (f.toFun x) = aB.zero) :
    {u : GHom mM mA // ∀ x, ses.ι.toFun (u.toFun x) = f.toFun x} := by
  have hex : ∀ x, ∃ a, ses.ι.toFun a = f.toFun x := fun x => (ses.exact (f.toFun x)).mp (hf x)
  let uFun : M → A := fun x => Classical.choose (hex x)
  have huSpec : ∀ x, ses.ι.toFun (uFun x) = f.toFun x := fun x => Classical.choose_spec (hex x)
  refine ⟨{ toFun := uFun
            map_add := fun x y => ses.ι_inj _ _ (by
              rw [ses.ι.map_add, huSpec, huSpec, huSpec, f.map_add])
            map_act := fun g x => ses.ι_inj _ _ (by
              rw [ses.ι.map_act, huSpec, huSpec, f.map_act]) }, huSpec⟩

private theorem bockstein_well_defined {G A E B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aE : AbGroup E} {aB : AbGroup B}
    {mA : GMod gG aA} {mE : GMod gG aE} {mB : GMod gG aB}
    (ses : ShortExactGMod mA mE mB)
    (C : GChainComplex gG) (n : Nat)
    (hlift : ∀ k (f : GHom (C.mod k) mB),
      ∃ g : GHom (C.mod k) mE, ∀ x, ses.q.toFun (g.toFun x) = f.toFun x)
    (b₁ b₂ : {f : GHom (C.mod n) mB // isCocycle C mB n f})
    (hrel : cohomRel C mB n b₁ b₂)
    (e₁ e₂ : GHom (C.mod n) mE)
    (he₁ : ∀ x, ses.q.toFun (e₁.toFun x) = b₁.1.toFun x)
    (he₂ : ∀ x, ses.q.toFun (e₂.toFun x) = b₂.1.toFun x)
    (a₁ a₂ : {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f})
    (ha₁ : ∀ y, ses.ι.toFun (a₁.1.toFun y) = e₁.toFun ((C.d n).toFun y))
    (ha₂ : ∀ y, ses.ι.toFun (a₂.1.toFun y) = e₂.toFun ((C.d n).toFun y)) :
    cohomRel C mA (n + 1) a₁ a₂ := by
  cases n with
  | zero =>
    let diffE : GHom (C.mod 0) mE := ghom_add e₁ (ghom_neg e₂)
    have hq0 : ∀ x, ses.q.toFun (diffE.toFun x) = aB.zero := fun x => by
      change ses.q.toFun (aE.add (e₁.toFun x) (aE.neg (e₂.toFun x))) = aB.zero
      rw [ses.q.map_add, ghom_map_neg, he₁ x, he₂ x, hrel x]
      exact ab_add_neg_cancel aB (b₂.1.toFun x)
    let u := bocksteinPullback ses diffE hq0
    refine ⟨u.1, fun y => ses.ι_inj _ _ ?_⟩
    rw [ses.ι.map_add, ghom_map_neg, ha₁ y, ha₂ y, u.2]
    rfl
  | succ k =>
    rcases hrel with ⟨gB, hgB⟩
    rcases hlift k gB with ⟨gE, hgE⟩
    let diffE : GHom (C.mod (k + 1)) mE :=
      ghom_add (ghom_add e₁ (ghom_neg e₂)) (ghom_neg (ghom_comp gE (C.d k)))
    have hq0 : ∀ x, ses.q.toFun (diffE.toFun x) = aB.zero := fun x => by
      change ses.q.toFun (aE.add (aE.add (e₁.toFun x) (aE.neg (e₂.toFun x)))
        (aE.neg (gE.toFun ((C.d k).toFun x)))) = aB.zero
      rw [ses.q.map_add, ses.q.map_add, ghom_map_neg, ghom_map_neg, he₁ x, he₂ x, hgE, hgB x]
      exact ab_add_neg_cancel aB (gB.toFun ((C.d k).toFun x))
    let u := bocksteinPullback ses diffE hq0
    refine ⟨u.1, fun y => ses.ι_inj _ _ ?_⟩
    rw [ses.ι.map_add, ghom_map_neg, ha₁ y, ha₂ y, u.2]
    change aE.add (e₁.toFun ((C.d (k + 1)).toFun y)) (aE.neg (e₂.toFun ((C.d (k + 1)).toFun y))) =
      aE.add (aE.add (e₁.toFun ((C.d (k + 1)).toFun y)) (aE.neg (e₂.toFun ((C.d (k + 1)).toFun y))))
        (aE.neg (gE.toFun ((C.d k).toFun ((C.d (k + 1)).toFun y))))
    rw [C.d_comp_d k y, ghom_map_zero, ab_neg_zero, aE.add_zero]

private theorem part3_bockstein {G A E B : Type} {gG : GroupData G}
    {aA : AbGroup A} {aE : AbGroup E} {aB : AbGroup B}
    {mA : GMod gG aA} {mE : GMod gG aE} {mB : GMod gG aB}
    (ses : ShortExactGMod mA mE mB)
    (C : GChainComplex gG) (n : Nat)
    (hlift : ∀ k (f : GHom (C.mod k) mB),
      ∃ g : GHom (C.mod k) mE, ∀ x, ses.q.toFun (g.toFun x) = f.toFun x)
    (hE_n : ∀ x y : TwistedCohom C mE n, x = y)
    (hE_succ : ∀ x y : TwistedCohom C mE (n + 1), x = y) :
    ∃ β : TwistedCohom C mB n → TwistedCohom C mA (n + 1),
      IsBijection β ∧
      ∀ (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}),
        ∃ (a : {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f})
          (e : GHom (C.mod n) mE),
          β (Quot.mk _ b) = Quot.mk _ a ∧
          (∀ x, ses.q.toFun (e.toFun x) = b.1.toFun x) ∧
          (∀ y, ses.ι.toFun (a.1.toFun y) = e.toFun ((C.d n).toFun y)) := by
  let liftE : ∀ (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}), GHom (C.mod n) mE :=
    fun b => Classical.choose (hlift n b.1)
  have hliftE : ∀ b x, ses.q.toFun ((liftE b).toFun x) = b.1.toFun x :=
    fun b => Classical.choose_spec (hlift n b.1)
  let mkA : ∀ (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}),
      {a : {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f} //
        ∀ y, ses.ι.toFun (a.1.toFun y) = (liftE b).toFun ((C.d n).toFun y)} := fun b =>
    let pb := bocksteinPullback ses (ghom_comp (liftE b) (C.d n)) (fun y => by
      change ses.q.toFun ((liftE b).toFun ((C.d n).toFun y)) = aB.zero
      rw [hliftE b]
      exact b.2 y)
    ⟨⟨pb.1, fun z => ses.ι_inj _ _ (by
      rw [pb.2, ghom_map_zero]
      change (liftE b).toFun ((C.d n).toFun ((C.d (n + 1)).toFun z)) = aE.zero
      rw [C.d_comp_d n z, ghom_map_zero])⟩, pb.2⟩
  let β : TwistedCohom C mB n → TwistedCohom C mA (n + 1) :=
    Quot.lift (fun b => Quot.mk _ (mkA b).1) fun b₁ b₂ hrel =>
      Quot.sound (bockstein_well_defined ses C n hlift b₁ b₂ hrel
        (liftE b₁) (liftE b₂) (hliftE b₁) (hliftE b₂) (mkA b₁).1 (mkA b₂).1 (mkA b₁).2 (mkA b₂).2)
  refine ⟨β, ⟨?_, ?_⟩, fun b => ⟨(mkA b).1, liftE b, rfl, hliftE b, (mkA b).2⟩⟩
  · intro q₁ q₂ hβ
    induction q₁ using Quot.ind with
    | _ b₁ =>
    induction q₂ using Quot.ind with
    | _ b₂ =>
    have hrelA : cohomRel C mA (n + 1) (mkA b₁).1 (mkA b₂).1 :=
      quot_exact_of_equiv (cohomRel_refl C mA (n + 1)) (cohomRel_symm C mA (n + 1))
        (cohomRel_trans C mA (n + 1)) hβ
    rcases hrelA with ⟨u, hu⟩
    let w : GHom (C.mod n) mE :=
      ghom_add (ghom_add (liftE b₁) (ghom_neg (liftE b₂))) (ghom_neg (ghom_comp ses.ι u))
    have hw_coc : isCocycle C mE n w := fun y => by
      change aE.add (aE.add ((liftE b₁).toFun ((C.d n).toFun y))
        (aE.neg ((liftE b₂).toFun ((C.d n).toFun y))))
        (aE.neg (ses.ι.toFun (u.toFun ((C.d n).toFun y)))) = aE.zero
      rw [← (mkA b₁).2 y, ← (mkA b₂).2 y, ← ghom_map_neg ses.ι, ← ses.ι.map_add, ← hu y]
      exact ab_add_neg_cancel aE _
    let zeroE : {f : GHom (C.mod n) mE // isCocycle C mE n f} :=
      ⟨ghom_zero (C.mod n) mE, fun _ => rfl⟩
    have hw_triv : cohomRel C mE n ⟨w, hw_coc⟩ zeroE :=
      quot_exact_of_equiv (cohomRel_refl C mE n) (cohomRel_symm C mE n) (cohomRel_trans C mE n)
        (hE_n (Quot.mk _ ⟨w, hw_coc⟩) (Quot.mk _ zeroE))
    have hqw : ∀ x, ses.q.toFun (w.toFun x) = aB.add (b₁.1.toFun x) (aB.neg (b₂.1.toFun x)) := fun x => by
      change ses.q.toFun (aE.add (aE.add ((liftE b₁).toFun x) (aE.neg ((liftE b₂).toFun x)))
        (aE.neg (ses.ι.toFun (u.toFun x)))) = aB.add (b₁.1.toFun x) (aB.neg (b₂.1.toFun x))
      rw [ses.q.map_add, ses.q.map_add, ghom_map_neg, ghom_map_neg, hliftE b₁, hliftE b₂]
      have hqi : ses.q.toFun (ses.ι.toFun (u.toFun x)) = aB.zero :=
        (ses.exact _).mpr ⟨u.toFun x, rfl⟩
      rw [hqi, ab_neg_zero, aB.add_zero]
    apply Quot.sound
    cases n with
    | zero =>
      intro x
      have hx : w.toFun x = aE.zero := hw_triv x
      have hqx := congrArg ses.q.toFun hx
      rw [hqw x, ghom_map_zero] at hqx
      exact (ab_sub_eq_zero_iff aB _ _).mp hqx
    | succ k =>
      rcases hw_triv with ⟨v, hv⟩
      refine ⟨ghom_comp ses.q v, fun x => ?_⟩
      have hx := hv x
      change aE.add (w.toFun x) (aE.neg aE.zero) = v.toFun ((C.d k).toFun x) at hx
      rw [ab_neg_zero, aE.add_zero] at hx
      rw [← hqw x, hx]
      rfl
  · intro qA
    induction qA using Quot.ind with
    | _ a =>
    let ia : GHom (C.mod (n + 1)) mE := ghom_comp ses.ι a.1
    have hia_coc : isCocycle C mE (n + 1) ia := fun z => by
      change ses.ι.toFun (a.1.toFun ((C.d (n + 1)).toFun z)) = aE.zero
      rw [a.2 z, ghom_map_zero]
    let zeroE : {f : GHom (C.mod (n + 1)) mE // isCocycle C mE (n + 1) f} :=
      ⟨ghom_zero (C.mod (n + 1)) mE, fun _ => rfl⟩
    have hia_triv : cohomRel C mE (n + 1) ⟨ia, hia_coc⟩ zeroE :=
      quot_exact_of_equiv (cohomRel_refl C mE (n + 1)) (cohomRel_symm C mE (n + 1))
        (cohomRel_trans C mE (n + 1))
        (hE_succ (Quot.mk _ ⟨ia, hia_coc⟩) (Quot.mk _ zeroE))
    rcases hia_triv with ⟨e, he⟩
    have he' : ∀ y, ses.ι.toFun (a.1.toFun y) = e.toFun ((C.d n).toFun y) := fun y => by
      have hy := he y
      change aE.add (ses.ι.toFun (a.1.toFun y)) (aE.neg aE.zero) = e.toFun ((C.d n).toFun y) at hy
      rw [ab_neg_zero, aE.add_zero] at hy
      exact hy
    let b : {f : GHom (C.mod n) mB // isCocycle C mB n f} :=
      ⟨ghom_comp ses.q e, fun y => by
        change ses.q.toFun (e.toFun ((C.d n).toFun y)) = aB.zero
        rw [← he' y]
        exact (ses.exact _).mpr ⟨a.1.toFun y, rfl⟩⟩
    refine ⟨Quot.mk _ b, ?_⟩
    apply Quot.sound
    exact bockstein_well_defined ses C n hlift b b (cohomRel_refl C mB n b)
      (liftE b) e (hliftE b) (fun _ => rfl) (mkA b).1 a (mkA b).2 he'

/-! ### 5. Part 4: Concrete ℤ/2ℤ Sign-Flip vs Trivial Separation Witness -/

private theorem z2_ghom_nat {m : GMod z2Group intAb} {n : Nat}
    (f : GHom (z2FreeRes.mod n) m) (k : Nat) :
    f.toFun (Int.ofNat k, 0) = Int.ofNat k * f.toFun (1, 0) := by
  induction k with
  | zero =>
    have h0 := ghom_map_zero f
    change f.toFun (0, 0) = 0 at h0
    change f.toFun (0, 0) = 0 * f.toFun (1, 0)
    rw [h0, Int.zero_mul]
  | succ k ih =>
    have hadd := f.map_add (Int.ofNat k, 0) (1, 0)
    change f.toFun (Int.ofNat k + 1, 0 + 0) = f.toFun (Int.ofNat k, 0) + f.toFun (1, 0) at hadd
    have hk : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    have hstep : (Int.ofNat (k + 1), (0 : Int)) = (Int.ofNat k + 1, 0 + 0) :=
      Prod.ext hk rfl
    rw [hstep, hadd, ih]
    rw [hk, Int.add_mul, Int.one_mul]

private theorem z2_ghom_int {m : GMod z2Group intAb} {n : Nat}
    (f : GHom (z2FreeRes.mod n) m) (k : Int) :
    f.toFun (k, 0) = k * f.toFun (1, 0) := by
  cases k with
  | ofNat j => exact z2_ghom_nat f j
  | negSucc j =>
    have hneg := ghom_map_neg f (Int.ofNat (j + 1), 0)
    change f.toFun (-Int.ofNat (j + 1), -0) = -f.toFun (Int.ofNat (j + 1), 0) at hneg
    have hm : Int.negSucc j = -Int.ofNat (j + 1) := rfl
    have heq : (Int.negSucc j, (0 : Int)) = (-Int.ofNat (j + 1), -0) :=
      Prod.ext hm rfl
    rw [heq, hneg, z2_ghom_nat f (j + 1), hm, Int.neg_mul]

private theorem z2_ghom_eval {m : GMod z2Group intAb} {n : Nat}
    (f : GHom (z2FreeRes.mod n) m) (p : Int × Int) :
    f.toFun p = p.1 * f.toFun (1, 0) + p.2 * m.act true (f.toFun (1, 0)) := by
  have hadd := f.map_add (p.1, 0) (0, p.2)
  change f.toFun (p.1 + 0, 0 + p.2) = f.toFun (p.1, 0) + f.toFun (0, p.2) at hadd
  have hswap : (0, p.2) = (z2FreeRes.mod n).act true (p.2, 0) := rfl
  have hact := f.map_act true (p.2, 0)
  have hp : p = (p.1 + 0, 0 + p.2) := Prod.ext (by omega) (by omega)
  conv_lhs => rw [hp]
  rw [hadd, hswap, hact, z2_ghom_int f p.1, z2_ghom_int f p.2]
  have hact_int : ∀ (c : Int) (x : Int), m.act true (c * x) = c * m.act true x := by
    intro c x
    have hnat : ∀ (j : Nat), m.act true (Int.ofNat j * x) = Int.ofNat j * m.act true x := by
      intro j
      induction j with
      | zero =>
        change m.act true (0 * x) = 0 * m.act true x
        rw [Int.zero_mul, Int.zero_mul]
        exact gmod_act_zero m true
      | succ j ih =>
        have hj : Int.ofNat (j + 1) = Int.ofNat j + 1 := rfl
        rw [hj, Int.add_mul, Int.one_mul]
        have ha := m.act_add true (Int.ofNat j * x) x
        change m.act true (Int.ofNat j * x + x) = m.act true (Int.ofNat j * x) + m.act true x at ha
        rw [ha, ih, Int.add_mul, Int.one_mul]
    cases c with
    | ofNat j => exact hnat j
    | negSucc j =>
      have hj : Int.negSucc j = -Int.ofNat (j + 1) := rfl
      rw [hj, Int.neg_mul]
      have hn := gmod_act_neg m true (Int.ofNat (j + 1) * x)
      change m.act true (-(Int.ofNat (j + 1) * x)) = -m.act true (Int.ofNat (j + 1) * x) at hn
      rw [hn, hnat (j + 1), Int.neg_mul]
  rw [hact_int]

private def z2SignHom (n : Nat) (c : Int) : GHom (z2FreeRes.mod n) z2SignMod where
  toFun p := (p.1 - p.2) * c
  map_add p q := by
    change ((p.1 + q.1) - (p.2 + q.2)) * c = (p.1 - p.2) * c + (q.1 - q.2) * c
    rw [← Int.add_mul]
    exact congrArg (· * c) (by omega)
  map_act g p := by
    cases g
    · rfl
    · change (p.2 - p.1) * c = -((p.1 - p.2) * c)
      rw [← Int.neg_mul]
      exact congrArg (· * c) (by omega)

private def z2TrivHom (n : Nat) (c : Int) : GHom (z2FreeRes.mod n) z2TrivMod where
  toFun p := (p.1 + p.2) * c
  map_add p q := by
    change ((p.1 + q.1) + (p.2 + q.2)) * c = (p.1 + p.2) * c + (q.1 + q.2) * c
    rw [← Int.add_mul]
    exact congrArg (· * c) (by omega)
  map_act g p := by
    cases g
    · rfl
    · change (p.2 + p.1) * c = (p.1 + p.2) * c
      exact congrArg (· * c) (by omega)

private theorem part4_z2_witness :
    (∃ x y : TwistedCohom z2FreeRes z2SignMod 1, x ≠ y ∧ ∀ z, z = x ∨ z = y) ∧
    (∀ x y : TwistedCohom z2FreeRes z2TrivMod 1, x = y) ∧
    (∀ x y : TwistedCohom z2FreeRes z2SignMod 2, x = y) ∧
    (∃ x y : TwistedCohom z2FreeRes z2TrivMod 2, x ≠ y ∧ ∀ z, z = x ∨ z = y) := by
  have hsign1_coc : ∀ c : Int, isCocycle z2FreeRes z2SignMod 1 (z2SignHom 1 c) := fun c p => by
    change ((p.1 + p.2) - (p.1 + p.2)) * c = 0
    have h0 : (p.1 + p.2) - (p.1 + p.2) = 0 := by omega
    rw [h0, Int.zero_mul]
  have htriv2_coc : ∀ c : Int, isCocycle z2FreeRes z2TrivMod 2 (z2TrivHom 2 c) := fun c p => by
    change ((p.1 - p.2) + (p.2 - p.1)) * c = 0
    have h0 : (p.1 - p.2) + (p.2 - p.1) = 0 := by omega
    rw [h0, Int.zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · let x : TwistedCohom z2FreeRes z2SignMod 1 := Quot.mk _ ⟨z2SignHom 1 0, hsign1_coc 0⟩
    let y : TwistedCohom z2FreeRes z2SignMod 1 := Quot.mk _ ⟨z2SignHom 1 1, hsign1_coc 1⟩
    let parity : TwistedCohom z2FreeRes z2SignMod 1 → Bool :=
      Quot.lift (fun f => decide (f.1.toFun (1, 0) % 2 = 0)) fun f₁ f₂ hrel => by
        rcases hrel with ⟨g, hg⟩
        have h1 := hg (1, 0)
        change f₁.1.toFun (1, 0) + -f₂.1.toFun (1, 0) = g.toFun (1 - 0, 0 - 1) at h1
        have hge := z2_ghom_eval g (1 - 0, 0 - 1)
        change g.toFun (1 - 0, 0 - 1) = (1 - 0) * g.toFun (1, 0) + (0 - 1) * -g.toFun (1, 0) at hge
        rw [hge] at h1
        have hmod : f₁.1.toFun (1, 0) % 2 = f₂.1.toFun (1, 0) % 2 := by omega
        rw [hmod]
    refine ⟨x, y, ?_, ?_⟩
    · intro hxy
      have hp := congrArg parity hxy
      dsimp only [parity, x, y, z2SignHom] at hp
      exact Bool.noConfusion hp
    · intro z
      induction z using Quot.ind with
      | _ f =>
      let c := f.1.toFun (1, 0)
      by_cases heven : c % 2 = 0
      · left
        apply Quot.sound
        let q := c / 2
        refine ⟨z2SignHom 0 q, fun p => ?_⟩
        have hf := z2_ghom_eval f.1 p
        change f.1.toFun p = p.1 * c + p.2 * -c at hf
        change f.1.toFun p + -((p.1 - p.2) * 0) = ((p.1 - p.2) - (p.2 - p.1)) * q
        rw [hf, Int.mul_zero, Int.neg_zero, Int.add_zero]
        have hdiv : c = 2 * q := by omega
        have hr1 : p.1 * c + p.2 * -c = (p.1 - p.2) * c := by
          rw [Int.mul_neg, ← Int.sub_eq_add_neg, ← Int.sub_mul]
        have hr2 : ((p.1 - p.2) - (p.2 - p.1)) * q = (p.1 - p.2) * (2 * q) := by
          have h2 : (p.1 - p.2) - (p.2 - p.1) = (p.1 - p.2) * 2 := by omega
          rw [h2, Int.mul_assoc]
        rw [hr1, hr2, hdiv]
      · right
        apply Quot.sound
        let q := (c - 1) / 2
        refine ⟨z2SignHom 0 q, fun p => ?_⟩
        have hf := z2_ghom_eval f.1 p
        change f.1.toFun p = p.1 * c + p.2 * -c at hf
        change f.1.toFun p + -((p.1 - p.2) * 1) = ((p.1 - p.2) - (p.2 - p.1)) * q
        rw [hf, Int.mul_one]
        have hdiv : c - 1 = 2 * q := by omega
        have hr1 : p.1 * c + p.2 * -c + -(p.1 - p.2) = (p.1 - p.2) * (c - 1) := by
          calc p.1 * c + p.2 * -c + -(p.1 - p.2)
              = (p.1 * c - p.2 * c) - (p.1 - p.2) := by rw [Int.mul_neg]; omega
            _ = (p.1 - p.2) * c - (p.1 - p.2) * 1 := by rw [← Int.sub_mul, Int.mul_one]
            _ = (p.1 - p.2) * (c - 1) := (Int.mul_sub (p.1 - p.2) c 1).symm
        have hr2 : ((p.1 - p.2) - (p.2 - p.1)) * q = (p.1 - p.2) * (2 * q) := by
          have h2 : (p.1 - p.2) - (p.2 - p.1) = (p.1 - p.2) * 2 := by omega
          rw [h2, Int.mul_assoc]
        rw [hr1, hr2, hdiv]
  · intro x y
    induction x using Quot.ind with
    | _ f₁ =>
    induction y using Quot.ind with
    | _ f₂ =>
    have hzero : ∀ (f : {f : GHom (z2FreeRes.mod 1) z2TrivMod // isCocycle z2FreeRes z2TrivMod 1 f}),
        f.1.toFun (1, 0) = 0 := fun f => by
      have hc := f.2 (1, 0)
      change f.1.toFun (1 + 0, 1 + 0) = 0 at hc
      have he := z2_ghom_eval f.1 (1 + 0, 1 + 0)
      change f.1.toFun (1 + 0, 1 + 0) = (1 + 0) * f.1.toFun (1, 0) + (1 + 0) * f.1.toFun (1, 0) at he
      rw [he] at hc
      omega
    apply Quot.sound
    refine ⟨ghom_zero (z2FreeRes.mod 0) z2TrivMod, fun p => ?_⟩
    have he1 := z2_ghom_eval f₁.1 p
    have he2 := z2_ghom_eval f₂.1 p
    change f₁.1.toFun p = p.1 * f₁.1.toFun (1, 0) + p.2 * f₁.1.toFun (1, 0) at he1
    change f₂.1.toFun p = p.1 * f₂.1.toFun (1, 0) + p.2 * f₂.1.toFun (1, 0) at he2
    rw [hzero f₁, Int.mul_zero, Int.mul_zero] at he1
    rw [hzero f₂, Int.mul_zero, Int.mul_zero] at he2
    change f₁.1.toFun p + -f₂.1.toFun p = 0
    rw [he1, he2]
    omega
  · intro x y
    induction x using Quot.ind with
    | _ f₁ =>
    induction y using Quot.ind with
    | _ f₂ =>
    have hzero : ∀ (f : {f : GHom (z2FreeRes.mod 2) z2SignMod // isCocycle z2FreeRes z2SignMod 2 f}),
        f.1.toFun (1, 0) = 0 := fun f => by
      have hc := f.2 (1, 0)
      change f.1.toFun (1 - 0, 0 - 1) = 0 at hc
      have he := z2_ghom_eval f.1 (1 - 0, 0 - 1)
      change f.1.toFun (1 - 0, 0 - 1) = (1 - 0) * f.1.toFun (1, 0) + (0 - 1) * -f.1.toFun (1, 0) at he
      rw [he] at hc
      omega
    apply Quot.sound
    refine ⟨ghom_zero (z2FreeRes.mod 1) z2SignMod, fun p => ?_⟩
    have he1 := z2_ghom_eval f₁.1 p
    have he2 := z2_ghom_eval f₂.1 p
    change f₁.1.toFun p = p.1 * f₁.1.toFun (1, 0) + p.2 * -f₁.1.toFun (1, 0) at he1
    change f₂.1.toFun p = p.1 * f₂.1.toFun (1, 0) + p.2 * -f₂.1.toFun (1, 0) at he2
    rw [hzero f₁, Int.neg_zero, Int.mul_zero, Int.mul_zero] at he1
    rw [hzero f₂, Int.neg_zero, Int.mul_zero, Int.mul_zero] at he2
    change f₁.1.toFun p + -f₂.1.toFun p = 0
    rw [he1, he2]
    omega
  · let x : TwistedCohom z2FreeRes z2TrivMod 2 := Quot.mk _ ⟨z2TrivHom 2 0, htriv2_coc 0⟩
    let y : TwistedCohom z2FreeRes z2TrivMod 2 := Quot.mk _ ⟨z2TrivHom 2 1, htriv2_coc 1⟩
    let parity : TwistedCohom z2FreeRes z2TrivMod 2 → Bool :=
      Quot.lift (fun f => decide (f.1.toFun (1, 0) % 2 = 0)) fun f₁ f₂ hrel => by
        rcases hrel with ⟨g, hg⟩
        have h1 := hg (1, 0)
        change f₁.1.toFun (1, 0) + -f₂.1.toFun (1, 0) = g.toFun (1 + 0, 1 + 0) at h1
        have hge := z2_ghom_eval g (1 + 0, 1 + 0)
        change g.toFun (1 + 0, 1 + 0) = (1 + 0) * g.toFun (1, 0) + (1 + 0) * g.toFun (1, 0) at hge
        rw [hge] at h1
        have hmod : f₁.1.toFun (1, 0) % 2 = f₂.1.toFun (1, 0) % 2 := by omega
        rw [hmod]
    refine ⟨x, y, ?_, ?_⟩
    · intro hxy
      have hp := congrArg parity hxy
      dsimp only [parity, x, y, z2TrivHom] at hp
      exact Bool.noConfusion hp
    · intro z
      induction z using Quot.ind with
      | _ f =>
      let c := f.1.toFun (1, 0)
      by_cases heven : c % 2 = 0
      · left
        apply Quot.sound
        let q := c / 2
        refine ⟨z2TrivHom 1 q, fun p => ?_⟩
        have hf := z2_ghom_eval f.1 p
        change f.1.toFun p = p.1 * c + p.2 * c at hf
        change f.1.toFun p + -((p.1 + p.2) * 0) = ((p.1 + p.2) + (p.1 + p.2)) * q
        rw [hf, Int.mul_zero, Int.neg_zero, Int.add_zero]
        have hdiv : c = 2 * q := by omega
        have hr1 : p.1 * c + p.2 * c = (p.1 + p.2) * c := (Int.add_mul p.1 p.2 c).symm
        have hr2 : ((p.1 + p.2) + (p.1 + p.2)) * q = (p.1 + p.2) * (2 * q) := by
          have h2 : (p.1 + p.2) + (p.1 + p.2) = (p.1 + p.2) * 2 := by omega
          rw [h2, Int.mul_assoc]
        rw [hr1, hr2, hdiv]
      · right
        apply Quot.sound
        let q := (c - 1) / 2
        refine ⟨z2TrivHom 1 q, fun p => ?_⟩
        have hf := z2_ghom_eval f.1 p
        change f.1.toFun p = p.1 * c + p.2 * c at hf
        change f.1.toFun p + -((p.1 + p.2) * 1) = ((p.1 + p.2) + (p.1 + p.2)) * q
        rw [hf, Int.mul_one]
        have hdiv : c - 1 = 2 * q := by omega
        have hr1 : p.1 * c + p.2 * c + -(p.1 + p.2) = (p.1 + p.2) * (c - 1) := by
          rw [← Int.add_mul, ← Int.sub_eq_add_neg]
          conv_lhs => rhs; rw [← Int.mul_one (p.1 + p.2)]
          rw [← Int.mul_sub]
        have hr2 : ((p.1 + p.2) + (p.1 + p.2)) * q = (p.1 + p.2) * (2 * q) := by
          have h2 : (p.1 + p.2) + (p.1 + p.2) = (p.1 + p.2) * 2 := by omega
          rw [h2, Int.mul_assoc]
        rw [hr1, hr2, hdiv]

end OMA.P_mo_489994

theorem OMA.solution : type_of% @OMA.S_mo_489994.main :=
  ⟨fun C mA n => OMA.P_mo_489994.part1_representability C mA n,
   fun mA => OMA.P_mo_489994.part2_semidirect_sections mA,
   fun ses C n hlift hE_n hE_succ => OMA.P_mo_489994.part3_bockstein ses C n hlift hE_n hE_succ,
   OMA.P_mo_489994.part4_z2_witness⟩
