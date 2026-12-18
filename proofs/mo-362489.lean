import OMAStatements.S_mo_362489
import Mathlib.Init

/-!
# First-Principles Proof for mo-362489:
# Dress' construction and Serre spectral sequence
# (Hurewicz-free proofs of Whitehead's homology theorem)

Zero-`Classical.choice` proof of `OMA.S_mo_362489.main`.
-/

open OMA.S_mo_362489

namespace OMA.P_mo_362489

/-! ## Section 1: Abelian Group & Quotient Equivalence Helpers -/

private theorem ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  have h := congrArg (fun t => G.add (G.neg (G.neg a)) t) (ab_neg_add G a)
  rw [← G.add_assoc, ab_neg_add, G.zero_add, ab_add_zero] at h
  exact h.symm

private theorem ab_neg_add_distrib (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc a b, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
        G.add_assoc (G.neg a) b, G.add_neg, ab_add_zero, G.add_neg]
  have h2 := congrArg (fun t => G.add (G.neg (G.add a b)) t) h
  rw [← G.add_assoc, ab_neg_add, G.zero_add, ab_add_zero] at h2
  exact h2.symm

private theorem ab_eq_of_add_neg_zero (G : AbGroup) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, ab_neg_add, ab_add_zero, G.zero_add] at h2
  exact h2

private theorem ab_add_neg_eq_zero_of_eq (G : AbGroup) {a b : G.Carrier} (h : a = b) :
    G.add a (G.neg b) = G.zero := by
  subst h
  exact G.add_neg a

private theorem ab_sub_trans (G : AbGroup) (a b c : G.Carrier) :
    G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c) := by
  rw [G.add_assoc a, ← G.add_assoc (G.neg b) b, ab_neg_add, G.zero_add]

private theorem ab_sub_add_sub (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a (G.neg b)) (G.add c (G.neg d)) =
      G.add (G.add a c) (G.neg (G.add b d)) := by
  rw [ab_neg_add_distrib, G.add_assoc a, ← G.add_assoc (G.neg b) c,
      G.add_comm (G.neg b) c, G.add_assoc c, ← G.add_assoc a]

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun A.zero))) h1
  rw [B.add_assoc, B.add_neg, ab_add_zero] at h2
  exact h2

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h1 : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, A.add_neg, abHom_map_zero]
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun a)) t) h1
  rw [← B.add_assoc, ab_neg_add, B.zero_add, ab_add_zero] at h2
  exact h2

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [AbHom.mk.injEq]
  exact funext h

private theorem chainMap_ext {C D : ChainComplex} {f g : ChainMap C D}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f; cases g
  simp only [ChainMap.mk.injEq]
  funext n
  exact abHom_ext (h n)

/-- Constructive exactness for `Quot r` when `r` is an equivalence relation. -/
private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let S : Setoid α := ⟨r, ⟨hrefl, fun h1 => hsym _ _ h1, fun h1 h2 => htrans _ _ _ h1 h2⟩⟩
  exact Quotient.exact (s := S) h

private theorem homologous_refl (C : ChainComplex) (n : Nat) (x : Cycle C n) :
    Homologous C n x x :=
  ⟨(C.obj (n + 1)).zero, by rw [abHom_map_zero, (C.obj n).add_neg]⟩

private theorem homologous_symm (C : ChainComplex) (n : Nat) (x y : Cycle C n)
    (h : Homologous C n x y) : Homologous C n y x := by
  rcases h with ⟨b, hb⟩
  refine ⟨(C.obj (n + 1)).neg b, ?_⟩
  rw [abHom_map_neg, hb, ab_neg_add_distrib, ab_neg_neg, (C.obj n).add_comm]

private theorem homologous_trans (C : ChainComplex) (n : Nat) (x y z : Cycle C n)
    (h1 : Homologous C n x y) (h2 : Homologous C n y z) : Homologous C n x z := by
  rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩
  refine ⟨(C.obj (n + 1)).add b1 b2, ?_⟩
  rw [(C.d n).map_add, hb1, hb2, ab_sub_trans]

private theorem homology_exact {C : ChainComplex} {n : Nat} {x y : Cycle C n}
    (h : Quot.mk (Homologous C n) x = Quot.mk (Homologous C n) y) : Homologous C n x y :=
  quot_exact_of_equiv (homologous_refl C n) (homologous_symm C n) (homologous_trans C n) h

/-! ## Section 2: Brown / Eilenberg-MacLane Representability (Part 1) -/

private def cocycleToChainMap {C : ChainComplex} {A : AbGroup} {n : Nat}
    (φ : Cocycle C A n) : ChainMap C (emComplex A n) where
  f k := {
    toFun := fun x h => φ.1.toFun (h ▸ x)
    map_add := fun x y => funext (fun h => by
      subst h
      exact φ.1.map_add x y)
  }
  comm k x := funext (fun h => by
    subst h
    exact (φ.2 x).symm)

private def chainMapToCocycle {C : ChainComplex} {A : AbGroup} {n : Nat}
    (g : ChainMap C (emComplex A n)) : Cocycle C A n :=
  ⟨{ toFun := fun x => (g.f n).toFun x rfl
     map_add := fun x y => congrFun ((g.f n).map_add x y) rfl },
   fun x => by
     have h := congrFun (g.comm n x) rfl
     exact h.symm⟩

private theorem chainMapToCocycle_cocycleToChainMap {C : ChainComplex} {A : AbGroup} {n : Nat}
    (φ : Cocycle C A n) : chainMapToCocycle (cocycleToChainMap φ) = φ := by
  apply Subtype.ext
  apply abHom_ext
  intro x
  rfl

private theorem cocycleToChainMap_chainMapToCocycle {C : ChainComplex} {A : AbGroup} {n : Nat}
    (g : ChainMap C (emComplex A n)) : cocycleToChainMap (chainMapToCocycle g) = g := by
  apply chainMap_ext
  intro k x
  funext h
  subst h
  rfl

private def cohToHtpy (C : ChainComplex) (A : AbGroup) (n : Nat) :
    Cohomology C A n → ChainHtpyClasses C (emComplex A n) :=
  Quot.lift (fun φ => Quot.mk _ (cocycleToChainMap φ)) (fun φ1 φ2 h => by
    cases n with
    | zero =>
      subst h
      rfl
    | succ k =>
      rcases h with ⟨β, hβ⟩
      apply Quot.sound
      refine ⟨{
        s := fun r => {
          toFun := fun x h => β.toFun (Nat.succ.inj h ▸ x)
          map_add := fun x y => funext (fun h => by
            cases Nat.succ.inj h
            exact β.map_add x y)
        }
        htpy_zero := fun x => funext (fun h => by cases h)
        htpy_succ := fun r x => funext (fun h => by
          cases Nat.succ.inj h
          change A.add A.zero (β.toFun ((C.d k).toFun x)) =
            A.add (φ1.1.toFun x) (A.neg (φ2.1.toFun x))
          rw [A.zero_add]
          exact hβ x)
      }⟩)

private def htpyToCoh (C : ChainComplex) (A : AbGroup) (n : Nat) :
    ChainHtpyClasses C (emComplex A n) → Cohomology C A n :=
  Quot.lift (fun g => Quot.mk _ (chainMapToCocycle g)) (fun g1 g2 h => by
    rcases h with ⟨H⟩
    cases n with
    | zero =>
      have heq : chainMapToCocycle g1 = chainMapToCocycle g2 := by
        apply Subtype.ext
        apply abHom_ext
        intro x
        have h0 := congrFun (H.htpy_zero x) rfl
        exact ab_eq_of_add_neg_zero A h0.symm
      rw [heq]
    | succ k =>
      apply Quot.sound
      refine ⟨{
        toFun := fun x => (H.s k).toFun x rfl
        map_add := fun x y => congrFun ((H.s k).map_add x y) rfl
      }, fun x => ?_⟩
      have hs := congrFun (H.htpy_succ k x) rfl
      change A.add A.zero ((H.s k).toFun ((C.d k).toFun x) rfl) =
        A.add ((g1.f (k + 1)).toFun x rfl) (A.neg ((g2.f (k + 1)).toFun x rfl)) at hs
      rw [A.zero_add] at hs
      exact hs)

private theorem part_em_representability (C D : ChainComplex) (f : ChainMap C D)
    (A : AbGroup) (n : Nat) :
    ∃ (toHtpyC : Cohomology C A n → ChainHtpyClasses C (emComplex A n))
      (ofHtpyC : ChainHtpyClasses C (emComplex A n) → Cohomology C A n)
      (toHtpyD : Cohomology D A n → ChainHtpyClasses D (emComplex A n))
      (ofHtpyD : ChainHtpyClasses D (emComplex A n) → Cohomology D A n),
      (∀ x, ofHtpyC (toHtpyC x) = x) ∧ (∀ y, toHtpyC (ofHtpyC y) = y) ∧
      (∀ x, ofHtpyD (toHtpyD x) = x) ∧ (∀ y, toHtpyD (ofHtpyD y) = y) ∧
      (∀ x, toHtpyC (cohomologyMap f A n x) = precompHtpy f (toHtpyD x)) := by
  refine ⟨cohToHtpy C A n, htpyToCoh C A n, cohToHtpy D A n, htpyToCoh D A n,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (chainMapToCocycle_cocycleToChainMap φ)
  · intro y
    induction y using Quot.ind with | _ g =>
    exact congrArg (Quot.mk _) (cocycleToChainMap_chainMapToCocycle g)
  · intro x
    induction x using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (chainMapToCocycle_cocycleToChainMap φ)
  · intro y
    induction y using Quot.ind with | _ g =>
    exact congrArg (Quot.mk _) (cocycleToChainMap_chainMapToCocycle g)
  · intro x
    induction x using Quot.ind with | _ φ =>
    apply congrArg (Quot.mk _)
    apply chainMap_ext
    intro k c
    funext h
    subst h
    rfl

/-! ## Section 3: Universal Coefficient & Injective Cogenerator Reflection (Part 2 / Proof A) -/

private def cycleAb (C : ChainComplex) (n : Nat) : AbGroup where
  Carrier := Cycle C n
  zero := ⟨(C.obj n).zero, by
    cases n with
    | zero => trivial
    | succ k => exact abHom_map_zero (C.d k)⟩
  add x y := ⟨(C.obj n).add x.1 y.1, by
    cases n with
    | zero => trivial
    | succ k =>
      change (C.d k).toFun ((C.obj (k + 1)).add x.1 y.1) = (C.obj k).zero
      rw [(C.d k).map_add, x.2, y.2, (C.obj k).zero_add]⟩
  neg x := ⟨(C.obj n).neg x.1, by
    cases n with
    | zero => trivial
    | succ k =>
      change (C.d k).toFun ((C.obj (k + 1)).neg x.1) = (C.obj k).zero
      rw [abHom_map_neg, x.2, ab_neg_zero]⟩
  add_assoc x y z := Subtype.ext ((C.obj n).add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext ((C.obj n).add_comm x.1 y.1)
  zero_add x := Subtype.ext ((C.obj n).zero_add x.1)
  add_neg x := Subtype.ext ((C.obj n).add_neg x.1)

private def cycleIncl (C : ChainComplex) (n : Nat) : AbHom (cycleAb C n) (C.obj n) where
  toFun z := z.1
  map_add _ _ := rfl

private def homologyAdd (C : ChainComplex) (n : Nat) :
    Homology C n → Homology C n → Homology C n :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk (Homologous C n) ((cycleAb C n).add x y))
      (fun y1 y2 hy => by
        rcases hy with ⟨b, hb⟩
        apply Quot.sound
        refine ⟨b, ?_⟩
        change (C.d n).toFun b =
          (C.obj n).add ((C.obj n).add x.1 y1.1) ((C.obj n).neg ((C.obj n).add x.1 y2.1))
        rw [ab_neg_add_distrib, (C.obj n).add_assoc x.1,
            ← (C.obj n).add_assoc y1.1 ((C.obj n).neg x.1),
            (C.obj n).add_comm y1.1 ((C.obj n).neg x.1),
            (C.obj n).add_assoc ((C.obj n).neg x.1) y1.1,
            ← (C.obj n).add_assoc x.1 ((C.obj n).neg x.1),
            (C.obj n).add_neg, (C.obj n).zero_add, hb]))
    (fun x1 x2 hx => by
      funext qy
      induction qy using Quot.ind with | _ y =>
      rcases hx with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨b, ?_⟩
      change (C.d n).toFun b =
        (C.obj n).add ((C.obj n).add x1.1 y.1) ((C.obj n).neg ((C.obj n).add x2.1 y.1))
      rw [ab_neg_add_distrib, (C.obj n).add_assoc x1.1,
          ← (C.obj n).add_assoc y.1 ((C.obj n).neg x2.1),
          (C.obj n).add_comm y.1 ((C.obj n).neg x2.1),
          (C.obj n).add_assoc ((C.obj n).neg x2.1) y.1,
          (C.obj n).add_neg, ab_add_zero, hb])

private def homologyNeg (C : ChainComplex) (n : Nat) : Homology C n → Homology C n :=
  Quot.lift
    (fun x => Quot.mk (Homologous C n) ((cycleAb C n).neg x))
    (fun x1 x2 hx => by
      rcases hx with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨(C.obj (n + 1)).neg b, ?_⟩
      rw [abHom_map_neg, hb, ab_neg_add_distrib]
      rfl)

private def homologyAb (C : ChainComplex) (n : Nat) : AbGroup where
  Carrier := Homology C n
  zero := Quot.mk (Homologous C n) (cycleAb C n).zero
  add := homologyAdd C n
  neg := homologyNeg C n
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) ((cycleAb C n).add_assoc x y z)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) ((cycleAb C n).add_comm x y)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((cycleAb C n).zero_add x)
  add_neg a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((cycleAb C n).add_neg x)

private def homologyAbHom {C D : ChainComplex} (f : ChainMap C D) (n : Nat) :
    AbHom (homologyAb C n) (homologyAb D n) where
  toFun := homologyMap f n
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((f.f n).map_add x.1 y.1)

private def ucMap (C : ChainComplex) (A : AbGroup) (n : Nat) :
    Cohomology C A n → AbHom (homologyAb C n) A :=
  Quot.lift
    (fun φ => {
      toFun := Quot.lift (fun z => φ.1.toFun z.1) (fun z1 z2 hz => by
        rcases hz with ⟨b, hb⟩
        have h0 := φ.2 b
        rw [hb, φ.1.map_add, abHom_map_neg] at h0
        exact ab_eq_of_add_neg_zero A h0)
      map_add := fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        exact φ.1.map_add x.1 y.1
    })
    (fun φ1 φ2 h => by
      cases n with
      | zero =>
        subst h
        rfl
      | succ k =>
        rcases h with ⟨β, hβ⟩
        apply abHom_ext
        intro qz
        induction qz using Quot.ind with | _ z =>
        have h0 := hβ z.1
        rw [z.2, abHom_map_zero] at h0
        exact ab_eq_of_add_neg_zero A h0.symm)

private theorem ucMap_nat {C D : ChainComplex} (f : ChainMap C D) (A : AbGroup) (n : Nat)
    (c : Cohomology D A n) :
    ucMap C A n (cohomologyMap f A n c) = abComp (homologyAbHom f n) (ucMap D A n c) := by
  induction c using Quot.ind with | _ φ =>
  apply abHom_ext
  intro qz
  induction qz using Quot.ind with | _ z =>
  rfl

/-- Constructive coimage `C_{k+1} / ker(d_k)` avoiding `Classical.choice`. -/
private def coimRel (C : ChainComplex) (k : Nat) (x y : (C.obj (k + 1)).Carrier) : Prop :=
  (C.d k).toFun x = (C.d k).toFun y

private def coimAb (C : ChainComplex) (k : Nat) : AbGroup where
  Carrier := Quot (coimRel C k)
  zero := Quot.mk (coimRel C k) (C.obj (k + 1)).zero
  add := Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk (coimRel C k) ((C.obj (k + 1)).add x y))
      (fun y1 y2 hy => Quot.sound (by
        change (C.d k).toFun ((C.obj (k + 1)).add x y1) = (C.d k).toFun ((C.obj (k + 1)).add x y2)
        rw [(C.d k).map_add, (C.d k).map_add, hy])))
    (fun x1 x2 hx => funext (fun qy => by
      induction qy using Quot.ind with | _ y =>
      apply Quot.sound
      change (C.d k).toFun ((C.obj (k + 1)).add x1 y) = (C.d k).toFun ((C.obj (k + 1)).add x2 y)
      rw [(C.d k).map_add, (C.d k).map_add, hx]))
  neg := Quot.lift
    (fun x => Quot.mk (coimRel C k) ((C.obj (k + 1)).neg x))
    (fun x1 x2 hx => Quot.sound (by
      change (C.d k).toFun ((C.obj (k + 1)).neg x1) = (C.d k).toFun ((C.obj (k + 1)).neg x2)
      rw [abHom_map_neg, abHom_map_neg, hx]))
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk (coimRel C k)) ((C.obj (k + 1)).add_assoc x y z)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (coimRel C k)) ((C.obj (k + 1)).add_comm x y)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (coimRel C k)) ((C.obj (k + 1)).zero_add x)
  add_neg a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (coimRel C k)) ((C.obj (k + 1)).add_neg x)

private def coimIncl (C : ChainComplex) (k : Nat) : AbHom (coimAb C k) (C.obj k) where
  toFun := Quot.lift (C.d k).toFun (fun _ _ h => h)
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact (C.d k).map_add x y

private theorem coimIncl_inj (C : ChainComplex) (k : Nat) (a b : (coimAb C k).Carrier)
    (h : (coimIncl C k).toFun a = (coimIncl C k).toFun b) : a = b := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  exact Quot.sound h

private theorem ucMap_bijective {I : AbGroup} (hI : IsInjectiveCogenerator I)
    (C : ChainComplex) (n : Nat) :
    (∀ x y, ucMap C I n x = ucMap C I n y → x = y) ∧
    (∀ ψ : AbHom (homologyAb C n) I, ∃ c : Cohomology C I n, ucMap C I n c = ψ) := by
  constructor
  · intro x y
    induction x using Quot.ind with | _ φ1 =>
    induction y using Quot.ind with | _ φ2 =>
    intro heq
    have hcyc : ∀ z : Cycle C n, φ1.1.toFun z.1 = φ2.1.toFun z.1 := fun z =>
      congrArg (fun g : AbHom (homologyAb C n) I => g.toFun (Quot.mk _ z)) heq
    cases n with
    | zero =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      apply abHom_ext
      intro c
      exact hcyc ⟨c, trivial⟩
    | succ k =>
      let δ : AbHom (C.obj (k + 1)) I := {
        toFun := fun c => I.add (φ1.1.toFun c) (I.neg (φ2.1.toFun c))
        map_add := fun a b => by
          rw [φ1.1.map_add, φ2.1.map_add, ab_sub_add_sub]
      }
      let δBar : AbHom (coimAb C k) I := {
        toFun := Quot.lift δ.toFun (fun x1 x2 hx => by
          have hz : IsCycle C (k + 1) ((C.obj (k + 1)).add x1 ((C.obj (k + 1)).neg x2)) := by
            change (C.d k).toFun ((C.obj (k + 1)).add x1 ((C.obj (k + 1)).neg x2)) = (C.obj k).zero
            rw [(C.d k).map_add, abHom_map_neg, hx, (C.obj k).add_neg]
          have h0 := hcyc ⟨(C.obj (k + 1)).add x1 ((C.obj (k + 1)).neg x2), hz⟩
          have hδ0 : δ.toFun ((C.obj (k + 1)).add x1 ((C.obj (k + 1)).neg x2)) = I.zero :=
            ab_add_neg_eq_zero_of_eq I h0
          rw [δ.map_add, abHom_map_neg] at hδ0
          exact ab_eq_of_add_neg_zero I hδ0)
        map_add := fun a b => by
          induction a using Quot.ind with | _ x1 =>
          induction b using Quot.ind with | _ x2 =>
          exact δ.map_add x1 x2
      }
      rcases hI.1 (coimAb C k) (C.obj k) (coimIncl C k) (coimIncl_inj C k) δBar with ⟨β, hβ⟩
      apply Quot.sound
      exact ⟨β, fun c => hβ (Quot.mk _ c)⟩
  · intro ψ
    let ψCyc : AbHom (cycleAb C n) I := {
      toFun := fun z => ψ.toFun (Quot.mk _ z)
      map_add := fun z1 z2 => ψ.map_add (Quot.mk _ z1) (Quot.mk _ z2)
    }
    rcases hI.1 (cycleAb C n) (C.obj n) (cycleIncl C n)
        (fun z1 z2 h => Subtype.ext h) ψCyc with ⟨φ, hφ⟩
    have hcocyc : IsCocycle C I n φ := by
      intro b
      let zb : Cycle C n := ⟨(C.d n).toFun b, by
        cases n with
        | zero => trivial
        | succ k => exact C.d_sq k b⟩
      have h0 : Quot.mk (Homologous C n) zb = (homologyAb C n).zero := by
        apply Quot.sound
        refine ⟨b, ?_⟩
        change (C.d n).toFun b = (C.obj n).add ((C.d n).toFun b) ((C.obj n).neg (C.obj n).zero)
        rw [ab_neg_zero, ab_add_zero]
      change φ.toFun ((cycleIncl C n).toFun zb) = I.zero
      rw [hφ zb]
      change ψ.toFun (Quot.mk (Homologous C n) zb) = I.zero
      rw [h0]
      exact abHom_map_zero ψ
    refine ⟨Quot.mk _ ⟨φ, hcocyc⟩, ?_⟩
    apply abHom_ext
    intro qz
    induction qz using Quot.ind with | _ z =>
    exact hφ z

private def cokerRel {M N : AbGroup} (α : AbHom M N) (y1 y2 : N.Carrier) : Prop :=
  ∃ x : M.Carrier, α.toFun x = N.add y1 (N.neg y2)

private theorem cokerRel_refl {M N : AbGroup} (α : AbHom M N) (y : N.Carrier) :
    cokerRel α y y :=
  ⟨M.zero, by rw [abHom_map_zero, N.add_neg]⟩

private theorem cokerRel_symm {M N : AbGroup} (α : AbHom M N) (y1 y2 : N.Carrier)
    (h : cokerRel α y1 y2) : cokerRel α y2 y1 := by
  rcases h with ⟨x, hx⟩
  refine ⟨M.neg x, ?_⟩
  rw [abHom_map_neg, hx, ab_neg_add_distrib, ab_neg_neg, N.add_comm]

private theorem cokerRel_trans {M N : AbGroup} (α : AbHom M N) (y1 y2 y3 : N.Carrier)
    (h1 : cokerRel α y1 y2) (h2 : cokerRel α y2 y3) : cokerRel α y1 y3 := by
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  refine ⟨M.add x1 x2, ?_⟩
  rw [α.map_add, hx1, hx2, ab_sub_trans]

private def cokerAb {M N : AbGroup} (α : AbHom M N) : AbGroup where
  Carrier := Quot (cokerRel α)
  zero := Quot.mk (cokerRel α) N.zero
  add := Quot.lift
    (fun y1 => Quot.lift
      (fun y2 => Quot.mk (cokerRel α) (N.add y1 y2))
      (fun a b hab => by
        rcases hab with ⟨x, hx⟩
        apply Quot.sound
        refine ⟨x, ?_⟩
        rw [ab_neg_add_distrib, N.add_assoc y1, ← N.add_assoc a (N.neg y1),
            N.add_comm a (N.neg y1), N.add_assoc (N.neg y1) a,
            ← N.add_assoc y1 (N.neg y1), N.add_neg, N.zero_add, hx]))
    (fun a b hab => funext (fun qy => by
      induction qy using Quot.ind with | _ y =>
      rcases hab with ⟨x, hx⟩
      apply Quot.sound
      refine ⟨x, ?_⟩
      rw [ab_neg_add_distrib, N.add_assoc a, ← N.add_assoc y (N.neg b),
          N.add_comm y (N.neg b), N.add_assoc (N.neg b) y, N.add_neg, ab_add_zero, hx]))
  neg := Quot.lift
    (fun y => Quot.mk (cokerRel α) (N.neg y))
    (fun a b hab => by
      rcases hab with ⟨x, hx⟩
      apply Quot.sound
      refine ⟨M.neg x, ?_⟩
      rw [abHom_map_neg, hx, ab_neg_add_distrib])
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk (cokerRel α)) (N.add_assoc x y z)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (cokerRel α)) (N.add_comm x y)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (cokerRel α)) (N.zero_add x)
  add_neg a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (cokerRel α)) (N.add_neg x)

private theorem cogenerator_reflects_bijective {I : AbGroup} (hI : IsInjectiveCogenerator I)
    {M N : AbGroup} (α : AbHom M N)
    (hinj : ∀ ψ1 ψ2 : AbHom N I, abComp α ψ1 = abComp α ψ2 → ψ1 = ψ2)
    (hsurj : ∀ φ : AbHom M I, ∃ ψ : AbHom N I, abComp α ψ = φ) :
    (∀ x y, α.toFun x = α.toFun y → x = y) ∧ (∀ y, ∃ x, α.toFun x = y) := by
  constructor
  · intro x y hxy
    have hdiff : α.toFun (M.add x (M.neg y)) = N.zero := by
      rw [α.map_add, abHom_map_neg, hxy, N.add_neg]
    have h0 : M.add x (M.neg y) = M.zero := by
      apply hI.2 M
      intro φ
      rcases hsurj φ with ⟨ψ, hψ⟩
      have h1 := congrArg (fun g : AbHom M I => g.toFun (M.add x (M.neg y))) hψ
      change ψ.toFun (α.toFun (M.add x (M.neg y))) = φ.toFun (M.add x (M.neg y)) at h1
      rw [hdiff, abHom_map_zero] at h1
      exact h1.symm
    exact ab_eq_of_add_neg_zero M h0
  · intro y
    let q : AbHom N (cokerAb α) := {
      toFun := fun b => Quot.mk (cokerRel α) b
      map_add := fun _ _ => rfl
    }
    let zeroHom : AbHom N I := {
      toFun := fun _ => I.zero
      map_add := fun _ _ => (I.zero_add I.zero).symm
    }
    have hqy : q.toFun y = (cokerAb α).zero := by
      apply hI.2 (cokerAb α)
      intro γ
      have hcomp : abComp α (abComp q γ) = abComp α zeroHom := by
        apply abHom_ext
        intro x
        change γ.toFun (Quot.mk (cokerRel α) (α.toFun x)) = I.zero
        have hq0 : Quot.mk (cokerRel α) (α.toFun x) = (cokerAb α).zero := by
          apply Quot.sound
          exact ⟨x, by rw [ab_neg_zero, ab_add_zero]⟩
        rw [hq0]
        exact abHom_map_zero γ
      have heq := hinj (abComp q γ) zeroHom hcomp
      exact congrArg (fun g : AbHom N I => g.toFun y) heq
    have hrel : cokerRel α y N.zero :=
      quot_exact_of_equiv (cokerRel_refl α) (cokerRel_symm α) (cokerRel_trans α) hqy
    rcases hrel with ⟨x, hx⟩
    rw [ab_neg_zero, ab_add_zero] at hx
    exact ⟨x, hx⟩

private theorem part_whitehead_via_cogenerator (I : AbGroup) (hI : IsInjectiveCogenerator I)
    (C D : ChainComplex) (f : ChainMap C D)
    (hpre : ∀ n : Nat,
      (∀ x y, precompHtpy (E := emComplex I n) f x = precompHtpy (E := emComplex I n) f y → x = y) ∧
      (∀ y, ∃ x, precompHtpy (E := emComplex I n) f x = y))
    (n : Nat) :
    (∀ x y, homologyMap f n x = homologyMap f n y → x = y) ∧
    (∀ y, ∃ x, homologyMap f n x = y) := by
  rcases part_em_representability C D f I n with
    ⟨toC, ofC, toD, ofD, hL_C, hR_C, hL_D, hR_D, hnat_em⟩
  have hcoh_inj : ∀ x y : Cohomology D I n, cohomologyMap f I n x = cohomologyMap f I n y → x = y := by
    intro x y hxy
    have h1 : precompHtpy f (toD x) = precompHtpy f (toD y) := by
      rw [← hnat_em x, ← hnat_em y, hxy]
    have h2 : toD x = toD y := (hpre n).1 _ _ h1
    rw [← hL_D x, ← hL_D y, h2]
  have hcoh_surj : ∀ y : Cohomology C I n, ∃ x : Cohomology D I n, cohomologyMap f I n x = y := by
    intro y
    rcases (hpre n).2 (toC y) with ⟨z, hz⟩
    refine ⟨ofD z, ?_⟩
    have h1 : toC (cohomologyMap f I n (ofD z)) = toC y := by
      rw [hnat_em (ofD z), hR_D z, hz]
    rw [← hL_C (cohomologyMap f I n (ofD z)), ← hL_C y, h1]
  have hucC := ucMap_bijective hI C n
  have hucD := ucMap_bijective hI D n
  apply cogenerator_reflects_bijective hI (homologyAbHom f n)
  · intro ψ1 ψ2 hψ
    rcases hucD.2 ψ1 with ⟨c1, rfl⟩
    rcases hucD.2 ψ2 with ⟨c2, rfl⟩
    rw [← ucMap_nat f I n c1, ← ucMap_nat f I n c2] at hψ
    have hc := hcoh_inj c1 c2 (hucC.1 _ _ hψ)
    rw [hc]
  · intro φ
    rcases hucC.2 φ with ⟨c, rfl⟩
    rcases hcoh_surj c with ⟨d, hd⟩
    refine ⟨ucMap D I n d, ?_⟩
    rw [← ucMap_nat f I n d, hd]

/-! ## Section 4: Mapping Cylinder Factorization & Direct Relative Compression (Part 3 / Proof B) -/

private theorem homologyMap_id (C : ChainComplex) (n : Nat) (x : Homology C n) :
    homologyMap (chainId C) n x = x := by
  induction x using Quot.ind with | _ z =>
  rfl

private theorem homologyMap_comp {C D E : ChainComplex} (f : ChainMap C D) (g : ChainMap D E)
    (n : Nat) (x : Homology C n) :
    homologyMap (chainComp f g) n x = homologyMap g n (homologyMap f n x) := by
  induction x using Quot.ind with | _ z =>
  rfl

private theorem homologyMap_eq_of_htpy {C D : ChainComplex} {f g : ChainMap C D}
    (H : ChainHomotopy f g) (n : Nat) (x : Homology C n) :
    homologyMap f n x = homologyMap g n x := by
  induction x using Quot.ind with | _ z =>
  apply Quot.sound
  refine ⟨(H.s n).toFun z.1, ?_⟩
  cases n with
  | zero => exact H.htpy_zero z.1
  | succ k =>
    have hs := H.htpy_succ k z.1
    rw [z.2, abHom_map_zero, ab_add_zero] at hs
    exact hs

private theorem part_mapping_cylinder (C D : ChainComplex) (f : ChainMap C D) :
    chainComp (cylInC f) (cylProjD f) = f ∧
    chainComp (cylInD f) (cylProjD f) = chainId D ∧
    ChainHtpyRel (chainComp (cylProjD f) (cylInD f)) (chainId (mapCyl f)) ∧
    (∀ n : Nat,
      (∀ x y, homologyMap (cylProjD f) n x = homologyMap (cylProjD f) n y → x = y) ∧
      (∀ y, ∃ x, homologyMap (cylProjD f) n x = y)) := by
  have h1 : chainComp (cylInC f) (cylProjD f) = f := by
    apply chainMap_ext
    intro n c
    cases n with
    | zero => exact ab_add_zero (D.obj 0) _
    | succ k => exact ab_add_zero (D.obj (k + 1)) _
  have h2 : chainComp (cylInD f) (cylProjD f) = chainId D := by
    apply chainMap_ext
    intro n d
    cases n with
    | zero =>
      change (D.obj 0).add ((f.f 0).toFun (C.obj 0).zero) d = d
      rw [abHom_map_zero, (D.obj 0).zero_add]
    | succ k =>
      change (D.obj (k + 1)).add ((f.f (k + 1)).toFun (C.obj (k + 1)).zero) d = d
      rw [abHom_map_zero, (D.obj (k + 1)).zero_add]
  have h3 : ChainHomotopy (chainComp (cylProjD f) (cylInD f)) (chainId (mapCyl f)) := {
    s := fun n => match n with
      | 0 => {
          toFun := fun p => ((C.obj 1).zero, (p.1, (D.obj 1).zero))
          map_add := fun _ _ =>
            Prod.ext ((C.obj 1).zero_add _).symm (Prod.ext rfl ((D.obj 1).zero_add _).symm)
        }
      | k + 1 => {
          toFun := fun p => ((C.obj (k + 2)).zero, (p.1, (D.obj (k + 2)).zero))
          map_add := fun _ _ =>
            Prod.ext ((C.obj (k + 2)).zero_add _).symm
              (Prod.ext rfl ((D.obj (k + 2)).zero_add _).symm)
        }
    htpy_zero := fun p => by
      apply Prod.ext
      · change (C.obj 0).add ((C.d 0).toFun (C.obj 1).zero) ((C.obj 0).neg p.1) =
          (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg p.1)
        rw [abHom_map_zero]
      · change (D.obj 0).add ((D.d 0).toFun (D.obj 1).zero) ((f.f 0).toFun p.1) =
          (D.obj 0).add ((D.obj 0).add ((f.f 0).toFun p.1) p.2) ((D.obj 0).neg p.2)
        rw [abHom_map_zero, (D.obj 0).zero_add, (D.obj 0).add_assoc, (D.obj 0).add_neg, ab_add_zero]
    htpy_succ := fun k p => by
      cases k with
      | zero =>
        apply Prod.ext
        · change (C.obj 1).add
            ((C.obj 1).add ((C.d 1).toFun (C.obj 2).zero) ((C.obj 1).neg p.1))
            (C.obj 1).zero =
            (C.obj 1).add (C.obj 1).zero ((C.obj 1).neg p.1)
          rw [abHom_map_zero, ab_add_zero]
        · apply Prod.ext
          · change (C.obj 0).add
              ((C.obj 0).neg ((C.d 0).toFun p.1))
              ((C.obj 0).add ((C.d 0).toFun p.1) ((C.obj 0).neg p.2.1)) =
              (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg p.2.1)
            rw [← (C.obj 0).add_assoc, ab_neg_add]
          · change (D.obj 1).add
              ((D.obj 1).add ((D.d 1).toFun (D.obj 2).zero) ((f.f 1).toFun p.1))
              (D.obj 1).zero =
              (D.obj 1).add ((D.obj 1).add ((f.f 1).toFun p.1) p.2.2) ((D.obj 1).neg p.2.2)
            rw [abHom_map_zero, (D.obj 1).zero_add, ab_add_zero,
                (D.obj 1).add_assoc, (D.obj 1).add_neg, ab_add_zero]
      | succ k' =>
        apply Prod.ext
        · change (C.obj (k' + 2)).add
            ((C.obj (k' + 2)).add ((C.d (k' + 2)).toFun (C.obj (k' + 3)).zero) ((C.obj (k' + 2)).neg p.1))
            (C.obj (k' + 2)).zero =
            (C.obj (k' + 2)).add (C.obj (k' + 2)).zero ((C.obj (k' + 2)).neg p.1)
          rw [abHom_map_zero, ab_add_zero]
        · apply Prod.ext
          · change (C.obj (k' + 1)).add
              ((C.obj (k' + 1)).neg ((C.d (k' + 1)).toFun p.1))
              ((C.obj (k' + 1)).add ((C.d (k' + 1)).toFun p.1) ((C.obj (k' + 1)).neg p.2.1)) =
              (C.obj (k' + 1)).add (C.obj (k' + 1)).zero ((C.obj (k' + 1)).neg p.2.1)
            rw [← (C.obj (k' + 1)).add_assoc, ab_neg_add]
          · change (D.obj (k' + 2)).add
              ((D.obj (k' + 2)).add ((D.d (k' + 2)).toFun (D.obj (k' + 3)).zero) ((f.f (k' + 2)).toFun p.1))
              (D.obj (k' + 2)).zero =
              (D.obj (k' + 2)).add ((D.obj (k' + 2)).add ((f.f (k' + 2)).toFun p.1) p.2.2)
                ((D.obj (k' + 2)).neg p.2.2)
            rw [abHom_map_zero, (D.obj (k' + 2)).zero_add, ab_add_zero,
                (D.obj (k' + 2)).add_assoc, (D.obj (k' + 2)).add_neg, ab_add_zero]
  }
  refine ⟨h1, h2, ⟨h3⟩, fun n => ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hL : ∀ z : Homology (mapCyl f) n,
        homologyMap (cylInD f) n (homologyMap (cylProjD f) n z) = z := fun z => by
      rw [← homologyMap_comp, homologyMap_eq_of_htpy h3 n z, homologyMap_id]
    rw [← hL x, ← hL y, hxy]
  · intro y
    refine ⟨homologyMap (cylInD f) n y, ?_⟩
    rw [← homologyMap_comp, h2, homologyMap_id]

private theorem part_relative_compression (A B : ChainComplex) (ι : ChainMap A B)
    (hcomp : HasRelativeCompression ι) (n : Nat) :
    (∀ x y, homologyMap ι n x = homologyMap ι n y → x = y) ∧
    (∀ y, ∃ x, homologyMap ι n x = y) := by
  constructor
  · intro x y
    induction x using Quot.ind with | _ z1 =>
    induction y using Quot.ind with | _ z2 =>
    intro hxy
    have hhom := homology_exact hxy
    rcases hhom with ⟨b, hb⟩
    have hdb : ∃ a' : (A.obj n).Carrier, (ι.f n).toFun a' = (B.d n).toFun b :=
      ⟨(A.obj n).add z1.1 ((A.obj n).neg z2.1), by
        rw [(ι.f n).map_add, abHom_map_neg, ← hb]⟩
    rcases hcomp.2 (n + 1) b hdb with ⟨a, c, hac⟩
    apply Quot.sound
    refine ⟨a, ?_⟩
    apply hcomp.1 n
    have hd : (B.d n).toFun ((B.obj (n + 1)).add b ((B.obj (n + 1)).neg ((ι.f (n + 1)).toFun a))) =
        (B.obj n).zero := by
      rw [hac]
      exact B.d_sq n c
    rw [(B.d n).map_add, abHom_map_neg, hb, ι.comm n a] at hd
    have heq := ab_eq_of_add_neg_zero (B.obj n) hd
    rw [← abHom_map_neg, ← (ι.f n).map_add] at heq
    exact heq.symm
  · intro y
    induction y using Quot.ind with | _ zb =>
    rcases zb with ⟨b, hb⟩
    have ⟨a, c, hac⟩ : ∃ (a : (A.obj n).Carrier) (c : (B.obj (n + 1)).Carrier),
        (B.obj n).add b ((B.obj n).neg ((ι.f n).toFun a)) = (B.d n).toFun c := by
      cases n with
      | zero => exact hcomp.2 0 b trivial
      | succ k => exact hcomp.2 (k + 1) b ⟨(A.obj k).zero, by rw [abHom_map_zero, hb]⟩
    have hcyc : IsCycle A n a := by
      cases n with
      | zero => trivial
      | succ k =>
        apply hcomp.1 k
        rw [abHom_map_zero, ← ι.comm k a]
        have hd := congrArg (B.d k).toFun hac
        rw [(B.d k).map_add, abHom_map_neg, hb, (B.obj k).zero_add, B.d_sq k c] at hd
        have hneg := congrArg (B.obj k).neg hd
        rw [ab_neg_neg, ab_neg_zero] at hneg
        exact hneg
    refine ⟨Quot.mk _ ⟨a, hcyc⟩, ?_⟩
    apply Quot.sound
    refine ⟨(B.obj (n + 1)).neg c, ?_⟩
    rw [abHom_map_neg, ← hac, ab_neg_add_distrib, ab_neg_neg, (B.obj n).add_comm]

/-! ## Section 5: Non-Vacuity Witness -/

private theorem part_non_vacuity :
    ∃ u v : Homology (emComplex z2AbGroup 1) 1, u ≠ v := by
  let z0 : Cycle (emComplex z2AbGroup 1) 1 := ⟨fun _ => false, rfl⟩
  let z1 : Cycle (emComplex z2AbGroup 1) 1 := ⟨fun _ => true, rfl⟩
  refine ⟨Quot.mk _ z0, Quot.mk _ z1, fun h => ?_⟩
  rcases homology_exact h with ⟨_, hb⟩
  have h1 := congrFun hb rfl
  cases h1

end OMA.P_mo_362489

theorem OMA.solution : type_of% @OMA.S_mo_362489.main :=
  ⟨OMA.P_mo_362489.part_em_representability,
   OMA.P_mo_362489.part_whitehead_via_cogenerator,
   OMA.P_mo_362489.part_mapping_cylinder,
   OMA.P_mo_362489.part_relative_compression,
   OMA.P_mo_362489.part_non_vacuity⟩
