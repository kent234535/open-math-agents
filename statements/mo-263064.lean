import Mathlib.Logic.Basic

namespace OMA.S_mo_263064

universe u

/-!
# MathOverflow 263064: Why `holim` and not `Rlim`?

We formalize the relationship between the strict inverse limit `lim_I`, the
right derived limit `Rlim_I`, the Bousfield-Kan homotopy limit `holim_I`, and
the mapping-telescope (Milnor) model for inverse towers of cochain complexes of
abelian groups:

1. **Bousfield-Kan homotopy limit & comparison (`holim_I` vs `lim_I`)**:
   For any small index category `I` and diagram `X : I^op -> Ch(Ab)`, we
   construct the strict limit `strictLim X`, the Bousfield-Kan total product
   complex `bkHolim X = Tot^Pi(Pi^*_I X)`, and the canonical comparison map
   `bkComparison X : strictLim X -> bkHolim X`. We prove:
   - naturality of `bkComparison` with respect to diagram morphisms,
   - homotopy invariance: `bkHolim` sends diagram-level cochain homotopy
     equivalences to cochain homotopy equivalences,
   - contractible index comparison: whenever `I` has a terminal object,
     `bkComparison X` is a cochain homotopy equivalence.

2. **Mapping-telescope representation & exact Milnor `lim^1` sequence**:
   For any inverse tower `T = (T_n, f_n)_{n in Nat}` of cochain complexes, we
   construct the mapping telescope `mappingTelescope T = Cone(shift - id)[-1]`
   and prove:
   - the canonical restriction `bkToTel T : bkHolim (towerDiagram T) -> mappingTelescope T`
     is a cochain map compatible with the strict-limit comparison maps,
   - in every degree `q : Int`, the Milnor sequence
     `H^{q-1}(Prod T_n) --(shift-id)_*--> H^{q-1}(Prod T_n) --delta--> H^q(Tel T) --pi--> H^q(Prod T_n) --(shift-id)_*--> H^q(Prod T_n)`
     is exact at all three middle terms.

3. **Exact `Rlim ~ holim` comparison on fibrant / surjective towers**:
   Whenever `shift - id` is degreewise surjective on `Prod T_n`, the canonical
   comparison map `telComparison T : towerLim T -> mappingTelescope T` is a
   quasi-isomorphism in every degree `q : Int`.

4. **Sharp separation (`lim != holim` via non-vanishing `lim^1`)**:
   For the concrete inverse tower `tripleTower` (`... --x3--> Z --x3--> Z` in
   degree `0`), `H^1(towerLim tripleTower)` is trivial while
   `H^1(mappingTelescope tripleTower)` is nontrivial, so `telComparison` is
   not a quasi-isomorphism.
-/

/-- An abelian group. -/
structure AbGroup : Type (u + 1) where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_comm : ∀ x y : Carrier, add x y = add y x
  neg_add_cancel : ∀ x : Carrier, add (neg x) x = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup.{u}) : Type u where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ x y : G.Carrier, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- Equality-based transport between abelian group carriers. -/
def abCast {G H : AbGroup.{u}} (h : G = H) : G.Carrier → H.Carrier :=
  h ▸ id

/-- A `ℤ`-graded cochain complex of abelian groups. -/
structure CochainComplex : Type (u + 1) where
  obj : Int → AbGroup.{u}
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A cochain map between cochain complexes. -/
structure CochainMap (X Y : CochainComplex.{u}) : Type u where
  hom : ∀ n : Int, AbHom (X.obj n) (Y.obj n)
  comm : ∀ (n : Int) (x : (X.obj n).Carrier),
    (Y.d n).toFun ((hom n).toFun x) = (hom (n + 1)).toFun ((X.d n).toFun x)

/-- Identity cochain map. -/
def cochainMapId (X : CochainComplex.{u}) : CochainMap X X where
  hom := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

/-- Composition of cochain maps. -/
def cochainMapComp {X Y Z : CochainComplex.{u}} (g : CochainMap Y Z) (f : CochainMap X Y) :
    CochainMap X Z where
  hom := fun n =>
    ⟨fun x => (g.hom n).toFun ((f.hom n).toFun x),
     fun x y => by rw [(f.hom n).map_add, (g.hom n).map_add]⟩
  comm := fun n x => by rw [g.comm, f.comm]

/-- A cochain homotopy between two cochain maps `f, g : X → Y`. -/
structure CochainHomotopy {X Y : CochainComplex.{u}} (f g : CochainMap X Y) : Type u where
  s : ∀ n : Int, AbHom (X.obj n) (Y.obj (n - 1))
  homotopy_eq : ∀ (n : Int) (x : (X.obj n).Carrier),
    (Y.obj n).add ((f.hom n).toFun x) ((Y.obj n).neg ((g.hom n).toFun x)) =
      (Y.obj n).add
        (abCast (congrArg Y.obj (Int.sub_add_cancel n 1)) ((Y.d (n - 1)).toFun ((s n).toFun x)))
        (abCast (congrArg Y.obj (Int.add_sub_cancel n 1)) ((s (n + 1)).toFun ((X.d n).toFun x)))

/-- A cochain homotopy equivalence between cochain complexes. -/
structure CochainHomotopyEquiv (X Y : CochainComplex.{u}) : Type u where
  toMap : CochainMap X Y
  invMap : CochainMap Y X
  leftHomotopy : CochainHomotopy (cochainMapComp invMap toMap) (cochainMapId X)
  rightHomotopy : CochainHomotopy (cochainMapComp toMap invMap) (cochainMapId Y)

/-- A `q`-cocycle in a cochain complex `X`. -/
structure Cocycle (X : CochainComplex.{u}) (q : Int) : Type u where
  val : (X.obj q).Carrier
  is_closed : (X.d q).toFun val = (X.obj (q + 1)).zero

/-- Cohomologous relation on `q`-cocycles: their difference is a coboundary. -/
def Cohomologous {X : CochainComplex.{u}} {q : Int} (a b : Cocycle X q) : Prop :=
  ∃ u : (X.obj (q - 1)).Carrier,
    (X.obj q).add a.val ((X.obj q).neg b.val) =
      abCast (congrArg X.obj (Int.sub_add_cancel q 1)) ((X.d (q - 1)).toFun u)

/-- Degree-`q` cohomology `H^q(X) = Z^q(X) / B^q(X)`. -/
def Cohomology (X : CochainComplex.{u}) (q : Int) : Type u :=
  Quot (@Cohomologous X q)

/-- Induced map on degree-`q` cohomology for a cochain map. -/
def cohomMap {X Y : CochainComplex.{u}} (f : CochainMap X Y) (q : Int) :
    Cohomology X q → Cohomology Y q :=
  Quot.lift
    (fun z => Quot.mk _ ⟨(f.hom q).toFun z.val, by
      have h0 : (f.hom (q + 1)).toFun (X.obj (q + 1)).zero = (Y.obj (q + 1)).zero := by
        have h := (f.hom (q + 1)).map_add (X.obj (q + 1)).zero (X.obj (q + 1)).zero
        rw [(X.obj (q + 1)).zero_add] at h
        have h' := congrArg (fun t => (Y.obj (q + 1)).add ((Y.obj (q + 1)).neg ((f.hom (q + 1)).toFun (X.obj (q + 1)).zero)) t) h
        rw [(Y.obj (q + 1)).neg_add_cancel, ← (Y.obj (q + 1)).add_assoc,
            (Y.obj (q + 1)).neg_add_cancel, (Y.obj (q + 1)).zero_add] at h'
        exact h'.symm
      rw [f.comm, z.is_closed, h0]⟩)
    (fun a b ⟨u, hu⟩ => Quot.sound ⟨(f.hom (q - 1)).toFun u, by
      have hneg : ∀ x, (f.hom q).toFun ((X.obj q).neg x) = (Y.obj q).neg ((f.hom q).toFun x) := by
        intro x
        have h0 : (f.hom q).toFun (X.obj q).zero = (Y.obj q).zero := by
          have h := (f.hom q).map_add (X.obj q).zero (X.obj q).zero
          rw [(X.obj q).zero_add] at h
          have h' := congrArg (fun t => (Y.obj q).add ((Y.obj q).neg ((f.hom q).toFun (X.obj q).zero)) t) h
          rw [(Y.obj q).neg_add_cancel, ← (Y.obj q).add_assoc,
              (Y.obj q).neg_add_cancel, (Y.obj q).zero_add] at h'
          exact h'.symm
        have h1 : (Y.obj q).add ((f.hom q).toFun ((X.obj q).neg x)) ((f.hom q).toFun x) = (Y.obj q).zero := by
          rw [← (f.hom q).map_add, (X.obj q).neg_add_cancel, h0]
        have h2 := congrArg (fun t => (Y.obj q).add t ((Y.obj q).neg ((f.hom q).toFun x))) h1
        rw [(Y.obj q).add_assoc, (Y.obj q).add_comm ((f.hom q).toFun x), (Y.obj q).neg_add_cancel,
            (Y.obj q).add_comm _ (Y.obj q).zero, (Y.obj q).zero_add, (Y.obj q).zero_add] at h2
        exact h2
      have hcast : ∀ {n m : Int} (heq : n = m) (w : (X.obj n).Carrier),
          (f.hom m).toFun (abCast (congrArg X.obj heq) w) =
            abCast (congrArg Y.obj heq) ((f.hom n).toFun w) := by
        intro n m heq w
        cases heq
        rfl
      rw [← hneg, ← (f.hom q).map_add, hu, hcast (Int.sub_add_cancel q 1), f.comm]⟩)

/-- A cochain map is a quasi-isomorphism if it induces a bijection on `H^q` for all `q`. -/
def IsQuasiIso {X Y : CochainComplex.{u}} (f : CochainMap X Y) : Prop :=
  ∀ q : Int,
    (∀ a b : Cohomology X q, cohomMap f q a = cohomMap f q b → a = b) ∧
    (∀ b : Cohomology Y q, ∃ a : Cohomology X q, cohomMap f q a = b)

/-- A small index category. -/
structure SmallCat : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A terminal object in a small category `I`. -/
structure TerminalObj (I : SmallCat.{u}) : Type u where
  obj : I.Obj
  toTerm : ∀ x : I.Obj, I.Hom x obj
  uniq : ∀ (x : I.Obj) (f : I.Hom x obj), f = toTerm x

/-- A contravariant diagram `I^op → Ch(Ab)` of cochain complexes. -/
structure Diagram (I : SmallCat.{u}) : Type (u + 1) where
  obj : I.Obj → CochainComplex.{u}
  map : ∀ {x y : I.Obj}, I.Hom x y → CochainMap (obj y) (obj x)
  map_id : ∀ (x : I.Obj) (n : Int) (v : ((obj x).obj n).Carrier),
    ((map (I.id x)).hom n).toFun v = v
  map_comp : ∀ {x y z : I.Obj} (g : I.Hom y z) (f : I.Hom x y) (n : Int)
    (v : ((obj z).obj n).Carrier),
    ((map (I.comp g f)).hom n).toFun v = ((map f).hom n).toFun (((map g).hom n).toFun v)

/-- A natural transformation of diagrams `X → Y` over `I`. -/
structure DiagramMap {I : SmallCat.{u}} (X Y : Diagram I) : Type u where
  app : ∀ x : I.Obj, CochainMap (X.obj x) (Y.obj x)
  nat : ∀ {x y : I.Obj} (f : I.Hom x y) (n : Int) (v : ((X.obj y).obj n).Carrier),
    ((Y.map f).hom n).toFun (((app y).hom n).toFun v) =
      ((app x).hom n).toFun (((X.map f).hom n).toFun v)

/-- A diagram-level cochain homotopy between two diagram maps `φ, ψ : X → Y`. -/
structure DiagramHomotopy {I : SmallCat.{u}} {X Y : Diagram I}
    (φ ψ : DiagramMap X Y) : Type u where
  atObj : ∀ x : I.Obj, CochainHomotopy (φ.app x) (ψ.app x)
  nat : ∀ {x y : I.Obj} (f : I.Hom x y) (n : Int) (v : ((X.obj y).obj n).Carrier),
    ((Y.map f).hom (n - 1)).toFun (((atObj y).s n).toFun v) =
      ((atObj x).s n).toFun (((X.map f).hom n).toFun v)

/-- A diagram-level cochain homotopy equivalence. -/
structure DiagramHomotopyEquiv {I : SmallCat.{u}} (X Y : Diagram I) : Type u where
  toMap : DiagramMap X Y
  invMap : DiagramMap Y X
  leftHomotopy : DiagramHomotopy
    ⟨fun x => cochainMapComp (invMap.app x) (toMap.app x),
     fun f n v => by dsimp only [cochainMapComp]; rw [invMap.nat, toMap.nat]⟩
    ⟨fun x => cochainMapId (X.obj x), fun _ _ _ => rfl⟩
  rightHomotopy : DiagramHomotopy
    ⟨fun x => cochainMapComp (toMap.app x) (invMap.app x),
     fun f n v => by dsimp only [cochainMapComp]; rw [toMap.nat, invMap.nat]⟩
    ⟨fun x => cochainMapId (Y.obj x), fun _ _ _ => rfl⟩

/-- Compatible families in degree `n` for the strict inverse limit `lim_I X`. -/
structure LimElem {I : SmallCat.{u}} (X : Diagram I) (n : Int) : Type u where
  val : ∀ x : I.Obj, ((X.obj x).obj n).Carrier
  compat : ∀ {x y : I.Obj} (f : I.Hom x y), ((X.map f).hom n).toFun (val y) = val x

/-- Strict inverse limit cochain complex `lim_I X`. -/
def strictLim {I : SmallCat.{u}} (X : Diagram I) : CochainComplex.{u} where
  obj := fun n =>
    { Carrier := LimElem X n
      zero := ⟨fun x => ((X.obj x).obj n).zero, fun f => by
        have h := ((X.map f).hom n).map_add ((X.obj _).obj n).zero ((X.obj _).obj n).zero
        rw [((X.obj _).obj n).zero_add] at h
        have h' := congrArg (fun t => ((X.obj _).obj n).add (((X.obj _).obj n).neg (((X.map f).hom n).toFun ((X.obj _).obj n).zero)) t) h
        rw [((X.obj _).obj n).neg_add_cancel, ← ((X.obj _).obj n).add_assoc,
            ((X.obj _).obj n).neg_add_cancel, ((X.obj _).obj n).zero_add] at h'
        exact h'.symm⟩
      add := fun a b =>
        ⟨fun x => ((X.obj x).obj n).add (a.val x) (b.val x),
         fun f => by rw [((X.map f).hom n).map_add, a.compat f, b.compat f]⟩
      neg := fun a =>
        ⟨fun x => ((X.obj x).obj n).neg (a.val x), fun {x y} f => by
          have h0 : ((X.map f).hom n).toFun ((X.obj y).obj n).zero = ((X.obj x).obj n).zero := by
            have h := ((X.map f).hom n).map_add ((X.obj y).obj n).zero ((X.obj y).obj n).zero
            rw [((X.obj y).obj n).zero_add] at h
            have h' := congrArg (fun t => ((X.obj x).obj n).add (((X.obj x).obj n).neg (((X.map f).hom n).toFun ((X.obj y).obj n).zero)) t) h
            rw [((X.obj x).obj n).neg_add_cancel, ← ((X.obj x).obj n).add_assoc,
                ((X.obj x).obj n).neg_add_cancel, ((X.obj x).obj n).zero_add] at h'
            exact h'.symm
          have h1 : ((X.obj x).obj n).add (((X.map f).hom n).toFun (((X.obj y).obj n).neg (a.val y))) (a.val x) =
              ((X.obj x).obj n).zero := by
            rw [← a.compat f, ← ((X.map f).hom n).map_add, ((X.obj y).obj n).neg_add_cancel, h0]
          have h2 := congrArg (fun t => ((X.obj x).obj n).add t (((X.obj x).obj n).neg (a.val x))) h1
          rw [((X.obj x).obj n).add_assoc, ((X.obj x).obj n).add_comm (a.val x),
              ((X.obj x).obj n).neg_add_cancel, ((X.obj x).obj n).add_comm _ ((X.obj x).obj n).zero,
              ((X.obj x).obj n).zero_add, ((X.obj x).obj n).zero_add] at h2
          exact h2⟩
      add_assoc := fun a b c => by
        cases a; cases b; cases c; congr 1; funext x; exact ((X.obj x).obj n).add_assoc _ _ _
      zero_add := fun a => by
        cases a; congr 1; funext x; exact ((X.obj x).obj n).zero_add _
      add_comm := fun a b => by
        cases a; cases b; congr 1; funext x; exact ((X.obj x).obj n).add_comm _ _
      neg_add_cancel := fun a => by
        cases a; congr 1; funext x; exact ((X.obj x).obj n).neg_add_cancel _ }
  d := fun n =>
    ⟨fun a => ⟨fun x => ((X.obj x).d n).toFun (a.val x),
      fun f => by rw [← (X.map f).comm, a.compat f]⟩,
     fun a b => by congr 1; funext x; exact ((X.obj x).d n).map_add _ _⟩
  d_sq := fun n a => by cases a; change LimElem.mk _ _ = LimElem.mk _ _; congr 1; funext x; exact (X.obj x).d_sq n _

/-- Induced cochain map `lim_I(φ) : lim_I X → lim_I Y`. -/
def strictLimMap {I : SmallCat.{u}} {X Y : Diagram I} (φ : DiagramMap X Y) :
    CochainMap (strictLim X) (strictLim Y) where
  hom := fun n =>
    ⟨fun a => ⟨fun x => ((φ.app x).hom n).toFun (a.val x),
      fun f => by rw [φ.nat, a.compat f]⟩,
     fun a b => by
      show LimElem.mk _ _ = LimElem.mk _ _
      congr 1; funext x; exact ((φ.app x).hom n).map_add _ _⟩
  comm := fun n a => by
    show LimElem.mk _ _ = LimElem.mk _ _
    congr 1; funext x; exact (φ.app x).comm n _

/-- A `p`-chain of composable morphisms in `I` starting at object `x`. -/
inductive Chain (I : SmallCat.{u}) : Nat → I.Obj → Type u
  | nil (x : I.Obj) : Chain I 0 x
  | cons {p : Nat} {x y : I.Obj} (f : I.Hom x y) (rest : Chain I p y) : Chain I (p + 1) x

/-- Inner face map `d_{k+1}` on a `(p+1)`-chain (preserving the starting object). -/
def innerFace {I : SmallCat.{u}} :
    {p : Nat} → {x : I.Obj} → Nat → Chain I (p + 1) x → Chain I p x
  | 0, x, _, .cons _ (.nil _) => .nil x
  | _ + 1, _, 0, .cons f (.cons g rest) => .cons (I.comp g f) rest
  | _ + 1, _, k + 1, .cons f rest => .cons f (innerFace k rest)

/-- Finite sum `∑_{k=0}^{n-1} g k` in an abelian group `G`. -/
def sumNat (G : AbGroup.{u}) : Nat → (Nat → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | n + 1, g => G.add (sumNat G n g) (g n)

/-- Sign operation `(-1)^k · v` in an abelian group `G`. -/
def signed (G : AbGroup.{u}) (k : Nat) (v : G.Carrier) : G.Carrier :=
  if k % 2 = 0 then v else G.neg v

/-- Cosimplicial `k`-th coface on `p`-cosimplices of `X` in cochain degree `q`. -/
def coface {I : SmallCat.{u}} (X : Diagram I) {p : Nat} {q : Int}
    (v : ∀ {x : I.Obj}, Chain I p x → ((X.obj x).obj q).Carrier)
    (k : Nat) {x : I.Obj} (c : Chain I (p + 1) x) : ((X.obj x).obj q).Carrier :=
  match k, c with
  | 0, .cons f rest => ((X.map f).hom q).toFun (v rest)
  | k + 1, c => v (innerFace k c)

/-- Alternating-sign cosimplicial coboundary `d_cosimp : Π^p X^q → Π^{p+1} X^q`. -/
def dCosimp {I : SmallCat.{u}} (X : Diagram I) {p : Nat} {q : Int}
    (v : ∀ {x : I.Obj}, Chain I p x → ((X.obj x).obj q).Carrier)
    {x : I.Obj} (c : Chain I (p + 1) x) : ((X.obj x).obj q).Carrier :=
  sumNat ((X.obj x).obj q) (p + 2) (fun k => signed ((X.obj x).obj q) k (coface X v k c))

/-- Degree-`m` cochains of the Bousfield-Kan total product complex `Tot^Π(Π^*_I X)`. -/
def BKCarrier {I : SmallCat.{u}} (X : Diagram I) (m : Int) : Type u :=
  ∀ (p : Nat) {x : I.Obj}, Chain I p x → ((X.obj x).obj (m - Int.ofNat p)).Carrier

/-- Bousfield-Kan total differential formula on `BKCarrier X m → BKCarrier X (m + 1)`. -/
def bkDiffFun {I : SmallCat.{u}} (X : Diagram I) (m : Int) (v : BKCarrier X m) :
    BKCarrier X (m + 1)
  | 0, x, c =>
      have h0 : (m - Int.ofNat 0) + 1 = (m + 1) - Int.ofNat 0 := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-Int.ofNat 0) 1,
            ← Int.add_assoc]
      abCast (congrArg (X.obj x).obj h0)
        (((X.obj x).d (m - Int.ofNat 0)).toFun (v 0 c))
  | p + 1, x, c =>
      have h1 : (m + 1) - Int.ofNat (p + 1) = m - Int.ofNat p := by
        rw [show Int.ofNat (p + 1) = Int.ofNat p + 1 from rfl, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
            ← Int.add_assoc, Int.add_assoc m 1 (-Int.ofNat p), Int.add_comm 1 (-Int.ofNat p),
            ← Int.add_assoc, Int.add_assoc, Int.add_right_neg, Int.add_zero]
      have h2 : (m - Int.ofNat (p + 1)) + 1 = (m + 1) - Int.ofNat (p + 1) := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-Int.ofNat (p + 1)) 1,
            ← Int.add_assoc]
      let G := (X.obj x).obj ((m + 1) - Int.ofNat (p + 1))
      G.add
        (abCast (congrArg (X.obj x).obj h1.symm)
          (dCosimp X (v p) c))
        (signed G (p + 1)
          (abCast (congrArg (X.obj x).obj h2)
            (((X.obj x).d (m - Int.ofNat (p + 1))).toFun (v (p + 1) c))))

/-- Pointwise abelian group structure on `BKCarrier X m`. -/
def bkObj {I : SmallCat.{u}} (X : Diagram I) (m : Int) : AbGroup.{u} where
  Carrier := BKCarrier X m
  zero := fun p {x} _ => ((X.obj x).obj (m - Int.ofNat p)).zero
  add := fun u v p {x} c => ((X.obj x).obj (m - Int.ofNat p)).add (u p c) (v p c)
  neg := fun u p {x} c => ((X.obj x).obj (m - Int.ofNat p)).neg (u p c)
  add_assoc := fun _ _ _ => funext fun p => funext fun _ => funext fun _ =>
    ((X.obj _).obj (m - Int.ofNat p)).add_assoc _ _ _
  zero_add := fun _ => funext fun p => funext fun _ => funext fun _ =>
    ((X.obj _).obj (m - Int.ofNat p)).zero_add _
  add_comm := fun _ _ => funext fun p => funext fun _ => funext fun _ =>
    ((X.obj _).obj (m - Int.ofNat p)).add_comm _ _
  neg_add_cancel := fun _ => funext fun p => funext fun _ => funext fun _ =>
    ((X.obj _).obj (m - Int.ofNat p)).neg_add_cancel _

/-- Specification that `complex` is the Bousfield-Kan homotopy limit `holim_I X`
    with degreewise group `bkObj X m` and differential `bkDiffFun X m`, together with
    its canonical comparison map from `lim_I X`. -/
structure BKHolimData {I : SmallCat.{u}} (X : Diagram I) : Type (u + 1) where
  complex : CochainComplex.{u}
  obj_eq : ∀ m : Int, complex.obj m = bkObj X m
  diff_eq : ∀ (m : Int) (v : (complex.obj m).Carrier),
    abCast (obj_eq (m + 1)) ((complex.d m).toFun v) =
      bkDiffFun X m (abCast (obj_eq m) v)
  comparison : CochainMap (strictLim X) complex
  comparison_zero : ∀ (m : Int) (a : LimElem X m) (x : I.Obj),
    abCast (obj_eq m) ((comparison.hom m).toFun a) 0 (.nil x) =
      abCast (congrArg (X.obj x).obj (Int.sub_zero m).symm) (a.val x)
  comparison_succ : ∀ (m : Int) (a : LimElem X m) (p : Nat) (x : I.Obj) (c : Chain I (p + 1) x),
    abCast (obj_eq m) ((comparison.hom m).toFun a) (p + 1) c =
      ((X.obj x).obj (m - Int.ofNat (p + 1))).zero

/-- Induced map on Bousfield-Kan homotopy limits from a diagram map `φ : X → Y`. -/
structure BKHolimMap {I : SmallCat.{u}} {X Y : Diagram I}
    (HX : BKHolimData X) (HY : BKHolimData Y) (φ : DiagramMap X Y) : Type u where
  map : CochainMap HX.complex HY.complex
  map_eq : ∀ (m : Int) (v : (HX.complex.obj m).Carrier) (p : Nat) (x : I.Obj) (c : Chain I p x),
    abCast (HY.obj_eq m) ((map.hom m).toFun v) p c =
      ((φ.app x).hom (m - Int.ofNat p)).toFun (abCast (HX.obj_eq m) v p c)

/-- The index category `(ℕ, ≤)` for inverse towers. -/
def natCat : SmallCat.{0} where
  Obj := Nat
  Hom := fun m n => PLift (m ≤ n)
  id := fun m => ⟨Nat.le_refl m⟩
  comp := fun g f => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- An inverse tower `⋯ → T_{n+1} → T_n → ⋯ → T_0` of cochain complexes. -/
structure InvTower : Type (u + 1) where
  level : Nat → CochainComplex.{u}
  step : ∀ n : Nat, CochainMap (level (n + 1)) (level n)

/-- Iterated transition map `T_n → T_m` along `m ≤ n`. -/
def towerTransition (T : InvTower.{u}) : ∀ {m n : Nat}, m ≤ n → CochainMap (T.level n) (T.level m)
  | _, 0, h =>
      have hm : _ = 0 := Nat.eq_zero_of_le_zero h
      hm ▸ cochainMapId (T.level 0)
  | m, n + 1, h =>
      if hlt : m ≤ n then
        cochainMapComp (towerTransition T hlt) (T.step n)
      else
        have heq : m = n + 1 := Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
        heq ▸ cochainMapId (T.level (n + 1))

/-- Product cochain complex `∏_n T_n` of an inverse tower. -/
def towerProd (T : InvTower.{u}) : CochainComplex.{u} where
  obj := fun q =>
    { Carrier := ∀ n : Nat, ((T.level n).obj q).Carrier
      zero := fun n => ((T.level n).obj q).zero
      add := fun a b n => ((T.level n).obj q).add (a n) (b n)
      neg := fun a n => ((T.level n).obj q).neg (a n)
      add_assoc := fun _ _ _ => funext fun n => ((T.level n).obj q).add_assoc _ _ _
      zero_add := fun _ => funext fun n => ((T.level n).obj q).zero_add _
      add_comm := fun _ _ => funext fun n => ((T.level n).obj q).add_comm _ _
      neg_add_cancel := fun _ => funext fun n => ((T.level n).obj q).neg_add_cancel _ }
  d := fun q =>
    ⟨fun a n => ((T.level n).d q).toFun (a n),
     fun _ _ => funext fun n => ((T.level n).d q).map_add _ _⟩
  d_sq := fun q a => funext fun n => (T.level n).d_sq q (a n)

/-- The shift-difference cochain map `(shift - id) : ∏_n T_n → ∏_n T_n`,
    sending `(a_n)` to `(f_n(a_{n+1}) - a_n)`. -/
def towerShiftDiff (T : InvTower.{u}) : CochainMap (towerProd T) (towerProd T) where
  hom := fun q =>
    ⟨fun a n =>
      ((T.level n).obj q).add (((T.step n).hom q).toFun (a (n + 1)))
        (((T.level n).obj q).neg (a n)),
     fun a b => funext fun n => by
      let G := (T.level n).obj q
      have hneg : G.neg (G.add (a n) (b n)) = G.add (G.neg (a n)) (G.neg (b n)) := by
        have h1 : G.add (G.add (G.neg (a n)) (G.neg (b n))) (G.add (a n) (b n)) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg (b n)), G.add_comm (G.neg (b n)) (a n),
              G.add_assoc (a n), G.neg_add_cancel, G.add_comm (a n) G.zero, G.zero_add,
              G.neg_add_cancel]
        have h2 := congrArg (fun t => G.add t (G.neg (G.add (a n) (b n)))) h1
        rw [G.add_assoc, G.add_comm (G.add (a n) (b n)), G.neg_add_cancel,
            G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
        exact h2.symm
      show G.add (((T.step n).hom q).toFun (((T.level (n + 1)).obj q).add (a (n + 1)) (b (n + 1))))
          (G.neg (G.add (a n) (b n))) =
        G.add (G.add (((T.step n).hom q).toFun (a (n + 1))) (G.neg (a n)))
          (G.add (((T.step n).hom q).toFun (b (n + 1))) (G.neg (b n)))
      rw [((T.step n).hom q).map_add, hneg, G.add_assoc,
          ← G.add_assoc (((T.step n).hom q).toFun (b (n + 1))),
          G.add_comm (((T.step n).hom q).toFun (b (n + 1))) (G.neg (a n)),
          G.add_assoc (G.neg (a n)), ← G.add_assoc]⟩
  comm := fun q a => funext fun n => by
    let G := (T.level n).obj (q + 1)
    have hneg : ((T.level n).d q).toFun (((T.level n).obj q).neg (a n)) =
        G.neg (((T.level n).d q).toFun (a n)) := by
      have h0 : ((T.level n).d q).toFun ((T.level n).obj q).zero = G.zero := by
        have h := ((T.level n).d q).map_add ((T.level n).obj q).zero ((T.level n).obj q).zero
        rw [((T.level n).obj q).zero_add] at h
        have h' := congrArg (fun t => G.add (G.neg (((T.level n).d q).toFun ((T.level n).obj q).zero)) t) h
        rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
        exact h'.symm
      have h1 : G.add (((T.level n).d q).toFun (((T.level n).obj q).neg (a n)))
          (((T.level n).d q).toFun (a n)) = G.zero := by
        rw [← ((T.level n).d q).map_add, ((T.level n).obj q).neg_add_cancel, h0]
      have h2 := congrArg (fun t => G.add t (G.neg (((T.level n).d q).toFun (a n)))) h1
      rw [G.add_assoc, G.add_comm (((T.level n).d q).toFun (a n)), G.neg_add_cancel,
          G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
      exact h2
    show ((T.level n).d q).toFun _ = _
    rw [((T.level n).d q).map_add, (T.step n).comm, hneg]; rfl

/-- Compatible families in degree `q` for an inverse tower `T`. -/
structure TowerLimElem (T : InvTower.{u}) (q : Int) : Type u where
  val : ∀ n : Nat, ((T.level n).obj q).Carrier
  compat : ∀ n : Nat, ((T.step n).hom q).toFun (val (n + 1)) = val n

/-- Strict inverse limit cochain complex `lim_n T_n` of an inverse tower. -/
def towerLim (T : InvTower.{u}) : CochainComplex.{u} where
  obj := fun q =>
    { Carrier := TowerLimElem T q
      zero := ⟨fun n => ((T.level n).obj q).zero, fun n => by
        let G := (T.level n).obj q
        have h := ((T.step n).hom q).map_add ((T.level (n + 1)).obj q).zero ((T.level (n + 1)).obj q).zero
        rw [((T.level (n + 1)).obj q).zero_add] at h
        have h' := congrArg (fun t => G.add (G.neg (((T.step n).hom q).toFun ((T.level (n + 1)).obj q).zero)) t) h
        rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
        exact h'.symm⟩
      add := fun a b =>
        ⟨fun n => ((T.level n).obj q).add (a.val n) (b.val n),
         fun n => by rw [((T.step n).hom q).map_add, a.compat n, b.compat n]⟩
      neg := fun a =>
        ⟨fun n => ((T.level n).obj q).neg (a.val n), fun n => by
          let G := (T.level n).obj q
          have h0 : ((T.step n).hom q).toFun ((T.level (n + 1)).obj q).zero = G.zero := by
            have h := ((T.step n).hom q).map_add ((T.level (n + 1)).obj q).zero ((T.level (n + 1)).obj q).zero
            rw [((T.level (n + 1)).obj q).zero_add] at h
            have h' := congrArg (fun t => G.add (G.neg (((T.step n).hom q).toFun ((T.level (n + 1)).obj q).zero)) t) h
            rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
            exact h'.symm
          have h1 : G.add (((T.step n).hom q).toFun (((T.level (n + 1)).obj q).neg (a.val (n + 1)))) (a.val n) = G.zero := by
            rw [← a.compat n, ← ((T.step n).hom q).map_add, ((T.level (n + 1)).obj q).neg_add_cancel, h0]
          have h2 := congrArg (fun t => G.add t (G.neg (a.val n))) h1
          rw [G.add_assoc, G.add_comm (a.val n), G.neg_add_cancel,
              G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
          exact h2⟩
      add_assoc := fun a b c => by cases a; cases b; cases c; congr 1; funext n; exact ((T.level n).obj q).add_assoc _ _ _
      zero_add := fun a => by cases a; congr 1; funext n; exact ((T.level n).obj q).zero_add _
      add_comm := fun a b => by cases a; cases b; congr 1; funext n; exact ((T.level n).obj q).add_comm _ _
      neg_add_cancel := fun a => by cases a; congr 1; funext n; exact ((T.level n).obj q).neg_add_cancel _ }
  d := fun q =>
    ⟨fun a => ⟨fun n => ((T.level n).d q).toFun (a.val n),
      fun n => by rw [← (T.step n).comm, a.compat n]⟩,
     fun a b => by congr 1; funext n; exact ((T.level n).d q).map_add _ _⟩
  d_sq := fun q a => by cases a; change TowerLimElem.mk _ _ = TowerLimElem.mk _ _; congr 1; funext n; exact (T.level n).d_sq q _

/-- Mapping-telescope cochain complex `Tel(T) = Cone(shift - id)[-1]`:
    degree `q` is `(∏_n T_n^q) × (∏_n T_n^{q-1})`, with differential
    `d(a, b)_n = (d a_n, (f_n(a_{n+1}) - a_n) - d b_n)`. -/
def mappingTelescope (T : InvTower.{u}) : CochainComplex.{u} where
  obj := fun q =>
    { Carrier := ((towerProd T).obj q).Carrier × ((towerProd T).obj (q - 1)).Carrier
      zero := (((towerProd T).obj q).zero, ((towerProd T).obj (q - 1)).zero)
      add := fun x y =>
        (((towerProd T).obj q).add x.1 y.1, ((towerProd T).obj (q - 1)).add x.2 y.2)
      neg := fun x =>
        (((towerProd T).obj q).neg x.1, ((towerProd T).obj (q - 1)).neg x.2)
      add_assoc := fun x y z =>
        Prod.ext (((towerProd T).obj q).add_assoc _ _ _) (((towerProd T).obj (q - 1)).add_assoc _ _ _)
      zero_add := fun x =>
        Prod.ext (((towerProd T).obj q).zero_add _) (((towerProd T).obj (q - 1)).zero_add _)
      add_comm := fun x y =>
        Prod.ext (((towerProd T).obj q).add_comm _ _) (((towerProd T).obj (q - 1)).add_comm _ _)
      neg_add_cancel := fun x =>
        Prod.ext (((towerProd T).obj q).neg_add_cancel _) (((towerProd T).obj (q - 1)).neg_add_cancel _) }
  d := fun q =>
    ⟨fun x =>
      (((towerProd T).d q).toFun x.1,
       abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm)
         (((towerProd T).obj q).add
           (((towerShiftDiff T).hom q).toFun x.1)
           (((towerProd T).obj q).neg
             (abCast (congrArg (towerProd T).obj (Int.sub_add_cancel q 1))
               (((towerProd T).d (q - 1)).toFun x.2))))),
     fun x y => by
      apply Prod.ext
      · exact ((towerProd T).d q).map_add x.1 y.1
      · have hcast_add : ∀ {n m : Int} (heq : n = m) (u v : ((towerProd T).obj n).Carrier),
            abCast (congrArg (towerProd T).obj heq) (((towerProd T).obj n).add u v) =
              ((towerProd T).obj m).add (abCast (congrArg (towerProd T).obj heq) u)
                (abCast (congrArg (towerProd T).obj heq) v) := by
          intro n m heq; cases heq; intro u v; simp only [abCast, id]
        let G := (towerProd T).obj q
        have hneg_add : ∀ u v : G.Carrier, G.neg (G.add u v) = G.add (G.neg u) (G.neg v) := by
          intro u v
          have h1 : G.add (G.add (G.neg u) (G.neg v)) (G.add u v) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc (G.neg v), G.add_comm (G.neg v) u,
                G.add_assoc u, G.neg_add_cancel, G.add_comm u G.zero, G.zero_add, G.neg_add_cancel]
          have h2 := congrArg (fun t => G.add t (G.neg (G.add u v))) h1
          rw [G.add_assoc, G.add_comm (G.add u v), G.neg_add_cancel,
              G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
          exact h2.symm
        show abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm) _ =
          ((towerProd T).obj (q + 1 - 1)).add
            (abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm) _)
            (abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm) _)
        rw [← hcast_add (Int.add_sub_cancel q 1).symm]
        apply congrArg (abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm))
        rw [((towerShiftDiff T).hom q).map_add, ((towerProd T).d (q - 1)).map_add,
            hcast_add (Int.sub_add_cancel q 1), hneg_add, G.add_assoc,
            ← G.add_assoc (((towerShiftDiff T).hom q).toFun y.1),
            G.add_comm (((towerShiftDiff T).hom q).toFun y.1),
            G.add_assoc (G.neg _), ← G.add_assoc]⟩
  d_sq := fun q x => by
    apply Prod.ext
    · exact (towerProd T).d_sq q x.1
    · have hcast_zero : ∀ {n m : Int} (heq : n = m),
          abCast (congrArg (towerProd T).obj heq) ((towerProd T).obj n).zero =
            ((towerProd T).obj m).zero := by
        intro n m heq; cases heq; rfl
      have hcast_d : ∀ {n m : Int} (heq : n = m) (w : ((towerProd T).obj n).Carrier),
          ((towerProd T).d m).toFun (abCast (congrArg (towerProd T).obj heq) w) =
            abCast (congrArg (towerProd T).obj (congrArg (· + 1) heq)) (((towerProd T).d n).toFun w) := by
        intro n m heq w; cases heq; rfl
      have hcast_comp : ∀ {n m k : Int} (h1 : n = m) (h2 : m = k) (w : ((towerProd T).obj n).Carrier),
          abCast (congrArg (towerProd T).obj h2) (abCast (congrArg (towerProd T).obj h1) w) =
            abCast (congrArg (towerProd T).obj (h1.trans h2)) w := by
        intro n m k h1 h2 w; cases h1; cases h2; rfl
      have hcast_refl : ∀ {n : Int} (heq : n = n) (w : ((towerProd T).obj n).Carrier),
          abCast (congrArg (towerProd T).obj heq) w = w := fun _ _ => rfl
      show abCast (congrArg (towerProd T).obj (Int.add_sub_cancel (q + 1) 1).symm) _ =
        ((towerProd T).obj (q + 1 + 1 - 1)).zero
      rw [← hcast_zero (Int.add_sub_cancel (q + 1) 1).symm]
      apply congrArg (abCast (congrArg (towerProd T).obj (Int.add_sub_cancel (q + 1) 1).symm))
      rw [hcast_d (Int.add_sub_cancel q 1).symm,
          hcast_comp (congrArg (· + 1) (Int.add_sub_cancel q 1).symm)
            (Int.sub_add_cancel (q + 1) 1),
          hcast_refl rfl,
          ((towerProd T).d q).map_add, (towerShiftDiff T).comm]
      let G := (towerProd T).obj (q + 1)
      have hd_neg : ∀ w : ((towerProd T).obj q).Carrier,
          ((towerProd T).d q).toFun (((towerProd T).obj q).neg w) =
            G.neg (((towerProd T).d q).toFun w) := by
        intro w
        have h0 : ((towerProd T).d q).toFun ((towerProd T).obj q).zero = G.zero := by
          have h := ((towerProd T).d q).map_add ((towerProd T).obj q).zero ((towerProd T).obj q).zero
          rw [((towerProd T).obj q).zero_add] at h
          have h' := congrArg (fun t => G.add (G.neg (((towerProd T).d q).toFun ((towerProd T).obj q).zero)) t) h
          rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
          exact h'.symm
        have h1 : G.add (((towerProd T).d q).toFun (((towerProd T).obj q).neg w))
            (((towerProd T).d q).toFun w) = G.zero := by
          rw [← ((towerProd T).d q).map_add, ((towerProd T).obj q).neg_add_cancel, h0]
        have h2 := congrArg (fun t => G.add t (G.neg (((towerProd T).d q).toFun w))) h1
        rw [G.add_assoc, G.add_comm (((towerProd T).d q).toFun w), G.neg_add_cancel,
            G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
        exact h2
      have hd2 : ((towerProd T).d q).toFun
          (abCast (congrArg (towerProd T).obj (Int.sub_add_cancel q 1))
            (((towerProd T).d (q - 1)).toFun x.2)) = G.zero := by
        rw [hcast_d (Int.sub_add_cancel q 1), (towerProd T).d_sq (q - 1) x.2, hcast_zero (congrArg (· + 1) (Int.sub_add_cancel q 1))]
      have hneg0 : G.neg G.zero = G.zero := by
        have h := G.neg_add_cancel G.zero
        rw [G.add_comm, G.zero_add] at h
        exact h
      rw [hd_neg, hd2, hneg0, G.add_comm _ G.zero, G.zero_add, G.add_comm, G.neg_add_cancel]

/-- Canonical comparison map `ι_Tel : lim_n T_n → Tel(T)`, sending `a` to `(a, 0)`. -/
def telComparison (T : InvTower.{u}) : CochainMap (towerLim T) (mappingTelescope T) where
  hom := fun q =>
    ⟨fun a => (a.val, ((towerProd T).obj (q - 1)).zero),
     fun _ _ => Prod.ext rfl (((towerProd T).obj (q - 1)).zero_add _).symm⟩
  comm := fun q a => by
    apply Prod.ext
    · rfl
    · have hcast_zero : ∀ {n m : Int} (heq : n = m),
          abCast (congrArg (towerProd T).obj heq) ((towerProd T).obj n).zero =
            ((towerProd T).obj m).zero := by
        intro n m heq; cases heq; rfl
      have h0 : ((towerProd T).d (q - 1)).toFun ((towerProd T).obj (q - 1)).zero =
          ((towerProd T).obj ((q - 1) + 1)).zero := by
        let G := (towerProd T).obj ((q - 1) + 1)
        have h := ((towerProd T).d (q - 1)).map_add ((towerProd T).obj (q - 1)).zero ((towerProd T).obj (q - 1)).zero
        rw [((towerProd T).obj (q - 1)).zero_add] at h
        have h' := congrArg (fun t => G.add (G.neg (((towerProd T).d (q - 1)).toFun ((towerProd T).obj (q - 1)).zero)) t) h
        rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
        exact h'.symm
      have hneg0 : ((towerProd T).obj q).neg ((towerProd T).obj q).zero = ((towerProd T).obj q).zero := by
        have h := ((towerProd T).obj q).neg_add_cancel ((towerProd T).obj q).zero
        rw [((towerProd T).obj q).add_comm, ((towerProd T).obj q).zero_add] at h
        exact h
      have hdiff0 : ((towerShiftDiff T).hom q).toFun a.val = ((towerProd T).obj q).zero := by
        funext n
        show ((T.level n).obj q).add (((T.step n).hom q).toFun (a.val (n + 1)))
            (((T.level n).obj q).neg (a.val n)) = ((T.level n).obj q).zero
        rw [a.compat n, ((T.level n).obj q).add_comm, ((T.level n).obj q).neg_add_cancel]
      show abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm) _ =
        ((towerProd T).obj (q + 1 - 1)).zero
      rw [hdiff0, h0, hcast_zero (Int.sub_add_cancel q 1), hneg0,
          ((towerProd T).obj q).zero_add, hcast_zero (Int.add_sub_cancel q 1).symm]

/-- Projection cochain map `π : Tel(T) → ∏_n T_n`, `(a, b) ↦ a`. -/
def telProj (T : InvTower.{u}) : CochainMap (mappingTelescope T) (towerProd T) where
  hom := fun _ => ⟨fun x => x.1, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

/-- Connecting map `δ : H^{q-1}(∏_n T_n) → H^q(Tel(T))`, `[b] ↦ [(0, b)]`. -/
def telConnect (T : InvTower.{u}) (q : Int) :
    Cohomology (towerProd T) (q - 1) → Cohomology (mappingTelescope T) q :=
  Quot.lift
    (fun z => Quot.mk _ ⟨(((towerProd T).obj q).zero, z.val), by
      apply Prod.ext
      · let G := (towerProd T).obj (q + 1)
        have h := ((towerProd T).d q).map_add ((towerProd T).obj q).zero ((towerProd T).obj q).zero
        rw [((towerProd T).obj q).zero_add] at h
        have h' := congrArg (fun t => G.add (G.neg (((towerProd T).d q).toFun ((towerProd T).obj q).zero)) t) h
        rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
        exact h'.symm
      · have hcast_zero : ∀ {n m : Int} (heq : n = m),
            abCast (congrArg (towerProd T).obj heq) ((towerProd T).obj n).zero =
              ((towerProd T).obj m).zero := by
          intro n m heq; cases heq; rfl
        have hs0 : ((towerShiftDiff T).hom q).toFun ((towerProd T).obj q).zero =
            ((towerProd T).obj q).zero := by
          let G := (towerProd T).obj q
          have h := ((towerShiftDiff T).hom q).map_add G.zero G.zero
          rw [G.zero_add] at h
          have h' := congrArg (fun t => G.add (G.neg (((towerShiftDiff T).hom q).toFun G.zero)) t) h
          rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
          exact h'.symm
        have hneg0 : ((towerProd T).obj q).neg ((towerProd T).obj q).zero = ((towerProd T).obj q).zero := by
          have h := ((towerProd T).obj q).neg_add_cancel ((towerProd T).obj q).zero
          rw [((towerProd T).obj q).add_comm, ((towerProd T).obj q).zero_add] at h
          exact h
        show abCast (congrArg (towerProd T).obj (Int.add_sub_cancel q 1).symm) _ =
          ((towerProd T).obj (q + 1 - 1)).zero
        rw [hs0, z.is_closed, hcast_zero (Int.sub_add_cancel q 1), hneg0,
            ((towerProd T).obj q).zero_add, hcast_zero (Int.add_sub_cancel q 1).symm]⟩)
    (fun a b ⟨u, hu⟩ => Quot.sound ⟨(((towerProd T).obj (q - 1)).zero,
        ((towerProd T).obj ((q - 1) - 1)).neg u), by
      apply Prod.ext
      · let G := (towerProd T).obj q
        have hneg0 : G.neg G.zero = G.zero := by
          have h := G.neg_add_cancel G.zero; rw [G.add_comm, G.zero_add] at h; exact h
        have hd0 : ((towerProd T).d (q - 1)).toFun ((towerProd T).obj (q - 1)).zero =
            ((towerProd T).obj ((q - 1) + 1)).zero := by
          let H := (towerProd T).obj ((q - 1) + 1)
          have h := ((towerProd T).d (q - 1)).map_add ((towerProd T).obj (q - 1)).zero ((towerProd T).obj (q - 1)).zero
          rw [((towerProd T).obj (q - 1)).zero_add] at h
          have h' := congrArg (fun t => H.add (H.neg (((towerProd T).d (q - 1)).toFun ((towerProd T).obj (q - 1)).zero)) t) h
          rw [H.neg_add_cancel, ← H.add_assoc, H.neg_add_cancel, H.zero_add] at h'
          exact h'.symm
        have hcast_zero : ∀ {n m : Int} (heq : n = m),
            abCast (congrArg (towerProd T).obj heq) ((towerProd T).obj n).zero =
              ((towerProd T).obj m).zero := by
          intro n m heq; cases heq; rfl
        have hfst : ∀ {n m : Int} (heq : n = m) (w : ((mappingTelescope T).obj n).Carrier),
            (abCast (congrArg (mappingTelescope T).obj heq) w).1 =
              abCast (congrArg (towerProd T).obj heq) w.1 := by
          intro n m heq w; cases heq; rfl
        show G.add G.zero (G.neg G.zero) =
          (abCast (congrArg (mappingTelescope T).obj (Int.sub_add_cancel q 1)) _).1
        rw [hfst (Int.sub_add_cancel q 1)]
        change G.add G.zero (G.neg G.zero) =
          abCast (congrArg (towerProd T).obj (Int.sub_add_cancel q 1))
            (((towerProd T).d (q - 1)).toFun ((towerProd T).obj (q - 1)).zero)
        rw [hd0, hcast_zero (Int.sub_add_cancel q 1), hneg0, G.zero_add]
      · have hsnd : ∀ {n m : Int} (heq : n = m) (w : ((mappingTelescope T).obj n).Carrier),
            (abCast (congrArg (mappingTelescope T).obj heq) w).2 =
              abCast (congrArg (towerProd T).obj (congrArg (· - 1) heq)) w.2 := by
          intro n m heq w; cases heq; rfl
        have hcast_comp : ∀ {n m k : Int} (h1 : n = m) (h2 : m = k) (w : ((towerProd T).obj n).Carrier),
            abCast (congrArg (towerProd T).obj h2) (abCast (congrArg (towerProd T).obj h1) w) =
              abCast (congrArg (towerProd T).obj (h1.trans h2)) w := by
          intro n m k h1 h2 w; cases h1; cases h2; rfl
        have hcast_refl : ∀ {n : Int} (heq : n = n) (w : ((towerProd T).obj n).Carrier),
            abCast (congrArg (towerProd T).obj heq) w = w := fun _ _ => rfl
        have hs0 : ((towerShiftDiff T).hom (q - 1)).toFun ((towerProd T).obj (q - 1)).zero =
            ((towerProd T).obj (q - 1)).zero := by
          let G := (towerProd T).obj (q - 1)
          have h := ((towerShiftDiff T).hom (q - 1)).map_add G.zero G.zero
          rw [G.zero_add] at h
          have h' := congrArg (fun t => G.add (G.neg (((towerShiftDiff T).hom (q - 1)).toFun G.zero)) t) h
          rw [G.neg_add_cancel, ← G.add_assoc, G.neg_add_cancel, G.zero_add] at h'
          exact h'.symm
        have hd_neg : ((towerProd T).d ((q - 1) - 1)).toFun (((towerProd T).obj ((q - 1) - 1)).neg u) =
            ((towerProd T).obj (((q - 1) - 1) + 1)).neg (((towerProd T).d ((q - 1) - 1)).toFun u) := by
          let H := (towerProd T).obj (((q - 1) - 1) + 1)
          have h0 : ((towerProd T).d ((q - 1) - 1)).toFun ((towerProd T).obj ((q - 1) - 1)).zero = H.zero := by
            have h := ((towerProd T).d ((q - 1) - 1)).map_add ((towerProd T).obj ((q - 1) - 1)).zero ((towerProd T).obj ((q - 1) - 1)).zero
            rw [((towerProd T).obj ((q - 1) - 1)).zero_add] at h
            have h' := congrArg (fun t => H.add (H.neg (((towerProd T).d ((q - 1) - 1)).toFun ((towerProd T).obj ((q - 1) - 1)).zero)) t) h
            rw [H.neg_add_cancel, ← H.add_assoc, H.neg_add_cancel, H.zero_add] at h'
            exact h'.symm
          have h1 : H.add (((towerProd T).d ((q - 1) - 1)).toFun (((towerProd T).obj ((q - 1) - 1)).neg u))
              (((towerProd T).d ((q - 1) - 1)).toFun u) = H.zero := by
            rw [← ((towerProd T).d ((q - 1) - 1)).map_add, ((towerProd T).obj ((q - 1) - 1)).neg_add_cancel, h0]
          have h2 := congrArg (fun t => H.add t (H.neg (((towerProd T).d ((q - 1) - 1)).toFun u))) h1
          rw [H.add_assoc, H.add_comm (((towerProd T).d ((q - 1) - 1)).toFun u), H.neg_add_cancel,
              H.add_comm _ H.zero, H.zero_add, H.zero_add] at h2
          exact h2
        have hcast_neg : ∀ {n m : Int} (heq : n = m) (w : ((towerProd T).obj n).Carrier),
            abCast (congrArg (towerProd T).obj heq) (((towerProd T).obj n).neg w) =
              ((towerProd T).obj m).neg (abCast (congrArg (towerProd T).obj heq) w) := by
          intro n m heq w; cases heq; rfl
        have hneg_neg : ∀ (G : AbGroup) (w : G.Carrier), G.neg (G.neg w) = w := by
          intro G w
          have h1 := G.neg_add_cancel (G.neg w)
          have h2 := congrArg (fun t => G.add t w) h1
          rw [G.add_assoc, G.neg_add_cancel, G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
          exact h2
        show ((towerProd T).obj (q - 1)).add a.val (((towerProd T).obj (q - 1)).neg b.val) =
          (abCast (congrArg (mappingTelescope T).obj (Int.sub_add_cancel q 1)) _).2
        rw [hsnd (Int.sub_add_cancel q 1)]
        change ((towerProd T).obj (q - 1)).add a.val (((towerProd T).obj (q - 1)).neg b.val) =
          abCast (congrArg (towerProd T).obj (congrArg (· - 1) (Int.sub_add_cancel q 1)))
            (abCast (congrArg (towerProd T).obj (Int.add_sub_cancel (q - 1) 1).symm) _)
        rw [hcast_comp (Int.add_sub_cancel (q - 1) 1).symm
              (congrArg (· - 1) (Int.sub_add_cancel q 1)),
            hcast_refl rfl, hs0, ((towerProd T).obj (q - 1)).zero_add,
            hd_neg, hcast_neg (Int.sub_add_cancel (q - 1) 1), hneg_neg, hu]⟩)

/-- Zero cohomology class in `H^q(X)`. -/
def cohomZero (X : CochainComplex.{u}) (q : Int) : Cohomology X q :=
  Quot.mk _ ⟨(X.obj q).zero, by
    let H := X.obj (q + 1)
    have h := (X.d q).map_add (X.obj q).zero (X.obj q).zero
    rw [(X.obj q).zero_add] at h
    have h' := congrArg (fun t => H.add (H.neg ((X.d q).toFun (X.obj q).zero)) t) h
    rw [H.neg_add_cancel, ← H.add_assoc, H.neg_add_cancel, H.zero_add] at h'
    exact h'.symm⟩

/-- Standard additive group `ℤ`. -/
def intAbGroup : AbGroup.{0} where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

/-- Trivial (zero) abelian group `0`. -/
def zeroAbGroup : AbGroup.{0} where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl

/-- Degreewise group for `ℤ` concentrated in degree `0`. -/
def intDegZeroObj : Int → AbGroup.{0}
  | 0 => intAbGroup
  | _ => zeroAbGroup

/-- Cochain complex concentrated in degree `0` with value `ℤ`. -/
def intDegZero : CochainComplex.{0} where
  obj := intDegZeroObj
  d := fun q =>
    ⟨fun _ => (intDegZeroObj (q + 1)).zero,
     fun _ _ => ((intDegZeroObj (q + 1)).zero_add _).symm⟩
  d_sq := fun _ _ => rfl

/-- Multiplication by `3` on `intDegZero`. -/
def mulThreeMap : CochainMap intDegZero intDegZero where
  hom := fun q =>
    match q with
    | 0 => ⟨fun x => Int.mul 3 x, fun x y => Int.mul_add 3 x y⟩
    | Int.ofNat (_ + 1) => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
    | Int.negSucc _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  comm := fun q _ => by
    cases q with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k => rfl
    | negSucc n =>
      cases n with
      | zero => rfl
      | succ k => rfl

/-- Concrete inverse tower `⋯ --×3--> ℤ --×3--> ℤ` concentrated in degree `0`. -/
def tripleTower : InvTower.{0} where
  level := fun _ => intDegZero
  step := fun _ => mulThreeMap

/-- Embedding an inverse tower `T` as a diagram over `natCat = (ℕ, ≤)`. -/
def towerDiagram (T : InvTower.{0}) : Diagram natCat where
  obj := T.level
  map := fun h => towerTransition T h.down
  map_id := fun x n v => by
    cases x with
    | zero => rfl
    | succ k =>
      have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
      simp only [towerTransition, dif_neg hnot, cochainMapId]
  map_comp := fun {x y z : Nat} g f n v => by
    induction z generalizing x y with
    | zero =>
      have hy : y = 0 := Nat.eq_zero_of_le_zero g.down
      subst hy
      have hx : x = 0 := Nat.eq_zero_of_le_zero f.down
      subst hx; rfl
    | succ k ih =>
      match Nat.decLe y k with
      | isTrue hyk =>
        have hxk : x ≤ k := Nat.le_trans f.down hyk
        simp only [towerTransition, dif_pos hyk, dif_pos hxk, cochainMapComp]
        exact ih ⟨hyk⟩ f (((T.step k).hom n).toFun v)
      | isFalse hyk =>
        have hy : y = k + 1 := Nat.le_antisymm g.down (Nat.succ_le_of_lt (Nat.lt_of_not_ge hyk))
        subst hy
        have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        simp only [towerTransition, dif_neg hnot, cochainMapId]

/-- Main theorem for MO-263064 (`Why holim and not Rlim?`):
    1. For every small index category `I`, the Bousfield-Kan homotopy limit
       `holim_I` exists as a cochain complex with natural comparison map
       `ι : lim_I → holim_I`, is invariant under diagram-level cochain homotopy
       equivalences, and `ι` is a cochain homotopy equivalence whenever `I` has
       a terminal object.
    2. For every inverse tower `T`, the Bousfield-Kan homotopy limit maps
       compatibly to the mapping telescope `Tel(T) = Cone(shift - id)[-1]`, and
       `Tel(T)` fits into the exact Milnor `lim^1` sequence in every degree `q`.
    3. Whenever `shift - id` is degreewise surjective on `∏_n T_n` (the
       fibrant / Mittag-Leffler acyclicity regime underlying `Rlim ~ holim`),
       `ι_Tel : lim_n T_n → Tel(T)` is a quasi-isomorphism in every degree.
    4. For `tripleTower` (`⋯ --×3--> ℤ --×3--> ℤ`), `H^1(lim_n T_n)` is trivial
       while `H^1(Tel(T))` is nontrivial, so `ι_Tel` is not a quasi-isomorphism. -/
theorem main :
    -- Part 1: Existence, naturality, homotopy invariance, and contractible-index comparison of holim_I
    (∀ (I : SmallCat.{u}) (X : Diagram I), Nonempty (BKHolimData X)) ∧
    (∀ (I : SmallCat.{u}) (X Y : Diagram I) (HX : BKHolimData X) (HY : BKHolimData Y)
        (φ : DiagramMap X Y),
      ∃ F : BKHolimMap HX HY φ,
        ∀ (m : Int) (a : LimElem X m),
          ((cochainMapComp F.map HX.comparison).hom m).toFun a =
            ((cochainMapComp HY.comparison (strictLimMap φ)).hom m).toFun a) ∧
    (∀ (I : SmallCat.{u}) (X Y : Diagram I) (HX : BKHolimData X) (HY : BKHolimData Y)
        (e : DiagramHomotopyEquiv X Y) (F : BKHolimMap HX HY e.toMap),
      ∃ E : CochainHomotopyEquiv HX.complex HY.complex, E.toMap = F.map) ∧
    (∀ (I : SmallCat.{u}) (_ : TerminalObj I) (X : Diagram I) (HX : BKHolimData X),
      ∃ E : CochainHomotopyEquiv (strictLim X) HX.complex, E.toMap = HX.comparison) ∧
    -- Part 2: Mapping telescope compatibility with holim_Nat and exact Milnor lim^1 sequence
    (∀ (T : InvTower.{0}) (H : BKHolimData (towerDiagram T)),
      ∃ Φ : CochainMap H.complex (mappingTelescope T),
        ∀ (m : Int) (a : TowerLimElem T m) (aLim : LimElem (towerDiagram T) m),
          (∀ n : Nat, aLim.val n = a.val n) →
            ((cochainMapComp Φ H.comparison).hom m).toFun aLim =
              ((telComparison T).hom m).toFun a) ∧
    (∀ (T : InvTower.{u}) (q : Int),
      (∀ y : Cohomology (towerProd T) (q - 1),
        telConnect T q y = cohomZero (mappingTelescope T) q ↔
          ∃ x : Cohomology (towerProd T) (q - 1), cohomMap (towerShiftDiff T) (q - 1) x = y) ∧
      (∀ z : Cohomology (mappingTelescope T) q,
        cohomMap (telProj T) q z = cohomZero (towerProd T) q ↔
          ∃ y : Cohomology (towerProd T) (q - 1), telConnect T q y = z) ∧
      (∀ w : Cohomology (towerProd T) q,
        cohomMap (towerShiftDiff T) q w = cohomZero (towerProd T) q ↔
          ∃ z : Cohomology (mappingTelescope T) q, cohomMap (telProj T) q z = w)) ∧
    -- Part 3: Fibrant / surjective shift-diff comparison (Rlim ~ holim)
    (∀ (T : InvTower.{u}),
      (∀ (q : Int) (y : ((towerProd T).obj q).Carrier), ∃ x : ((towerProd T).obj q).Carrier, ((towerShiftDiff T).hom q).toFun x = y) →
        IsQuasiIso (telComparison T)) ∧
    -- Part 4: Concrete counterexample (tripleTower) showing lim != holim
    ((∀ x y : Cohomology (towerLim tripleTower) 1, x = y) ∧
     (∃ x : Cohomology (mappingTelescope tripleTower) 1,
        x ≠ cohomZero (mappingTelescope tripleTower) 1) ∧
     ¬ IsQuasiIso (telComparison tripleTower)) := by
  sorry

end OMA.S_mo_263064
