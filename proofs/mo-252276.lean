import OMAStatements.S_mo_252276

/-!
# Proof of MathOverflow 252276: Davis-Lück Spectrum Approach vs. Equivariant KK-Theory

Complete, purely constructive (zero `Classical.choice`) proof of `OMA.S_mo_252276.main`:
1. Constructive Five Lemma via direct abelian-group diagram chase.
2. Davis-Lück comparison theorem on proper finite `G`-CW-complexes by cellular induction
   on `ProperFinGCW G` using the Five Lemma on each equivariant cell attachment.
3. Directed colimit extension to arbitrary proper `G`-CW-complexes via equivalence-relation
   characterization of `Quot (ColimRel _)`.
4. Concrete `2`-periodic Bott-periodic `Z/2` realization of `K_*(C_r^*(H)) ≅ R(H)` (with
   Fourier-dual character isomorphism and doubling non-isomorphism) plus converse orbit
   necessity via the `0`-cell `G/H = attachCell empty 0 H`.
-/

namespace OMA.P_mo_252276

open OMA.S_mo_252276

/-! ## Section 1: Abelian Group Helpers and Constructive Five Lemma -/

private theorem ab_add_right_neg (A : AbGroup) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_sub_eq_zero_iff (A : AbGroup) (x y : A.Carrier) :
    A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = A.add x A.zero := (A.add_zero x).symm
      _ = A.add x (A.add (A.neg y) y) := by rw [A.add_left_neg]
      _ = A.add (A.add x (A.neg y)) y := (A.add_assoc _ _ _).symm
      _ = A.add A.zero y := by rw [h]
      _ = y := A.zero_add y
  · intro h
    rw [h]
    exact ab_add_right_neg A y

private theorem ab_hom_injective_of_ker_zero {A B : AbGroup} (f : AbHom A B)
    (hker : ∀ x, f.fn x = B.zero → x = A.zero) : IsInjective f := by
  intro x y hxy
  have hdiff : f.fn (A.add x (A.neg y)) = B.zero := by
    rw [f.map_add, f.map_neg, hxy, ab_add_right_neg]
  exact (ab_sub_eq_zero_iff A x y).mp (hker _ hdiff)

private theorem part1_five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (φ1 : AbHom A1 B1) (φ2 : AbHom A2 B2) (φ3 : AbHom A3 B3)
    (φ4 : AbHom A4 B4) (φ5 : AbHom A5 B5)
    (hf12 : ExactAt f1 f2) (hf23 : ExactAt f2 f3) (hf34 : ExactAt f3 f4)
    (hg12 : ExactAt g1 g2) (hg23 : ExactAt g2 g3) (hg34 : ExactAt g3 g4)
    (hc1 : ∀ x, φ2.fn (f1.fn x) = g1.fn (φ1.fn x))
    (hc2 : ∀ x, φ3.fn (f2.fn x) = g2.fn (φ2.fn x))
    (hc3 : ∀ x, φ4.fn (f3.fn x) = g3.fn (φ3.fn x))
    (hc4 : ∀ x, φ5.fn (f4.fn x) = g4.fn (φ4.fn x))
    (h1surj : IsSurjective φ1) (h2iso : IsIso φ2) (h4iso : IsIso φ4) (h5inj : IsInjective φ5) :
    IsIso φ3 := by
  constructor
  · apply ab_hom_injective_of_ker_zero φ3
    intro a3 ha3
    have h4zero : φ4.fn (f3.fn a3) = B4.zero := by
      rw [hc3 a3, ha3, g3.map_zero]
    have hf3zero : f3.fn a3 = A4.zero := by
      apply h4iso.1
      rw [h4zero, φ4.map_zero]
    rcases (hf23 a3).mp hf3zero with ⟨a2, ha2⟩
    have hg2zero : g2.fn (φ2.fn a2) = B3.zero := by
      rw [← hc2 a2, ha2, ha3]
    rcases (hg12 (φ2.fn a2)).mp hg2zero with ⟨b1, hb1⟩
    rcases h1surj b1 with ⟨a1, ha1⟩
    have ha2eq : a2 = f1.fn a1 := by
      apply h2iso.1
      rw [hc1 a1, ha1, hb1]
    rw [← ha2, ha2eq]
    exact (hf12 (f1.fn a1)).mpr ⟨a1, rfl⟩
  · intro b3
    rcases h4iso.2 (g3.fn b3) with ⟨a4, ha4⟩
    have h5zero : φ5.fn (f4.fn a4) = B5.zero := by
      rw [hc4 a4, ha4]
      exact (hg34 (g3.fn b3)).mpr ⟨b3, rfl⟩
    have hf4zero : f4.fn a4 = A5.zero := by
      apply h5inj
      rw [h5zero, φ5.map_zero]
    rcases (hf34 a4).mp hf4zero with ⟨a3, ha3⟩
    have hg3diff : g3.fn (B3.add b3 (B3.neg (φ3.fn a3))) = B4.zero := by
      rw [g3.map_add, g3.map_neg, ← hc3 a3, ha3, ha4, ab_add_right_neg]
    rcases (hg23 _).mp hg3diff with ⟨b2, hb2⟩
    rcases h2iso.2 b2 with ⟨a2, ha2⟩
    refine ⟨A3.add (f2.fn a2) a3, ?_⟩
    rw [φ3.map_add, hc2 a2, ha2, hb2]
    calc
      B3.add (B3.add b3 (B3.neg (φ3.fn a3))) (φ3.fn a3)
          = B3.add b3 (B3.add (B3.neg (φ3.fn a3)) (φ3.fn a3)) := B3.add_assoc _ _ _
      _ = B3.add b3 B3.zero := by rw [B3.add_left_neg]
      _ = b3 := B3.add_zero b3

/-! ## Section 2: Part 2 — Davis-Lück Comparison on Proper Finite `G`-CW-Complexes -/

private theorem attach_step_helper (G : DiscGroup) (E F : EquivHomologyTheory G)
    (τ : HomologyNatTrans E F)
    (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G)
    (m n : Int) (hm : m - 1 = n)
    (horbit_m : IsSurjective (τ.atOrbit H_sub (m - (d : Int))))
    (horbit_n : IsIso (τ.atOrbit H_sub (n - (d : Int))))
    (ih_n : IsIso (τ.atObj X n))
    (ih_n1 : IsInjective (τ.atObj X (n - 1))) :
    IsIso (τ.atObj (ProperFinGCW.attachCell X d H_sub) n) := by
  subst hm
  exact part1_five_lemma
    (E.bdry X d H_sub m) (E.incl X d H_sub (m - 1)) (E.quot X d H_sub (m - 1)) (E.bdry X d H_sub (m - 1))
    (F.bdry X d H_sub m) (F.incl X d H_sub (m - 1)) (F.quot X d H_sub (m - 1)) (F.bdry X d H_sub (m - 1))
    (τ.atOrbit H_sub (m - (d : Int))) (τ.atObj X (m - 1))
    (τ.atObj (ProperFinGCW.attachCell X d H_sub) (m - 1))
    (τ.atOrbit H_sub ((m - 1) - (d : Int))) (τ.atObj X ((m - 1) - 1))
    (E.exact_at_base X d H_sub m) (E.exact_at_attach X d H_sub (m - 1)) (E.exact_at_orbit X d H_sub (m - 1))
    (F.exact_at_base X d H_sub m) (F.exact_at_attach X d H_sub (m - 1)) (F.exact_at_orbit X d H_sub (m - 1))
    (τ.comm_bdry X d H_sub m) (τ.comm_incl X d H_sub (m - 1))
    (τ.comm_quot X d H_sub (m - 1)) (τ.comm_bdry X d H_sub (m - 1))
    horbit_m ih_n horbit_n ih_n1

private theorem part2_finite_cw (G : DiscGroup) (E F : EquivHomologyTheory G)
    (τ : HomologyNatTrans E F)
    (horbit : ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) :
    ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n) := by
  intro X
  induction X with
  | empty =>
    intro n
    constructor
    · intro x y _
      rw [E.empty_zero n x, E.empty_zero n y]
    · intro y
      refine ⟨(E.H ProperFinGCW.empty n).zero, ?_⟩
      rw [(τ.atObj ProperFinGCW.empty n).map_zero, F.empty_zero n y]
  | attachCell X d H_sub ih =>
    intro n
    exact attach_step_helper G E F τ X d H_sub (n + 1) n (by omega)
      (horbit H_sub ((n + 1) - (d : Int))).2
      (horbit H_sub (n - (d : Int)))
      (ih n)
      (ih (n - 1)).1

/-! ## Section 3: Part 3 — Directed Colimit Extension to Arbitrary Proper `G`-CW-Complexes -/

private theorem colimRel_refl {D : DirectedIndex} (S : DirectSystem D)
    (p : Sigma (fun i => (S.A i).Carrier)) : ColimRel S p p :=
  ⟨p.1, D.le_refl p.1, D.le_refl p.1, rfl⟩

private theorem colimRel_symm {D : DirectedIndex} (S : DirectSystem D)
    {p q : Sigma (fun i => (S.A i).Carrier)} (h : ColimRel S p q) : ColimRel S q p := by
  rcases h with ⟨k, hik, hjk, heq⟩
  exact ⟨k, hjk, hik, heq.symm⟩

private theorem colimRel_trans {D : DirectedIndex} (S : DirectSystem D)
    {p q r : Sigma (fun i => (S.A i).Carrier)}
    (hpq : ColimRel S p q) (hqr : ColimRel S q r) : ColimRel S p r := by
  rcases hpq with ⟨k1, hik1, hjk1, heq1⟩
  rcases hqr with ⟨k2, hjk2, hlk2, heq2⟩
  let k := D.join k1 k2
  have hk1 : D.le k1 k := D.le_join_left k1 k2
  have hk2 : D.le k2 k := D.le_join_right k1 k2
  refine ⟨k, D.le_trans hik1 hk1, D.le_trans hlk2 hk2, ?_⟩
  calc
    (S.map (D.le_trans hik1 hk1)).fn p.2
        = (S.map hk1).fn ((S.map hik1).fn p.2) := (S.map_comp hik1 hk1 p.2).symm
    _ = (S.map hk1).fn ((S.map hjk1).fn q.2) := by rw [heq1]
    _ = (S.map (D.le_trans hjk1 hk1)).fn q.2 := S.map_comp hjk1 hk1 q.2
    _ = (S.map (D.le_trans hjk2 hk2)).fn q.2 := rfl
    _ = (S.map hk2).fn ((S.map hjk2).fn q.2) := (S.map_comp hjk2 hk2 q.2).symm
    _ = (S.map hk2).fn ((S.map hlk2).fn r.2) := by rw [heq2]
    _ = (S.map (D.le_trans hlk2 hk2)).fn r.2 := S.map_comp hlk2 hk2 r.2

private theorem colimRel_of_quot_eq {D : DirectedIndex} (S : DirectSystem D)
    {p q : Sigma (fun i => (S.A i).Carrier)}
    (h : Quot.mk (ColimRel S) p = Quot.mk (ColimRel S) q) : ColimRel S p q := by
  let P : ColimCarrier S → Prop :=
    Quot.lift (fun r => ColimRel S p r) (fun r1 r2 h12 =>
      propext ⟨fun hpr1 => colimRel_trans S hpr1 h12,
               fun hpr2 => colimRel_trans S hpr2 (colimRel_symm S h12)⟩)
  have hp : P (Quot.mk (ColimRel S) p) := colimRel_refl S p
  rw [h] at hp
  exact hp

private theorem colimMapFn_bijective {D : DirectedIndex} {S T : DirectSystem D}
    (Φ : DirectSystemMor S T) (hiso : ∀ i, IsIso (Φ.atIdx i)) :
    (∀ x y, colimMapFn Φ x = colimMapFn Φ y → x = y) ∧
    (∀ y, ∃ x, colimMapFn Φ x = y) := by
  constructor
  · intro x y
    induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q =>
        intro h
        rcases colimRel_of_quot_eq T h with ⟨k, hik, hjk, heq⟩
        apply Quot.sound
        refine ⟨k, hik, hjk, ?_⟩
        apply (hiso k).1
        rw [Φ.comm hik p.2, Φ.comm hjk q.2, heq]
  · intro y
    induction y using Quot.ind with
    | _ q =>
      rcases (hiso q.1).2 q.2 with ⟨a, ha⟩
      refine ⟨Quot.mk (ColimRel S) ⟨q.1, a⟩, ?_⟩
      change Quot.mk (ColimRel T) ⟨q.1, (Φ.atIdx q.1).fn a⟩ = Quot.mk (ColimRel T) q
      rw [ha]

private theorem isIso_transport {A A' B B' : AbGroup} (hA : A = A') (hB : B = B')
    (f : AbHom A B) (g : AbHom A' B')
    (heq : ∀ x, (hB ▸ f.fn x : B'.Carrier) = g.fn (hA ▸ x))
    (hg : IsIso g) : IsIso f := by
  subst hA; subst hB
  constructor
  · intro x y hxy
    apply hg.1
    rw [← heq x, ← heq y, hxy]
  · intro y
    rcases hg.2 y with ⟨x, hx⟩
    exact ⟨x, (heq x).trans hx⟩

private theorem part3_colimit_extension (G : DiscGroup) (E F : EquivHomologyTheory G)
    (τ : HomologyNatTrans E F) (D : DirectedIndex) (n : Int)
    (sys : ProperGCWColimData τ D n)
    (horbit : ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) :
    (∀ x y, colimMapFn sys.mor x = colimMapFn sys.mor y → x = y) ∧
    (∀ y, ∃ x, colimMapFn sys.mor x = y) := by
  apply colimMapFn_bijective sys.mor
  intro i
  exact isIso_transport (sys.objE i) (sys.objF i) (sys.mor.atIdx i) (τ.atObj (sys.sub i) n)
    (sys.mor_eq i) (part2_finite_cw G E F τ horbit (sys.sub i) n)

/-! ## Section 4: Part 4a — Concrete Bott-Periodic `Z/2` Realization -/

private abbrev zeroAbGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

private abbrev directSumAbGroup (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_zero x := Prod.ext (A.add_zero x.1) (B.add_zero x.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)

private abbrev charAbGroup : AbGroup where
  Carrier := Bool → Int
  zero := fun _ => 0
  add f g := fun b => f b + g b
  neg f := fun b => -f b
  add_assoc f g h := funext (fun b => Int.add_assoc (f b) (g b) (h b))
  zero_add f := funext (fun b => Int.zero_add (f b))
  add_zero f := funext (fun b => Int.add_zero (f b))
  add_left_neg f := funext (fun b => Int.add_left_neg (f b))
  add_comm f g := funext (fun b => Int.add_comm (f b) (g b))

private abbrev abHomId (A : AbGroup) : AbHom A A where
  fn x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private abbrev abHomZero (A B : AbGroup) : AbHom A B where
  fn _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero B.zero).symm
  map_neg _ := by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

private abbrev directSumInl (A B : AbGroup) : AbHom A (directSumAbGroup A B) where
  fn x := (x, B.zero)
  map_zero := rfl
  map_add _ _ := Prod.ext rfl (B.add_zero B.zero).symm
  map_neg _ := Prod.ext rfl (by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm)

private abbrev directSumSnd (A B : AbGroup) : AbHom (directSumAbGroup A B) B where
  fn x := x.2
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private abbrev directSumMap {A1 A2 B1 B2 : AbGroup} (f : AbHom A1 A2) (g : AbHom B1 B2) :
    AbHom (directSumAbGroup A1 B1) (directSumAbGroup A2 B2) where
  fn x := (f.fn x.1, g.fn x.2)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add x y := Prod.ext (f.map_add x.1 y.1) (g.map_add x.2 y.2)
  map_neg x := Prod.ext (f.map_neg x.1) (g.map_neg x.2)

/-- Construct a split equivariant homology theory on `G` from any assignment of orbit groups. -/
private def splitTheoryH (G : DiscGroup) (orb : FinSubgroup G → Int → AbGroup) :
    ProperFinGCW G → Int → AbGroup
  | ProperFinGCW.empty, _ => zeroAbGroup
  | ProperFinGCW.attachCell X d H_sub, n =>
      directSumAbGroup (splitTheoryH G orb X n) (orb H_sub (n - (d : Int)))

private def splitTheory (G : DiscGroup) (orb : FinSubgroup G → Int → AbGroup) :
    EquivHomologyTheory G where
  H := splitTheoryH G orb
  orbitH := orb
  empty_zero _ _ := rfl
  incl X d H_sub n := directSumInl (splitTheoryH G orb X n) (orb H_sub (n - (d : Int)))
  quot X d H_sub n := directSumSnd (splitTheoryH G orb X n) (orb H_sub (n - (d : Int)))
  bdry X d H_sub n := abHomZero (orb H_sub (n - (d : Int))) (splitTheoryH G orb X (n - 1))
  exact_at_attach X d H_sub n := by
    intro b
    constructor
    · intro hb
      exact ⟨b.1, Prod.ext rfl hb.symm⟩
    · rintro ⟨a, ha⟩
      have h2 := congrArg Prod.snd ha
      exact h2.symm
  exact_at_orbit X d H_sub n := by
    intro b
    constructor
    · intro _
      exact ⟨((splitTheoryH G orb X n).zero, b), rfl⟩
    · intro _
      rfl
  exact_at_base X d H_sub n := by
    intro b
    constructor
    · intro hb
      refine ⟨(orb H_sub (n - (d : Int))).zero, ?_⟩
      exact (congrArg Prod.fst hb).symm
    · rintro ⟨_, ha⟩
      exact Prod.ext ha.symm rfl

private def splitNatTransAtObj {G : DiscGroup} {orbE orbF : FinSubgroup G → Int → AbGroup}
    (η : ∀ H_sub k, AbHom (orbE H_sub k) (orbF H_sub k)) :
    ∀ (X : ProperFinGCW G) (n : Int),
      AbHom (splitTheoryH G orbE X n) (splitTheoryH G orbF X n)
  | ProperFinGCW.empty, _ => abHomId zeroAbGroup
  | ProperFinGCW.attachCell X d H_sub, n =>
      directSumMap (splitNatTransAtObj η X n) (η H_sub (n - (d : Int)))

private def splitNatTrans {G : DiscGroup} {orbE orbF : FinSubgroup G → Int → AbGroup}
    (η : ∀ H_sub k, AbHom (orbE H_sub k) (orbF H_sub k)) :
    HomologyNatTrans (splitTheory G orbE) (splitTheory G orbF) where
  atObj := splitNatTransAtObj η
  atOrbit := η
  comm_incl _ d H_sub n _ := Prod.ext rfl (η H_sub (n - (d : Int))).map_zero
  comm_quot _ _ _ _ _ := rfl
  comm_bdry X _ _ n _ := (splitNatTransAtObj η X (n - 1)).map_zero

/-- Davis-Lück orbit values for `Z/2`: `2`-periodic `K_*(C_r^*(H))`. -/
private def dlOrbit (H_sub : FinSubgroup z2Group) (k : Int) : AbGroup :=
  match decide (k % 2 = 0), H_sub.elems.contains true with
  | true, true => intProdAbGroup
  | true, false => intAbGroup
  | false, _ => zeroAbGroup

/-- Kasparov Fourier-dual orbit values for `Z/2`: `2`-periodic `R(H)` on `Z/2`-characters. -/
private def kkOrbit (H_sub : FinSubgroup z2Group) (k : Int) : AbGroup :=
  match decide (k % 2 = 0), H_sub.elems.contains true with
  | true, true => charAbGroup
  | true, false => intAbGroup
  | false, _ => zeroAbGroup

/-- Explicit Fourier/character isomorphism `Z ⊕ Z ≃ (Bool → Int)`. -/
private abbrev pairToCharHom : AbHom intProdAbGroup charAbGroup where
  fn p b := if b then p.2 else p.1
  map_zero := funext (fun b => by cases b <;> rfl)
  map_add x y := funext (fun b => by cases b <;> rfl)
  map_neg x := funext (fun b => by cases b <;> rfl)

private theorem pairToCharHom_isIso : IsIso pairToCharHom := by
  constructor
  · intro x y hxy
    have h0 := congrFun hxy false
    have h1 := congrFun hxy true
    exact Prod.ext h0 h1
  · intro f
    refine ⟨(f false, f true), funext (fun b => by cases b <;> rfl)⟩

private def dlToKKOrbitAux :
    (even : Bool) → (full : Bool) →
    AbHom
      (match even, full with | true, true => intProdAbGroup | true, false => intAbGroup | false, _ => zeroAbGroup)
      (match even, full with | true, true => charAbGroup | true, false => intAbGroup | false, _ => zeroAbGroup)
  | true, true => pairToCharHom
  | true, false => abHomId intAbGroup
  | false, _ => abHomId zeroAbGroup

private theorem dlToKKOrbitAux_isIso (even full : Bool) : IsIso (dlToKKOrbitAux even full) := by
  cases even <;> cases full
  · exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · exact pairToCharHom_isIso

private def dlToKKOrbit (H_sub : FinSubgroup z2Group) (k : Int) :
    AbHom (dlOrbit H_sub k) (kkOrbit H_sub k) :=
  dlToKKOrbitAux (decide (k % 2 = 0)) (H_sub.elems.contains true)

private theorem dlToKKOrbit_isIso (H_sub : FinSubgroup z2Group) (k : Int) :
    IsIso (dlToKKOrbit H_sub k) :=
  dlToKKOrbitAux_isIso (decide (k % 2 = 0)) (H_sub.elems.contains true)

private abbrev doubleHom (A : AbGroup) : AbHom A A where
  fn x := A.add x x
  map_zero := A.add_zero A.zero
  map_add x y := by
    rw [A.add_assoc, ← A.add_assoc y, A.add_comm y x, A.add_assoc x, ← A.add_assoc x]
  map_neg x := by
    have h : A.add (A.add x x) (A.add (A.neg x) (A.neg x)) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc x (A.neg x), ab_add_right_neg, A.zero_add, ab_add_right_neg]
    have hunique : ∀ u v : A.Carrier, A.add u v = A.zero → v = A.neg u := by
      intro u v huv
      calc
        v = A.add A.zero v := (A.zero_add v).symm
        _ = A.add (A.add (A.neg u) u) v := by rw [A.add_left_neg]
        _ = A.add (A.neg u) (A.add u v) := A.add_assoc _ _ _
        _ = A.add (A.neg u) A.zero := by rw [huv]
        _ = A.neg u := A.add_zero _
    exact hunique (A.add x x) (A.add (A.neg x) (A.neg x)) h

private theorem part4a_z2_witness :
    ∃ (E F : EquivHomologyTheory z2Group) (τ : HomologyNatTrans E F),
      (∃ i0 : AbHom (E.orbitH z2TrivialSubgroup 0) intAbGroup, IsIso i0) ∧
      (∃ i2 : AbHom (E.orbitH z2FullSubgroup 0) intProdAbGroup, IsIso i2) ∧
      (∀ x : (E.orbitH z2FullSubgroup 1).Carrier, x = (E.orbitH z2FullSubgroup 1).zero) ∧
      (∀ (H_sub : FinSubgroup z2Group) (k : Int), IsIso (τ.atOrbit H_sub k)) ∧
      (∃ σ : HomologyNatTrans E E,
        ¬ IsIso (σ.atObj (ProperFinGCW.attachCell ProperFinGCW.empty 0 z2FullSubgroup) 0)) := by
  let E := splitTheory z2Group dlOrbit
  let F := splitTheory z2Group kkOrbit
  let τ := splitNatTrans dlToKKOrbit
  refine ⟨E, F, τ, ?_, ?_, ?_, dlToKKOrbit_isIso, ?_⟩
  · refine ⟨abHomId intAbGroup, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩⟩
  · refine ⟨abHomId intProdAbGroup, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩⟩
  · intro x; rfl
  · refine ⟨splitNatTrans (fun H_sub k => doubleHom (dlOrbit H_sub k)), ?_⟩
    intro hiso
    rcases hiso.2 ((), ((1 : Int), (0 : Int))) with ⟨x, hx⟩
    have h1 : x.2.1 + x.2.1 = (1 : Int) := congrArg (fun p => p.2.1) hx
    omega

/-! ## Section 5: Part 4b — Converse Orbit Necessity -/

private theorem part4b_orbit_necessity (G : DiscGroup) (E F : EquivHomologyTheory G)
    (τ : HomologyNatTrans E F)
    (hObj : ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n)) :
    ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k) := by
  intro H_sub k
  let X0 := ProperFinGCW.attachCell ProperFinGCW.empty 0 H_sub
  have hsub : k - ((0 : Nat) : Int) = k := Int.sub_zero k
  have hqE_inj : IsInjective (E.quot ProperFinGCW.empty 0 H_sub k) := by
    apply ab_hom_injective_of_ker_zero
    intro x hx
    rcases (E.exact_at_attach ProperFinGCW.empty 0 H_sub k x).mp hx with ⟨a, ha⟩
    rw [← ha, E.empty_zero k a, (E.incl ProperFinGCW.empty 0 H_sub k).map_zero]
  have hqE_surj : IsSurjective (E.quot ProperFinGCW.empty 0 H_sub k) := by
    intro y
    have hbdry : (E.bdry ProperFinGCW.empty 0 H_sub k).fn y =
        (E.H ProperFinGCW.empty (k - 1)).zero :=
      E.empty_zero (k - 1) _
    exact (E.exact_at_orbit ProperFinGCW.empty 0 H_sub k y).mp hbdry
  have hqF_inj : IsInjective (F.quot ProperFinGCW.empty 0 H_sub k) := by
    apply ab_hom_injective_of_ker_zero
    intro x hx
    rcases (F.exact_at_attach ProperFinGCW.empty 0 H_sub k x).mp hx with ⟨a, ha⟩
    rw [← ha, F.empty_zero k a, (F.incl ProperFinGCW.empty 0 H_sub k).map_zero]
  have hqF_surj : IsSurjective (F.quot ProperFinGCW.empty 0 H_sub k) := by
    intro y
    have hbdry : (F.bdry ProperFinGCW.empty 0 H_sub k).fn y =
        (F.H ProperFinGCW.empty (k - 1)).zero :=
      F.empty_zero (k - 1) _
    exact (F.exact_at_orbit ProperFinGCW.empty 0 H_sub k y).mp hbdry
  have hτ0 : IsIso (τ.atObj X0 k) := hObj X0 k
  have hcomm := τ.comm_quot ProperFinGCW.empty 0 H_sub k
  have hiso_sub : IsIso (τ.atOrbit H_sub (k - ((0 : Nat) : Int))) := by
    constructor
    · intro x y hxy
      rcases hqE_surj x with ⟨a, ha⟩
      rcases hqE_surj y with ⟨b, hb⟩
      have h1 : (F.quot ProperFinGCW.empty 0 H_sub k).fn ((τ.atObj X0 k).fn a) =
          (F.quot ProperFinGCW.empty 0 H_sub k).fn ((τ.atObj X0 k).fn b) := by
        rw [← hcomm a, ← hcomm b, ha, hb, hxy]
      have h2 : a = b := hτ0.1 a b (hqF_inj _ _ h1)
      rw [← ha, ← hb, h2]
    · intro y
      rcases hqF_surj y with ⟨b, hb⟩
      rcases hτ0.2 b with ⟨a, ha⟩
      refine ⟨(E.quot ProperFinGCW.empty 0 H_sub k).fn a, ?_⟩
      rw [hcomm a, ha, hb]
  rw [hsub] at hiso_sub
  exact hiso_sub

end OMA.P_mo_252276

theorem OMA.solution : type_of% @OMA.S_mo_252276.main :=
  ⟨OMA.P_mo_252276.part1_five_lemma,
   OMA.P_mo_252276.part2_finite_cw,
   OMA.P_mo_252276.part3_colimit_extension,
   ⟨OMA.P_mo_252276.part4a_z2_witness,
    OMA.P_mo_252276.part4b_orbit_necessity⟩⟩
