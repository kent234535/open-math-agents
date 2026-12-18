import OMAStatements.S_mo_506096

open OMA.S_mo_506096

/-!
# Proof of MathOverflow 506096: Incompatibility of `End(1)` with Non-Invertible Higher Morphisms

Complete first-principles proof of `OMA.S_mo_506096.main` (zero `Classical.choice`):
1. Pointed 1-categories (`Cat_*`): conjugation along invertible 2-morphisms vs. concrete
   counterexample on `B(Bool, ∧, true)` for non-invertible 2-morphisms.
2. Strict monoidal 1-categories: unit-coherence rigidity of `Ω` vs. concrete non-invertible
   monoidal natural transformation on `(Nat, +, 0, ≤)`.
3. Pointed strict 2-categories (`2Cat_*`): strict 2-natural transformations with `α₁ = id₁`
   induce natural transformations on `Ω`, whereas arbitrary non-invertible strict 2-natural
   transformations do not (concrete obstruction on `B(Bool, ∧, true, ≤)`).
4. Adjunctions and Beck-Chevalley mates: contravariant functoriality `id^R = id`,
   `(β ∘ α)^R = α^R ∘ β^R`, and concrete non-existence of a covariant mate `F^R ⇒ G^R` on
   `(Nat, ≤)` for `F(n) = n`, `G(n) = 2n`.
-/

namespace OMA.S_mo_506096.Proof

/-! ### Pillar 1: Pointed 1-Categories (`Cat_*`) -/

private theorem castHom_comp {C : SmallCat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    castHom hX hZ (C.comp g f) = C.comp (castHom hY hZ g) (castHom hX hY f) := by
  cases hX; cases hY; cases hZ; rfl

private theorem part1a_invertible_conj
    (C D : PointedCat) (F G : PointedFunctor C D) (α : NatTrans F.functor G.functor)
    (a aInv : D.cat.Hom D.pt D.pt)
    (ha : castHom F.map_pt G.map_pt (α.app C.pt) = a)
    (hinv1 : D.cat.comp a aInv = D.cat.id D.pt)
    (_ : D.cat.comp aInv a = D.cat.id D.pt) :
    (∀ f : C.cat.Hom C.pt C.pt,
      endMap G f = D.cat.comp (D.cat.comp a (endMap F f)) aInv) ∧
    ((∀ u v : D.cat.Hom D.pt D.pt, D.cat.comp u v = D.cat.comp v u) →
      ∀ f : C.cat.Hom C.pt C.pt, endMap F f = endMap G f) := by
  have hcomm : ∀ f : C.cat.Hom C.pt C.pt,
      D.cat.comp a (endMap F f) = D.cat.comp (endMap G f) a := by
    intro f
    have hnat := congrArg (castHom F.map_pt G.map_pt) (α.natural f)
    rw [castHom_comp F.map_pt F.map_pt G.map_pt (α.app C.pt) (F.functor.map f),
        castHom_comp F.map_pt G.map_pt G.map_pt (G.functor.map f) (α.app C.pt), ha] at hnat
    exact hnat
  have hconj : ∀ f : C.cat.Hom C.pt C.pt,
      endMap G f = D.cat.comp (D.cat.comp a (endMap F f)) aInv := by
    intro f
    calc endMap G f
        = D.cat.comp (endMap G f) (D.cat.id D.pt) := (D.cat.comp_id _).symm
      _ = D.cat.comp (endMap G f) (D.cat.comp a aInv) := by rw [hinv1]
      _ = D.cat.comp (D.cat.comp (endMap G f) a) aInv := (D.cat.comp_assoc _ _ _).symm
      _ = D.cat.comp (D.cat.comp a (endMap F f)) aInv := by rw [← hcomm f]
  refine ⟨hconj, ?_⟩
  intro hcommD f
  calc endMap F f
      = D.cat.comp (endMap F f) (D.cat.id D.pt) := (D.cat.comp_id _).symm
    _ = D.cat.comp (endMap F f) (D.cat.comp a aInv) := by rw [hinv1]
    _ = D.cat.comp (D.cat.comp (endMap F f) a) aInv := (D.cat.comp_assoc _ _ _).symm
    _ = D.cat.comp (D.cat.comp a (endMap F f)) aInv := by rw [hcommD (endMap F f) a]
    _ = endMap G f := (hconj f).symm

private def boolAndCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

private def boolAndPointedCat : PointedCat where
  cat := boolAndCat
  pt := ()

private def boolIdPointedFunctor : PointedFunctor boolAndPointedCat boolAndPointedCat where
  functor := {
    obj := fun _ => ()
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  map_pt := rfl

private def boolConstTruePointedFunctor : PointedFunctor boolAndPointedCat boolAndPointedCat where
  functor := {
    obj := fun _ => ()
    map := fun _ => true
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  map_pt := rfl

private def boolZeroNatTrans :
    NatTrans boolIdPointedFunctor.functor boolConstTruePointedFunctor.functor where
  app := fun _ => false
  natural := fun f => by cases f <;> rfl

private theorem part1b_noninvertible_breaks_end :
    ∃ (C D : PointedCat) (F G : PointedFunctor C D) (_ : NatTrans F.functor G.functor),
      (∀ u v : D.cat.Hom D.pt D.pt, D.cat.comp u v = D.cat.comp v u) ∧
      ∃ f : C.cat.Hom C.pt C.pt, endMap F f ≠ endMap G f := by
  refine ⟨boolAndPointedCat, boolAndPointedCat, boolIdPointedFunctor,
    boolConstTruePointedFunctor, boolZeroNatTrans, ?_, false, ?_⟩
  · intro u v; cases u <;> cases v <;> rfl
  · intro h; exact Bool.noConfusion h

/-! ### Pillar 2: Strict Monoidal 1-Categories -/

private abbrev natLeCat : SmallCat where
  Obj := Nat
  Hom := fun m n => PLift (m ≤ n)
  id := fun n => ⟨Nat.le_refl n⟩
  comp := fun h₂ h₁ => ⟨Nat.le_trans h₁.down h₂.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private abbrev natAddLeMonCat : StrictMonCat where
  cat := natLeCat
  unit := 0
  tensor := fun m n => m + n
  tensorHom := fun h₁ h₂ => ⟨Nat.add_le_add h₁.down h₂.down⟩
  tensorHom_id := fun _ _ => rfl
  tensorHom_comp := fun _ _ _ _ => rfl
  tensor_unit_left := Nat.zero_add
  tensor_unit_right := Nat.add_zero
  tensor_assoc := Nat.add_assoc

private def natIdMonFunctor : StrictMonFunctor natAddLeMonCat natAddLeMonCat where
  functor := {
    obj := fun n => n
    map := fun h => h
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  map_unit := rfl
  map_tensor := fun _ _ => rfl

private def natDoubleMonFunctor : StrictMonFunctor natAddLeMonCat natAddLeMonCat where
  functor := {
    obj := fun n => n + n
    map := fun h => ⟨Nat.add_le_add h.down h.down⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  map_unit := rfl
  map_tensor := fun (m n : Nat) => by show (m + n) + (m + n) = (m + m) + (n + n); omega

private def natDoubleMonNatTrans : MonNatTrans natIdMonFunctor natDoubleMonFunctor where
  trans := {
    app := fun n => ⟨Nat.le_add_right n n⟩
    natural := fun _ => rfl
  }
  unit_coh := rfl

private theorem part2_strict_monoidal :
    (∀ (C D : StrictMonCat) (F G : StrictMonFunctor C D) (_ : MonNatTrans F G)
      (f : C.cat.Hom C.unit C.unit),
      endMap F.toPointed f = endMap G.toPointed f) ∧
    (∃ (C D : StrictMonCat) (F G : StrictMonFunctor C D) (α : MonNatTrans F G) (X : C.cat.Obj),
      ¬ ∃ inv : D.cat.Hom (G.functor.obj X) (F.functor.obj X),
        D.cat.comp inv (α.trans.app X) = D.cat.id (F.functor.obj X)) := by
  refine ⟨?_, ?_⟩
  · intro C D F G α f
    have h := (part1a_invertible_conj C.toPointed D.toPointed F.toPointed G.toPointed α.trans
      (D.cat.id D.unit) (D.cat.id D.unit) α.unit_coh (D.cat.id_comp _) (D.cat.id_comp _)).1 f
    have h1 : D.cat.comp (D.cat.comp (D.cat.id D.unit) (endMap F.toPointed f)) (D.cat.id D.unit) =
        endMap F.toPointed f :=
      (D.cat.comp_id _).trans (D.cat.id_comp _)
    exact h1.symm.trans h.symm
  · refine ⟨natAddLeMonCat, natAddLeMonCat, natIdMonFunctor, natDoubleMonFunctor,
      natDoubleMonNatTrans, 1, ?_⟩
    rintro ⟨inv, _⟩
    have hle : 1 + 1 ≤ 1 := inv.down
    omega

/-! ### Pillar 3: Pointed Strict 2-Categories (`2Cat_*` → `Cat`) -/

private theorem part3a_aux {E : StrictTwoCat}
    {eF eG e : E.Obj} (hF : eF = e) (hG : eG = e)
    (c : E.Hom1 eF eG) (hc : castHom1 hF hG c = E.id1 e)
    {ObjB : Type} {HomB : ObjB → ObjB → Type}
    (f1 : ObjB → E.Hom1 eF eF) (g1 : ObjB → E.Hom1 eG eG)
    (f2 : ∀ {x y : ObjB}, HomB x y → E.Hom2 (f1 x) (f1 y))
    (g2 : ∀ {x y : ObjB}, HomB x y → E.Hom2 (g1 x) (g1 y))
    (hnat1 : ∀ x : ObjB, E.comp1 c (f1 x) = E.comp1 (g1 x) c)
    (hnat2 : ∀ {x y : ObjB} (θ : HomB x y),
      (hnat1 y) ▸ (hnat1 x ▸ E.hcomp2 (E.id2 c) (f2 θ)) =
        E.hcomp2 (g2 θ) (E.id2 c)) :
    ∀ x : ObjB, castHom1 hF hF (f1 x) = castHom1 hG hG (g1 x) := by
  cases hF; cases hG
  change c = E.id1 eF at hc
  subst hc
  intro x
  have h1 := hnat1 x
  rw [E.id1_comp1, E.comp1_id1] at h1
  exact h1

private theorem part3a_map2_aux {E : StrictTwoCat}
    {eF eG e : E.Obj} (hF : eF = e) (hG : eG = e)
    (c : E.Hom1 eF eG) (hc : castHom1 hF hG c = E.id1 e)
    {ObjB : Type} {HomB : ObjB → ObjB → Type}
    (f1 : ObjB → E.Hom1 eF eF) (g1 : ObjB → E.Hom1 eG eG)
    (f2 : ∀ {x y : ObjB}, HomB x y → E.Hom2 (f1 x) (f1 y))
    (g2 : ∀ {x y : ObjB}, HomB x y → E.Hom2 (g1 x) (g1 y))
    (hnat1 : ∀ x : ObjB, E.comp1 c (f1 x) = E.comp1 (g1 x) c)
    (hnat2 : ∀ {x y : ObjB} (θ : HomB x y),
      (hnat1 y) ▸ (hnat1 x ▸ E.hcomp2 (E.id2 c) (f2 θ)) =
        E.hcomp2 (g2 θ) (E.id2 c)) :
    ∀ {x y : ObjB} (θ : HomB x y)
      (hx : castHom1 hF hF (f1 x) = castHom1 hG hG (g1 x))
      (hy : castHom1 hF hF (f1 y) = castHom1 hG hG (g1 y)),
      E.vcomp2 (hy ▸ E.id2 (castHom1 hF hF (f1 y))) (castEndHom2 hF (f2 θ)) =
        E.vcomp2 (castEndHom2 hG (g2 θ)) (hx ▸ E.id2 (castHom1 hF hF (f1 x))) := by
  cases hF; cases hG
  change c = E.id1 eF at hc
  subst hc
  intro x y θ hx hy
  change f1 x = g1 x at hx
  change f1 y = g1 y at hy
  have h2 := hnat2 θ
  -- Eliminate equalities `hx : f1 x = g1 x` and `hy : f1 y = g1 y` via transport!
  have hcomp_eq : ∀ {u₁ u₂ v₁ v₂ : E.Hom1 eF eF}
      (hu : u₁ = u₂) (hv : v₁ = v₂)
      (p : E.Hom2 u₁ v₁) (q : E.Hom2 u₂ v₂),
      (hv ▸ (hu ▸ p)) = q →
      E.vcomp2 (hv ▸ E.id2 v₁) p = E.vcomp2 q (hu ▸ E.id2 u₁) := by
    intro u₁ u₂ v₁ v₂ hu hv p q hpq
    cases hu; cases hv
    change p = q at hpq
    subst hpq
    rw [E.id2_vcomp2, E.vcomp2_id2]
  apply hcomp_eq hx hy
  -- Need `(hy ▸ (hx ▸ f2 θ)) = g2 θ` from `h2` + `hcomp2_id1_left` + `hcomp2_id1_right`!
  have hL := E.hcomp2_id1_left (f2 θ)
  have hR := E.hcomp2_id1_right (g2 θ)
  -- Since `E.id1_comp1 (f1 x) : E.comp1 (E.id1 e) (f1 x) = f1 x`, etc., generalize all equalities:
  have htrans : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : E.Hom1 eF eF}
      (h1a : a₁ = b₁) (h1b : a₂ = b₂)
      (h2a : b₁ = c₁) (h2b : b₂ = c₂)
      (h3a : a₁ = c₁) (h3b : a₂ = c₂)
      (w : E.Hom2 a₁ a₂),
      (h2b ▸ (h2a ▸ (h1b ▸ (h1a ▸ w)))) = (h3b ▸ (h3a ▸ w)) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ h1a h1b h2a h2b h3a h3b w
    cases h1a; cases h1b; cases h2a; cases h2b; rfl
  have hEq1 : (hy ▸ (hx ▸ (E.id1_comp1 (f1 y) ▸ (E.id1_comp1 (f1 x) ▸ E.hcomp2 (E.id2 (E.id1 eF)) (f2 θ))))) =
      (E.comp1_id1 (g1 y) ▸ (E.comp1_id1 (g1 x) ▸ ((hnat1 y) ▸ ((hnat1 x) ▸ E.hcomp2 (E.id2 (E.id1 eF)) (f2 θ))))) := by
    rw [htrans (E.id1_comp1 (f1 x)) (E.id1_comp1 (f1 y)) hx hy
          ((E.id1_comp1 (f1 x)).trans hx) ((E.id1_comp1 (f1 y)).trans hy),
        htrans (hnat1 x) (hnat1 y) (E.comp1_id1 (g1 x)) (E.comp1_id1 (g1 y))
          ((E.id1_comp1 (f1 x)).trans hx) ((E.id1_comp1 (f1 y)).trans hy)]
  rw [hL, h2, hR] at hEq1
  exact hEq1

private theorem part3a_twoCat_id_unit
    (B E : PointedTwoCat) (F G : PointedTwoFunctor B E) (α : StrictTwoNatTrans F G)
    (hunit : castHom1 F.map_pt G.map_pt (α.comp1 B.pt) = E.twoCat.id1 E.pt) :
    Nonempty (NatTrans (endFunctor F) (endFunctor G)) := by
  have hobj : ∀ f : (endCat B).Obj, (endFunctor F).obj f = (endFunctor G).obj f :=
    part3a_aux F.map_pt G.map_pt (α.comp1 B.pt) hunit
      (fun f => F.map1 f) (fun f => G.map1 f)
      (fun θ => F.map2 θ) (fun θ => G.map2 θ)
      (fun f => α.nat1 f) (fun θ => α.nat2 θ)
  refine ⟨{
    app := fun f => hobj f ▸ E.twoCat.id2 ((endFunctor F).obj f)
    natural := fun {f g} θ =>
      part3a_map2_aux F.map_pt G.map_pt (α.comp1 B.pt) hunit
        (fun x => F.map1 x) (fun x => G.map1 x)
        (fun ω => F.map2 ω) (fun ω => G.map2 ω)
        (fun x => α.nat1 x) (fun ω => α.nat2 ω) θ (hobj f) (hobj g)
  }⟩

private def boolLe (a b : Bool) : Prop :=
  a = false ∨ b = true

private def boolPreorderTwoCat : StrictTwoCat where
  Obj := Unit
  Hom1 := fun _ _ => Bool
  Hom2 := fun a b => PLift (boolLe a b)
  id1 := fun _ => true
  comp1 := fun b a => b && a
  id1_comp1 := fun f => by cases f <;> rfl
  comp1_id1 := fun f => by cases f <;> rfl
  comp1_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  id2 := fun a => ⟨by cases a <;> simp [boolLe]⟩
  vcomp2 := fun { _ _ a b c } h₂ h₁ => ⟨by
    cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
    cases a <;> cases b <;> cases c <;> simp [boolLe] at h₁ h₂ ⊢⟩
  id2_vcomp2 := fun _ => rfl
  vcomp2_id2 := fun _ => rfl
  vcomp2_assoc := fun _ _ _ => rfl
  hcomp2 := fun { _ _ _ f₁ f₂ g₁ g₂ } hg hf => ⟨by
    cases hg with | up hg => cases hf with | up hf =>
    cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> simp [boolLe] at hg hf ⊢⟩
  hcomp2_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp2_id1_left := fun { _ _ _ _ } α => by
    have hsub : ∀ {P : Prop} (x y : PLift P), x = y := fun x y => by cases x; cases y; rfl
    exact hsub _ α
  hcomp2_id1_right := fun { _ _ _ _ } α => by
    have hsub : ∀ {P : Prop} (x y : PLift P), x = y := fun x y => by cases x; cases y; rfl
    exact hsub _ α

private def boolPreorderPointedTwoCat : PointedTwoCat where
  twoCat := boolPreorderTwoCat
  pt := ()

private def boolConstTrueTwoFunctor :
    PointedTwoFunctor boolPreorderPointedTwoCat boolPreorderPointedTwoCat where
  obj := fun _ => ()
  map1 := fun _ => true
  map2 := fun _ => ⟨Or.inr rfl⟩
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map_pt := rfl

private def boolIdTwoFunctor :
    PointedTwoFunctor boolPreorderPointedTwoCat boolPreorderPointedTwoCat where
  obj := fun _ => ()
  map1 := fun f => f
  map2 := fun θ => θ
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map_pt := rfl

private def boolFalseTwoNatTrans :
    StrictTwoNatTrans boolConstTrueTwoFunctor boolIdTwoFunctor where
  comp1 := fun _ => false
  nat1 := fun f => by cases f <;> rfl
  nat2 := fun _ => by
    have hsub : ∀ {P : Prop} (x y : PLift P), x = y := fun x y => by cases x; cases y; rfl
    exact hsub _ _

private theorem part3b_twoCat_noninvertible_obstruction :
    ∃ (B E : PointedTwoCat) (F G : PointedTwoFunctor B E) (_ : StrictTwoNatTrans F G),
      NatTrans (endFunctor F) (endFunctor G) → False := by
  refine ⟨boolPreorderPointedTwoCat, boolPreorderPointedTwoCat,
    boolConstTrueTwoFunctor, boolIdTwoFunctor, boolFalseTwoNatTrans, ?_⟩
  intro η
  have h : boolLe true false := (η.app false).down
  rcases h with h1 | h2
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h2

/-! ### Pillar 4: Adjunctions and Contravariant Mate Calculus (Beck-Chevalley) -/

private theorem natTrans_ext {C D : SmallCat} {F G : CatFunctor C D}
    {α β : NatTrans F G} (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α; cases β
  simp only [NatTrans.mk.injEq]
  funext X
  exact h X

private theorem part4a_mate_id
    (C D : SmallCat) (F : CatFunctor C D) (FR : CatFunctor D C) (adjF : Adjunction F FR) :
    mate adjF adjF (NatTrans.id F) = NatTrans.id FR := by
  apply natTrans_ext
  intro Y
  change C.comp (FR.map (D.comp (adjF.counit Y) (D.id (F.obj (FR.obj Y))))) (adjF.unit (FR.obj Y)) =
    C.id (FR.obj Y)
  rw [D.comp_id, adjF.triangle_right]

private theorem part4b_mate_vcomp
    (C D : SmallCat) (F G H : CatFunctor C D) (FR GR HR : CatFunctor D C)
    (adjF : Adjunction F FR) (adjG : Adjunction G GR) (adjH : Adjunction H HR)
    (β : NatTrans G H) (α : NatTrans F G) :
    mate adjF adjH (NatTrans.vcomp β α) =
      NatTrans.vcomp (mate adjF adjG α) (mate adjG adjH β) := by
  apply natTrans_ext
  intro Y
  change C.comp (FR.map (D.comp (adjH.counit Y) (D.comp (β.app (HR.obj Y)) (α.app (HR.obj Y)))))
      (adjF.unit (HR.obj Y)) =
    C.comp (C.comp (FR.map (D.comp (adjG.counit Y) (α.app (GR.obj Y)))) (adjF.unit (GR.obj Y)))
      (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y)))) (adjG.unit (HR.obj Y)))
  symm
  calc C.comp (C.comp (FR.map (D.comp (adjG.counit Y) (α.app (GR.obj Y)))) (adjF.unit (GR.obj Y)))
          (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y)))) (adjG.unit (HR.obj Y)))
      = C.comp (FR.map (D.comp (adjG.counit Y) (α.app (GR.obj Y))))
          (C.comp (adjF.unit (GR.obj Y))
            (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y)))) (adjG.unit (HR.obj Y)))) :=
        C.comp_assoc _ _ _
    _ = C.comp (FR.map (D.comp (adjG.counit Y) (α.app (GR.obj Y))))
          (C.comp (FR.map (F.map (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y))))
            (adjG.unit (HR.obj Y))))) (adjF.unit (HR.obj Y))) := by
        rw [adjF.unit_nat]
    _ = C.comp (C.comp (FR.map (D.comp (adjG.counit Y) (α.app (GR.obj Y))))
          (FR.map (F.map (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y))))
            (adjG.unit (HR.obj Y)))))) (adjF.unit (HR.obj Y)) := (C.comp_assoc _ _ _).symm
    _ = C.comp (FR.map (D.comp (D.comp (adjG.counit Y) (α.app (GR.obj Y)))
          (F.map (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y))))
            (adjG.unit (HR.obj Y)))))) (adjF.unit (HR.obj Y)) := by
        rw [← FR.map_comp]
    _ = C.comp (FR.map (D.comp (adjG.counit Y)
          (D.comp (α.app (GR.obj Y))
            (F.map (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y))))
              (adjG.unit (HR.obj Y))))))) (adjF.unit (HR.obj Y)) := by
        rw [D.comp_assoc]
    _ = C.comp (FR.map (D.comp (adjG.counit Y)
          (D.comp (G.map (C.comp (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y))))
            (adjG.unit (HR.obj Y)))) (α.app (HR.obj Y))))) (adjF.unit (HR.obj Y)) := by
        rw [α.natural]
    _ = C.comp (FR.map (D.comp (D.comp (adjG.counit Y)
          (D.comp (G.map (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y)))))
            (G.map (adjG.unit (HR.obj Y))))) (α.app (HR.obj Y)))) (adjF.unit (HR.obj Y)) := by
        rw [G.map_comp, ← D.comp_assoc]
    _ = C.comp (FR.map (D.comp (D.comp (D.comp (adjG.counit Y)
          (G.map (GR.map (D.comp (adjH.counit Y) (β.app (HR.obj Y))))))
            (G.map (adjG.unit (HR.obj Y)))) (α.app (HR.obj Y)))) (adjF.unit (HR.obj Y)) := by
        rw [← D.comp_assoc (adjG.counit Y)]
    _ = C.comp (FR.map (D.comp (D.comp (D.comp (D.comp (adjH.counit Y) (β.app (HR.obj Y)))
          (adjG.counit (G.obj (HR.obj Y)))) (G.map (adjG.unit (HR.obj Y))))
            (α.app (HR.obj Y)))) (adjF.unit (HR.obj Y)) := by
        rw [← adjG.counit_nat]
    _ = C.comp (FR.map (D.comp (D.comp (D.comp (adjH.counit Y) (β.app (HR.obj Y)))
          (D.comp (adjG.counit (G.obj (HR.obj Y))) (G.map (adjG.unit (HR.obj Y)))))
            (α.app (HR.obj Y)))) (adjF.unit (HR.obj Y)) := by
        rw [D.comp_assoc (D.comp (adjH.counit Y) (β.app (HR.obj Y)))]
    _ = C.comp (FR.map (D.comp (D.comp (adjH.counit Y) (β.app (HR.obj Y)))
          (α.app (HR.obj Y)))) (adjF.unit (HR.obj Y)) := by
        rw [adjG.triangle_left, D.comp_id]
    _ = C.comp (FR.map (D.comp (adjH.counit Y)
          (D.comp (β.app (HR.obj Y)) (α.app (HR.obj Y))))) (adjF.unit (HR.obj Y)) := by
        rw [D.comp_assoc]

private def natHalfFunctor : CatFunctor natLeCat natLeCat where
  obj := fun m => m / 2
  map := fun h => ⟨Nat.div_le_div_right h.down⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def natIdAdj : Adjunction natIdMonFunctor.functor natIdMonFunctor.functor where
  unit := fun n => ⟨Nat.le_refl n⟩
  unit_nat := fun _ => rfl
  counit := fun m => ⟨Nat.le_refl m⟩
  counit_nat := fun _ => rfl
  triangle_left := fun _ => rfl
  triangle_right := fun _ => rfl

private def natDoubleHalfAdj : Adjunction natDoubleMonFunctor.functor natHalfFunctor where
  unit := fun (n : Nat) => ⟨by show n ≤ (n + n) / 2; omega⟩
  unit_nat := fun _ => rfl
  counit := fun (m : Nat) => ⟨by show m / 2 + m / 2 ≤ m; omega⟩
  counit_nat := fun _ => rfl
  triangle_left := fun _ => rfl
  triangle_right := fun _ => rfl

private theorem part4c_no_covariant_mate :
    ∃ (C D : SmallCat) (F G : CatFunctor C D) (FR GR : CatFunctor D C)
      (_ : Adjunction F FR) (_ : Adjunction G GR) (_ : NatTrans F G),
      NatTrans FR GR → False := by
  refine ⟨natLeCat, natLeCat, natIdMonFunctor.functor, natDoubleMonFunctor.functor,
    natIdMonFunctor.functor, natHalfFunctor, natIdAdj, natDoubleHalfAdj,
    natDoubleMonNatTrans.trans, ?_⟩
  intro η
  have h : 1 ≤ 1 / 2 := (η.app 1).down
  omega

end OMA.S_mo_506096.Proof

theorem OMA.solution : type_of% @OMA.S_mo_506096.main :=
  ⟨OMA.S_mo_506096.Proof.part1a_invertible_conj,
   OMA.S_mo_506096.Proof.part1b_noninvertible_breaks_end,
   OMA.S_mo_506096.Proof.part2_strict_monoidal,
   OMA.S_mo_506096.Proof.part3a_twoCat_id_unit,
   OMA.S_mo_506096.Proof.part3b_twoCat_noninvertible_obstruction,
   ⟨OMA.S_mo_506096.Proof.part4a_mate_id,
    OMA.S_mo_506096.Proof.part4b_mate_vcomp,
    OMA.S_mo_506096.Proof.part4c_no_covariant_mate⟩⟩
