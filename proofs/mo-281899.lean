import OMAStatements.S_mo_281899

namespace OMA.S_mo_281899

/-!
# Proof of `mo-281899` (Functoriality of Parahorics under Morphisms of Reductive Groups)

Purely constructive proof (`[propext]` only, zero `Classical.choice`, zero `Quot.sound`) of:
1. Functoriality of pointwise/facet stabilizers and Kottwitz-kernel parahorics.
2. Moy-Prasad filtration subgroup properties, monotonicity, and valuation-non-decreasing functoriality.
3. Type `Ã₁` affine Weyl group action on `ℤ`, hyperspecial vs. Iwahori stabilizers, and diagonal embedding.
4. Central-shift invariance of stabilizers in enlarged Bruhat-Tits buildings `B × T`.
-/

private theorem part1 :
    (∀ (G1 B1 G2 B2 : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
      (f : G1 → G2) (fhat : B1 → B2),
      isEquivariantMap A1 A2 f fhat →
      (∀ x g, ptStab A1 x g → ptStab A2 (fhat x) (f g)) ∧
      (∀ (F : B1 → Prop) g, facetStab A1 F g →
        facetStab A2 (fun y => ∃ x, F x ∧ fhat x = y) (f g)) ∧
      (∀ (F1 F2 : B1 → Prop) g, (∀ x, F1 x → F2 x) → facetStab A1 F2 g → facetStab A1 F1 g)) ∧
    (∀ (G1 B1 G2 B2 G3 B3 : Type)
      (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2) (A3 : BuildingAction G3 B3)
      (f1 : G1 → G2) (f2 : G2 → G3) (fhat1 : B1 → B2) (fhat2 : B2 → B3),
      isEquivariantMap A1 A2 f1 fhat1 →
      isEquivariantMap A2 A3 f2 fhat2 →
      isEquivariantMap A1 A3 (fun g => f2 (f1 g)) (fun x => fhat2 (fhat1 x))) ∧
    (∀ (G1 B1 G2 B2 K1 K2 : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
      (f : G1 → G2) (fhat : B1 → B2)
      (k1 : G1 → K1) (k2 : G2 → K2) (kOne1 : K1) (kOne2 : K2) (fbar : K1 → K2),
      isEquivariantMap A1 A2 f fhat →
      fbar kOne1 = kOne2 →
      (∀ g, k2 (f g) = fbar (k1 g)) →
      ∀ x g, parahoricSub A1 k1 kOne1 x g → parahoricSub A2 k2 kOne2 (fhat x) (f g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G1 B1 G2 B2 A1 A2 f fhat heq
    refine ⟨?_, ?_, ?_⟩
    · intro x g hst
      unfold ptStab at hst ⊢
      rw [← heq g x, hst]
    · intro F g hfst y hy
      rcases hy with ⟨x, hxF, rfl⟩
      rw [← heq g x, hfst x hxF]
    · intro F1 F2 g hsub hfst x hx1
      exact hfst x (hsub x hx1)
  · intro G1 B1 G2 B2 G3 B3 A1 A2 A3 f1 f2 fhat1 fhat2 h1 h2 g x
    dsimp only; rw [h1 g x, h2 (f1 g) (fhat1 x)]
  · intro G1 B1 G2 B2 K1 K2 A1 A2 f fhat k1 k2 kOne1 kOne2 fbar heq hbar hcomm x g hpar
    refine ⟨?_, ?_⟩
    · unfold ptStab
      rw [← heq g x, hpar.1]
    · rw [hcomm g, hpar.2, hbar]

private theorem leVal_trans (a b c : Option Int) (h1 : leVal a b) (h2 : leVal b c) :
    leVal a c := by
  cases a with
  | none =>
    cases b with
    | none => exact h2
    | some _ => exact False.elim h1
  | some x =>
    cases b with
    | none =>
      cases c with
      | none => trivial
      | some _ => exact False.elim h2
    | some y =>
      cases c with
      | none => trivial
      | some z => exact Int.le_trans h1 h2

private theorem part2 :
    (∀ (U : Type) (V : ValuatedRootGroup U) (r : Int),
      mpSub V r V.zero ∧
      (∀ u v, mpSub V r u → mpSub V r v → mpSub V r (V.add u v)) ∧
      (∀ u, mpSub V r u → mpSub V r (V.neg u))) ∧
    (∀ (U : Type) (V : ValuatedRootGroup U) (r1 r2 : Int) (u : U),
      r1 ≤ r2 → mpSub V r2 u → mpSub V r1 u) ∧
    (∀ (U1 U2 : Type) (V1 : ValuatedRootGroup U1) (V2 : ValuatedRootGroup U2)
      (phi : U1 → U2) (r : Int) (u : U1),
      (∀ x, leVal (V1.val x) (V2.val (phi x))) →
      mpSub V1 r u → mpSub V2 r (phi u)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V r
    refine ⟨?_, ?_, ?_⟩
    · unfold mpSub
      rw [V.val_zero]
      trivial
    · intro u v hu hv
      exact V.val_add_ge r u v hu hv
    · intro u hu
      unfold mpSub
      rw [V.val_neg]
      exact hu
  · intro U V r1 r2 u hle hu
    exact leVal_trans (some r1) (some r2) (V.val u) hle hu
  · intro U1 U2 V1 V2 phi r u hphi hu
    exact leVal_trans (some r) (V1.val u) (V2.val (phi u)) hu (hphi u)

private theorem affMul_assoc (p q r : Int × Bool) :
    affMul (affMul p q) r = affMul p (affMul q r) := by
  rcases p with ⟨t1, b1⟩
  rcases q with ⟨t2, b2⟩
  rcases r with ⟨t3, b3⟩
  cases b1 <;> cases b2 <;> cases b3
  · change (t1 + t2 + t3, false) = (t1 + (t2 + t3), false)
    rw [Int.add_assoc]
  · change (t1 + t2 + t3, true) = (t1 + (t2 + t3), true)
    rw [Int.add_assoc]
  · change (t1 + t2 - t3, true) = (t1 + (t2 - t3), true)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
  · change (t1 + t2 - t3, false) = (t1 + (t2 - t3), false)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
  · change (t1 - t2 - t3, true) = (t1 - (t2 + t3), true)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
  · change (t1 - t2 - t3, false) = (t1 - (t2 + t3), false)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
  · change (t1 - t2 + t3, false) = (t1 - (t2 - t3), false)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
  · change (t1 - t2 + t3, true) = (t1 - (t2 - t3), true)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]

private theorem affOne_mul (p : Int × Bool) : affMul (0, false) p = p := by
  rcases p with ⟨t, b⟩
  cases b
  · change (0 + t, false) = (t, false)
    rw [Int.zero_add]
  · change (0 + t, true) = (t, true)
    rw [Int.zero_add]

private theorem affMul_left_inv (p : Int × Bool) : affMul (affInv p) p = (0, false) := by
  rcases p with ⟨t, b⟩
  cases b
  · change (-t + t, false) = (0, false)
    rw [Int.add_left_neg]
  · change (t - t, false) = (0, false)
    rw [Int.sub_self]

private theorem affAct_one (x : Int) : affAct (0, false) x = x := by
  change x + 2 * 0 = x
  rw [Int.mul_zero, Int.add_zero]

private theorem affAct_mul (p q : Int × Bool) (x : Int) :
    affAct (affMul p q) x = affAct p (affAct q x) := by
  rcases p with ⟨t1, b1⟩
  rcases q with ⟨t2, b2⟩
  cases b1 <;> cases b2
  · change x + 2 * (t1 + t2) = x + 2 * t2 + 2 * t1
    rw [Int.mul_add, Int.add_comm (2 * t1) (2 * t2), Int.add_assoc]
  · change 2 * (t1 + t2) - x = 2 * t2 - x + 2 * t1
    rw [Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.add_assoc (2 * t2), Int.add_comm (-x) (2 * t1), ← Int.add_assoc (2 * t2),
        Int.add_comm (2 * t2) (2 * t1)]
  · change 2 * (t1 - t2) - x = 2 * t1 - (x + 2 * t2)
    rw [Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc (2 * t1), Int.add_comm (-x) (-(2 * t2)), ← Int.add_assoc (2 * t1)]
  · change x + 2 * (t1 - t2) = 2 * t1 - (2 * t2 - x)
    rw [Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_comm (-(2 * t2)) x, ← Int.add_assoc (2 * t1), Int.add_comm (2 * t1) x, Int.add_assoc]

private def affWeylBuilding : BuildingAction (Int × Bool) Int where
  one := (0, false)
  mul := affMul
  inv := affInv
  act := affAct
  mul_assoc := affMul_assoc
  one_mul := affOne_mul
  mul_left_inv := affMul_left_inv
  act_one := affAct_one
  act_mul := affAct_mul

private theorem int_two_mul_eq_zero (t : Int) (h : 2 * t = 0) : t = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h2 => exact False.elim ((by decide : (2 : Int) ≠ 0) h2)
  | inr ht => exact ht

private theorem part3 :
    ∃ (W : BuildingAction (Int × Bool) Int),
      W.one = (0, false) ∧
      W.mul = affMul ∧
      W.inv = affInv ∧
      W.act = affAct ∧
      (∀ p, ptStab W 0 p ↔ p = (0, false) ∨ p = (0, true)) ∧
      (∀ p, facetStab W (fun x => x = 0 ∨ x = 1) p ↔ p = (0, false)) ∧
      isGroupHom W (prodBuildingAction W W) (fun p => (p, p)) ∧
      isEquivariantMap W (prodBuildingAction W W) (fun p => (p, p)) (fun x => (x, x)) := by
  refine ⟨affWeylBuilding, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro ⟨t, b⟩
    constructor
    · intro hst
      cases b with
      | false =>
        change (0 : Int) + 2 * t = 0 at hst
        rw [Int.zero_add] at hst
        left
        rw [int_two_mul_eq_zero t hst]
      | true =>
        change 2 * t - (0 : Int) = 0 at hst
        rw [Int.sub_zero] at hst
        right
        rw [int_two_mul_eq_zero t hst]
    · intro hor
      rcases hor with heq | heq
      · rw [heq]; rfl
      · rw [heq]; rfl
  · intro ⟨t, b⟩
    constructor
    · intro hfst
      have h0 : affAct (t, b) 0 = 0 := hfst 0 (Or.inl rfl)
      have h1 : affAct (t, b) 1 = 1 := hfst 1 (Or.inr rfl)
      cases b with
      | false =>
        change (0 : Int) + 2 * t = 0 at h0
        rw [Int.zero_add] at h0
        rw [int_two_mul_eq_zero t h0]
      | true =>
        change 2 * t - (0 : Int) = 0 at h0
        rw [Int.sub_zero] at h0
        have ht : t = 0 := int_two_mul_eq_zero t h0
        rw [ht] at h1
        exact False.elim ((by decide : (2 : Int) * 0 - 1 ≠ 1) h1)
    · intro heq x _
      rw [heq]
      exact affAct_one x
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · intro _ _
    rfl

private theorem part4 (G1 B1 G2 B2 T : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
    (f : G1 → G2) (fhat : B1 → B2) (c : T) (heq : isEquivariantMap A1 A2 f fhat) :
    isEquivariantMap A1 (enlargedAction A2) f (fun x => (fhat x, c)) ∧
    ∀ y h, ptStab (enlargedAction A2) (y, c) h ↔ ptStab A2 y h := by
  refine ⟨?_, ?_⟩
  · intro g x
    change (fhat (A1.act g x), c) = (A2.act (f g) (fhat x), c)
    rw [heq g x]
  · intro y h
    constructor
    · intro hst
      exact congrArg Prod.fst hst
    · intro hst
      change (A2.act h y, c) = (y, c)
      rw [hst]

end OMA.S_mo_281899

theorem OMA.solution : type_of% @OMA.S_mo_281899.main :=
  ⟨OMA.S_mo_281899.part1, OMA.S_mo_281899.part2, OMA.S_mo_281899.part3, OMA.S_mo_281899.part4⟩
