import OMAStatements.S_mo_281762

open OMA.S_mo_281762

namespace Mo281762Proof

/-! ## Part 1: General Excess-Intersection Formula and Obstruction -/

private theorem cohom_add_zero (A : EvenCohomRing) (k : Nat) (a : A.H k) :
    A.add k a (A.zero k) = a := by
  rw [A.add_comm, A.zero_add]

private theorem cohom_cup_zero_right (A : EvenCohomRing) {i j : Nat} (a : A.H i) :
    A.cup a (A.zero j) = A.zero (i + j) := by
  have h : A.add (i + j) (A.cup a (A.zero j)) (A.cup a (A.zero j)) = A.cup a (A.zero j) := by
    rw [← A.cup_add_right, A.zero_add]
  have h1 := congrArg (fun z => A.add (i + j) (A.neg (i + j) (A.cup a (A.zero j))) z) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

private theorem cohom_cup_nsmul_right (A : EvenCohomRing) {i j : Nat}
    (a : A.H i) (n : Nat) (b : A.H j) :
    A.cup a (nsmulCohom A j n b) = nsmulCohom A (i + j) n (A.cup a b) := by
  induction n with
  | zero => exact cohom_cup_zero_right A a
  | succ m ih =>
    show A.cup a (A.add j (nsmulCohom A j m b) b) =
         A.add (i + j) (nsmulCohom A (i + j) m (A.cup a b)) (A.cup a b)
    rw [A.cup_add_right, ih]

private theorem hom_map_nsmulCohom {B A : EvenCohomRing} (f : GradedRingHom B A)
    (k n : Nat) (x : B.H k) :
    f.map k (nsmulCohom B k n x) = nsmulCohom A k n (f.map k x) := by
  induction n with
  | zero => exact f.map_zero k
  | succ m ih =>
    show f.map k (B.add k (nsmulCohom B k m x) x) =
         A.add k (nsmulCohom A k m (f.map k x)) (f.map k x)
    rw [f.map_add, ih]

private theorem gysin_push_nsmulCohom {A B : EvenCohomRing} (g : GysinMap A B)
    (k n : Nat) (x : A.H k) :
    g.push (nsmulCohom A k n x) = nsmulCohom B (k + 1) n (g.push x) := by
  induction n with
  | zero => exact g.push_zero
  | succ m ih =>
    show g.push (A.add k (nsmulCohom A k m x) x) =
         B.add (k + 1) (nsmulCohom B (k + 1) m (g.push x)) (g.push x)
    rw [g.push_add, ih]

private theorem part1_general_obstruction (D : BlowUpCohomologyData) (β : D.HX.H 1) :
    D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 β)) =
      D.HW.add 2
        (D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))
        (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β)))) ∧
    (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β) ≠ D.HY.zero 1 →
      D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)) ≠
        D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 (D.pi1_pull.map 1 (D.j2.pull.map 1 β))))) := by
  have hformula :
      D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 β)) =
        D.HW.add 2
          (D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))
          (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β)))) := by
    have h1 : D.j2.push (D.j2.pull.map 1 β) = D.HX.cup β (D.j2.push D.HZ.one) := by
      rw [← D.j2.proj_formula β D.HZ.one, D.HZ.cup_one]
    have h2 : D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)) =
        D.HW.cup (D.pi_pull.map 1 β) (D.j1.push D.HY1.one) := by
      rw [← D.sq_strict 1 β, ← D.j1.proj_formula (D.pi_pull.map 1 β) D.HY1.one, D.HY1.cup_one]
    have h3 : D.HW.cup (D.pi_pull.map 1 β) (D.jE.push D.HE.one) =
        D.jE.push (D.pE_pull.map 1 (D.iY_pull.map 1 β)) := by
      rw [← D.jE.proj_formula (D.pi_pull.map 1 β) D.HE.one, D.HE.cup_one, D.sq_exc 1 β]
    rw [h1, D.pi_pull.map_cup β (D.j2.push D.HZ.one), D.strict_transform_class,
        D.HW.cup_add_right, ← h2, cohom_cup_nsmul_right, h3,
        hom_map_nsmulCohom D.pE_pull, gysin_push_nsmulCohom D.jE]
  refine ⟨hformula, ?_⟩
  intro hne heq
  rw [D.pi1_left_inv 1 (D.j2.pull.map 1 β)] at heq
  have hcomb :
      D.HW.add 2 (D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 β)))
        (D.jE.push (D.pE_pull.map 1 (D.HY.zero 1))) =
      D.HW.add 2 (D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 β)))
        (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β)))) := by
    rw [D.pE_pull.map_zero 1, D.jE.push_zero, cohom_add_zero]
    exact hformula.trans (congrArg (fun z => D.HW.add 2 z _) heq)
  have hzero := (D.blowup_h4_inj _ _ _ _ hcomb).2
  exact hne hzero.symm

/-! ## Part 2: Concrete Projective Geometry of `Bl_L(ℙ³_k)` -/

private theorem bf_mul_zero (k : BaseField) (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
  exact h1

private theorem bf_zero_mul (k : BaseField) (a : k.carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, bf_mul_zero]

private theorem bf_inv_ne_zero (k : BaseField) {a : k.carrier} (ha : a ≠ k.zero) :
    k.inv a ≠ k.zero := by
  intro h0
  have h1 := k.mul_inv_cancel a ha
  rw [h0, bf_mul_zero] at h1
  exact k.zero_ne_one h1

private theorem bf_mul_ne_zero (k : BaseField) {a b : k.carrier}
    (ha : a ≠ k.zero) (hb : b ≠ k.zero) : k.mul a b ≠ k.zero := by
  intro hab
  have h1 := congrArg (k.mul (k.inv a)) hab
  rw [← k.mul_assoc, k.mul_comm (k.inv a) a, k.mul_inv_cancel a ha, k.one_mul, bf_mul_zero] at h1
  exact hb h1

private theorem bf_eq_zero_of_mul_eq_zero (k : BaseField) {a b : k.carrier}
    (ha : a ≠ k.zero) (hab : k.mul a b = k.zero) : b = k.zero := by
  have h1 := congrArg (k.mul (k.inv a)) hab
  rw [← k.mul_assoc, k.mul_comm (k.inv a) a, k.mul_inv_cancel a ha, k.one_mul, bf_mul_zero] at h1
  exact h1

private theorem bf_one_ne_zero (k : BaseField) : k.one ≠ k.zero :=
  fun h => k.zero_ne_one h.symm

private theorem part2_concrete_blowup_geometry (k : BaseField) :
    (∀ p₁ p₂ : BlowUpP3Line k, ¬ excDivisor k p₁ → ¬ excDivisor k p₂ →
      blowUpProj k p₁ = blowUpProj k p₂ → p₁ = p₂) ∧
    (∀ x : ProjSpace k 3, ¬ lineP3 k x → ∃ p : BlowUpP3Line k, ¬ excDivisor k p ∧ blowUpProj k p = x) ∧
    (∀ p₁ p₂ : BlowUpP3Line k, strictTransformH k p₁ → strictTransformH k p₂ →
      blowUpProj k p₁ = blowUpProj k p₂ → p₁ = p₂) ∧
    (∀ x : ProjSpace k 3, hyperplaneP3 k x → ∃ p : BlowUpP3Line k, strictTransformH k p ∧ blowUpProj k p = x) ∧
    (∃ p : BlowUpP3Line k, strictTransformH k p ∧ excDivisor k p) ∧
    (∃ p : BlowUpP3Line k, excDivisor k p ∧ ¬ strictTransformH k p) ∧
    (∀ p : BlowUpP3Line k, hyperplaneP3 k (blowUpProj k p) ↔ strictTransformH k p ∨ excDivisor k p) := by
  let e0_3 : NonzeroVec k 3 :=
    ⟨fun i => if i.val = 0 then k.one else k.zero, ⟨⟨0, by decide⟩, bf_one_ne_zero k⟩⟩
  let u10 : NonzeroVec k 1 :=
    ⟨fun i => if i.val = 0 then k.one else k.zero, ⟨⟨0, by decide⟩, bf_one_ne_zero k⟩⟩
  let u01 : NonzeroVec k 1 :=
    ⟨fun i => if i.val = 1 then k.one else k.zero, ⟨⟨1, by decide⟩, bf_one_ne_zero k⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Outside E, π is injective
    rintro ⟨⟨x₁, u₁⟩, hbl₁⟩ ⟨⟨x₂, u₂⟩, hbl₂⟩ hne₁ _ hproj
    have hxeq : x₁ = x₂ := hproj
    subst hxeq
    apply Subtype.ext
    show (x₁, u₁) = (x₁, u₂)
    refine Prod.ext rfl ?_
    refine Quotient.inductionOn₃ x₁ u₁ u₂ (fun vx vu₁ vu₂ hbl₁' hbl₂' hne₁' => ?_) hbl₁ hbl₂ hne₁
    apply Quotient.sound
    show ∃ c : k.carrier, c ≠ k.zero ∧ ∀ i : Fin 2, vu₂.1 i = k.mul c (vu₁.1 i)
    have hbl1 : k.mul (vx.1 ⟨2, by decide⟩) (vu₁.1 ⟨1, by decide⟩) =
                k.mul (vx.1 ⟨3, by decide⟩) (vu₁.1 ⟨0, by decide⟩) := hbl₁'
    have hbl2 : k.mul (vx.1 ⟨2, by decide⟩) (vu₂.1 ⟨1, by decide⟩) =
                k.mul (vx.1 ⟨3, by decide⟩) (vu₂.1 ⟨0, by decide⟩) := hbl₂'
    have hnotL : ¬ (vx.1 ⟨2, by decide⟩ = k.zero ∧ vx.1 ⟨3, by decide⟩ = k.zero) := hne₁'
    by_cases hx2 : vx.1 ⟨2, by decide⟩ = k.zero
    · have hx3 : vx.1 ⟨3, by decide⟩ ≠ k.zero := fun h => hnotL ⟨hx2, h⟩
      rw [hx2, bf_zero_mul] at hbl1 hbl2
      have hu10 : vu₁.1 ⟨0, by decide⟩ = k.zero := bf_eq_zero_of_mul_eq_zero k hx3 hbl1.symm
      have hu20 : vu₂.1 ⟨0, by decide⟩ = k.zero := bf_eq_zero_of_mul_eq_zero k hx3 hbl2.symm
      have hu11 : vu₁.1 ⟨1, by decide⟩ ≠ k.zero := by
        rcases vu₁.2 with ⟨⟨idx, hlt⟩, hne⟩
        match idx, hlt with
        | 0, _ => exact absurd hu10 hne
        | 1, _ => exact hne
      have hu21 : vu₂.1 ⟨1, by decide⟩ ≠ k.zero := by
        rcases vu₂.2 with ⟨⟨idx, hlt⟩, hne⟩
        match idx, hlt with
        | 0, _ => exact absurd hu20 hne
        | 1, _ => exact hne
      refine ⟨k.mul (vu₂.1 ⟨1, by decide⟩) (k.inv (vu₁.1 ⟨1, by decide⟩)),
              bf_mul_ne_zero k hu21 (bf_inv_ne_zero k hu11), ?_⟩
      intro ⟨idx, hlt⟩
      match idx, hlt with
      | 0, _ => rw [hu10, hu20, bf_mul_zero]
      | 1, _ => rw [k.mul_assoc, k.mul_comm (k.inv _) (vu₁.1 ⟨1, by decide⟩),
                    k.mul_inv_cancel _ hu11, k.mul_comm, k.one_mul]
    · have hu10 : vu₁.1 ⟨0, by decide⟩ ≠ k.zero := by
        intro h0
        rw [h0, bf_mul_zero] at hbl1
        have h1 := bf_eq_zero_of_mul_eq_zero k hx2 hbl1
        rcases vu₁.2 with ⟨⟨idx, hlt⟩, hne⟩
        match idx, hlt with
        | 0, _ => exact hne h0
        | 1, _ => exact hne h1
      have hu20 : vu₂.1 ⟨0, by decide⟩ ≠ k.zero := by
        intro h0
        rw [h0, bf_mul_zero] at hbl2
        have h1 := bf_eq_zero_of_mul_eq_zero k hx2 hbl2
        rcases vu₂.2 with ⟨⟨idx, hlt⟩, hne⟩
        match idx, hlt with
        | 0, _ => exact hne h0
        | 1, _ => exact hne h1
      let c := k.mul (vu₂.1 ⟨0, by decide⟩) (k.inv (vu₁.1 ⟨0, by decide⟩))
      refine ⟨c, bf_mul_ne_zero k hu20 (bf_inv_ne_zero k hu10), ?_⟩
      intro ⟨idx, hlt⟩
      match idx, hlt with
      | 0, _ =>
        dsimp only [c]
        rw [k.mul_assoc, k.mul_comm (k.inv _) (vu₁.1 ⟨0, by decide⟩),
            k.mul_inv_cancel _ hu10, k.mul_comm, k.one_mul]
      | 1, _ =>
        have hEq : k.mul (vx.1 ⟨2, by decide⟩) (vu₂.1 ⟨1, by decide⟩) =
            k.mul (vx.1 ⟨2, by decide⟩) (k.mul c (vu₁.1 ⟨1, by decide⟩)) := by
          rw [hbl2, ← k.mul_assoc, k.mul_comm (vx.1 ⟨2, by decide⟩) c, k.mul_assoc, hbl1,
              ← k.mul_assoc c, k.mul_comm c (vx.1 ⟨3, by decide⟩), k.mul_assoc]
          congr 1
          dsimp only [c]
          rw [k.mul_assoc, k.mul_comm (k.inv _) (vu₁.1 ⟨0, by decide⟩),
              k.mul_inv_cancel _ hu10, k.mul_comm, k.one_mul]
        have hmul := congrArg (k.mul (k.inv (vx.1 ⟨2, by decide⟩))) hEq
        rw [← k.mul_assoc, ← k.mul_assoc, k.mul_comm (k.inv _) (vx.1 ⟨2, by decide⟩),
            k.mul_inv_cancel _ hx2, k.one_mul, k.one_mul] at hmul
        exact hmul
  · -- 2. Outside L, π is surjective
    intro x
    refine Quotient.inductionOn x (fun vx hnotL => ?_)
    have hv23 : ∃ i : Fin 2, (if i.val = 0 then vx.1 ⟨2, by decide⟩ else vx.1 ⟨3, by decide⟩) ≠ k.zero := by
      by_cases h2 : vx.1 ⟨2, by decide⟩ = k.zero
      · exact ⟨⟨1, by decide⟩, fun h3 => hnotL ⟨h2, h3⟩⟩
      · exact ⟨⟨0, by decide⟩, h2⟩
    let u : NonzeroVec k 1 := ⟨fun i => if i.val = 0 then vx.1 ⟨2, by decide⟩ else vx.1 ⟨3, by decide⟩, hv23⟩
    have hbl : blowUpEq k (Quotient.mk (projSetoid k 3) vx) (Quotient.mk (projSetoid k 1) u) := by
      show k.mul (vx.1 ⟨2, by decide⟩) (vx.1 ⟨3, by decide⟩) =
           k.mul (vx.1 ⟨3, by decide⟩) (vx.1 ⟨2, by decide⟩)
      exact k.mul_comm _ _
    exact ⟨⟨(Quotient.mk (projSetoid k 3) vx, Quotient.mk (projSetoid k 1) u), hbl⟩, hnotL, rfl⟩
  · -- 3. On Y₁ = strictTransformH k, π is injective
    rintro ⟨⟨x₁, u₁⟩, hbl₁⟩ ⟨⟨x₂, u₂⟩, hbl₂⟩ hst₁ hst₂ hproj
    have hxeq : x₁ = x₂ := hproj
    subst hxeq
    apply Subtype.ext
    show (x₁, u₁) = (x₁, u₂)
    refine Prod.ext rfl ?_
    have h1' : Quotient.lift (s := projSetoid k 1) (fun u => u.1 ⟨1, by decide⟩ = k.zero) _ u₁ := hst₁.2
    have h2' : Quotient.lift (s := projSetoid k 1) (fun u => u.1 ⟨1, by decide⟩ = k.zero) _ u₂ := hst₂.2
    clear hbl₁ hbl₂ hst₁ hst₂ hproj
    refine Quotient.inductionOn₂ u₁ u₂ (fun vu₁ vu₂ h1 h2 => ?_) h1' h2'
    apply Quotient.sound
    show ∃ c : k.carrier, c ≠ k.zero ∧ ∀ i : Fin 2, vu₂.1 i = k.mul c (vu₁.1 i)
    have hu11 : vu₁.1 ⟨1, by decide⟩ = k.zero := h1
    have hu21 : vu₂.1 ⟨1, by decide⟩ = k.zero := h2
    have hu10 : vu₁.1 ⟨0, by decide⟩ ≠ k.zero := by
      rcases vu₁.2 with ⟨⟨idx, hlt⟩, hne⟩
      match idx, hlt with
      | 0, _ => exact hne
      | 1, _ => exact absurd hu11 hne
    have hu20 : vu₂.1 ⟨0, by decide⟩ ≠ k.zero := by
      rcases vu₂.2 with ⟨⟨idx, hlt⟩, hne⟩
      match idx, hlt with
      | 0, _ => exact hne
      | 1, _ => exact absurd hu21 hne
    refine ⟨k.mul (vu₂.1 ⟨0, by decide⟩) (k.inv (vu₁.1 ⟨0, by decide⟩)),
            bf_mul_ne_zero k hu20 (bf_inv_ne_zero k hu10), ?_⟩
    intro ⟨idx, hlt⟩
    match idx, hlt with
    | 0, _ => rw [k.mul_assoc, k.mul_comm (k.inv _) (vu₁.1 ⟨0, by decide⟩),
                  k.mul_inv_cancel _ hu10, k.mul_comm, k.one_mul]
    | 1, _ => rw [hu11, hu21, bf_mul_zero]
  · -- 4. On Y₁ = strictTransformH k, π maps onto H
    intro x
    refine Quotient.inductionOn x (fun vx hH => ?_)
    have hx3 : vx.1 ⟨3, by decide⟩ = k.zero := hH
    have hbl : blowUpEq k (Quotient.mk (projSetoid k 3) vx) (Quotient.mk (projSetoid k 1) u10) := by
      show k.mul (vx.1 ⟨2, by decide⟩) k.zero = k.mul (vx.1 ⟨3, by decide⟩) k.one
      rw [hx3, bf_mul_zero, bf_zero_mul]
    exact ⟨⟨(Quotient.mk (projSetoid k 3) vx, Quotient.mk (projSetoid k 1) u10), hbl⟩, ⟨hH, rfl⟩, rfl⟩
  · -- 5. Y₁ ∩ E is nonempty
    have hbl : blowUpEq k (Quotient.mk (projSetoid k 3) e0_3) (Quotient.mk (projSetoid k 1) u10) := by
      show k.mul k.zero k.zero = k.mul k.zero k.one
      rw [bf_mul_zero, bf_zero_mul]
    exact ⟨⟨(Quotient.mk (projSetoid k 3) e0_3, Quotient.mk (projSetoid k 1) u10), hbl⟩,
           ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · -- 6. E \ Y₁ is nonempty (so Y₁ meets E properly)
    have hbl : blowUpEq k (Quotient.mk (projSetoid k 3) e0_3) (Quotient.mk (projSetoid k 1) u01) := by
      show k.mul k.zero k.one = k.mul k.zero k.zero
      rw [bf_zero_mul, bf_zero_mul]
    exact ⟨⟨(Quotient.mk (projSetoid k 3) e0_3, Quotient.mk (projSetoid k 1) u01), hbl⟩,
           ⟨rfl, rfl⟩, fun h => bf_one_ne_zero k h.2⟩
  · -- 7. Total transform π⁻¹(H) = Y₁ ∪ E
    rintro ⟨⟨x, u⟩, hbl⟩
    refine Quotient.inductionOn₂ x u (fun vx vu hbl' => ?_) hbl
    constructor
    · intro hx3
      have hx3' : vx.1 ⟨3, by decide⟩ = k.zero := hx3
      have hprod : k.mul (vx.1 ⟨2, by decide⟩) (vu.1 ⟨1, by decide⟩) = k.zero := by
        have h : k.mul (vx.1 ⟨2, by decide⟩) (vu.1 ⟨1, by decide⟩) =
                 k.mul (vx.1 ⟨3, by decide⟩) (vu.1 ⟨0, by decide⟩) := hbl'
        rw [hx3', bf_zero_mul] at h
        exact h
      by_cases hx2 : vx.1 ⟨2, by decide⟩ = k.zero
      · exact Or.inr ⟨hx2, hx3'⟩
      · exact Or.inl ⟨hx3', bf_eq_zero_of_mul_eq_zero k hx2 hprod⟩
    · rintro (⟨hH, _⟩ | ⟨_, hx3⟩)
      · exact hH
      · exact hx3

/-! ## Part 3: Explicit Integral Cohomology Rings of `Bl_L(ℙ³)` and Refutation -/

/-- `H^{2*}(ℙ³; ℤ) ≅ ℤ[H]/(H⁴)`. -/
private abbrev ringP3 : EvenCohomRing where
  H := fun k => match k with | 0 | 1 | 2 | 3 => Int | _ + 4 => Unit
  zero := fun k => match k with | 0 | 1 | 2 | 3 => (0 : Int) | _ + 4 => ()
  add := fun k => match k with | 0 | 1 | 2 | 3 => fun a b => a + b | _ + 4 => fun _ _ => ()
  neg := fun k => match k with | 0 | 1 | 2 | 3 => fun a => -a | _ + 4 => fun _ => ()
  one := (1 : Int)
  cup := fun {i j} =>
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 3, 0 => fun a b => a * b
    | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => fun _ _ => ()
    | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 | _, _ + 4 => fun _ _ => ()
  add_assoc := fun k a b c => match k with
    | 0 | 1 | 2 | 3 => Int.add_assoc a b c
    | _ + 4 => rfl
  zero_add := fun k a => match k with
    | 0 | 1 | 2 | 3 => Int.zero_add a
    | _ + 4 => rfl
  add_comm := fun k a b => match k with
    | 0 | 1 | 2 | 3 => Int.add_comm a b
    | _ + 4 => rfl
  add_left_neg := fun k a => match k with
    | 0 | 1 | 2 | 3 => Int.add_left_neg a
    | _ + 4 => rfl
  cup_one := fun {k} a => match k with
    | 0 | 1 | 2 | 3 => Int.mul_one a
    | _ + 4 => rfl
  cup_add_right := fun {i j} a b c => match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 3, 0 => Int.mul_add a b c
    | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => rfl
    | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 | _, _ + 4 => rfl

/-- `H^{2*}(L; ℤ) ≅ ℤ[t]/(t²)`. -/
private abbrev ringP1 : EvenCohomRing where
  H := fun k => match k with | 0 | 1 => Int | _ + 2 => Unit
  zero := fun k => match k with | 0 | 1 => (0 : Int) | _ + 2 => ()
  add := fun k => match k with | 0 | 1 => fun a b => a + b | _ + 2 => fun _ _ => ()
  neg := fun k => match k with | 0 | 1 => fun a => -a | _ + 2 => fun _ => ()
  one := (1 : Int)
  cup := fun {i j} =>
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 => fun a b => a * b
    | 1, 1 | _ + 2, 0 | _ + 2, 1 | _, _ + 2 => fun _ _ => ()
  add_assoc := fun k a b c => match k with | 0 | 1 => Int.add_assoc a b c | _ + 2 => rfl
  zero_add := fun k a => match k with | 0 | 1 => Int.zero_add a | _ + 2 => rfl
  add_comm := fun k a b => match k with | 0 | 1 => Int.add_comm a b | _ + 2 => rfl
  add_left_neg := fun k a => match k with | 0 | 1 => Int.add_left_neg a | _ + 2 => rfl
  cup_one := fun {k} a => match k with | 0 | 1 => Int.mul_one a | _ + 2 => rfl
  cup_add_right := fun {i j} a b c => match i, j with
    | 0, 0 | 0, 1 | 1, 0 => Int.mul_add a b c
    | 1, 1 | _ + 2, 0 | _ + 2, 1 | _, _ + 2 => rfl

/-- `H^{2*}(H; ℤ) ≅ H^{2*}(Y₁; ℤ) ≅ ℤ[h]/(h³)`. -/
private abbrev ringP2 : EvenCohomRing where
  H := fun k => match k with | 0 | 1 | 2 => Int | _ + 3 => Unit
  zero := fun k => match k with | 0 | 1 | 2 => (0 : Int) | _ + 3 => ()
  add := fun k => match k with | 0 | 1 | 2 => fun a b => a + b | _ + 3 => fun _ _ => ()
  neg := fun k => match k with | 0 | 1 | 2 => fun a => -a | _ + 3 => fun _ => ()
  one := (1 : Int)
  cup := fun {i j} =>
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 => fun a b => a * b
    | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => fun _ _ => ()
  add_assoc := fun k a b c => match k with | 0 | 1 | 2 => Int.add_assoc a b c | _ + 3 => rfl
  zero_add := fun k a => match k with | 0 | 1 | 2 => Int.zero_add a | _ + 3 => rfl
  add_comm := fun k a b => match k with | 0 | 1 | 2 => Int.add_comm a b | _ + 3 => rfl
  add_left_neg := fun k a => match k with | 0 | 1 | 2 => Int.add_left_neg a | _ + 3 => rfl
  cup_one := fun {k} a => match k with | 0 | 1 | 2 => Int.mul_one a | _ + 3 => rfl
  cup_add_right := fun {i j} a b c => match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 => Int.mul_add a b c
    | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl

/-- `H^{2*}(E; ℤ)` for `E = ℙ(O_L(1) ⊕ O_L(1))` with basis `H² = ℤ·t ⊕ ℤ·ζ`, `H⁴ = ℤ·(tζ)`,
    and relations `t² = 0`, `ζ² = -2 tζ`. -/
private abbrev ringE : EvenCohomRing where
  H := fun k => match k with | 0 => Int | 1 => Int × Int | 2 => Int | _ + 3 => Unit
  zero := fun k => match k with | 0 => (0 : Int) | 1 => ((0 : Int), (0 : Int)) | 2 => (0 : Int) | _ + 3 => ()
  add := fun k => match k with
    | 0 => fun a b => a + b
    | 1 => fun p q => (p.1 + q.1, p.2 + q.2)
    | 2 => fun a b => a + b
    | _ + 3 => fun _ _ => ()
  neg := fun k => match k with
    | 0 => fun a => -a
    | 1 => fun p => (-p.1, -p.2)
    | 2 => fun a => -a
    | _ + 3 => fun _ => ()
  one := (1 : Int)
  cup := fun {i j} =>
    match i, j with
    | 0, 0 => fun a b => a * b
    | 0, 1 => fun (a : Int) (p : Int × Int) => (a * p.1, a * p.2)
    | 0, 2 => fun a b => a * b
    | 1, 0 => fun (p : Int × Int) (a : Int) => (p.1 * a, p.2 * a)
    | 1, 1 => fun (p q : Int × Int) => p.1 * q.2 + p.2 * q.1 - 2 * (p.2 * q.2)
    | 2, 0 => fun a b => a * b
    | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => fun _ _ => ()
  add_assoc := fun k a b c => match k with
    | 0 => Int.add_assoc a b c
    | 1 => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
    | 2 => Int.add_assoc a b c
    | _ + 3 => rfl
  zero_add := fun k a => match k with
    | 0 => Int.zero_add a
    | 1 => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
    | 2 => Int.zero_add a
    | _ + 3 => rfl
  add_comm := fun k a b => match k with
    | 0 => Int.add_comm a b
    | 1 => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
    | 2 => Int.add_comm a b
    | _ + 3 => rfl
  add_left_neg := fun k a => match k with
    | 0 => Int.add_left_neg a
    | 1 => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
    | 2 => Int.add_left_neg a
    | _ + 3 => rfl
  cup_one := fun {k} a => match k with
    | 0 => Int.mul_one a
    | 1 => Prod.ext (Int.mul_one a.1) (Int.mul_one a.2)
    | 2 => Int.mul_one a
    | _ + 3 => rfl
  cup_add_right := fun {i j} a b c => match i, j with
    | 0, 0 => Int.mul_add a b c
    | 0, 1 => Prod.ext (Int.mul_add a b.1 c.1) (Int.mul_add a b.2 c.2)
    | 0, 2 => Int.mul_add a b c
    | 1, 0 => Prod.ext (Int.mul_add a.1 b c) (Int.mul_add a.2 b c)
    | 1, 1 => by simp only [Int.mul_add]; omega
    | 2, 0 => Int.mul_add a b c
    | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl

/-- `H^{2*}(Bl_L(ℙ³); ℤ)` with bases `H² = ℤ·H_W ⊕ ℤ·E`, `H⁴ = ℤ·H_W² ⊕ ℤ·f`, `H⁶ = ℤ·[pt]`,
    and exact intersection ring `H_W·E = f`, `E² = -H_W² + 2f`, `H_W³ = 1`, `H_W·f = 0`, `E·f = -1`. -/
private abbrev ringW : EvenCohomRing where
  H := fun k => match k with | 0 => Int | 1 => Int × Int | 2 => Int × Int | 3 => Int | _ + 4 => Unit
  zero := fun k => match k with
    | 0 => (0 : Int) | 1 => ((0 : Int), (0 : Int)) | 2 => ((0 : Int), (0 : Int)) | 3 => (0 : Int) | _ + 4 => ()
  add := fun k => match k with
    | 0 => fun a b => a + b
    | 1 => fun p q => (p.1 + q.1, p.2 + q.2)
    | 2 => fun p q => (p.1 + q.1, p.2 + q.2)
    | 3 => fun a b => a + b
    | _ + 4 => fun _ _ => ()
  neg := fun k => match k with
    | 0 => fun a => -a
    | 1 => fun p => (-p.1, -p.2)
    | 2 => fun p => (-p.1, -p.2)
    | 3 => fun a => -a
    | _ + 4 => fun _ => ()
  one := (1 : Int)
  cup := fun {i j} =>
    match i, j with
    | 0, 0 => fun a b => a * b
    | 0, 1 => fun (a : Int) (p : Int × Int) => (a * p.1, a * p.2)
    | 0, 2 => fun (a : Int) (p : Int × Int) => (a * p.1, a * p.2)
    | 0, 3 => fun a b => a * b
    | 1, 0 => fun (p : Int × Int) (a : Int) => (p.1 * a, p.2 * a)
    | 1, 1 => fun (p q : Int × Int) => (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 + 2 * (p.2 * q.2))
    | 1, 2 => fun (p q : Int × Int) => p.1 * q.1 - p.2 * q.2
    | 2, 0 => fun (p : Int × Int) (a : Int) => (p.1 * a, p.2 * a)
    | 2, 1 => fun (p q : Int × Int) => p.1 * q.1 - p.2 * q.2
    | 3, 0 => fun a b => a * b
    | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => fun _ _ => ()
    | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 | _, _ + 4 => fun _ _ => ()
  add_assoc := fun k a b c => match k with
    | 0 => Int.add_assoc a b c
    | 1 => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
    | 2 => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
    | 3 => Int.add_assoc a b c
    | _ + 4 => rfl
  zero_add := fun k a => match k with
    | 0 => Int.zero_add a
    | 1 => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
    | 2 => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
    | 3 => Int.zero_add a
    | _ + 4 => rfl
  add_comm := fun k a b => match k with
    | 0 => Int.add_comm a b
    | 1 => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
    | 2 => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
    | 3 => Int.add_comm a b
    | _ + 4 => rfl
  add_left_neg := fun k a => match k with
    | 0 => Int.add_left_neg a
    | 1 => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
    | 2 => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
    | 3 => Int.add_left_neg a
    | _ + 4 => rfl
  cup_one := fun {k} a => match k with
    | 0 => Int.mul_one a
    | 1 => Prod.ext (Int.mul_one a.1) (Int.mul_one a.2)
    | 2 => Prod.ext (Int.mul_one a.1) (Int.mul_one a.2)
    | 3 => Int.mul_one a
    | _ + 4 => rfl
  cup_add_right := fun {i j} a b c => match i, j with
    | 0, 0 => Int.mul_add a b c
    | 0, 1 => Prod.ext (Int.mul_add a b.1 c.1) (Int.mul_add a b.2 c.2)
    | 0, 2 => Prod.ext (Int.mul_add a b.1 c.1) (Int.mul_add a b.2 c.2)
    | 0, 3 => Int.mul_add a b c
    | 1, 0 => Prod.ext (Int.mul_add a.1 b c) (Int.mul_add a.2 b c)
    | 1, 1 => Prod.ext (by simp only [Int.mul_add]; omega) (by simp only [Int.mul_add]; omega)
    | 1, 2 => by simp only [Int.mul_add]; omega
    | 2, 0 => Prod.ext (Int.mul_add a.1 b c) (Int.mul_add a.2 b c)
    | 2, 1 => by simp only [Int.mul_add]; omega
    | 3, 0 => Int.mul_add a b c
    | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => rfl
    | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 | _, _ + 4 => rfl

private abbrev blowupDataP3Line : BlowUpCohomologyData where
  HX := ringP3
  HY := ringP1
  HZ := ringP2
  HW := ringW
  HE := ringE
  HY1 := ringP2
  pi_pull := {
    map := fun k => match k with
      | 0 => fun n => n
      | 1 => fun n => (n, 0)
      | 2 => fun n => (n, 0)
      | 3 => fun n => n
      | _ + 4 => fun _ => ()
    map_zero := fun k => match k with | 0 | 1 | 2 | 3 | _ + 4 => rfl
    map_add := fun k _ _ => match k with
      | 0 | 3 | _ + 4 => rfl
      | 1 | 2 => Prod.ext rfl rfl
    map_one := rfl
    map_cup := fun {i j} x y => match i, j with
      | 0, 0 | 0, 3 | 3, 0 => rfl
      | 0, 1 | 0, 2 => Prod.ext rfl (Int.mul_zero x).symm
      | 1, 0 | 2, 0 => Prod.ext rfl (Int.zero_mul y).symm
      | 1, 1 => Prod.ext (Int.sub_zero (x * y)).symm
                         (by show (0 : Int) = x * 0 + 0 * y + 2 * (0 * 0); simp only [Int.mul_zero, Int.zero_mul]; omega)
      | 1, 2 | 2, 1 => (Int.sub_zero (x * y)).symm
      | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => rfl
      | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 | _, _ + 4 => rfl
  }
  iY_pull := {
    map := fun k => match k with | 0 | 1 => fun n => n | _ + 2 => fun _ => ()
    map_zero := fun k => match k with | 0 | 1 | _ + 2 => rfl
    map_add := fun k _ _ => match k with | 0 | 1 | _ + 2 => rfl
    map_one := rfl
    map_cup := fun {i j} _ _ => match i, j with
      | 0, 0 | 0, 1 | 1, 0 => rfl
      | 1, 1 | _ + 2, 0 | _ + 2, 1 | _, _ + 2 => rfl
  }
  pE_pull := {
    map := fun k => match k with
      | 0 => fun n => n
      | 1 => fun n => (n, 0)
      | 2 => fun _ => (0 : Int)
      | _ + 3 => fun _ => ()
    map_zero := fun k => match k with | 0 | 1 | 2 | _ + 3 => rfl
    map_add := fun k _ _ => match k with | 0 | 2 | _ + 3 => rfl | 1 => Prod.ext rfl rfl
    map_one := rfl
    map_cup := fun {i j} x y => match i, j with
      | 0, 0 => rfl
      | 0, 1 => Prod.ext rfl (Int.mul_zero x).symm
      | 1, 0 => Prod.ext rfl (Int.zero_mul y).symm
      | 1, 1 => by show (0 : Int) = x * 0 + 0 * y - 2 * (0 * 0); simp only [Int.mul_zero, Int.zero_mul]; omega
      | 0, 2 => (Int.mul_zero x).symm
      | 2, 0 => (Int.zero_mul y).symm
      | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
  }
  pi1_pull := {
    map := fun _ x => x
    map_zero := fun _ => rfl
    map_add := fun _ _ _ => rfl
    map_one := rfl
    map_cup := fun _ _ => rfl
  }
  pi1_pull_inv := {
    map := fun _ x => x
    map_zero := fun _ => rfl
    map_add := fun _ _ _ => rfl
    map_one := rfl
    map_cup := fun _ _ => rfl
  }
  pi1_left_inv := fun _ _ => rfl
  pi1_right_inv := fun _ _ => rfl
  j1 := {
    pull := {
      map := fun k => match k with
        | 0 => fun n => n
        | 1 => fun p => p.1 + p.2
        | 2 => fun p => p.1 + p.2
        | _ + 3 => fun _ => ()
      map_zero := fun k => match k with | 0 | 1 | 2 | _ + 3 => rfl
      map_add := fun k x y => match k with
        | 0 | _ + 3 => rfl
        | 1 | 2 => by show (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2); omega
      map_one := rfl
      map_cup := fun {i j} x y => match i, j with
        | 0, 0 => rfl
        | 0, 1 | 0, 2 => (Int.mul_add x y.1 y.2).symm
        | 1, 0 | 2, 0 => (Int.add_mul x.1 x.2 y).symm
        | 1, 1 => by
          show (x.1 * y.1 - x.2 * y.2) + (x.1 * y.2 + x.2 * y.1 + 2 * (x.2 * y.2)) =
               (x.1 + x.2) * (y.1 + y.2)
          simp only [Int.mul_add, Int.add_mul]; omega
        | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
    }
    push := fun {k} => match k with
      | 0 => fun n => (n, -n)
      | 1 => fun n => (n, -n)
      | 2 => fun n => n
      | _ + 3 => fun _ => ()
    push_zero := fun {k} => match k with | 0 | 1 | 2 | _ + 3 => rfl
    push_add := fun {k} x y => match k with
      | 0 | 1 => Prod.ext rfl Int.neg_add
      | 2 | _ + 3 => rfl
    proj_formula := fun {i j} b a => match i, j with
      | 0, 0 | 0, 1 => Prod.ext rfl (by show -(b * a) = b * -a; rw [Int.mul_neg])
      | 0, 2 => rfl
      | 1, 0 => Prod.ext
          (by show (b.1 + b.2) * a = b.1 * a - b.2 * -a; simp only [Int.add_mul, Int.mul_neg]; omega)
          (by show -((b.1 + b.2) * a) = b.1 * -a + b.2 * a + 2 * (b.2 * -a)
              simp only [Int.add_mul, Int.mul_neg]; omega)
      | 1, 1 => by show (b.1 + b.2) * a = b.1 * a - b.2 * -a; simp only [Int.add_mul, Int.mul_neg]; omega
      | 2, 0 => by show (b.1 + b.2) * a = b.1 * a - b.2 * -a; simp only [Int.add_mul, Int.mul_neg]; omega
      | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
  }
  j2 := {
    pull := {
      map := fun k => match k with | 0 | 1 | 2 => fun n => n | _ + 3 => fun _ => ()
      map_zero := fun k => match k with | 0 | 1 | 2 | _ + 3 => rfl
      map_add := fun k _ _ => match k with | 0 | 1 | 2 | _ + 3 => rfl
      map_one := rfl
      map_cup := fun {i j} _ _ => match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 => rfl
        | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
    }
    push := fun {k} => match k with | 0 | 1 | 2 => fun n => n | _ + 3 => fun _ => ()
    push_zero := fun {k} => match k with | 0 | 1 | 2 | _ + 3 => rfl
    push_add := fun {k} _ _ => match k with | 0 | 1 | 2 | _ + 3 => rfl
    proj_formula := fun {i j} _ _ => match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 => rfl
      | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
  }
  jE := {
    pull := {
      map := fun k => match k with
        | 0 => fun n => n
        | 1 => fun p => (p.1, -p.2)
        | 2 => fun p => -p.2
        | _ + 3 => fun _ => ()
      map_zero := fun k => match k with | 0 | 1 | 2 | _ + 3 => rfl
      map_add := fun k x y => match k with
        | 0 | _ + 3 => rfl
        | 1 => Prod.ext rfl (by show -(x.2 + y.2) = -x.2 + -y.2; omega)
        | 2 => by show -(x.2 + y.2) = -x.2 + -y.2; omega
      map_one := rfl
      map_cup := fun {i j} x y => match i, j with
        | 0, 0 => rfl
        | 0, 1 => Prod.ext rfl (by show -(x * y.2) = x * -y.2; rw [Int.mul_neg])
        | 0, 2 => by show -(x * y.2) = x * -y.2; rw [Int.mul_neg]
        | 1, 0 => Prod.ext rfl (by show -(x.2 * y) = -x.2 * y; rw [Int.neg_mul])
        | 1, 1 => by
          show -(x.1 * y.2 + x.2 * y.1 + 2 * (x.2 * y.2)) =
               x.1 * -y.2 + -x.2 * y.1 - 2 * (-x.2 * -y.2)
          simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega
        | 2, 0 => by show -(x.2 * y) = -x.2 * y; rw [Int.neg_mul]
        | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
    }
    push := fun {k} => match k with
      | 0 => fun n => (0, n)
      | 1 => fun p => (p.2, p.1 - 2 * p.2)
      | 2 => fun n => n
      | _ + 3 => fun _ => ()
    push_zero := fun {k} => match k with | 0 | 1 | 2 | _ + 3 => rfl
    push_add := fun {k} x y => match k with
      | 0 => Prod.ext rfl rfl
      | 1 => Prod.ext rfl (by show (x.1 + y.1) - 2 * (x.2 + y.2) = (x.1 - 2 * x.2) + (y.1 - 2 * y.2); omega)
      | 2 | _ + 3 => rfl
    proj_formula := fun {i j} b a => match i, j with
      | 0, 0 => Prod.ext (Int.mul_zero b).symm rfl
      | 0, 1 => Prod.ext rfl (by show b * a.1 - 2 * (b * a.2) = b * (a.1 - 2 * a.2)
                                 rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm 2 b, Int.mul_assoc])
      | 0, 2 => rfl
      | 1, 0 => Prod.ext
          (by show -b.2 * a = b.1 * 0 - b.2 * a; simp only [Int.mul_zero, Int.neg_mul]; omega)
          (by show b.1 * a - 2 * (-b.2 * a) = b.1 * a + b.2 * 0 + 2 * (b.2 * a)
              simp only [Int.mul_zero, Int.neg_mul]; omega)
      | 1, 1 => by
        show b.1 * a.2 + -b.2 * a.1 - 2 * (-b.2 * a.2) = b.1 * a.2 - b.2 * (a.1 - 2 * a.2)
        rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, ← Int.mul_assoc, Int.mul_comm b.2 2, Int.mul_assoc]
        omega
      | 2, 0 => by show -b.2 * a = b.1 * 0 - b.2 * a; simp only [Int.mul_zero, Int.neg_mul]; omega
      | 1, 2 | 2, 1 | 2, 2 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _, _ + 3 => rfl
  }
  sq_strict := fun k x => match k with
    | 0 | _ + 3 => rfl
    | 1 | 2 => Int.add_zero x
  sq_exc := fun k _ => match k with
    | 0 | 1 | 2 | _ + 3 => rfl
  mult := 1
  strict_transform_class := rfl
  blowup_h4_inj := fun a₁ a₂ b₁ b₂ h => by
    have h' : (a₁ + 0, 0 + (b₁ - 2 * 0)) = (a₂ + 0, 0 + (b₂ - 2 * 0)) := h
    have h1 : a₁ + 0 = a₂ + 0 := congrArg Prod.fst h'
    have h2 : 0 + (b₁ - 2 * 0) = 0 + (b₂ - 2 * 0) := congrArg Prod.snd h'
    rw [Int.add_zero, Int.add_zero] at h1
    rw [Int.zero_add, Int.zero_add, Int.mul_zero, Int.sub_zero, Int.sub_zero] at h2
    exact ⟨h1, h2⟩

private theorem part3_explicit_counterexample :
    ∃ (D : BlowUpCohomologyData) (α : D.HY1.H 1),
      D.mult = 1 ∧
      D.j1.push α ≠ D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 α)) := by
  refine ⟨blowupDataP3Line, (1 : Int), rfl, ?_⟩
  intro h
  have h2 : (-1 : Int) = (0 : Int) := congrArg Prod.snd h
  omega

end Mo281762Proof

theorem OMA.solution : type_of% @OMA.S_mo_281762.main :=
  ⟨Mo281762Proof.part1_general_obstruction,
   Mo281762Proof.part2_concrete_blowup_geometry,
   Mo281762Proof.part3_explicit_counterexample⟩
