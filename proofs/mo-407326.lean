import OMAStatements.S_mo_407326

open OMA.S_mo_407326

/-! ### Abelian group helpers -/

private theorem ab_add_zero (G : AbGroup) (x : G.ty) : G.add x G.zero = x :=
  (G.add_comm x G.zero).trans (G.zero_add x)

private theorem ab_add_right_neg (G : AbGroup) (x : G.ty) : G.add x (G.neg x) = G.zero :=
  (G.add_comm x (G.neg x)).trans (G.add_left_neg x)

private theorem ab_sub_eq_zero {G : AbGroup} {x y : G.ty}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  calc
    x = G.add x G.zero := (ab_add_zero G x).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [G.add_left_neg]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc x (G.neg y) y).symm
    _ = G.add G.zero y := by rw [h]
    _ = y := G.zero_add y

private theorem abHom_neg {G H : AbGroup} (f : AbHom G H) (x : G.ty) :
    f.val (G.neg x) = H.neg (f.val x) := by
  calc
    f.val (G.neg x) = H.add (f.val (G.neg x)) H.zero := (ab_add_zero H _).symm
    _ = H.add (f.val (G.neg x)) (H.add (f.val x) (H.neg (f.val x))) := by
          rw [ab_add_right_neg]
    _ = H.add (H.add (f.val (G.neg x)) (f.val x)) (H.neg (f.val x)) :=
          (H.add_assoc _ _ _).symm
    _ = H.add (f.val (G.add (G.neg x) x)) (H.neg (f.val x)) := by rw [← f.property.2]
    _ = H.add (f.val G.zero) (H.neg (f.val x)) := by rw [G.add_left_neg]
    _ = H.add H.zero (H.neg (f.val x)) := by rw [f.property.1]
    _ = H.neg (f.val x) := H.zero_add _

private theorem abHom_inj_of_ker {G H : AbGroup} (f : AbHom G H)
    (hker : ∀ x, f.val x = H.zero → x = G.zero) :
    ∀ x y, f.val x = f.val y → x = y := by
  intro x y hxy
  apply ab_sub_eq_zero
  apply hker
  rw [f.property.2, abHom_neg, hxy, ab_add_right_neg]

/-! ### Constructive Five Lemma -/

private theorem five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    {f1 : AbHom A1 A2} {f2 : AbHom A2 A3} {f3 : AbHom A3 A4} {f4 : AbHom A4 A5}
    {g1 : AbHom B1 B2} {g2 : AbHom B2 B3} {g3 : AbHom B3 B4} {g4 : AbHom B4 B5}
    {h1 : AbHom A1 B1} {h2 : AbHom A2 B2} {h3 : AbHom A3 B3}
    {h4 : AbHom A4 B4} {h5 : AbHom A5 B5}
    (hA2 : ExactAt f1 f2) (hA3 : ExactAt f2 f3) (hA4 : ExactAt f3 f4)
    (hB2 : ExactAt g1 g2) (hB3 : ExactAt g2 g3) (hB4 : ExactAt g3 g4)
    (c1 : ∀ x, g1.val (h1.val x) = h2.val (f1.val x))
    (c2 : ∀ x, g2.val (h2.val x) = h3.val (f2.val x))
    (c3 : ∀ x, g3.val (h3.val x) = h4.val (f3.val x))
    (c4 : ∀ x, g4.val (h4.val x) = h5.val (f4.val x))
    (iso1 : IsAbIso h1) (iso2 : IsAbIso h2) (iso4 : IsAbIso h4) (iso5 : IsAbIso h5) :
    IsAbIso h3 := by
  constructor
  · apply abHom_inj_of_ker
    intro a3 ha3
    have hf3 : f3.val a3 = A4.zero := by
      apply iso4.1
      rw [← c3 a3, ha3, g3.property.1, h4.property.1]
    rcases hA3.2 a3 hf3 with ⟨a2, rfl⟩
    have hg2 : g2.val (h2.val a2) = B3.zero := (c2 a2).trans ha3
    rcases hB2.2 (h2.val a2) hg2 with ⟨b1, hb1⟩
    rcases iso1.2 b1 with ⟨a1, rfl⟩
    have hf1 : f1.val a1 = a2 := iso2.1 _ _ ((c1 a1).symm.trans hb1)
    rw [← hf1]
    exact hA2.1 a1
  · intro b3
    rcases iso4.2 (g3.val b3) with ⟨a4, ha4⟩
    have hf4 : f4.val a4 = A5.zero := by
      apply iso5.1
      rw [← c4 a4, ha4, hB4.1 b3, h5.property.1]
    rcases hA4.2 a4 hf4 with ⟨a3, rfl⟩
    let b3' := B3.add b3 (B3.neg (h3.val a3))
    have hg3' : g3.val b3' = B4.zero := by
      dsimp only [b3']
      rw [g3.property.2, abHom_neg, c3 a3, ha4, ab_add_right_neg]
    rcases hB3.2 b3' hg3' with ⟨b2, hb2⟩
    rcases iso2.2 b2 with ⟨a2, rfl⟩
    refine ⟨A3.add a3 (f2.val a2), ?_⟩
    rw [h3.property.2, ← c2 a2, hb2]
    dsimp only [b3']
    rw [B3.add_comm b3 (B3.neg (h3.val a3)), ← B3.add_assoc, ab_add_right_neg, B3.zero_add]

/-! ### Transfer of exactness along isomorphisms -/

private theorem exactAt_of_iso
    {A B C A' B' C' : AbGroup}
    {f : AbHom A B} {g : AbHom B C}
    {f' : AbHom A' B'} {g' : AbHom B' C'}
    {hA : AbHom A A'} {hB : AbHom B B'} {hC : AbHom C C'}
    (cf : ∀ a, f'.val (hA.val a) = hB.val (f.val a))
    (cg : ∀ b, g'.val (hB.val b) = hC.val (g.val b))
    (isoA : IsAbIso hA) (isoB : IsAbIso hB) (isoC : IsAbIso hC)
    (hEx : ExactAt f' g') :
    ExactAt f g := by
  constructor
  · intro a
    apply isoC.1
    rw [← cg (f.val a), ← cf a, hEx.1 (hA.val a), hC.property.1]
  · intro b hgb
    have hg' : g'.val (hB.val b) = C'.zero := by
      rw [cg b, hgb, hC.property.1]
    rcases hEx.2 (hB.val b) hg' with ⟨a', ha'⟩
    rcases isoA.2 a' with ⟨a, rfl⟩
    refine ⟨a, isoB.1 _ _ ((cf a).symm.trans ha')⟩

/-! ### Negative witness 2: Moore-type non-exact theory vs exact zero theory -/

private def ZeroAb : AbGroup where
  ty := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

private def zeroHom (G H : AbGroup) : AbHom G H :=
  ⟨fun _ => H.zero, ⟨rfl, fun _ _ => (H.zero_add H.zero).symm⟩⟩

private def idAbHom (G : AbGroup) : AbHom G G :=
  ⟨fun x => x, ⟨rfl, fun _ _ => rfl⟩⟩

private def isCofibNode : FinCW → Bool
  | FinCW.pt => false
  | FinCW.shift _ X => isCofibNode X
  | FinCW.cofib _ _ => true

private def nonExactT : GradedTheory where
  val := fun X _ => if isCofibNode X then Z2Ab else ZeroAb
  shiftMap := fun X _ _ => idAbHom (if isCofibNode X then Z2Ab else ZeroAb)
  shiftMap_iso := fun _ _ _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  cofib_f := fun _ _ _ => zeroHom _ _
  cofib_g := fun _ _ _ => zeroHom _ _
  cofib_d := fun _ _ _ => zeroHom _ _

private def exactZeroU : GradedTheory where
  val := fun _ _ => ZeroAb
  shiftMap := fun _ _ _ => idAbHom ZeroAb
  shiftMap_iso := fun _ _ _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  cofib_f := fun _ _ _ => zeroHom _ _
  cofib_g := fun _ _ _ => zeroHom _ _
  cofib_d := fun _ _ _ => zeroHom _ _

private def zeroComparison : TheoryComparison nonExactT exactZeroU where
  comp := fun _ _ => zeroHom _ _
  comm_shift := fun _ _ _ _ => rfl
  comm_f := fun _ _ _ _ => rfl
  comm_g := fun _ _ _ _ => rfl
  comm_d := fun _ _ _ _ => rfl

theorem OMA.solution : type_of% @OMA.S_mo_407326.main := by
  refine ⟨?p1, ?p2, ?p3, ?p4⟩
  · -- (1) Finite-CW equivalence of Landweber exactness
    intro T U κ hU hpt
    constructor
    · intro hiso X Y n
      refine ⟨?_, ?_, ?_⟩
      · exact exactAt_of_iso (κ.comm_f X Y n) (κ.comm_g X Y n)
          (hiso X n) (hiso Y n) (hiso (FinCW.cofib X Y) n) (hU X Y n).1
      · exact exactAt_of_iso (κ.comm_g X Y n) (κ.comm_d X Y n)
          (hiso Y n) (hiso (FinCW.cofib X Y) n) (hiso X (n - 1)) (hU X Y n).2.1
      · exact exactAt_of_iso (κ.comm_d X Y n) (κ.comm_f X Y (n - 1))
          (hiso (FinCW.cofib X Y) n) (hiso X (n - 1)) (hiso Y (n - 1)) (hU X Y n).2.2
    · intro hT X
      induction X with
      | pt => exact hpt
      | shift k X ih =>
        intro n
        have hTs := T.shiftMap_iso X k n
        have hUs := U.shiftMap_iso X k n
        have hX := ih (n - k)
        constructor
        · intro x y hxy
          apply hTs.1
          apply hX.1
          rw [← κ.comm_shift X k n x, ← κ.comm_shift X k n y, hxy]
        · intro u
          rcases hX.2 ((U.shiftMap X k n).val u) with ⟨tx, htx⟩
          rcases hTs.2 tx with ⟨tsx, rfl⟩
          refine ⟨tsx, hUs.1 _ _ ?_⟩
          rw [κ.comm_shift X k n tsx, htx]
      | cofib X Y ihX ihY =>
        intro n
        exact five_lemma
          (hT X Y n).1 (hT X Y n).2.1 (hT X Y n).2.2
          (hU X Y n).1 (hU X Y n).2.1 (hU X Y n).2.2
          (κ.comm_f X Y n) (κ.comm_g X Y n) (κ.comm_d X Y n) (κ.comm_f X Y (n - 1))
          (ihX n) (ihY n) (ihX (n - 1)) (ihY (n - 1))
  · -- (2) Hovey–Strickland comodule-exactness: Mod2Ab preserves SES with 2-torsion-free quotient
    intro A B C f g ⟨hf_inj, ⟨hgf, hex⟩, hg_surj⟩ hCtf
    refine ⟨?inj, ⟨?comp_zero, ?ker_im⟩, ?surj⟩
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun a1 a2 h => ?_) hxy
      have hrel : Mod2Rel B (f.val a1) (f.val a2) := Quotient.exact h
      rcases hrel with ⟨w, hw⟩
      have hgw2 : C.add (g.val w) (g.val w) = C.zero := by
        rw [← g.property.2, ← hw, g.property.2, abHom_neg, hgf a1, hgf a2]
        have hneg0 : C.neg C.zero = C.zero := by
          have h0 := C.add_left_neg C.zero
          rwa [ab_add_zero] at h0
        rw [hneg0, C.zero_add]
      have hgw : g.val w = C.zero := hCtf (g.val w) hgw2
      rcases hex w hgw with ⟨a, rfl⟩
      apply Quotient.sound
      refine ⟨a, hf_inj _ _ ?_⟩
      rw [f.property.2, abHom_neg, f.property.2]
      exact hw
    · intro x
      refine Quotient.inductionOn x fun a => ?_
      exact congrArg (Quotient.mk (mod2Setoid C)) (hgf a)
    · intro y hy
      refine Quotient.inductionOn y (fun b hb => ?_) hy
      have hrel : Mod2Rel C (g.val b) C.zero := Quotient.exact hb
      rcases hrel with ⟨wc, hwc⟩
      have hneg0 : C.neg C.zero = C.zero := by
        have h0 := C.add_left_neg C.zero
        rwa [ab_add_zero] at h0
      rw [hneg0, ab_add_zero] at hwc
      rcases hg_surj wc with ⟨w, rfl⟩
      have hgb' : g.val (B.add b (B.neg (B.add w w))) = C.zero := by
        rw [g.property.2, abHom_neg, g.property.2, hwc, ab_add_right_neg]
      rcases hex (B.add b (B.neg (B.add w w))) hgb' with ⟨a, ha⟩
      refine ⟨Quotient.mk (mod2Setoid A) a, ?_⟩
      apply Quotient.sound
      refine ⟨B.neg w, ?_⟩
      have hneg_add : B.neg (B.add w w) = B.add (B.neg w) (B.neg w) := by
        have h1 : B.add (B.add (B.neg w) (B.neg w)) (B.add w w) = B.zero := by
          rw [B.add_assoc, ← B.add_assoc (B.neg w) w w, B.add_left_neg, B.zero_add,
              B.add_left_neg]
        calc
          B.neg (B.add w w) = B.add B.zero (B.neg (B.add w w)) := (B.zero_add _).symm
          _ = B.add (B.add (B.add (B.neg w) (B.neg w)) (B.add w w)) (B.neg (B.add w w)) := by
                rw [h1]
          _ = B.add (B.add (B.neg w) (B.neg w)) (B.add (B.add w w) (B.neg (B.add w w))) :=
                B.add_assoc _ _ _
          _ = B.add (B.add (B.neg w) (B.neg w)) B.zero := by rw [ab_add_right_neg]
          _ = B.add (B.neg w) (B.neg w) := ab_add_zero B _
      rw [ha, B.add_comm b (B.neg (B.add w w)), B.add_assoc, ab_add_right_neg, ab_add_zero,
          hneg_add]
    · intro z
      refine Quotient.inductionOn z fun c => ?_
      rcases hg_surj c with ⟨b, rfl⟩
      exact ⟨Quotient.mk (mod2Setoid B) b, rfl⟩
  · -- (3) Negative witness 1: Mod2Ab is NOT flat over ℤ
    let f : AbHom IntAb IntAb :=
      ⟨fun (x : Int) => x + x, ⟨rfl, fun (x y : Int) => by dsimp only [IntAb]; omega⟩⟩
    let g : AbHom IntAb Z2Ab :=
      ⟨fun (x : Int) => decide (x % 2 ≠ 0),
       ⟨rfl, fun (x y : Int) => by
         dsimp only [IntAb, Z2Ab]
         rcases Decidable.em (x % 2 = 0) with hx | hx <;>
         rcases Decidable.em (y % 2 = 0) with hy | hy
         · have hxy : (x + y) % 2 = 0 := by omega
           simp [hx, hy, hxy]
         · have hxy : (x + y) % 2 ≠ 0 := by omega
           simp [hx, hxy]; exact hy
         · have hxy : (x + y) % 2 ≠ 0 := by omega
           simp [hy, hxy]; exact hx
         · have hxy : (x + y) % 2 = 0 := by omega
           simp [hx, hy, hxy]⟩⟩
    refine ⟨f, g, ?ses, ?notses⟩
    · refine ⟨fun (x y : Int) h => by change x + x = y + y at h; change x = y; omega, ⟨?_, ?_⟩, ?_⟩
      · intro (x : Int)
        dsimp only [f, g, Z2Ab]
        have h2 : (x + x) % 2 = 0 := by omega
        simp [h2]
      · intro (y : Int) hy
        dsimp only [g, Z2Ab] at hy
        have hdiv : y % 2 = 0 := by
          rcases Decidable.em (y % 2 = 0) with h0 | h0
          · exact h0
          · exfalso
            have ht : decide (y % 2 ≠ 0) = true := decide_eq_true h0
            rw [ht] at hy
            cases hy
        exact ⟨(y / 2 : Int), by change (y / 2) + (y / 2) = y; omega⟩
      · intro c
        cases c
        · exact ⟨(0 : Int), rfl⟩
        · exact ⟨(1 : Int), rfl⟩
    · rintro ⟨hinj, _, _⟩
      have h01 : (mod2Map f).val (Quotient.mk (mod2Setoid IntAb) (1 : Int)) =
          (mod2Map f).val (Quotient.mk (mod2Setoid IntAb) (0 : Int)) :=
        Quotient.sound ⟨(1 : Int), by dsimp only [f, IntAb]; omega⟩
      have h10 : Quotient.mk (mod2Setoid IntAb) (1 : Int) =
          Quotient.mk (mod2Setoid IntAb) (0 : Int) :=
        hinj _ _ h01
      rcases Quotient.exact h10 with ⟨(w : Int), hw⟩
      dsimp only [IntAb] at hw
      omega
  · -- (4) Negative witness 2: κ_pt iso does NOT imply κ_{cofib pt pt} iso without exactness
    refine ⟨nonExactT, exactZeroU, zeroComparison, ?_, ?_, ?_, ?_⟩
    · intro _ _ _
      exact ⟨⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
             ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
             ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩⟩
    · intro _
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
    · intro hT
      have hex := (hT FinCW.pt FinCW.pt 1).2.1
      rcases hex.2 true rfl with ⟨_, h⟩
      cases h
    · intro hiso
      have hft := hiso.1 false true rfl
      cases hft
