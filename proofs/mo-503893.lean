import OMAStatements.S_mo_503893

/-!
# Proof of MO 503893: Determinant Morphism on Moduli of Vector Bundles as an Albanese Morphism

First-principles proof of all three pillars:
1. Pillar 1: Fiber constancy, surjectivity, and the Albanese universal property of
   `det : M(r, d) -> Pic^d(X)` deduced from the `J[r]`-Galois tensor-twist cover.
2. Pillar 2: Functorial commutative isomorphism square for `M(r, d_1) ~= M(r, d_2)`
   and uniqueness of the Albanese variety up to unique isomorphism.
3. Pillar 3: Concrete non-degenerate rank-2 realization over `Q / Z` (`QModZ`) with
   nontrivial 2-torsion and 2-to-1 Galois cover, plus the abelian-fiber counterexample.
-/

open OMA.S_mo_503893

/-! ### Part 1: Abelian group lemmas and Pillar 1 (Albanese property of `det`) -/

private theorem ab_add_zero (G : AbelianGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add_cancel (G : AbelianGrp) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg_cancel]

private theorem ab_add_neg_cancel_right (G : AbelianGrp) (a b : G.carrier) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, G.add_neg_cancel, ab_add_zero]

private theorem ab_neg_zero (G : AbelianGrp) : G.neg G.zero = G.zero := by
  have h := G.zero_add (G.neg G.zero)
  rw [G.add_neg_cancel] at h
  exact h.symm

private theorem ab_neg_add (G : AbelianGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    calc
      G.add (G.add a b) (G.add (G.neg a) (G.neg b))
          = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
      _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
            rw [← G.add_assoc b (G.neg a), G.add_comm b (G.neg a), G.add_assoc]
      _ = G.add a (G.add (G.neg a) G.zero) := by rw [G.add_neg_cancel]
      _ = G.add a (G.neg a) := by rw [ab_add_zero]
      _ = G.zero := G.add_neg_cancel a
  have h2 := congrArg (G.add (G.neg (G.add a b))) h1
  rw [← G.add_assoc, ab_neg_add_cancel, G.zero_add, ab_add_zero] at h2
  exact h2.symm

private theorem zsmul_add (G : AbelianGrp) (r : Nat) (a b : G.carrier) :
    zsmul G r (G.add a b) = G.add (zsmul G r a) (zsmul G r b) := by
  induction r with
  | zero => exact (G.zero_add G.zero).symm
  | succ k ih =>
    simp only [zsmul]
    rw [ih]
    calc
      G.add (G.add (zsmul G k a) (zsmul G k b)) (G.add a b)
          = G.add (zsmul G k a) (G.add (zsmul G k b) (G.add a b)) := G.add_assoc _ _ _
      _ = G.add (zsmul G k a) (G.add a (G.add (zsmul G k b) b)) := by
            rw [← G.add_assoc (zsmul G k b) a b, G.add_comm (zsmul G k b) a, G.add_assoc]
      _ = G.add (G.add (zsmul G k a) a) (G.add (zsmul G k b) b) := (G.add_assoc _ _ _).symm

private theorem zsmul_neg (G : AbelianGrp) (r : Nat) (a : G.carrier) :
    zsmul G r (G.neg a) = G.neg (zsmul G r a) := by
  induction r with
  | zero => exact (ab_neg_zero G).symm
  | succ k ih =>
    simp only [zsmul]
    rw [ih, ab_neg_add]

private theorem isTorsion_neg (G : AbelianGrp) (r : Nat) {xi : G.carrier}
    (hxi : IsTorsion G r xi) : IsTorsion G r (G.neg xi) := by
  unfold IsTorsion at *
  rw [zsmul_neg, hxi, ab_neg_zero]

private theorem isTorsion_sub_of_zsmul_eq (G : AbelianGrp) (r : Nat) {m1 m2 : G.carrier}
    (heq : zsmul G r m1 = zsmul G r m2) : IsTorsion G r (G.add m2 (G.neg m1)) := by
  unfold IsTorsion
  rw [zsmul_add, zsmul_neg, ← heq, G.add_neg_cancel]

private theorem slice_const (C : VarCat) (D : ModuliDetData C)
    (A : C.Obj) (hA : C.IsAbelian A) (f : C.Hom D.M A)
    (m : D.Jgrp.carrier) (e1 e2 : C.pt D.F) :
    C.eval f (D.cover e1 m) = C.eval f (D.cover e2 m) := by
  rcases D.slice_hom m with ⟨s, hs⟩
  have hconst := C.ratConn_to_abelian_const D.F_ratConn hA (C.comp f s) e1 e2
  rw [C.eval_comp, C.eval_comp, hs e1, hs e2] at hconst
  exact hconst

private theorem fiber_const (C : VarCat) (D : ModuliDetData C)
    (A : C.Obj) (hA : C.IsAbelian A) (f : C.Hom D.M A)
    (x y : C.pt D.M) (hdet : C.eval D.det x = C.eval D.det y) :
    C.eval f x = C.eval f y := by
  rcases D.cover_surj x with ⟨e1, m1, rfl⟩
  rcases D.cover_surj y with ⟨e2, m2, rfl⟩
  rw [D.det_cover, D.det_cover] at hdet
  have hz : zsmul D.Jgrp D.rank m1 = zsmul D.Jgrp D.rank m2 := by
    have h1 := congrArg D.shiftInv hdet
    rw [D.shift_left, D.shift_left] at h1
    exact h1
  let xi := D.Jgrp.add m2 (D.Jgrp.neg m1)
  have hxi : IsTorsion D.Jgrp D.rank xi := isTorsion_sub_of_zsmul_eq D.Jgrp D.rank hz
  have hnegxi : IsTorsion D.Jgrp D.rank (D.Jgrp.neg xi) := isTorsion_neg D.Jgrp D.rank hxi
  have hm2 : D.Jgrp.add m2 (D.Jgrp.neg xi) = m1 := by
    dsimp only [xi]
    rw [ab_neg_add, D.Jgrp.add_comm (D.Jgrp.neg m2), ← D.Jgrp.add_assoc]
    have hcancel : D.Jgrp.add m2 (D.Jgrp.neg m2) = D.Jgrp.zero := D.Jgrp.add_neg_cancel m2
    have hnn : D.Jgrp.neg (D.Jgrp.neg m1) = m1 := by
      have h := D.Jgrp.add_neg_cancel (D.Jgrp.neg m1)
      have h' := congrArg (D.Jgrp.add m1) h
      rw [← D.Jgrp.add_assoc, D.Jgrp.add_neg_cancel, D.Jgrp.zero_add, ab_add_zero] at h'
      exact h'
    rw [hnn, D.Jgrp.add_comm m2 m1, D.Jgrp.add_assoc, hcancel, ab_add_zero]
  have hcov : D.cover (D.twistF (D.Jgrp.neg xi) e2) m1 = D.cover e2 m2 := by
    rw [← hm2]
    exact D.cover_torsion e2 m2 (D.Jgrp.neg xi) hnegxi
  rw [← hcov]
  exact slice_const C D A hA f m1 e1 (D.twistF (D.Jgrp.neg xi) e2)

private theorem det_surj (C : VarCat) (D : ModuliDetData C) (p : C.pt D.P) :
    ∃ x : C.pt D.M, C.eval D.det x = p := by
  rcases D.divisible_r (D.shiftInv p) with ⟨m, hm⟩
  refine ⟨D.cover D.baseFiber m, ?_⟩
  rw [D.det_cover, hm, D.shift_right]

private theorem det_isAlbanese (C : VarCat) (D : ModuliDetData C) :
    IsAlbanese C D.det := by
  refine ⟨D.P_abelian, fun A hA f => ?_⟩
  constructor
  · have hslice : ∀ (m : D.Jgrp.carrier) (e1 e2 : C.pt D.F),
        C.eval f (D.cover e1 m) = C.eval f (D.cover e2 m) :=
      fun m e1 e2 => slice_const C D A hA f m e1 e2
    have htors : ∀ (m xi : D.Jgrp.carrier), IsTorsion D.Jgrp D.rank xi →
        C.eval f (D.cover D.baseFiber (D.Jgrp.add m xi)) = C.eval f (D.cover D.baseFiber m) := by
      intro m xi hxi
      have h1 := D.cover_torsion D.baseFiber m xi hxi
      rw [← h1]
      exact hslice (D.Jgrp.add m xi) D.baseFiber (D.twistF xi D.baseFiber)
    rcases D.descend_isogeny A hA f hslice htors with ⟨g, hg⟩
    refine ⟨g, C.hom_ext (fun x => ?_)⟩
    rcases D.cover_surj x with ⟨e, m, rfl⟩
    rw [C.eval_comp, D.det_cover, hg m]
    exact hslice m D.baseFiber e
  · intro g1 g2 h1 h2
    apply C.hom_ext
    intro p
    rcases det_surj C D p with ⟨x, rfl⟩
    have hx1 : C.eval g1 (C.eval D.det x) = C.eval f x := by
      rw [← C.eval_comp, h1]
    have hx2 : C.eval g2 (C.eval D.det x) = C.eval f x := by
      rw [← C.eval_comp, h2]
    exact hx1.trans hx2.symm

private theorem pillar1 (C : VarCat) (D : ModuliDetData C) :
    (∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A) (x y : C.pt D.M),
      C.eval D.det x = C.eval D.det y → C.eval f x = C.eval f y) ∧
    (∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p) ∧
    IsAlbanese C D.det :=
  ⟨fiber_const C D, det_surj C D, det_isAlbanese C D⟩

/-! ### Part 2: Pillar 2 (Functorial isomorphism square & Albanese uniqueness) -/

private theorem comp_assoc (C : VarCat) {W X Y Z : C.Obj}
    (h : C.Hom Y Z) (g : C.Hom X Y) (f : C.Hom W X) :
    C.comp (C.comp h g) f = C.comp h (C.comp g f) := by
  apply C.hom_ext
  intro x
  rw [C.eval_comp, C.eval_comp, C.eval_comp, C.eval_comp]

private theorem comp_id (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.id X) = f := by
  apply C.hom_ext
  intro x
  rw [C.eval_comp, C.eval_id]

private theorem id_comp (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.id Y) f = f := by
  apply C.hom_ext
  intro x
  rw [C.eval_comp, C.eval_id]

private theorem pillar2_functorial (C : VarCat) {M1 P1 M2 P2 : C.Obj}
    (phi1 : C.Hom M1 P1) (phi2 : C.Hom M2 P2) (Phi1 : C.Hom M1 M2)
    (halb1 : IsAlbanese C phi1) (halb2 : IsAlbanese C phi2) (hiso : IsIso C Phi1) :
    ∃ Phi2 : C.Hom P1 P2,
      C.comp Phi2 phi1 = C.comp phi2 Phi1 ∧
      IsIso C Phi2 ∧
      ∀ Phi2' : C.Hom P1 P2, C.comp Phi2' phi1 = C.comp phi2 Phi1 → Phi2' = Phi2 := by
  rcases hiso with ⟨Psi1, hleft, hright⟩
  rcases (halb1.2 P2 halb2.1 (C.comp phi2 Phi1)) with ⟨⟨Phi2, hPhi2⟩, hPhi2_uniq⟩
  rcases (halb2.2 P1 halb1.1 (C.comp phi1 Psi1)) with ⟨⟨Psi2, hPsi2⟩, _⟩
  have hcomp1 : C.comp (C.comp Psi2 Phi2) phi1 = C.comp (C.id P1) phi1 := by
    rw [comp_assoc, hPhi2, ← comp_assoc, hPsi2, comp_assoc, hleft, comp_id, id_comp]
  have hcomp2 : C.comp (C.comp Phi2 Psi2) phi2 = C.comp (C.id P2) phi2 := by
    rw [comp_assoc, hPsi2, ← comp_assoc, hPhi2, comp_assoc, hright, comp_id, id_comp]
  have h1 : C.comp Psi2 Phi2 = C.id P1 :=
    (halb1.2 P1 halb1.1 phi1).2 _ _ (hcomp1.trans (id_comp C phi1)) (id_comp C phi1)
  have h2 : C.comp Phi2 Psi2 = C.id P2 :=
    (halb2.2 P2 halb2.1 phi2).2 _ _ (hcomp2.trans (id_comp C phi2)) (id_comp C phi2)
  exact ⟨Phi2, hPhi2, ⟨Psi2, h1, h2⟩, fun Phi2' h' => hPhi2_uniq Phi2' Phi2 h' hPhi2⟩

private theorem pillar2_unique (C : VarCat) {M P1 P2 : C.Obj}
    (phi1 : C.Hom M P1) (phi2 : C.Hom M P2)
    (halb1 : IsAlbanese C phi1) (halb2 : IsAlbanese C phi2) :
    ∃ Phi : C.Hom P1 P2,
      C.comp Phi phi1 = phi2 ∧
      IsIso C Phi ∧
      ∀ Phi' : C.Hom P1 P2, C.comp Phi' phi1 = phi2 → Phi' = Phi := by
  have hiso_id : IsIso C (C.id M) := ⟨C.id M, id_comp C (C.id M), id_comp C (C.id M)⟩
  rcases pillar2_functorial C phi1 phi2 (C.id M) halb1 halb2 hiso_id with
    ⟨Phi, hsq, hiso, huniq⟩
  rw [comp_id] at hsq
  exact ⟨Phi, hsq, hiso, fun Phi' h' => huniq Phi' (by rw [comp_id]; exact h')⟩

/-! ### Part 3: Concrete `Q / Z` (`QModZ`) arithmetic & rank-2 realization -/

private theorem qModZ_ext {a b : QModZ} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [QModZ.mk.injEq]; exact h

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  Std.lt_trans h1 h2

private theorem rat_le_trans {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Std.le_trans h1 h2

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases Rat.le_iff_lt_or_eq.mp h1 with hlt | heq
  · exact rat_lt_trans hlt h2
  · rw [heq]; exact h2

private theorem rat_lt_of_not_ge {a b : Rat} (h : ¬ b ≤ a) : a < b := by
  have htot : a ≤ b ∨ b ≤ a := Std.le_total
  rcases htot with hle | hge
  · exact Rat.lt_iff_le_and_not_ge.mpr ⟨hle, h⟩
  · exact False.elim (h hge)

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  rw [Rat.sub_eq_add_neg]
  have h1 : a + (-a) ≤ b + (-a) := Rat.add_le_add_right.mpr h
  rw [Rat.add_neg_cancel] at h1
  exact h1

private theorem rat_sub_lt_one_of_lt_add_one {a b : Rat} (h : b < a + 1) : b - a < 1 := by
  rw [Rat.sub_eq_add_neg]
  have h1 : b + (-a) < (a + 1) + (-a) := Rat.add_lt_add_right.mpr h
  have h2 : (a + 1) + (-a) = 1 := by
    rw [Rat.add_comm a 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rw [h2] at h1
  exact h1

private theorem rat_nat_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) :=
  Rat.natCast_lt_natCast.mpr h

private theorem rat_two_eq : (2 : Rat) = 1 + 1 := by
  change ((1 + 1 : Nat) : Rat) = (1 : Rat) + 1
  exact Rat.natCast_add 1 1

private theorem rat_two_pos : (0 : Rat) < 2 := rat_nat_lt (by decide : 0 < 2)

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := (Rat.ne_of_lt rat_two_pos).symm

private def halfRat : Rat := (2 : Rat)⁻¹

private theorem halfRat_pos : (0 : Rat) < halfRat :=
  Rat.inv_pos.mpr rat_two_pos

private theorem halfRat_nonneg : (0 : Rat) ≤ halfRat :=
  Rat.le_of_lt halfRat_pos

private theorem halfRat_add_self : halfRat + halfRat = 1 := by
  have h1 : halfRat + halfRat = (1 + 1) * halfRat := by
    rw [Rat.add_mul, Rat.one_mul]
  rw [h1, ← rat_two_eq]
  exact Rat.mul_inv_cancel 2 rat_two_ne_zero

private theorem halfRat_lt_one : halfRat < 1 := by
  have h := Rat.add_lt_add_left (c := halfRat).mpr halfRat_pos
  rw [Rat.add_zero, halfRat_add_self] at h
  exact h

private theorem inv_nat_nonneg (n : Nat) (hn : 0 < n) : (0 : Rat) ≤ (n : Rat)⁻¹ :=
  Rat.le_of_lt (Rat.inv_pos.mpr (rat_nat_lt hn))

private theorem inv_nat_lt_one (n : Nat) (hn : 1 < n) : (n : Rat)⁻¹ < 1 := by
  have hpos : (0 : Rat) < (n : Rat) := rat_nat_lt (Nat.lt_trans (by decide : 0 < 1) hn)
  have h1 : (n : Rat)⁻¹ = 1 / (n : Rat) := by rw [Rat.div_def, Rat.one_mul]
  rw [h1, Rat.div_lt_iff hpos, Rat.one_mul]
  exact rat_nat_lt hn

private def fracPart (q : Rat) : QModZ where
  val := q - (q.floor : Rat)
  nonneg := rat_sub_nonneg_of_le (Rat.floor_le q)
  lt_one := by
    have h := Rat.lt_floor_add_one q
    rw [Rat.intCast_add] at h
    exact rat_sub_lt_one_of_lt_add_one h

private theorem fracPart_add_intCast (q : Rat) (k : Int) :
    fracPart (q + (k : Rat)) = fracPart q := by
  apply qModZ_ext
  dsimp only [fracPart]
  rw [Rat.floor_add_intCast, Rat.intCast_add]
  have h : (q + (k : Rat)) - ((q.floor : Rat) + (k : Rat)) = q - (q.floor : Rat) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
      Rat.add_assoc q (k : Rat), ← Rat.add_assoc (k : Rat) (-(q.floor : Rat)),
      Rat.add_comm (k : Rat) (-(q.floor : Rat)), Rat.add_assoc (-(q.floor : Rat)),
      Rat.add_neg_cancel, Rat.add_zero]
  exact h

private theorem floor_of_qModZ (a : QModZ) : a.val.floor = 0 := by
  have hge : (0 : Int) ≤ a.val.floor := Rat.le_floor_iff.mpr a.nonneg
  have hlt : a.val.floor < (1 : Int) := Rat.floor_lt_iff.mpr a.lt_one
  omega

private theorem fracPart_of_qModZ (a : QModZ) : fracPart a.val = a := by
  apply qModZ_ext
  dsimp only [fracPart]
  rw [floor_of_qModZ a, Rat.intCast_zero, rat_sub_zero]

private def qModZZero : QModZ := ⟨0, Rat.le_of_lt (rat_nat_lt (by decide : 0 < 1)) |> fun _ =>
  Rat.le_iff_lt_or_eq.mpr (Or.inr rfl), rat_nat_lt (by decide : 0 < 1)⟩

private def qModZAdd (a b : QModZ) : QModZ := fracPart (a.val + b.val)

private def qModZNeg (a : QModZ) : QModZ := fracPart (-a.val)

private def qModZGrp : AbelianGrp where
  carrier := QModZ
  zero := qModZZero
  add := qModZAdd
  neg := qModZNeg
  add_assoc := fun a b c => by
    dsimp only [qModZAdd]
    have h1 : (fracPart (a.val + b.val)).val + c.val =
        ((a.val + b.val) + c.val) + ((-(a.val + b.val).floor : Int) : Rat) := by
      dsimp only [fracPart]
      rw [Rat.intCast_neg, Rat.sub_eq_add_neg, Rat.add_assoc (a.val + b.val),
        Rat.add_comm (-((a.val + b.val).floor : Rat)) c.val, ← Rat.add_assoc]
    have h2 : a.val + (fracPart (b.val + c.val)).val =
        (a.val + (b.val + c.val)) + ((-(b.val + c.val).floor : Int) : Rat) := by
      dsimp only [fracPart]
      rw [Rat.intCast_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc]
    rw [h1, h2, fracPart_add_intCast, fracPart_add_intCast, Rat.add_assoc]
  zero_add := fun a => by
    dsimp only [qModZAdd, qModZZero]
    rw [Rat.zero_add, fracPart_of_qModZ]
  add_neg_cancel := fun a => by
    dsimp only [qModZAdd, qModZNeg]
    have h1 : a.val + (fracPart (-a.val)).val =
        (0 : Rat) + ((-(-a.val).floor : Int) : Rat) := by
      dsimp only [fracPart]
      rw [Rat.intCast_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_neg_cancel]
    rw [h1, fracPart_add_intCast]
    exact fracPart_of_qModZ qModZZero
  add_comm := fun a b => by
    dsimp only [qModZAdd]
    rw [Rat.add_comm]

private def halfQModZ : QModZ := ⟨halfRat, halfRat_nonneg, halfRat_lt_one⟩

private def thirdQModZ : QModZ := ⟨(3 : Rat)⁻¹, inv_nat_nonneg 3 (by decide), inv_nat_lt_one 3 (by decide)⟩

private def fifthQModZ : QModZ := ⟨(5 : Rat)⁻¹, inv_nat_nonneg 5 (by decide), inv_nat_lt_one 5 (by decide)⟩

private theorem zsmul2_qModZ (m : QModZ) :
    zsmul qModZGrp 2 m = fracPart (m.val + m.val) := by
  have hz : qModZGrp.add qModZGrp.zero m = m := qModZGrp.zero_add m
  change qModZGrp.add (qModZGrp.add qModZGrp.zero m) m = fracPart (m.val + m.val)
  rw [hz]
  rfl

private theorem qModZ_divisible_2 (y : QModZ) :
    ∃ m : QModZ, zsmul qModZGrp 2 m = y := by
  have hm_nonneg : 0 ≤ y.val / 2 := by
    have h := Rat.mul_le_mul_of_nonneg_right y.nonneg halfRat_nonneg
    rw [Rat.zero_mul] at h
    exact h
  have hm_lt : y.val / 2 < 1 := by
    rw [Rat.div_lt_iff rat_two_pos, Rat.one_mul]
    exact rat_lt_trans y.lt_one (rat_nat_lt (by decide : 1 < 2))
  let m : QModZ := ⟨y.val / 2, hm_nonneg, hm_lt⟩
  refine ⟨m, ?_⟩
  rw [zsmul2_qModZ]
  have hsum : m.val + m.val = y.val := by
    dsimp only [m]
    rw [Rat.div_def, ← Rat.mul_add]
    change y.val * (halfRat + halfRat) = y.val
    rw [halfRat_add_self, Rat.mul_one]
  rw [hsum]
  exact fracPart_of_qModZ y

private theorem qModZ_two_torsion_cases (xi : QModZ) (ht : IsTorsion qModZGrp 2 xi) :
    xi = qModZZero ∨ xi = halfQModZ := by
  unfold IsTorsion at ht
  rw [zsmul2_qModZ] at ht
  have hval : (xi.val + xi.val) - ((xi.val + xi.val).floor : Rat) = 0 := congrArg QModZ.val ht
  have heq : xi.val + xi.val = ((xi.val + xi.val).floor : Rat) := by
    have h := congrArg (· + ((xi.val + xi.val).floor : Rat)) hval
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h
    exact h
  have hge0 : 0 ≤ xi.val + xi.val := by
    have h1 : 0 + xi.val ≤ xi.val + xi.val := Rat.add_le_add_right.mpr xi.nonneg
    rw [Rat.zero_add] at h1
    exact rat_le_trans xi.nonneg h1
  have hlt2 : xi.val + xi.val < ((2 : Int) : Rat) := by
    have h1 : xi.val + xi.val < 1 + xi.val := Rat.add_lt_add_right.mpr xi.lt_one
    have h2 : 1 + xi.val < 1 + 1 := Rat.add_lt_add_left.mpr xi.lt_one
    rw [← rat_two_eq] at h2
    exact rat_lt_trans h1 h2
  have hf0 : (0 : Int) ≤ (xi.val + xi.val).floor := Rat.le_floor_iff.mpr hge0
  have hf2 : (xi.val + xi.val).floor < (2 : Int) := Rat.floor_lt_iff.mpr hlt2
  have hcases : (xi.val + xi.val).floor = 0 ∨ (xi.val + xi.val).floor = 1 := by omega
  cases hcases with
  | inl hz =>
    left
    apply qModZ_ext
    rw [hz, Rat.intCast_zero] at heq
    have h2xi : (2 : Rat) * xi.val = 0 := by
      rw [rat_two_eq, Rat.add_mul, Rat.one_mul]
      exact heq
    have h := congrArg (halfRat * ·) h2xi
    dsimp only [halfRat] at h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 rat_two_ne_zero, Rat.one_mul, Rat.mul_zero] at h
    exact h
  | inr ho =>
    right
    apply qModZ_ext
    rw [ho, Rat.intCast_one] at heq
    have h2xi : (2 : Rat) * xi.val = 1 := by
      rw [rat_two_eq, Rat.add_mul, Rat.one_mul]
      exact heq
    have h := congrArg (halfRat * ·) h2xi
    dsimp only [halfRat] at h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 rat_two_ne_zero, Rat.one_mul, Rat.mul_one] at h
    exact h

private theorem halfQModZ_add_half_ge (m : QModZ) :
    decide (halfRat ≤ (qModZAdd m halfQModZ).val) = !decide (halfRat ≤ m.val) := by
  by_cases hm : halfRat ≤ m.val
  · have hge1 : (1 : Rat) ≤ m.val + halfRat := by
      have h := Rat.add_le_add_right (c := halfRat).mpr hm
      rw [halfRat_add_self] at h
      exact h
    have hlt2 : m.val + halfRat < ((2 : Int) : Rat) := by
      have h1 : m.val + halfRat < 1 + halfRat := Rat.add_lt_add_right.mpr m.lt_one
      have h2 : (1 : Rat) + halfRat < 1 + 1 := Rat.add_lt_add_left.mpr halfRat_lt_one
      rw [← rat_two_eq] at h2
      exact rat_lt_trans h1 h2
    have hfl : (m.val + halfRat).floor = 1 := by
      have h1 : (1 : Int) ≤ (m.val + halfRat).floor := Rat.le_floor_iff.mpr hge1
      have h2 : (m.val + halfRat).floor < (2 : Int) := Rat.floor_lt_iff.mpr hlt2
      omega
    have hval : (qModZAdd m halfQModZ).val = m.val - halfRat := by
      dsimp only [qModZAdd, fracPart, halfQModZ]
      rw [hfl, Rat.intCast_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
      have hh : halfRat + (-1 : Rat) = -halfRat := by
        rw [← halfRat_add_self, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hh]
    have hlt : (qModZAdd m halfQModZ).val < halfRat := by
      rw [hval, Rat.sub_eq_add_neg]
      have h := Rat.add_lt_add_right (c := -halfRat).mpr m.lt_one
      have hh : (1 : Rat) + (-halfRat) = halfRat := by
        rw [← halfRat_add_self, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [hh] at h
      exact h
    have hnot : ¬ (halfRat ≤ (qModZAdd m halfQModZ).val) := fun hle =>
      Rat.lt_irrefl (rat_lt_of_le_of_lt hle hlt)
    simp [hm, hnot]
  · have hlt : m.val < halfRat := rat_lt_of_not_ge hm
    have hlt1 : m.val + halfRat < ((1 : Int) : Rat) := by
      have h := Rat.add_lt_add_right (c := halfRat).mpr hlt
      rw [halfRat_add_self] at h
      exact h
    have hge0 : (0 : Rat) ≤ m.val + halfRat := by
      have h := Rat.add_le_add_right (c := halfRat).mpr m.nonneg
      rw [Rat.zero_add] at h
      exact rat_le_trans halfRat_nonneg h
    have hfl : (m.val + halfRat).floor = 0 := by
      have h1 : (0 : Int) ≤ (m.val + halfRat).floor := Rat.le_floor_iff.mpr hge0
      have h2 : (m.val + halfRat).floor < (1 : Int) := Rat.floor_lt_iff.mpr hlt1
      omega
    have hval : (qModZAdd m halfQModZ).val = m.val + halfRat := by
      dsimp only [qModZAdd, fracPart, halfQModZ]
      rw [hfl, Rat.intCast_zero, rat_sub_zero]
    have hge : halfRat ≤ (qModZAdd m halfQModZ).val := by
      rw [hval]
      have h := Rat.add_le_add_right (c := halfRat).mpr m.nonneg
      rw [Rat.zero_add] at h
      exact h
    simp [hm, hge]

private def concretePt : ConcreteObj → Type
  | ConcreteObj.fiber => Bool
  | ConcreteObj.jac => QModZ
  | ConcreteObj.pic _ => QModZ
  | ConcreteObj.mod _ => Bool × QModZ

private def concreteIsAbelian : ConcreteObj → Prop
  | ConcreteObj.fiber => False
  | ConcreteObj.jac => True
  | ConcreteObj.pic _ => True
  | ConcreteObj.mod _ => False

private def concreteIsRatConn : ConcreteObj → Prop
  | ConcreteObj.fiber => True
  | ConcreteObj.jac => False
  | ConcreteObj.pic _ => False
  | ConcreteObj.mod _ => False

private def ValidConcreteHom : (X Y : ConcreteObj) → (concretePt X → concretePt Y) → Prop
  | ConcreteObj.fiber, ConcreteObj.fiber, _ => True
  | ConcreteObj.fiber, ConcreteObj.mod _, f => ∀ b1 b2, (f b1).2 = (f b2).2
  | ConcreteObj.fiber, ConcreteObj.jac, f => ∀ b1 b2, f b1 = f b2
  | ConcreteObj.fiber, ConcreteObj.pic _, f => ∀ b1 b2, f b1 = f b2
  | ConcreteObj.mod _, ConcreteObj.fiber, _ => True
  | ConcreteObj.mod _, ConcreteObj.mod _, f => ∀ b1 b2 p, (f (b1, p)).2 = (f (b2, p)).2
  | ConcreteObj.mod _, ConcreteObj.jac, f => ∀ b1 b2 p, f (b1, p) = f (b2, p)
  | ConcreteObj.mod _, ConcreteObj.pic _, f => ∀ b1 b2 p, f (b1, p) = f (b2, p)
  | ConcreteObj.jac, _, _ => True
  | ConcreteObj.pic _, _, _ => True

private structure ConcreteHom (X Y : ConcreteObj) where
  fn : concretePt X → concretePt Y
  valid : ValidConcreteHom X Y fn

private theorem concrete_comp_valid {X Y Z : ConcreteObj}
    (g : ConcreteHom Y Z) (f : ConcreteHom X Y) :
    ValidConcreteHom X Z (fun x => g.fn (f.fn x)) := by
  match X, Y, Z with
  | ConcreteObj.jac, _, _ => trivial
  | ConcreteObj.pic _, _, _ => trivial
  | ConcreteObj.fiber, _, ConcreteObj.fiber => trivial
  | ConcreteObj.mod _, _, ConcreteObj.fiber => trivial
  | ConcreteObj.fiber, ConcreteObj.fiber, ConcreteObj.mod _ =>
    intro b1 b2; exact g.valid (f.fn b1) (f.fn b2)
  | ConcreteObj.fiber, ConcreteObj.fiber, ConcreteObj.jac =>
    intro b1 b2; exact g.valid (f.fn b1) (f.fn b2)
  | ConcreteObj.fiber, ConcreteObj.fiber, ConcreteObj.pic _ =>
    intro b1 b2; exact g.valid (f.fn b1) (f.fn b2)
  | ConcreteObj.fiber, ConcreteObj.jac, ConcreteObj.mod _ =>
    intro b1 b2; dsimp only; rw [f.valid b1 b2]
  | ConcreteObj.fiber, ConcreteObj.jac, ConcreteObj.jac =>
    intro b1 b2; dsimp only; rw [f.valid b1 b2]
  | ConcreteObj.fiber, ConcreteObj.jac, ConcreteObj.pic _ =>
    intro b1 b2; dsimp only; rw [f.valid b1 b2]
  | ConcreteObj.fiber, ConcreteObj.pic _, ConcreteObj.mod _ =>
    intro b1 b2; dsimp only; rw [f.valid b1 b2]
  | ConcreteObj.fiber, ConcreteObj.pic _, ConcreteObj.jac =>
    intro b1 b2; dsimp only; rw [f.valid b1 b2]
  | ConcreteObj.fiber, ConcreteObj.pic _, ConcreteObj.pic _ =>
    intro b1 b2; dsimp only; rw [f.valid b1 b2]
  | ConcreteObj.fiber, ConcreteObj.mod _, ConcreteObj.mod _ =>
    intro b1 b2; dsimp only
    have h := f.valid b1 b2
    have h2 : f.fn b2 = ((f.fn b2).1, (f.fn b1).2) := Prod.ext rfl h.symm
    rw [h2]; exact g.valid (f.fn b1).1 (f.fn b2).1 (f.fn b1).2
  | ConcreteObj.fiber, ConcreteObj.mod _, ConcreteObj.jac =>
    intro b1 b2; dsimp only
    have h := f.valid b1 b2
    have h2 : f.fn b2 = ((f.fn b2).1, (f.fn b1).2) := Prod.ext rfl h.symm
    rw [h2]; exact g.valid (f.fn b1).1 (f.fn b2).1 (f.fn b1).2
  | ConcreteObj.fiber, ConcreteObj.mod _, ConcreteObj.pic _ =>
    intro b1 b2; dsimp only
    have h := f.valid b1 b2
    have h2 : f.fn b2 = ((f.fn b2).1, (f.fn b1).2) := Prod.ext rfl h.symm
    rw [h2]; exact g.valid (f.fn b1).1 (f.fn b2).1 (f.fn b1).2
  | ConcreteObj.mod _, ConcreteObj.fiber, ConcreteObj.mod _ =>
    intro b1 b2 p; exact g.valid (f.fn (b1, p)) (f.fn (b2, p))
  | ConcreteObj.mod _, ConcreteObj.fiber, ConcreteObj.jac =>
    intro b1 b2 p; exact g.valid (f.fn (b1, p)) (f.fn (b2, p))
  | ConcreteObj.mod _, ConcreteObj.fiber, ConcreteObj.pic _ =>
    intro b1 b2 p; exact g.valid (f.fn (b1, p)) (f.fn (b2, p))
  | ConcreteObj.mod _, ConcreteObj.jac, ConcreteObj.mod _ =>
    intro b1 b2 p; dsimp only; rw [f.valid b1 b2 p]
  | ConcreteObj.mod _, ConcreteObj.jac, ConcreteObj.jac =>
    intro b1 b2 p; dsimp only; rw [f.valid b1 b2 p]
  | ConcreteObj.mod _, ConcreteObj.jac, ConcreteObj.pic _ =>
    intro b1 b2 p; dsimp only; rw [f.valid b1 b2 p]
  | ConcreteObj.mod _, ConcreteObj.pic _, ConcreteObj.mod _ =>
    intro b1 b2 p; dsimp only; rw [f.valid b1 b2 p]
  | ConcreteObj.mod _, ConcreteObj.pic _, ConcreteObj.jac =>
    intro b1 b2 p; dsimp only; rw [f.valid b1 b2 p]
  | ConcreteObj.mod _, ConcreteObj.pic _, ConcreteObj.pic _ =>
    intro b1 b2 p; dsimp only; rw [f.valid b1 b2 p]
  | ConcreteObj.mod _, ConcreteObj.mod _, ConcreteObj.mod _ =>
    intro b1 b2 p; dsimp only
    have h := f.valid b1 b2 p
    have h2 : f.fn (b2, p) = ((f.fn (b2, p)).1, (f.fn (b1, p)).2) := Prod.ext rfl h.symm
    rw [h2]; exact g.valid (f.fn (b1, p)).1 (f.fn (b2, p)).1 (f.fn (b1, p)).2
  | ConcreteObj.mod _, ConcreteObj.mod _, ConcreteObj.jac =>
    intro b1 b2 p; dsimp only
    have h := f.valid b1 b2 p
    have h2 : f.fn (b2, p) = ((f.fn (b2, p)).1, (f.fn (b1, p)).2) := Prod.ext rfl h.symm
    rw [h2]; exact g.valid (f.fn (b1, p)).1 (f.fn (b2, p)).1 (f.fn (b1, p)).2
  | ConcreteObj.mod _, ConcreteObj.mod _, ConcreteObj.pic _ =>
    intro b1 b2 p; dsimp only
    have h := f.valid b1 b2 p
    have h2 : f.fn (b2, p) = ((f.fn (b2, p)).1, (f.fn (b1, p)).2) := Prod.ext rfl h.symm
    rw [h2]; exact g.valid (f.fn (b1, p)).1 (f.fn (b2, p)).1 (f.fn (b1, p)).2

private def concreteVarCat : VarCat where
  Obj := ConcreteObj
  pt := concretePt
  Hom := ConcreteHom
  eval := fun f x => f.fn x
  id := fun X => ⟨fun x => x, by cases X <;> simp [ValidConcreteHom]⟩
  comp := fun g f => ⟨fun x => g.fn (f.fn x), concrete_comp_valid g f⟩
  eval_id := fun _ => rfl
  eval_comp := fun _ _ _ => rfl
  hom_ext := fun {X Y} {f g} h => by
    cases f; cases g; simp only [ConcreteHom.mk.injEq]; funext x; exact h x
  IsAbelian := concreteIsAbelian
  IsRatConn := concreteIsRatConn
  ratConn_to_abelian_const := fun {F A} hF hA f x y => by
    cases F <;> cases A <;> simp [concreteIsRatConn, concreteIsAbelian] at hF hA
    · exact f.valid x y
    · exact f.valid x y

private theorem qModZ_shift_right (offset p : qModZGrp.carrier) :
    qModZGrp.add offset (qModZGrp.add p (qModZGrp.neg offset)) = p := by
  rw [qModZGrp.add_comm offset, qModZGrp.add_assoc, ab_neg_add_cancel, ab_add_zero]

private theorem qModZ_zsmul2_add (m xi : qModZGrp.carrier) (hxi : IsTorsion qModZGrp 2 xi) :
    zsmul qModZGrp 2 (qModZGrp.add m xi) = zsmul qModZGrp 2 m := by
  rw [zsmul_add, hxi, ab_add_zero]

private def mkConcreteModuli (offset : QModZ) : ModuliDetData concreteVarCat where
  rank := 2
  M := ConcreteObj.mod offset
  P := ConcreteObj.pic offset
  F := ConcreteObj.fiber
  J := ConcreteObj.jac
  P_abelian := trivial
  F_ratConn := trivial
  baseFiber := false
  Jgrp := qModZGrp
  J_carrier := rfl
  divisible_r := qModZ_divisible_2
  shift := fun m => qModZAdd offset m
  shiftInv := fun p => qModZAdd p (qModZNeg offset)
  shift_left := fun m => by
    change qModZGrp.add (qModZGrp.add offset m) (qModZGrp.neg offset) = m
    rw [qModZGrp.add_comm offset m]
    exact ab_add_neg_cancel_right qModZGrp m offset
  shift_right := fun p => qModZ_shift_right offset p
  det := ⟨fun x => x.2, fun _ _ _ => rfl⟩
  cover := fun e m => (xor e (decide (halfRat ≤ m.val)), qModZAdd offset (zsmul qModZGrp 2 m))
  cover_surj := fun x => by
    rcases x with ⟨b, p⟩
    rcases qModZ_divisible_2 (qModZAdd p (qModZNeg offset)) with ⟨m, hm⟩
    refine ⟨xor b (decide (halfRat ≤ m.val)), m, ?_⟩
    apply Prod.ext
    · cases b <;> cases decide (halfRat ≤ m.val) <;> rfl
    · rw [hm]
      exact qModZ_shift_right offset p
  det_cover := fun _ _ => rfl
  twistF := fun xi e => if xi.val = 0 then e else !e
  cover_torsion := fun (e : Bool) (m xi : QModZ) hxi => by
    rcases qModZ_two_torsion_cases xi hxi with rfl | rfl
    · have h0 : qModZZero.val = 0 := rfl
      simp only [h0, ↓reduceIte]
      have hm : qModZGrp.add m qModZZero = m := ab_add_zero qModZGrp m
      rw [hm]
    · have hne : halfQModZ.val ≠ 0 := (Rat.ne_of_lt halfRat_pos).symm
      simp only [hne, ↓reduceIte]
      apply Prod.ext
      · exact (congrArg (xor (!e)) (halfQModZ_add_half_ge m)).trans (by cases e <;> cases decide (halfRat ≤ m.val) <;> rfl)
      · exact congrArg (qModZAdd offset) (qModZ_zsmul2_add m halfQModZ hxi)
  slice_hom := fun m => ⟨⟨fun e => (xor e (decide (halfRat ≤ m.val)),
      qModZAdd offset (zsmul qModZGrp 2 m)), fun _ _ => rfl⟩, fun _ => rfl⟩
  descend_isogeny := fun A hA f _ _ => by
    cases A
    · exact False.elim hA
    · refine ⟨⟨fun p => f.fn (false, p), trivial⟩, fun m => ?_⟩
      exact f.valid false (xor false (decide (halfRat ≤ m.val))) _
    · refine ⟨⟨fun p => f.fn (false, p), trivial⟩, fun m => ?_⟩
      exact f.valid false (xor false (decide (halfRat ≤ m.val))) _
    · exact False.elim hA

private theorem pillar3_concrete :
    ∃ (C : VarCat) (hObj : C.Obj = ConcreteObj)
      (d1 d2 : QModZ) (D1 D2 : ModuliDetData C),
      d1 ≠ d2 ∧
      D1.rank = 2 ∧ D2.rank = 2 ∧
      D1.M = hObj.symm ▸ ConcreteObj.mod d1 ∧
      D1.P = hObj.symm ▸ ConcreteObj.pic d1 ∧
      D2.M = hObj.symm ▸ ConcreteObj.mod d2 ∧
      D2.P = hObj.symm ▸ ConcreteObj.pic d2 ∧
      (∃ xi : D1.Jgrp.carrier, xi ≠ D1.Jgrp.zero ∧ IsTorsion D1.Jgrp 2 xi) ∧
      (∃ x1 x2 : C.pt D1.M, x1 ≠ x2 ∧ C.eval D1.det x1 = C.eval D1.det x2) ∧
      (∃ Phi1 : C.Hom D1.M D2.M, IsIso C Phi1) ∧
      IsAlbanese C D1.det ∧ IsAlbanese C D2.det := by
  let D1 := mkConcreteModuli thirdQModZ
  let D2 := mkConcreteModuli fifthQModZ
  refine ⟨concreteVarCat, rfl, thirdQModZ, fifthQModZ, D1, D2, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, det_isAlbanese concreteVarCat D1, det_isAlbanese concreteVarCat D2⟩
  · intro h
    have hv : (3 : Rat)⁻¹ = (5 : Rat)⁻¹ := congrArg QModZ.val h
    have h3ne : (3 : Rat) ≠ 0 := (Rat.ne_of_lt (rat_nat_lt (by decide : 0 < 3))).symm
    have h5ne : (5 : Rat) ≠ 0 := (Rat.ne_of_lt (rat_nat_lt (by decide : 0 < 5))).symm
    have h1 := congrArg (fun z => (3 : Rat) * (z * (5 : Rat))) hv
    rw [Rat.mul_comm (3 : Rat)⁻¹, ← Rat.mul_assoc, Rat.mul_comm (3 : Rat) (5 : Rat),
      Rat.mul_assoc (5 : Rat) (3 : Rat) (3 : Rat)⁻¹, Rat.mul_inv_cancel 3 h3ne, Rat.mul_one,
      Rat.inv_mul_cancel 5 h5ne, Rat.mul_one] at h1
    have h53 : (5 : Nat) = 3 := Rat.natCast_inj.mp h1
    omega
  · refine ⟨halfQModZ, ?_, ?_⟩
    · intro h
      have hv : halfRat = 0 := congrArg QModZ.val h
      exact (Rat.ne_of_lt halfRat_pos).symm hv
    · unfold IsTorsion
      change zsmul qModZGrp 2 halfQModZ = qModZZero
      rw [zsmul2_qModZ]
      change fracPart (halfRat + halfRat) = qModZZero
      rw [halfRat_add_self]
      have h1 : fracPart (0 + ((1 : Int) : Rat)) = fracPart 0 := fracPart_add_intCast 0 1
      rw [Rat.zero_add, Rat.intCast_one] at h1
      rw [h1]
      exact fracPart_of_qModZ qModZZero
  · refine ⟨(false, thirdQModZ), (true, thirdQModZ), ?_, rfl⟩
    intro h
    have hf : false = true := congrArg Prod.fst h
    cases hf
  · let Phi1 : ConcreteHom (ConcreteObj.mod thirdQModZ) (ConcreteObj.mod fifthQModZ) :=
      ⟨fun x => x, fun _ _ _ => rfl⟩
    let Psi1 : ConcreteHom (ConcreteObj.mod fifthQModZ) (ConcreteObj.mod thirdQModZ) :=
      ⟨fun x => x, fun _ _ _ => rfl⟩
    exact ⟨Phi1, ⟨Psi1, rfl, rfl⟩⟩

/-! ### Part 4: Counterexample with abelian fiber (`E x J -> J` is not Albanese) -/

private def prodPt : ProdObj → Type
  | ProdObj.base => Bool
  | ProdObj.total => Bool × Bool

private def prodVarCat : VarCat where
  Obj := ProdObj
  pt := prodPt
  Hom := fun X Y => prodPt X → prodPt Y
  eval := fun f x => f x
  id := fun _ x => x
  comp := fun g f x => g (f x)
  eval_id := fun _ => rfl
  eval_comp := fun _ _ _ => rfl
  hom_ext := fun h => funext h
  IsAbelian := fun _ => True
  IsRatConn := fun _ => False
  ratConn_to_abelian_const := fun hF => False.elim hF

private theorem pillar3_counterexample :
    ∃ (C : VarCat) (hObj : C.Obj = ProdObj)
      (pr2 : C.Hom (hObj.symm ▸ ProdObj.total) (hObj.symm ▸ ProdObj.base)),
      C.IsAbelian (hObj.symm ▸ ProdObj.base) ∧
      ¬ IsAlbanese C pr2 := by
  let pr2 : prodVarCat.Hom ProdObj.total ProdObj.base := fun x => x.2
  refine ⟨prodVarCat, rfl, pr2, trivial, ?_⟩
  intro halb
  let pr1 : prodVarCat.Hom ProdObj.total ProdObj.base := fun x => x.1
  rcases (halb.2 ProdObj.base trivial pr1).1 with ⟨g, hg⟩
  have h1 : g false = false := congrFun hg (false, false)
  have h2 : g false = true := congrFun hg (true, false)
  rw [h1] at h2
  cases h2

theorem OMA.solution : type_of% @OMA.S_mo_503893.main :=
  ⟨pillar1,
   fun C {_ _ _ _} phi1 phi2 Phi1 h1 h2 hi => pillar2_functorial C phi1 phi2 Phi1 h1 h2 hi,
   fun C {_ _ _} phi1 phi2 h1 h2 => pillar2_unique C phi1 phi2 h1 h2,
   ⟨pillar3_concrete, pillar3_counterexample⟩⟩
