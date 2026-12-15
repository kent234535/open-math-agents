import OMAStatements.S_mo_296247
import Mathlib.Logic.Basic

namespace OMA.S_mo_296247

/-! ## Part 1: Abelian Group & `G`-Module Algebra + Pillar 1 (`delta^2 = 0`) -/

private theorem gmod_add_zero {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (x : M) : m.add x m.zero = x := by
  rw [hm.add_comm, hm.zero_add]

private theorem gmod_add_right_neg {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (x : M) : m.add x (m.neg x) = m.zero := by
  rw [hm.add_comm, hm.add_left_neg]

private theorem gmod_add_left_cancel {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) {x y z : M} (h : m.add x y = m.add x z) : y = z := by
  have h1 := congrArg (m.add (m.neg x)) h
  rw [← hm.add_assoc, ← hm.add_assoc, hm.add_left_neg, hm.zero_add, hm.zero_add] at h1
  exact h1

private theorem gmod_neg_unique {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) {x y : M} (h : m.add x y = m.zero) : y = m.neg x :=
  gmod_add_left_cancel hm (h.trans (gmod_add_right_neg hm x).symm)

private theorem gmod_neg_zero {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) : m.neg m.zero = m.zero :=
  (gmod_neg_unique hm (hm.zero_add m.zero)).symm

private theorem gmod_neg_neg {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (x : M) : m.neg (m.neg x) = x :=
  (gmod_neg_unique hm (hm.add_left_neg x)).symm

private theorem gmod_neg_add {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (x y : M) : m.neg (m.add x y) = m.add (m.neg x) (m.neg y) := by
  symm
  apply gmod_neg_unique hm
  calc m.add (m.add x y) (m.add (m.neg x) (m.neg y))
      = m.add x (m.add y (m.add (m.neg x) (m.neg y))) := hm.add_assoc _ _ _
    _ = m.add x (m.add (m.neg x) (m.add y (m.neg y))) := by
        rw [← hm.add_assoc y (m.neg x), hm.add_comm y (m.neg x), hm.add_assoc]
    _ = m.add x (m.add (m.neg x) m.zero) := by rw [gmod_add_right_neg hm y]
    _ = m.add x (m.neg x) := by rw [gmod_add_zero hm]
    _ = m.zero := gmod_add_right_neg hm x

private theorem gmod_act_zero {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (g : G) : m.act g m.zero = m.zero := by
  apply gmod_add_left_cancel hm (x := m.act g m.zero)
  rw [← hm.act_add, hm.zero_add, gmod_add_zero hm]

private theorem gmod_act_neg {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (g : G) (x : M) : m.act g (m.neg x) = m.neg (m.act g x) := by
  apply gmod_neg_unique hm
  rw [← hm.act_add, gmod_add_right_neg hm, gmod_act_zero hm]

private theorem gmod_act_sub {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (g : G) (x y : M) :
    m.act g (gSub m x y) = gSub m (m.act g x) (m.act g y) := by
  simp only [gSub, hm.act_add, gmod_act_neg hm]

private theorem ghom_zero {G M1 M2 : Type} {grp : GroupData G}
    {m1 : GModuleData G M1} {m2 : GModuleData G M2}
    (hm1 : IsGModule G M1 grp m1) (hm2 : IsGModule G M2 grp m2)
    {f : M1 → M2} (hf : IsGHom m1 m2 f) : f m1.zero = m2.zero := by
  apply gmod_add_left_cancel hm2 (x := f m1.zero)
  rw [← hf.1, hm1.zero_add, gmod_add_zero hm2]

private theorem ghom_neg {G M1 M2 : Type} {grp : GroupData G}
    {m1 : GModuleData G M1} {m2 : GModuleData G M2}
    (hm1 : IsGModule G M1 grp m1) (hm2 : IsGModule G M2 grp m2)
    {f : M1 → M2} (hf : IsGHom m1 m2 f) (x : M1) : f (m1.neg x) = m2.neg (f x) := by
  apply gmod_neg_unique hm2
  rw [← hf.1, gmod_add_right_neg hm1, ghom_zero hm1 hm2 hf]

private theorem ghom_sub {G M1 M2 : Type} {grp : GroupData G}
    {m1 : GModuleData G M1} {m2 : GModuleData G M2}
    (hm1 : IsGModule G M1 grp m1) (hm2 : IsGModule G M2 grp m2)
    {f : M1 → M2} (hf : IsGHom m1 m2 f) (x y : M1) :
    f (gSub m1 x y) = gSub m2 (f x) (f y) := by
  simp only [gSub, hf.1, ghom_neg hm1 hm2 hf]

private theorem gmod_add_cancel_mid {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a b c d : M) :
    m.add (m.add a b) (m.add c d) = m.add (m.add a c) (m.add b d) := by
  rw [hm.add_assoc, ← hm.add_assoc b c d, hm.add_comm b c, hm.add_assoc c b d, ← hm.add_assoc]

private theorem gmod_sub_cancel {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a b : M) :
    m.add (gSub m a b) b = a := by
  simp only [gSub]
  rw [hm.add_assoc, hm.add_left_neg, gmod_add_zero hm]

private theorem gmod_sub_self {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a : M) : gSub m a a = m.zero :=
  gmod_add_right_neg hm a

private theorem gmod_sub_sub_cancel {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a b c : M) :
    m.add (gSub m a b) (gSub m b c) = gSub m a c := by
  simp only [gSub]
  rw [hm.add_assoc, ← hm.add_assoc (m.neg b) b, hm.add_left_neg, hm.zero_add]

private theorem abel_cancel3 {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a b c : M) :
    m.add (gSub m (gSub m a b) (gSub m a c)) (gSub m b c) = m.zero := by
  have h1 : gSub m (gSub m a b) (gSub m a c) = gSub m c b := by
    simp only [gSub, gmod_neg_add hm, gmod_neg_neg hm]
    rw [gmod_add_cancel_mid hm, gmod_add_right_neg hm, hm.zero_add, hm.add_comm]
  rw [h1, gmod_sub_sub_cancel hm, gmod_sub_self hm]

private theorem abel_cancel6 {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a b c d e f : M) :
    gSub m
      (m.add (gSub m (m.add (gSub m a b) c) (m.add (gSub m a d) e)) (m.add (gSub m b d) f))
      (m.add (gSub m c e) f) = m.zero := by
  have h1 : gSub m (m.add (gSub m a b) c) (m.add (gSub m a d) e) =
      m.add (gSub m d b) (gSub m c e) := by
    simp only [gSub, gmod_neg_add hm, gmod_neg_neg hm]
    rw [gmod_add_cancel_mid hm]
    have h2 : m.add (m.add a (m.neg b)) (m.add (m.neg a) d) = m.add d (m.neg b) := by
      rw [gmod_add_cancel_mid hm, gmod_add_right_neg hm, hm.zero_add, hm.add_comm]
    rw [h2]
  rw [h1]
  have h3 : m.add (m.add (gSub m d b) (gSub m c e)) (m.add (gSub m b d) f) =
      m.add (gSub m c e) f := by
    rw [gmod_add_cancel_mid hm, gmod_sub_sub_cancel hm, gmod_sub_self hm, hm.zero_add]
  rw [h3, gmod_sub_self hm]

private theorem abel_cancel10 {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : M) :
    m.add
      (gSub m
        (m.add
          (gSub m
            (gSub m (m.add (gSub m a1 a2) a3) a4)
            (gSub m (m.add (gSub m a1 a5) a6) a7))
          (gSub m (m.add (gSub m a2 a5) a8) a9))
        (gSub m (m.add (gSub m a3 a6) a8) a10))
      (gSub m (m.add (gSub m a4 a7) a9) a10) = m.zero := by
  have hsub4 : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : M,
      gSub m (gSub m (m.add (gSub m x1 x2) x3) x4) (gSub m (m.add (gSub m y1 y2) y3) y4) =
      m.add (m.add (gSub m x1 y1) (gSub m y2 x2)) (m.add (gSub m x3 y3) (gSub m y4 x4)) := by
    intro x1 x2 x3 x4 y1 y2 y3 y4
    simp only [gSub, gmod_neg_add hm, gmod_neg_neg hm]
    calc m.add (m.add (m.add (m.add x1 (m.neg x2)) x3) (m.neg x4))
          (m.add (m.add (m.add (m.neg y1) y2) (m.neg y3)) y4)
        = m.add (m.add (m.add (m.add x1 (m.neg x2)) x3) (m.add (m.add (m.neg y1) y2) (m.neg y3)))
            (m.add (m.neg x4) y4) := gmod_add_cancel_mid hm _ _ _ _
      _ = m.add (m.add (m.add (m.add x1 (m.neg x2)) (m.add (m.neg y1) y2)) (m.add x3 (m.neg y3)))
            (m.add y4 (m.neg x4)) := by
          rw [gmod_add_cancel_mid hm (m.add x1 (m.neg x2)) x3 (m.add (m.neg y1) y2) (m.neg y3),
              hm.add_comm (m.neg x4) y4]
      _ = m.add (m.add (m.add (m.add x1 (m.neg y1)) (m.add y2 (m.neg x2))) (m.add x3 (m.neg y3)))
            (m.add y4 (m.neg x4)) := by
          rw [gmod_add_cancel_mid hm x1 (m.neg x2) (m.neg y1) y2, hm.add_comm (m.neg x2) y2]
      _ = m.add (m.add (m.add x1 (m.neg y1)) (m.add y2 (m.neg x2)))
            (m.add (m.add x3 (m.neg y3)) (m.add y4 (m.neg x4))) := hm.add_assoc _ _ _
  have h1 : gSub m (gSub m (m.add (gSub m a1 a2) a3) a4) (gSub m (m.add (gSub m a1 a5) a6) a7) =
      m.add (gSub m a5 a2) (m.add (gSub m a3 a6) (gSub m a7 a4)) := by
    rw [hsub4, gmod_sub_self hm, hm.zero_add]
  have h2 : gSub m (gSub m (m.add (gSub m a2 a5) a8) a9) (gSub m (m.add (gSub m a3 a6) a8) a10) =
      m.add (m.add (gSub m a2 a3) (gSub m a6 a5)) (gSub m a10 a9) := by
    rw [hsub4, gmod_sub_self hm, hm.zero_add]
  have hre :
      gSub m
        (m.add
          (gSub m (gSub m (m.add (gSub m a1 a2) a3) a4) (gSub m (m.add (gSub m a1 a5) a6) a7))
          (gSub m (m.add (gSub m a2 a5) a8) a9))
        (gSub m (m.add (gSub m a3 a6) a8) a10) =
      m.add
        (gSub m (gSub m (m.add (gSub m a1 a2) a3) a4) (gSub m (m.add (gSub m a1 a5) a6) a7))
        (gSub m (gSub m (m.add (gSub m a2 a5) a8) a9) (gSub m (m.add (gSub m a3 a6) a8) a10)) := by
    simp only [gSub, hm.add_assoc]
  rw [hre, h1, h2]
  have h3 : m.add (m.add (gSub m a5 a2) (m.add (gSub m a3 a6) (gSub m a7 a4)))
      (m.add (m.add (gSub m a2 a3) (gSub m a6 a5)) (gSub m a10 a9)) =
      m.add (gSub m a7 a4) (gSub m a10 a9) := by
    rw [gmod_add_cancel_mid hm]
    have h4 : m.add (gSub m a5 a2) (m.add (gSub m a2 a3) (gSub m a6 a5)) = gSub m a6 a3 := by
      rw [← hm.add_assoc, gmod_sub_sub_cancel hm, hm.add_comm, gmod_sub_sub_cancel hm]
    rw [h4, ← hm.add_assoc, ← hm.add_assoc, hm.add_comm (gSub m a6 a3), gmod_sub_sub_cancel hm,
        gmod_sub_self hm, hm.zero_add]
  rw [h3]
  have h5 : gSub m (m.add (gSub m a4 a7) a9) a10 = m.add (gSub m a4 a7) (gSub m a9 a10) := by
    simp only [gSub, hm.add_assoc]
  rw [h5, gmod_add_cancel_mid hm, gmod_sub_sub_cancel hm, gmod_sub_sub_cancel hm,
      gmod_sub_self hm, gmod_sub_self hm, hm.zero_add]

private theorem barDelta1_barDelta0 {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hm : IsGModule G M grp m) (h : M) (g1 g2 : G) :
    barDelta1 grp m (barDelta0 m h) g1 g2 = m.zero := by
  simp only [barDelta1, barDelta0, gmod_act_sub hm, ← hm.act_mul]
  exact abel_cancel3 hm (m.act (grp.mul g1 g2) h) (m.act g1 h) h

private theorem barDelta2_barDelta1 {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hgrp : IsGroup G grp) (hm : IsGModule G M grp m) (f : G → M) (g1 g2 g3 : G) :
    barDelta2 grp m (barDelta1 grp m f) g1 g2 g3 = m.zero := by
  simp only [barDelta2, barDelta1, hm.act_add, gmod_act_sub hm, ← hm.act_mul, hgrp.mul_assoc]
  exact abel_cancel6 hm
    (m.act (grp.mul g1 g2) (f g3))
    (m.act g1 (f (grp.mul g2 g3)))
    (m.act g1 (f g2))
    (f (grp.mul g1 (grp.mul g2 g3)))
    (f (grp.mul g1 g2))
    (f g1)

private theorem barDelta3_barDelta2 {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    (hgrp : IsGroup G grp) (hm : IsGModule G M grp m) (f : G → G → M) (g1 g2 g3 g4 : G) :
    barDelta3 grp m (barDelta2 grp m f) g1 g2 g3 g4 = m.zero := by
  simp only [barDelta3, barDelta2, hm.act_add, gmod_act_sub hm, ← hm.act_mul, hgrp.mul_assoc]
  exact abel_cancel10 hm
    (m.act (grp.mul g1 g2) (f g3 g4))
    (m.act g1 (f (grp.mul g2 g3) g4))
    (m.act g1 (f g2 (grp.mul g3 g4)))
    (m.act g1 (f g2 g3))
    (f (grp.mul g1 (grp.mul g2 g3)) g4)
    (f (grp.mul g1 g2) (grp.mul g3 g4))
    (f (grp.mul g1 g2) g3)
    (f g1 (grp.mul g2 (grp.mul g3 g4)))
    (f g1 (grp.mul g2 g3))
    (f g1 g2)

/-! ## Part 2: Universal Contracting-Homotopy Comparison & Extraction (Pillar 2) -/

private theorem eps_neg {G : Type} {grp : GroupData G} {R : ResolutionData G}
    (hR : IsContractedResolution G grp R) (x : R.P0) : R.eps (R.m0.neg x) = - R.eps x := by
  have h0 : R.eps R.m0.zero = 0 := by
    have h := hR.eps_add R.m0.zero R.m0.zero
    rw [hR.isMod0.zero_add] at h
    omega
  have h1 := hR.eps_add x (R.m0.neg x)
  rw [gmod_add_right_neg hR.isMod0, h0] at h1
  omega

private theorem eps_sub {G : Type} {grp : GroupData G} {R : ResolutionData G}
    (hR : IsContractedResolution G grp R) (x y : R.P0) : R.eps (gSub R.m0 x y) = R.eps x - R.eps y := by
  simp only [gSub, hR.eps_add, eps_neg hR]
  omega

private theorem d1_barPhi1 {G : Type} {grp : GroupData G} {R : ResolutionData G}
    (hR : IsContractedResolution G grp R) (g1 : G) :
    R.d1 (barPhi1 R g1) = gSub R.m0 (R.m0.act g1 (barPhi0 R)) (barPhi0 R) := by
  unfold barPhi1
  have h := hR.h0 (gSub R.m0 (R.m0.act g1 (barPhi0 R)) (barPhi0 R))
  have heps : R.eps (gSub R.m0 (R.m0.act g1 (barPhi0 R)) (barPhi0 R)) = 0 := by
    rw [eps_sub hR, hR.eps_act]
    omega
  rw [heps, hR.sM1_zero, gmod_add_zero hR.isMod0] at h
  exact h

private theorem d2_barPhi2 {G : Type} {grp : GroupData G} {R : ResolutionData G}
    (hR : IsContractedResolution G grp R) (g1 g2 : G) :
    R.d2 (barPhi2 grp R g1 g2) =
      R.m1.add (gSub R.m1 (R.m1.act g1 (barPhi1 R g2)) (barPhi1 R (grp.mul g1 g2)))
        (barPhi1 R g1) := by
  unfold barPhi2
  let z := R.m1.add (gSub R.m1 (R.m1.act g1 (barPhi1 R g2)) (barPhi1 R (grp.mul g1 g2)))
    (barPhi1 R g1)
  have h := hR.h1 z
  have hd1z : R.d1 z = R.m0.zero := by
    simp only [z, hR.d1_hom.1, ghom_sub hR.isMod1 hR.isMod0 hR.d1_hom, hR.d1_hom.2, d1_barPhi1 hR]
    exact barDelta1_barDelta0 hR.isMod0 (barPhi0 R) g1 g2
  rw [hd1z, hR.s0_zero, gmod_add_zero hR.isMod1] at h
  exact h

private theorem d3_barPhi3 {G : Type} {grp : GroupData G} {R : ResolutionData G}
    (hgrp : IsGroup G grp) (hR : IsContractedResolution G grp R) (g1 g2 g3 : G) :
    R.d3 (barPhi3 grp R g1 g2 g3) =
      gSub R.m2
        (R.m2.add
          (gSub R.m2 (R.m2.act g1 (barPhi2 grp R g2 g3)) (barPhi2 grp R (grp.mul g1 g2) g3))
          (barPhi2 grp R g1 (grp.mul g2 g3)))
        (barPhi2 grp R g1 g2) := by
  unfold barPhi3
  let z := gSub R.m2
    (R.m2.add
      (gSub R.m2 (R.m2.act g1 (barPhi2 grp R g2 g3)) (barPhi2 grp R (grp.mul g1 g2) g3))
      (barPhi2 grp R g1 (grp.mul g2 g3)))
    (barPhi2 grp R g1 g2)
  have h := hR.h2 z
  have hd2z : R.d2 z = R.m1.zero := by
    simp only [z, hR.d2_hom.1, ghom_sub hR.isMod2 hR.isMod1 hR.d2_hom, hR.d2_hom.2, d2_barPhi2 hR]
    exact barDelta2_barDelta1 hgrp hR.isMod1 (barPhi1 R) g1 g2 g3
  rw [hd2z, hR.s1_zero, gmod_add_zero hR.isMod2] at h
  exact h

private theorem extractBar1_cocycle {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R : ResolutionData G} (hm : IsGModule G M grp m) (hR : IsContractedResolution G grp R)
    (c : R.P1 → M) (hc : IsGHom R.m1 m c) (hzc : ∀ x, c (R.d2 x) = m.zero) (g1 g2 : G) :
    barDelta1 grp m (extractBar1 R c) g1 g2 = m.zero := by
  unfold barDelta1 extractBar1
  rw [← hc.2, ← ghom_sub hR.isMod1 hm hc, ← hc.1, ← d2_barPhi2 hR]
  exact hzc (barPhi2 grp R g1 g2)

private theorem extractBar2_cocycle {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R : ResolutionData G} (hgrp : IsGroup G grp) (hm : IsGModule G M grp m)
    (hR : IsContractedResolution G grp R)
    (c : R.P2 → M) (hc : IsGHom R.m2 m c) (hzc : ∀ x, c (R.d3 x) = m.zero) (g1 g2 g3 : G) :
    barDelta2 grp m (extractBar2 grp R c) g1 g2 g3 = m.zero := by
  unfold barDelta2 extractBar2
  rw [← hc.2, ← ghom_sub hR.isMod2 hm hc, ← hc.1, ← ghom_sub hR.isMod2 hm hc, ← d3_barPhi3 hgrp hR]
  exact hzc (barPhi3 grp R g1 g2 g3)

private theorem extractBar3_cocycle {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R : ResolutionData G} (hgrp : IsGroup G grp) (hm : IsGModule G M grp m)
    (hR : IsContractedResolution G grp R)
    (c : R.P3 → M) (hc : IsGHom R.m3 m c) (hzc : ∀ x, c (R.d4 x) = m.zero) (g1 g2 g3 g4 : G) :
    barDelta3 grp m (extractBar3 grp R c) g1 g2 g3 g4 = m.zero := by
  unfold barDelta3 extractBar3
  rw [← hc.2, ← ghom_sub hR.isMod3 hm hc, ← hc.1, ← ghom_sub hR.isMod3 hm hc, ← hc.1]
  let z := R.m3.add
    (gSub R.m3
      (R.m3.add
        (gSub R.m3 (R.m3.act g1 (barPhi3 grp R g2 g3 g4)) (barPhi3 grp R (grp.mul g1 g2) g3 g4))
        (barPhi3 grp R g1 (grp.mul g2 g3) g4))
      (barPhi3 grp R g1 g2 (grp.mul g3 g4)))
    (barPhi3 grp R g1 g2 g3)
  have hd3z : R.d3 z = R.m2.zero := by
    simp only [z, hR.d3_hom.1, ghom_sub hR.isMod3 hR.isMod2 hR.d3_hom, hR.d3_hom.2,
      d3_barPhi3 hgrp hR]
    exact barDelta3_barDelta2 hgrp hR.isMod2 (barPhi2 grp R) g1 g2 g3 g4
  have hh3 := hR.h3 z
  rw [hd3z, hR.s2_zero, gmod_add_zero hR.isMod3] at hh3
  change c z = m.zero
  rw [← hh3]
  exact hzc (R.s3 z)

private theorem extractBar1_coboundary {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R : ResolutionData G} (hm : IsGModule G M grp m) (hR : IsContractedResolution G grp R)
    (b : R.P0 → M) (hb : IsGHom R.m0 m b) (g1 : G) :
    extractBar1 R (fun x => b (R.d1 x)) g1 = barDelta0 m (b (barPhi0 R)) g1 := by
  change b (R.d1 (barPhi1 R g1)) = gSub m (m.act g1 (b (barPhi0 R))) (b (barPhi0 R))
  rw [d1_barPhi1 hR, ghom_sub hR.isMod0 hm hb, hb.2]

private theorem extractBar2_coboundary {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R : ResolutionData G} (hm : IsGModule G M grp m) (hR : IsContractedResolution G grp R)
    (b : R.P1 → M) (hb : IsGHom R.m1 m b) (g1 g2 : G) :
    extractBar2 grp R (fun x => b (R.d2 x)) g1 g2 = barDelta1 grp m (extractBar1 R b) g1 g2 := by
  change b (R.d2 (barPhi2 grp R g1 g2)) = barDelta1 grp m (extractBar1 R b) g1 g2
  unfold barDelta1 extractBar1
  rw [d2_barPhi2 hR, hb.1, ghom_sub hR.isMod1 hm hb, hb.2]

private theorem extractBar3_coboundary {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R : ResolutionData G} (hgrp : IsGroup G grp) (hm : IsGModule G M grp m)
    (hR : IsContractedResolution G grp R)
    (b : R.P2 → M) (hb : IsGHom R.m2 m b) (g1 g2 g3 : G) :
    extractBar3 grp R (fun x => b (R.d3 x)) g1 g2 g3 =
      barDelta2 grp m (extractBar2 grp R b) g1 g2 g3 := by
  change b (R.d3 (barPhi3 grp R g1 g2 g3)) = barDelta2 grp m (extractBar2 grp R b) g1 g2 g3
  unfold barDelta2 extractBar2
  rw [d3_barPhi3 hgrp hR, ghom_sub hR.isMod2 hm hb, hb.1, ghom_sub hR.isMod2 hm hb, hb.2]

private theorem homotopy_independence {G M : Type} {grp : GroupData G} {m : GModuleData G M}
    {R R' : ResolutionData G} (hm : IsGModule G M grp m)
    (hR : IsContractedResolution G grp R) (hR' : IsContractedResolution G grp R')
    (h0 : R'.P0 = R.P0) (h1 : R'.P1 = R.P1) (h2 : R'.P2 = R.P2)
    (heps : ∀ x, R'.eps x = R.eps (h0 ▸ x))
    (hd1 : ∀ x, h0 ▸ R'.d1 x = R.d1 (h1 ▸ x))
    (hd2 : ∀ x, h1 ▸ R'.d2 x = R.d2 (h2 ▸ x))
    (hm0a : ∀ g x, h0 ▸ R'.m0.act g x = R.m0.act g (h0 ▸ x))
    (hm0p : ∀ x y, h0 ▸ R'.m0.add x y = R.m0.add (h0 ▸ x) (h0 ▸ y))
    (hm1a : ∀ g x, h1 ▸ R'.m1.act g x = R.m1.act g (h1 ▸ x))
    (hm1p : ∀ x y, h1 ▸ R'.m1.add x y = R.m1.add (h1 ▸ x) (h1 ▸ y)) :
    (∀ c : R.P1 → M, IsGHom R.m1 m c → (∀ x, c (R.d2 x) = m.zero) →
      ∃ u : M, ∀ g1,
        gSub m (extractBar1 R c g1) (extractBar1 R' (fun y => c (h1 ▸ y)) g1) =
          barDelta0 m u g1) ∧
    (∀ c : R.P2 → M, IsGHom R.m2 m c → (∀ x, c (R.d3 x) = m.zero) →
      ∃ u : G → M, ∀ g1 g2,
        gSub m (extractBar2 grp R c g1 g2) (extractBar2 grp R' (fun y => c (h2 ▸ y)) g1 g2) =
          barDelta1 grp m u g1 g2) := by
  have hm0neg : ∀ x, h0 ▸ R'.m0.neg x = R.m0.neg (h0 ▸ x) := by
    intro x
    apply gmod_neg_unique hR.isMod0
    have hz : h0 ▸ R'.m0.zero = R.m0.zero := by
      apply gmod_add_left_cancel hR.isMod0 (x := h0 ▸ R'.m0.zero)
      rw [← hm0p, hR'.isMod0.zero_add, gmod_add_zero hR.isMod0]
    rw [← hm0p, gmod_add_right_neg hR'.isMod0, hz]
  have hm0sub : ∀ x y, h0 ▸ gSub R'.m0 x y = gSub R.m0 (h0 ▸ x) (h0 ▸ y) := by
    intro x y; simp only [gSub, hm0p, hm0neg]
  have hm1neg : ∀ x, h1 ▸ R'.m1.neg x = R.m1.neg (h1 ▸ x) := by
    intro x
    apply gmod_neg_unique hR.isMod1
    have hz : h1 ▸ R'.m1.zero = R.m1.zero := by
      apply gmod_add_left_cancel hR.isMod1 (x := h1 ▸ R'.m1.zero)
      rw [← hm1p, hR'.isMod1.zero_add, gmod_add_zero hR.isMod1]
    rw [← hm1p, gmod_add_right_neg hR'.isMod1, hz]
  have hm1sub : ∀ x y, h1 ▸ gSub R'.m1 x y = gSub R.m1 (h1 ▸ x) (h1 ▸ y) := by
    intro x y; simp only [gSub, hm1p, hm1neg]
  let v0 : R.P0 := gSub R.m0 (barPhi0 R) (h0 ▸ barPhi0 R')
  have hv0_eps : R.eps v0 = 0 := by
    simp only [v0, eps_sub hR, ← heps, barPhi0]
    rw [hR.eps_sM1, hR'.eps_sM1]
    omega
  have hd1_s0v0 : R.d1 (R.s0 v0) = v0 := by
    have h := hR.h0 v0
    rw [hv0_eps, hR.sM1_zero, gmod_add_zero hR.isMod0] at h
    exact h
  let Δ1 : G → R.P1 := fun g => gSub R.m1 (barPhi1 R g) (h1 ▸ barPhi1 R' g)
  let u1 : G → R.P2 := fun g => R.s1 (gSub R.m1 (Δ1 g) (barDelta0 R.m1 (R.s0 v0) g))
  have hd2_u1 : ∀ g, R.d2 (u1 g) = gSub R.m1 (Δ1 g) (barDelta0 R.m1 (R.s0 v0) g) := by
    intro g
    have h := hR.h1 (gSub R.m1 (Δ1 g) (barDelta0 R.m1 (R.s0 v0) g))
    have hd1_eq : R.d1 (gSub R.m1 (Δ1 g) (barDelta0 R.m1 (R.s0 v0) g)) = R.m0.zero := by
      rw [ghom_sub hR.isMod1 hR.isMod0 hR.d1_hom]
      have hA : R.d1 (Δ1 g) = gSub R.m0 (R.m0.act g v0) v0 := by
        simp only [Δ1, ghom_sub hR.isMod1 hR.isMod0 hR.d1_hom, ← hd1, d1_barPhi1 hR, d1_barPhi1 hR',
          hm0sub, hm0a, v0, gmod_act_sub hR.isMod0]
        simp only [gSub, gmod_neg_add hR.isMod0, gmod_neg_neg hR.isMod0]
        rw [gmod_add_cancel_mid hR.isMod0]
      have hB : R.d1 (barDelta0 R.m1 (R.s0 v0) g) = gSub R.m0 (R.m0.act g v0) v0 := by
        simp only [barDelta0, ghom_sub hR.isMod1 hR.isMod0 hR.d1_hom, hR.d1_hom.2, hd1_s0v0]
      rw [hA, hB, gmod_sub_self hR.isMod0]
    rw [hd1_eq, hR.s0_zero, gmod_add_zero hR.isMod1] at h
    exact h
  constructor
  · intro c hc hzc
    refine ⟨c (R.s0 v0), ?_⟩
    intro g1
    unfold extractBar1
    rw [← ghom_sub hR.isMod1 hm hc]
    have hsplit : Δ1 g1 = R.m1.add (R.d2 (u1 g1)) (barDelta0 R.m1 (R.s0 v0) g1) := by
      rw [hd2_u1 g1, gmod_sub_cancel hR.isMod1]
    change c (Δ1 g1) = barDelta0 m (c (R.s0 v0)) g1
    rw [hsplit, hc.1, hzc (u1 g1), hm.zero_add]
    simp only [barDelta0, ghom_sub hR.isMod1 hm hc, hc.2]
  · intro c hc hzc
    refine ⟨fun g => c (u1 g), ?_⟩
    intro g1 g2
    unfold extractBar2
    rw [← ghom_sub hR.isMod2 hm hc]
    let Δ2 := gSub R.m2 (barPhi2 grp R g1 g2) (h2 ▸ barPhi2 grp R' g1 g2)
    let rhs2 := R.m2.add (gSub R.m2 (R.m2.act g1 (u1 g2)) (u1 (grp.mul g1 g2))) (u1 g1)
    have hd2_eq : R.d2 (gSub R.m2 Δ2 rhs2) = R.m1.zero := by
      rw [ghom_sub hR.isMod2 hR.isMod1 hR.d2_hom]
      have hadd3 : ∀ x1 x2 x3 y1 y2 y3 : R.P1,
          R.m1.add (R.m1.add (R.m1.add x1 x2) x3) (R.m1.add (R.m1.add y1 y2) y3) =
          R.m1.add (R.m1.add (R.m1.add x1 y1) (R.m1.add x2 y2)) (R.m1.add x3 y3) := by
        intro x1 x2 x3 y1 y2 y3
        rw [gmod_add_cancel_mid hR.isMod1 (R.m1.add x1 x2) x3 (R.m1.add y1 y2) y3,
            gmod_add_cancel_mid hR.isMod1 x1 x2 y1 y2]
      have hA : R.d2 Δ2 = barDelta1 grp R.m1 Δ1 g1 g2 := by
        simp only [Δ2, ghom_sub hR.isMod2 hR.isMod1 hR.d2_hom, ← hd2, d2_barPhi2 hR, d2_barPhi2 hR',
          hm1p, hm1sub, hm1a, barDelta1, Δ1, gmod_act_sub hR.isMod1]
        simp only [gSub, gmod_neg_add hR.isMod1, gmod_neg_neg hR.isMod1]
        exact hadd3 _ _ _ _ _ _
      have hB : R.d2 rhs2 = barDelta1 grp R.m1 (fun g => R.d2 (u1 g)) g1 g2 := by
        simp only [rhs2, barDelta1, hR.d2_hom.1, ghom_sub hR.isMod2 hR.isMod1 hR.d2_hom, hR.d2_hom.2]
      have hC : barDelta1 grp R.m1 (fun g => R.d2 (u1 g)) g1 g2 = barDelta1 grp R.m1 Δ1 g1 g2 := by
        have hstep : ∀ g, R.d2 (u1 g) = gSub R.m1 (Δ1 g) (barDelta0 R.m1 (R.s0 v0) g) := hd2_u1
        have hlin : barDelta1 grp R.m1 (fun g => gSub R.m1 (Δ1 g) (barDelta0 R.m1 (R.s0 v0) g)) g1 g2 =
            gSub R.m1 (barDelta1 grp R.m1 Δ1 g1 g2)
              (barDelta1 grp R.m1 (barDelta0 R.m1 (R.s0 v0)) g1 g2) := by
          simp only [barDelta1, gmod_act_sub hR.isMod1]
          simp only [gSub, gmod_neg_add hR.isMod1, gmod_neg_neg hR.isMod1]
          exact (hadd3 _ _ _ _ _ _).symm
        simp only [hstep]
        rw [hlin, barDelta1_barDelta0 hR.isMod1, gSub, gmod_neg_zero hR.isMod1, gmod_add_zero hR.isMod1]
      rw [hA, hB, hC, gmod_sub_self hR.isMod1]
    have hh2 := hR.h2 (gSub R.m2 Δ2 rhs2)
    rw [hd2_eq, hR.s1_zero, gmod_add_zero hR.isMod2] at hh2
    have hsplit : Δ2 = R.m2.add (R.d3 (R.s2 (gSub R.m2 Δ2 rhs2))) rhs2 := by
      rw [hh2, gmod_sub_cancel hR.isMod2]
    change c Δ2 = barDelta1 grp m (fun g => c (u1 g)) g1 g2
    rw [hsplit, hc.1, hzc, hm.zero_add]
    simp only [rhs2, barDelta1, hc.1, ghom_sub hR.isMod2 hm hc, hc.2]

/-! ## Part 3: Generic Free `Z[G]`-Module Machinery -/

private def mkZG {G : Type} [DecidableEq G] (L : List (G × Int)) : ZG G :=
  Quot.mk (@zgEqv G _) L

private theorem zg_ind {G : Type} [DecidableEq G] {P : ZG G → Prop}
    (h : ∀ L : List (G × Int), P (mkZG L)) (u : ZG G) : P u :=
  Quot.ind h u

private theorem p_coeffList_shift {G : Type} [DecidableEq G] (u : List (G × Int)) (x : G) (s : Int) :
    u.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) s = s + coeffList u x := by
  induction u generalizing s with
  | nil => simp [coeffList]
  | cons p t ih =>
    simp only [List.foldl_cons, coeffList]
    rw [ih, ih (if p.1 = x then 0 + p.2 else 0)]
    by_cases h : p.1 = x <;> simp [h] <;> omega

private theorem p_coeffList_cons {G : Type} [DecidableEq G] (p : G × Int) (t : List (G × Int)) (x : G) :
    coeffList (p :: t) x = (if p.1 = x then p.2 else 0) + coeffList t x := by
  simp only [coeffList, List.foldl_cons]
  rw [p_coeffList_shift]
  by_cases h : p.1 = x <;> simp [h, coeffList]

private theorem p_coeffList_single {G : Type} [DecidableEq G] (a : G) (c : Int) (x : G) :
    coeffList [(a, c)] x = if a = x then c else 0 := by
  rw [p_coeffList_cons]
  simp [coeffList]

private theorem p_coeffList_append {G : Type} [DecidableEq G] (u v : List (G × Int)) (x : G) :
    coeffList (u ++ v) x = coeffList u x + coeffList v x := by
  induction u with
  | nil => simp [coeffList]
  | cons p t ih => simp only [List.cons_append, p_coeffList_cons, ih]; omega

private theorem p_coeffList_scale {G : Type} [DecidableEq G] (c : Int) (u : List (G × Int)) (x : G) :
    coeffList (u.map (fun q => (q.1, c * q.2))) x = c * coeffList u x := by
  induction u with
  | nil => simp [coeffList]
  | cons q t ih =>
    simp only [List.map_cons, p_coeffList_cons, ih]
    by_cases h : q.1 = x <;> simp [h, Int.mul_add]

private theorem p_evalList_shift {G : Type} (phi : G → Int) (u : List (G × Int)) (s : Int) :
    u.foldl (fun acc p => acc + p.2 * phi p.1) s = s + evalList phi u := by
  induction u generalizing s with
  | nil => simp [evalList]
  | cons p t ih =>
    simp only [List.foldl_cons, evalList]
    rw [ih, ih (0 + p.2 * phi p.1)]
    omega

private theorem p_evalList_cons {G : Type} (phi : G → Int) (p : G × Int) (t : List (G × Int)) :
    evalList phi (p :: t) = p.2 * phi p.1 + evalList phi t := by
  simp only [evalList, List.foldl_cons]
  rw [p_evalList_shift]
  simp [evalList]

private theorem p_evalList_single {G : Type} (phi : G → Int) (a : G) (c : Int) :
    evalList phi [(a, c)] = c * phi a := by
  rw [p_evalList_cons]
  simp [evalList]

private theorem p_evalList_append {G : Type} (phi : G → Int) (u v : List (G × Int)) :
    evalList phi (u ++ v) = evalList phi u + evalList phi v := by
  induction u with
  | nil => simp [evalList]
  | cons p t ih => simp only [List.cons_append, p_evalList_cons, ih]; omega

private theorem p_evalList_scale {G : Type} (phi : G → Int) (c : Int) (u : List (G × Int)) :
    evalList phi (u.map (fun q => (q.1, c * q.2))) = c * evalList phi u := by
  induction u with
  | nil => simp [evalList]
  | cons q t ih =>
    simp only [List.map_cons, p_evalList_cons, ih, Int.mul_assoc, Int.mul_add]

private theorem p_evalList_linExtList {G H : Type} (phi : H → Int)
    (F : G → List (H × Int)) (u : List (G × Int)) :
    evalList phi (linExtList F u) = evalList (fun g => evalList phi (F g)) u := by
  induction u with
  | nil => simp [linExtList, evalList]
  | cons p t ih =>
    simp only [linExtList, List.flatMap_cons, p_evalList_append, p_evalList_scale, p_evalList_cons]
    rw [← ih]; rfl

private theorem p_coeffList_linExtList {G H : Type} [DecidableEq H]
    (F : G → List (H × Int)) (u : List (G × Int)) (h : H) :
    coeffList (linExtList F u) h = evalList (fun g => coeffList (F g) h) u := by
  induction u with
  | nil => simp [linExtList, coeffList, evalList]
  | cons p t ih =>
    simp only [linExtList, List.flatMap_cons, p_coeffList_append, p_coeffList_scale, p_evalList_cons]
    rw [← ih]; rfl

private theorem p_linExtList_append {G H : Type} (F : G → List (H × Int))
    (u v : List (G × Int)) :
    linExtList F (u ++ v) = linExtList F u ++ linExtList F v := by
  simp only [linExtList, List.flatMap_append]

private theorem zgLinExt_add {G H : Type} [DecidableEq G] [DecidableEq H]
    (F : G → List (H × Int)) (u v : ZG G) :
    zgLinExt F (zgAdd u v) = zgAdd (zgLinExt F u) (zgLinExt F v) := by
  revert u v; refine zg_ind fun a => zg_ind fun b => ?_
  exact congrArg (Quot.mk (@zgEqv H _)) (p_linExtList_append F a b)

private theorem zgLinExt_comp {G H K : Type} [DecidableEq G] [DecidableEq H] [DecidableEq K]
    (F2 : H → List (K × Int)) (F1 : G → List (H × Int)) (u : ZG G) :
    zgLinExt F2 (zgLinExt F1 u) = zgLinExt (fun g => linExtList F2 (F1 g)) u := by
  revert u; refine zg_ind fun a => ?_
  apply Quot.sound
  intro k
  simp only [p_coeffList_linExtList, p_evalList_linExtList]

private theorem zgLinExt_eq {G H : Type} [DecidableEq G] [DecidableEq H]
    {F1 F2 : G → List (H × Int)} (h : ∀ g x, coeffList (F1 g) x = coeffList (F2 g) x) (u : ZG G) :
    zgLinExt F1 u = zgLinExt F2 u := by
  revert u; refine zg_ind fun a => ?_
  apply Quot.sound
  intro x
  simp only [p_coeffList_linExtList]
  induction a with
  | nil => rfl
  | cons p t ih => simp only [p_evalList_cons, h p.1 x, ih]

private theorem zgLinExt_id {G : Type} [DecidableEq G] (u : ZG G) :
    zgLinExt (fun g => [(g, 1)]) u = u := by
  revert u; refine zg_ind fun a => ?_
  apply Quot.sound
  intro x
  rw [p_coeffList_linExtList]
  induction a with
  | nil => simp [evalList, coeffList]
  | cons p t ih =>
    rw [p_evalList_cons, p_coeffList_single, p_coeffList_cons, ih]
    by_cases h : p.1 = x <;> simp [h]

private theorem zgLinExt_nil {G H : Type} [DecidableEq G] [DecidableEq H] (u : ZG G) :
    zgLinExt (fun _ : G => ([] : List (H × Int))) u = zgZero := by
  revert u; refine zg_ind fun L => ?_
  apply Quot.sound; intro x
  rw [p_coeffList_linExtList]
  induction L with
  | nil => rfl
  | cons q t ih =>
    rw [p_evalList_cons, ih]
    simp [coeffList]

private theorem zgAdd_linExt {G H : Type} [DecidableEq G] [DecidableEq H]
    (F1 F2 : G → List (H × Int)) (u : ZG G) :
    zgAdd (zgLinExt F1 u) (zgLinExt F2 u) = zgLinExt (fun g => F1 g ++ F2 g) u := by
  revert u; refine zg_ind fun a => ?_
  apply Quot.sound
  intro x
  rw [p_coeffList_append, p_coeffList_linExtList, p_coeffList_linExtList, p_coeffList_linExtList]
  induction a with
  | nil => simp [evalList]
  | cons p t ih =>
    rw [p_evalList_cons, p_evalList_cons, p_evalList_cons, p_coeffList_append, Int.mul_add, ← ih]
    omega

private theorem zgEval_mkZG {G : Type} [DecidableEq G] (phi : G → Int) (L : List (G × Int)) :
    zgEval phi (mkZG L) = evalList phi L := rfl

private theorem zgEval_add {G : Type} [DecidableEq G] (phi : G → Int) (u v : ZG G) :
    zgEval phi (zgAdd u v) = zgEval phi u + zgEval phi v := by
  revert u v; refine zg_ind fun a => zg_ind fun b => ?_
  exact p_evalList_append phi a b

private theorem zgEval_linExt {G H : Type} [DecidableEq G] [DecidableEq H]
    (phi : H → Int) (F : G → List (H × Int)) (u : ZG G) :
    zgEval phi (zgLinExt F u) = zgEval (fun g => evalList phi (F g)) u := by
  revert u; refine zg_ind fun a => ?_
  exact p_evalList_linExtList phi F a

private theorem isGModule_zg {G : Type} [DecidableEq G] (grp : GroupData G) (hgrp : IsGroup G grp) :
    IsGModule G (ZG G) grp (zgModuleData grp) where
  add_assoc u v w := by
    revert u v w; refine zg_ind fun a => zg_ind fun b => zg_ind fun c => ?_
    apply Quot.sound; intro x
    simp only [p_coeffList_append]; omega
  add_comm u v := by
    revert u v; refine zg_ind fun a => zg_ind fun b => ?_
    apply Quot.sound; intro x
    simp only [p_coeffList_append]; omega
  zero_add u := by
    revert u; refine zg_ind fun a => ?_
    rfl
  add_left_neg u := by
    revert u; refine zg_ind fun a => ?_
    apply Quot.sound; intro x
    rw [p_coeffList_append, p_coeffList_linExtList]
    induction a with
    | nil => simp [evalList, coeffList]
    | cons p t ih =>
      rw [p_evalList_cons, p_coeffList_single, p_coeffList_cons]
      by_cases h : p.1 = x <;> simp [h] <;> omega
  act_one u := by
    change zgLinExt (fun h => [(grp.mul grp.one h, 1)]) u = u
    rw [zgLinExt_eq (F2 := fun h => [(h, 1)]) (fun h x => by rw [hgrp.one_mul])]
    exact zgLinExt_id u
  act_mul g h u := by
    change zgLinExt (fun k => [(grp.mul (grp.mul g h) k, 1)]) u =
      zgLinExt (fun k => [(grp.mul g k, 1)]) (zgLinExt (fun k => [(grp.mul h k, 1)]) u)
    rw [zgLinExt_comp]
    apply zgLinExt_eq
    intro k x
    simp [linExtList, hgrp.mul_assoc]
  act_add g u v := zgLinExt_add _ u v

private theorem isGModule_prod {G M1 M2 : Type} {grp : GroupData G}
    {m1 : GModuleData G M1} {m2 : GModuleData G M2}
    (h1 : IsGModule G M1 grp m1) (h2 : IsGModule G M2 grp m2) :
    IsGModule G (M1 × M2) grp (prodModuleData m1 m2) where
  add_assoc a b c := Prod.ext (h1.add_assoc a.1 b.1 c.1) (h2.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (h1.add_comm a.1 b.1) (h2.add_comm a.2 b.2)
  zero_add a := Prod.ext (h1.zero_add a.1) (h2.zero_add a.2)
  add_left_neg a := Prod.ext (h1.add_left_neg a.1) (h2.add_left_neg a.2)
  act_one a := Prod.ext (h1.act_one a.1) (h2.act_one a.2)
  act_mul g h a := Prod.ext (h1.act_mul g h a.1) (h2.act_mul g h a.2)
  act_add g a b := Prod.ext (h1.act_add g a.1 b.1) (h2.act_add g a.2 b.2)

private theorem isGModule_unit {G : Type} (grp : GroupData G) :
    IsGModule G Unit grp (unitModuleData G) where
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

/-! ## Part 4: Integer Sign Helpers & Pillar 3 (Klein Bottle Crystal Group `pg`) -/

private theorem intSgn_zero : intSgn 0 = 1 := rfl

private theorem intSgn_add (x y : Int) : intSgn (x + y) = intSgn x * intSgn y := by
  unfold intSgn
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    (have hxy : (x + y) % 2 = (x % 2 + y % 2) % 2 := by omega) <;>
    simp [hx, hy, hxy]

private theorem intSgn_neg (x : Int) : intSgn (-x) = intSgn x := by
  unfold intSgn
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx | hx <;>
    (have hnx : (-x) % 2 = x % 2 := by omega) <;>
    simp [hx, hnx]

private theorem intSgn_sq (x : Int) : intSgn x * intSgn x = 1 := by
  unfold intSgn
  by_cases h : x % 2 = 0 <;> simp [h]

private theorem pg_isGroup : IsGroup Pg pgGroup where
  mul_assoc a b c := by
    simp only [pgGroup, Prod.mk.injEq]
    constructor
    · omega
    · rw [intSgn_add, Int.mul_add, Int.mul_assoc,
          ← Int.mul_assoc (intSgn c.1) (intSgn b.1), Int.mul_comm (intSgn c.1) (intSgn b.1),
          Int.mul_assoc, Int.add_assoc]
  one_mul a := by
    cases a; simp [pgGroup]
  mul_one a := by
    cases a; simp [pgGroup, intSgn_zero]
  mul_left_inv a := by
    simp only [pgGroup, Prod.mk.injEq]
    constructor
    · omega
    · rw [Int.mul_neg, ← Int.mul_assoc, intSgn_sq, Int.one_mul]
      omega

private theorem pgSgnMod_isGModule : IsGModule Pg Int pgGroup pgSgnMod where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg x := Int.add_left_neg x
  act_one x := by simp [pgSgnMod, pgGroup, intSgn_zero]
  act_mul g h x := by simp [pgSgnMod, pgGroup, intSgn_add, Int.mul_assoc]
  act_add g x y := by simp [pgSgnMod, Int.mul_add]

private theorem coeffList_map_range (n : Nat) (f : Nat → Pg) (c : Int)
    (hinj : ∀ i j, f i = f j → i = j) (x : Pg) :
    coeffList ((List.range n).map (fun i => (f i, c))) x =
      if ∃ i, i < n ∧ f i = x then c else 0 := by
  induction n with
  | zero => simp [coeffList]
  | succ k ih =>
    rw [List.range_succ, List.map_append, p_coeffList_append, ih]
    simp only [List.map_cons, List.map_nil]
    rw [p_coeffList_single]
    by_cases hfk : f k = x
    · have hno : ¬ ∃ i, i < k ∧ f i = x := by
        rintro ⟨i, hi, hfi⟩
        have := hinj i k (hfi.trans hfk.symm)
        omega
      have hyes : ∃ i, i < k + 1 ∧ f i = x := ⟨k, by omega, hfk⟩
      simp [hfk, hno, hyes]
    · have heq : (∃ i, i < k + 1 ∧ f i = x) ↔ (∃ i, i < k ∧ f i = x) := by
        constructor
        · rintro ⟨i, hi, hfi⟩
          have hne : i ≠ k := fun he => hfk (he ▸ hfi)
          exact ⟨i, by omega, hfi⟩
        · rintro ⟨i, hi, hfi⟩; exact ⟨i, by omega, hfi⟩
      by_cases h : ∃ i, i < k ∧ f i = x
      · simp [hfk, h, heq.mpr h]
      · simp [hfk, h, mt heq.mp h]

private theorem coeffList_pgRangeA (x : Int) (p : Pg) :
    coeffList (pgRangeA x) p =
      if p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < x then 1
      else if p.2 = 0 ∧ x ≤ p.1 ∧ p.1 < 0 then -1
      else 0 := by
  cases x with
  | ofNat n =>
    unfold pgRangeA
    rw [coeffList_map_range n (fun i => (Int.ofNat i, 0)) 1
      (fun i j h => by injection h with h1; exact Int.ofNat.inj h1)]
    change (if ∃ i, i < n ∧ ((i : Int), (0 : Int)) = p then (1 : Int) else 0) =
      if p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < (n : Int) then 1
      else if p.2 = 0 ∧ (n : Int) ≤ p.1 ∧ p.1 < 0 then -1 else 0
    by_cases h : p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < (n : Int)
    · have hex : ∃ i, i < n ∧ ((i : Int), (0 : Int)) = p :=
        ⟨p.1.toNat, by omega, Prod.ext (by omega) h.1.symm⟩
      rw [if_pos hex, if_pos h]
    · have hnex : ¬ ∃ i, i < n ∧ ((i : Int), (0 : Int)) = p := by
        rintro ⟨i, hi, heq⟩
        apply h; cases heq; exact ⟨rfl, by omega, by omega⟩
      have h2 : ¬ (p.2 = 0 ∧ (n : Int) ≤ p.1 ∧ p.1 < 0) := by omega
      rw [if_neg hnex, if_neg h, if_neg h2]
  | negSucc n =>
    unfold pgRangeA
    rw [coeffList_map_range (n + 1) (fun i => (Int.negSucc i, 0)) (-1)
      (fun i j h => by injection h with h1; exact Int.negSucc.inj h1)]
    have h1 : ¬ (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < Int.negSucc n) := by omega
    by_cases h2 : p.2 = 0 ∧ Int.negSucc n ≤ p.1 ∧ p.1 < 0
    · have hex : ∃ i, i < n + 1 ∧ (Int.negSucc i, (0 : Int)) = p :=
        ⟨(-1 - p.1).toNat, by omega, Prod.ext (by omega) h2.1.symm⟩
      rw [if_pos hex, if_neg h1, if_pos h2]
    · have hnex : ¬ ∃ i, i < n + 1 ∧ (Int.negSucc i, (0 : Int)) = p := by
        rintro ⟨i, hi, heq⟩
        apply h2; cases heq; exact ⟨rfl, by omega, by omega⟩
      rw [if_neg hnex, if_neg h1, if_neg h2]

private theorem coeffList_pgRangeB (x y : Int) (p : Pg) :
    coeffList (pgRangeB x y) p =
      if p.1 = x ∧ 0 ≤ p.2 ∧ p.2 < y then 1
      else if p.1 = x ∧ y ≤ p.2 ∧ p.2 < 0 then -1
      else 0 := by
  cases y with
  | ofNat n =>
    unfold pgRangeB
    rw [coeffList_map_range n (fun j => (x, Int.ofNat j)) 1
      (fun i j h => by injection h with _ h2; exact Int.ofNat.inj h2)]
    change (if ∃ j, j < n ∧ (x, (j : Int)) = p then (1 : Int) else 0) =
      if p.1 = x ∧ 0 ≤ p.2 ∧ p.2 < (n : Int) then 1
      else if p.1 = x ∧ (n : Int) ≤ p.2 ∧ p.2 < 0 then -1 else 0
    by_cases h : p.1 = x ∧ 0 ≤ p.2 ∧ p.2 < (n : Int)
    · have hex : ∃ j, j < n ∧ (x, (j : Int)) = p :=
        ⟨p.2.toNat, by omega, Prod.ext h.1.symm (by omega)⟩
      rw [if_pos hex, if_pos h]
    · have hnex : ¬ ∃ j, j < n ∧ (x, (j : Int)) = p := by
        rintro ⟨j, hj, heq⟩
        apply h; cases heq; exact ⟨rfl, by omega, by omega⟩
      have h2 : ¬ (p.1 = x ∧ (n : Int) ≤ p.2 ∧ p.2 < 0) := by omega
      rw [if_neg hnex, if_neg h, if_neg h2]
  | negSucc n =>
    unfold pgRangeB
    rw [coeffList_map_range (n + 1) (fun j => (x, Int.negSucc j)) (-1)
      (fun i j h => by injection h with _ h2; exact Int.negSucc.inj h2)]
    have h1 : ¬ (p.1 = x ∧ 0 ≤ p.2 ∧ p.2 < Int.negSucc n) := by omega
    by_cases h2 : p.1 = x ∧ Int.negSucc n ≤ p.2 ∧ p.2 < 0
    · have hex : ∃ j, j < n + 1 ∧ (x, Int.negSucc j) = p :=
        ⟨(-1 - p.2).toNat, by omega, Prod.ext h2.1.symm (by omega)⟩
      rw [if_pos hex, if_neg h1, if_pos h2]
    · have hnex : ¬ ∃ j, j < n + 1 ∧ (x, Int.negSucc j) = p := by
        rintro ⟨j, hj, heq⟩
        apply h2; cases heq; exact ⟨rfl, by omega, by omega⟩
      rw [if_neg hnex, if_neg h1, if_neg h2]

private theorem evalList_pgRangeA_const (c : Int) (x : Int) :
    evalList (fun _ => c) (pgRangeA x) = x * c := by
  have hmap : ∀ (n : Nat) (f : Nat → Pg) (w : Int),
      evalList (fun _ => c) ((List.range n).map (fun i => (f i, w))) = (n : Int) * (w * c) := by
    intro n f w
    induction n with
    | zero => simp [evalList]
    | succ k ih =>
      rw [List.range_succ, List.map_append, p_evalList_append, ih]
      simp only [List.map_cons, List.map_nil]
      rw [p_evalList_single, Int.natCast_succ, Int.add_mul, Int.one_mul]
  cases x with
  | ofNat n =>
    unfold pgRangeA
    rw [hmap, Int.one_mul]; rfl
  | negSucc n =>
    unfold pgRangeA
    rw [hmap]
    change ((n + 1 : Nat) : Int) * (-1 * c) = Int.negSucc n * c
    have hns : Int.negSucc n = - ((n + 1 : Nat) : Int) := by omega
    rw [hns, Int.neg_one_mul, Int.mul_neg, Int.neg_mul]

private theorem evalList_pgRangeB_sgn (x y : Int) :
    evalList (fun g => intSgn g.1) (pgRangeB x y) = y * intSgn x := by
  have hmap : ∀ (n : Nat) (f : Nat → Int) (w : Int),
      evalList (fun g => intSgn g.1) ((List.range n).map (fun j => ((x, f j), w))) =
        (n : Int) * (w * intSgn x) := by
    intro n f w
    induction n with
    | zero => simp [evalList]
    | succ k ih =>
      rw [List.range_succ, List.map_append, p_evalList_append, ih]
      simp only [List.map_cons, List.map_nil]
      rw [p_evalList_single, Int.natCast_succ, Int.add_mul, Int.one_mul]
  cases y with
  | ofNat n =>
    unfold pgRangeB
    rw [hmap, Int.one_mul]; rfl
  | negSucc n =>
    unfold pgRangeB
    rw [hmap]
    change ((n + 1 : Nat) : Int) * (-1 * intSgn x) = Int.negSucc n * intSgn x
    have hns : Int.negSucc n = - ((n + 1 : Nat) : Int) := by omega
    rw [hns, Int.neg_one_mul, Int.mul_neg, Int.neg_mul]

private theorem evalList_map_range_eq {G : Type} (n : Nat) (f : Nat → G) (w : Int) (phi : G → Int)
    (h : ∀ i, i < n → phi (f i) = 0) :
    evalList phi ((List.range n).map (fun i => (f i, w))) = 0 := by
  induction n with
  | zero => simp [evalList]
  | succ k ih =>
    rw [List.range_succ, List.map_append, p_evalList_append, ih (fun i hi => h i (by omega))]
    simp only [List.map_cons, List.map_nil]
    rw [p_evalList_single, h k (by omega)]
    omega

private theorem coeffList_linExt_pgStep (F : Pg → List (Pg × Int)) (a : Pg) (x : Pg) :
    coeffList (linExtList (fun h => [(pgGroup.mul h a, 1), (h, -1)]) (F x)) =
      fun p => coeffList (F x) (pgGroup.mul p (pgGroup.inv a)) - coeffList (F x) p := by
  funext p
  rw [p_coeffList_linExtList]
  have hcond : ∀ h : Pg,
      coeffList [(pgGroup.mul h a, (1 : Int)), (h, -1)] p =
        (if h = pgGroup.mul p (pgGroup.inv a) then 1 else 0) + (if h = p then -1 else 0) := by
    intro h
    rw [p_coeffList_cons, p_coeffList_single]
    have hiff : pgGroup.mul h a = p ↔ h = pgGroup.mul p (pgGroup.inv a) := by
      constructor
      · intro heq
        have hri : pgGroup.mul a (pgGroup.inv a) = pgGroup.one := by
          have h1 := pg_isGroup.mul_left_inv (pgGroup.inv a)
          have hinv : pgGroup.inv (pgGroup.inv a) = a := by
            cases a with | mk ax ay =>
            simp only [pgGroup, Int.neg_neg, intSgn_neg, Int.mul_neg, ← Int.mul_assoc, intSgn_sq, Int.one_mul]
          rwa [hinv] at h1
        calc h = pgGroup.mul h pgGroup.one := (pg_isGroup.mul_one h).symm
          _ = pgGroup.mul h (pgGroup.mul a (pgGroup.inv a)) := by rw [hri]
          _ = pgGroup.mul (pgGroup.mul h a) (pgGroup.inv a) := (pg_isGroup.mul_assoc h a _).symm
          _ = pgGroup.mul p (pgGroup.inv a) := by rw [heq]
      · intro heq
        rw [heq, pg_isGroup.mul_assoc, pg_isGroup.mul_left_inv, pg_isGroup.mul_one]
    by_cases h1 : h = pgGroup.mul p (pgGroup.inv a)
    · rw [if_pos (hiff.mpr h1), if_pos h1]
    · rw [if_neg (mt hiff.mp h1), if_neg h1]
  have hev : ∀ u : List (Pg × Int),
      evalList (fun h => coeffList [(pgGroup.mul h a, (1 : Int)), (h, -1)] p) u =
        coeffList u (pgGroup.mul p (pgGroup.inv a)) - coeffList u p := by
    intro u
    induction u with
    | nil => simp [evalList, coeffList]
    | cons q t ih =>
      rw [p_evalList_cons, hcond q.1, p_coeffList_cons, p_coeffList_cons, ih]
      by_cases h1 : q.1 = pgGroup.mul p (pgGroup.inv a) <;>
        by_cases h2 : q.1 = p
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; omega
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; omega
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; omega
  exact hev (F x)

private theorem pg_hu0_zero (u : ZG Pg) :
    zgLinExt (fun g =>
      linExtList (fun h => [(pgGroup.mul h (1, -1), 1), (h, 1)]) (pgRangeB g.1 g.2) ++
      linExtList (fun h => pgRangeB h.1 h.2) [(pgGroup.mul g (1, 0), 1), (g, -1)]) u = zgZero := by
  rw [← zgLinExt_nil u]
  apply zgLinExt_eq; intro g q
  rw [p_coeffList_append]
  have hpart1 : coeffList (linExtList (fun h => [(pgGroup.mul h (1, -1), 1), (h, 1)])
      (pgRangeB g.1 g.2)) q =
      coeffList (pgRangeB g.1 g.2) (q.1 - 1, -(q.2 + 1)) + coeffList (pgRangeB g.1 g.2) q := by
    rw [p_coeffList_linExtList]
    have hpt : ∀ h : Pg,
        coeffList [(pgGroup.mul h (1, -1), (1 : Int)), (h, 1)] q =
          (if h = (q.1 - 1, -(q.2 + 1)) then 1 else 0) + (if h = q then 1 else 0) := by
      intro h
      rw [p_coeffList_cons, p_coeffList_single]
      have hiff : pgGroup.mul h (1, -1) = q ↔ h = (q.1 - 1, -(q.2 + 1)) := by
        cases h; cases q; simp [pgGroup, intSgn]; omega
      by_cases h1 : h = (q.1 - 1, -(q.2 + 1))
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · rw [if_neg (mt hiff.mp h1), if_neg h1]
    have hev : ∀ L : List (Pg × Int),
        evalList (fun h => coeffList [(pgGroup.mul h (1, -1), (1 : Int)), (h, 1)] q) L =
          coeffList L (q.1 - 1, -(q.2 + 1)) + coeffList L q := by
      intro L
      induction L with
      | nil => simp [evalList, coeffList]
      | cons r t ih =>
        rw [p_evalList_cons, hpt r.1, p_coeffList_cons, p_coeffList_cons, ih]
        by_cases c1 : r.1 = (q.1 - 1, -(q.2 + 1)) <;>
          by_cases c2 : r.1 = q
        · rw [if_pos c1, if_pos c2, if_pos c1, if_pos c2]; omega
        · rw [if_pos c1, if_neg c2, if_pos c1, if_neg c2]; omega
        · rw [if_neg c1, if_pos c2, if_neg c1, if_pos c2]; omega
        · rw [if_neg c1, if_neg c2, if_neg c1, if_neg c2]; omega
    exact hev (pgRangeB g.1 g.2)
  have hpart2 : coeffList (linExtList (fun h => pgRangeB h.1 h.2)
      [(pgGroup.mul g (1, 0), 1), (g, -1)]) q =
      coeffList (pgRangeB (g.1 + 1) (-g.2)) q - coeffList (pgRangeB g.1 g.2) q := by
    simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [p_coeffList_append, p_coeffList_scale, p_coeffList_scale]
    have hs1 : intSgn 1 = -1 := rfl
    simp only [pgGroup, hs1, Int.neg_one_mul, Int.add_zero]
    omega
  rw [hpart1, hpart2, coeffList_pgRangeB, coeffList_pgRangeB, coeffList_pgRangeB]
  simp only [coeffList, List.foldl_nil]
  by_cases h1 : q.1 = g.1
  · repeat (first | split | omega)
  · by_cases h2 : q.1 - 1 = g.1
    · repeat (first | split | omega)
    · repeat (first | split | omega)

private theorem pg_h2 (u : ZG Pg) :
    pgResData.m2.add (pgResData.d3 (pgResData.s2 u)) (pgResData.s1 (pgResData.d2 u)) = u := by
  have hm0 := isGModule_zg pgGroup pg_isGroup
  have hzg_zero_add : ∀ a : ZG Pg, zgAdd zgZero a = a := hm0.zero_add
  change zgAdd zgZero (zgLinExt _ (zgLinExt _ u)) = u
  rw [hzg_zero_add, zgLinExt_comp]
  refine Eq.trans ?_ (zgLinExt_id u)
  apply zgLinExt_eq; intro g q
  have hB : coeffList (linExtList (fun h => pgRangeB h.1 h.2)
      [(pgGroup.mul g (0, 1), 1), (g, -1)]) q =
      coeffList (pgRangeB g.1 (g.2 + 1)) q - coeffList (pgRangeB g.1 g.2) q := by
    simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [p_coeffList_append, p_coeffList_scale, p_coeffList_scale]
    simp only [pgGroup, intSgn_zero, Int.one_mul, Int.add_zero]
    omega
  rw [hB, coeffList_pgRangeB, coeffList_pgRangeB, p_coeffList_single]
  have hq : g = q ↔ (q.1 = g.1 ∧ q.2 = g.2) := by
    cases g; cases q; simp; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
  by_cases hgq : g = q
  · have h1 := hq.mp hgq; rw [if_pos hgq]; repeat (first | split | omega)
  · have h1 : ¬ (q.1 = g.1 ∧ q.2 = g.2) := mt hq.mpr hgq; rw [if_neg hgq]; repeat (first | split | omega)

private theorem pg_h1 (p : ZG Pg × ZG Pg) :
    pgResData.m1.add (pgResData.d2 (pgResData.s1 p)) (pgResData.s0 (pgResData.d1 p)) = p := by
  have hm0 := isGModule_zg pgGroup pg_isGroup
  have hzg_assoc : ∀ a b c : ZG Pg, zgAdd (zgAdd a b) c = zgAdd a (zgAdd b c) := hm0.add_assoc
  have hzg_zero_add : ∀ a : ZG Pg, zgAdd zgZero a = a := hm0.zero_add
  have hzg_add_zero : ∀ a : ZG Pg, zgAdd a zgZero = a := gmod_add_zero hm0
  rcases p with ⟨u, v⟩
  apply Prod.ext
  · change zgAdd (zgLinExt _ (zgLinExt _ u))
      (zgLinExt _ (zgAdd (zgLinExt _ u) (zgLinExt _ v))) = u
    rw [zgLinExt_add, zgLinExt_comp, zgLinExt_comp, zgLinExt_comp,
        ← hzg_assoc, zgAdd_linExt]
    have hv0 : zgLinExt (fun g => linExtList (fun h => pgRangeA h.1)
        [(pgGroup.mul g (0, 1), 1), (g, -1)]) v = zgZero := by
      rw [← zgLinExt_nil v]
      apply zgLinExt_eq; intro g x
      simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [p_coeffList_append, p_coeffList_scale, p_coeffList_scale]
      simp only [pgGroup, Int.add_zero, coeffList, List.foldl_nil]
      omega
    rw [hv0, hzg_add_zero]
    refine Eq.trans ?_ (zgLinExt_id u)
    apply zgLinExt_eq; intro g q
    rw [p_coeffList_append, coeffList_linExt_pgStep (fun h => pgRangeB h.1 h.2) (0, 1) g,
        p_coeffList_single]
    have hA : coeffList (linExtList (fun h => pgRangeA h.1)
        [(pgGroup.mul g (1, 0), 1), (g, -1)]) q =
        coeffList (pgRangeA (g.1 + 1)) q - coeffList (pgRangeA g.1) q := by
      simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [p_coeffList_append, p_coeffList_scale, p_coeffList_scale]
      simp only [pgGroup]
      omega
    dsimp only []
    rw [hA, coeffList_pgRangeB, coeffList_pgRangeB, coeffList_pgRangeA, coeffList_pgRangeA]
    simp only [pgGroup, Int.neg_zero, intSgn_zero, Int.one_mul, Int.add_zero]
    have hq : g = q ↔ (q.1 = g.1 ∧ q.2 = g.2) := by
      cases g; cases q; simp; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
    by_cases hgq : g = q
    · have h1 := hq.mp hgq; rw [if_pos hgq]; repeat (first | split | omega)
    · have h1 : ¬ (q.1 = g.1 ∧ q.2 = g.2) := mt hq.mpr hgq; rw [if_neg hgq]; repeat (first | split | omega)
  · change zgAdd (zgLinExt _ (zgLinExt _ u))
      (zgLinExt _ (zgAdd (zgLinExt _ u) (zgLinExt _ v))) = v
    rw [zgLinExt_add, zgLinExt_comp, zgLinExt_comp, zgLinExt_comp,
        ← hzg_assoc, zgAdd_linExt]
    have hu0 := pg_hu0_zero u
    rw [hu0, hzg_zero_add]
    refine Eq.trans ?_ (zgLinExt_id v)
    apply zgLinExt_eq; intro g q
    have hB : coeffList (linExtList (fun h => pgRangeB h.1 h.2)
        [(pgGroup.mul g (0, 1), 1), (g, -1)]) q =
        coeffList (pgRangeB g.1 (g.2 + 1)) q - coeffList (pgRangeB g.1 g.2) q := by
      simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [p_coeffList_append, p_coeffList_scale, p_coeffList_scale]
      simp only [pgGroup, intSgn_zero, Int.one_mul, Int.add_zero]
      omega
    rw [hB, coeffList_pgRangeB, coeffList_pgRangeB, p_coeffList_single]
    have hq : g = q ↔ (q.1 = g.1 ∧ q.2 = g.2) := by
      cases g; cases q; simp; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
    by_cases hgq : g = q
    · have h1 := hq.mp hgq; rw [if_pos hgq]; repeat (first | split | omega)
    · have h1 : ¬ (q.1 = g.1 ∧ q.2 = g.2) := mt hq.mpr hgq; rw [if_neg hgq]; repeat (first | split | omega)

private theorem pgResData_isContracted : IsContractedResolution Pg pgGroup pgResData := by
  have hm0 := isGModule_zg pgGroup pg_isGroup
  have hm1 := isGModule_prod hm0 hm0
  have hm3 := isGModule_unit pgGroup
  refine
    { isMod0 := hm0
      isMod1 := hm1
      isMod2 := hm0
      isMod3 := hm3
      isMod4 := hm3
      eps_add := fun u v => zgEval_add _ u v
      eps_act := fun g (u : ZG Pg) => by
        change zgEval (fun _ => 1) (zgLinExt (fun h => [(pgGroup.mul g h, 1)]) u) =
          zgEval (fun _ => 1) u
        rw [zgEval_linExt]
        revert u; refine zg_ind fun a => ?_
        simp only [zgEval_mkZG]
        induction a with
        | nil => rfl
        | cons p t ih => rw [p_evalList_cons, p_evalList_single, p_evalList_cons, Int.one_mul, ih]
      d1_hom := by
        constructor
        · intro (p : ZG Pg × ZG Pg) (q : ZG Pg × ZG Pg)
          change zgAdd (zgLinExt _ (zgAdd p.1 q.1)) (zgLinExt _ (zgAdd p.2 q.2)) =
            zgAdd (zgAdd (zgLinExt _ p.1) (zgLinExt _ p.2)) (zgAdd (zgLinExt _ q.1) (zgLinExt _ q.2))
          rw [zgLinExt_add, zgLinExt_add]
          exact gmod_add_cancel_mid hm0 _ _ _ _
        · intro g (p : ZG Pg × ZG Pg)
          change zgAdd (zgLinExt _ (zgLinExt _ p.1)) (zgLinExt _ (zgLinExt _ p.2)) =
            zgLinExt _ (zgAdd (zgLinExt _ p.1) (zgLinExt _ p.2))
          rw [zgLinExt_add, zgLinExt_comp, zgLinExt_comp, zgLinExt_comp, zgLinExt_comp]
          congr 1 <;>
          · apply zgLinExt_eq; intro h x
            simp [linExtList, pg_isGroup.mul_assoc]
      d2_hom := by
        constructor
        · intro (u : ZG Pg) (v : ZG Pg)
          exact Prod.ext (zgLinExt_add _ u v) (zgLinExt_add _ u v)
        · intro g (u : ZG Pg)
          apply Prod.ext
          · change zgLinExt _ (zgLinExt _ u) = zgLinExt _ (zgLinExt _ u)
            rw [zgLinExt_comp, zgLinExt_comp]
            apply zgLinExt_eq; intro h x; simp [linExtList, pg_isGroup.mul_assoc]
          · change zgLinExt _ (zgLinExt _ u) = zgLinExt _ (zgLinExt _ u)
            rw [zgLinExt_comp, zgLinExt_comp]
            apply zgLinExt_eq; intro h x; simp [linExtList, pg_isGroup.mul_assoc]
      d3_hom := ⟨fun _ _ => (hm0.zero_add _).symm, fun g _ => (gmod_act_zero hm0 g).symm⟩
      d4_hom := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      eps_d1 := fun (p : ZG Pg × ZG Pg) => by
        change zgEval (fun _ => 1) (zgAdd (zgLinExt _ p.1) (zgLinExt _ p.2)) = 0
        rw [zgEval_add, zgEval_linExt, zgEval_linExt]
        have hz : ∀ (a : Pg) (u : ZG Pg),
            zgEval (fun g => evalList (fun _ => 1) [(pgGroup.mul g a, 1), (g, -1)]) u = 0 := by
          intro a u
          revert u; refine zg_ind fun L => ?_
          simp only [zgEval_mkZG]
          induction L with
          | nil => rfl
          | cons q t ih =>
            rw [p_evalList_cons, p_evalList_cons, p_evalList_single, ih]
            omega
        rw [hz, hz]; rfl
      d1_d2 := fun (u : ZG Pg) => by
        change zgAdd (zgLinExt _ (zgLinExt _ u)) (zgLinExt _ (zgLinExt _ u)) = zgZero
        rw [zgLinExt_comp, zgLinExt_comp, zgAdd_linExt, ← zgLinExt_nil u]
        apply zgLinExt_eq
        intro g x
        simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.cons_append, List.nil_append]
        rw [p_coeffList_cons, p_coeffList_cons, p_coeffList_cons, p_coeffList_cons,
            p_coeffList_cons, p_coeffList_cons, p_coeffList_cons, p_coeffList_single]
        have h1 : pgGroup.mul (pgGroup.mul g (0, 1)) (1, 0) = pgGroup.mul g (1, -1) := by
          simp [pgGroup, intSgn]; omega
        have h2 : pgGroup.mul (pgGroup.mul g (1, -1)) (0, 1) = pgGroup.mul g (1, 0) := by
          simp [pgGroup, intSgn_zero]; omega
        rw [h1, h2]
        simp only [coeffList, List.foldl_nil]
        by_cases c1 : pgGroup.mul g (1, -1) = x <;> simp only [c1, ite_true, ite_false] <;>
        by_cases c2 : pgGroup.mul g (0, 1) = x <;> simp only [c2, ite_true, ite_false] <;>
        by_cases c3 : pgGroup.mul g (1, 0) = x <;> simp only [c3, ite_true, ite_false] <;>
        by_cases c4 : g = x <;> simp only [c4, ite_true, ite_false] <;> omega
      d2_d3 := fun _ => Prod.ext rfl rfl
      d3_d4 := fun _ => rfl
      sM1_zero := Quot.sound (fun x => by
        rw [p_coeffList_single]; simp [coeffList])
      s0_zero := Prod.ext rfl rfl
      s1_zero := rfl
      s2_zero := rfl
      eps_sM1 := fun k => by simp [pgResData, zgEval, evalList]
      h0 := fun (u : ZG Pg) => by
        change zgAdd (zgAdd (zgLinExt _ (zgLinExt _ u)) (zgLinExt _ (zgLinExt _ u)))
            (Quot.mk (@zgEqv Pg _) [((0, 0), zgEval (fun _ => 1) u)]) = u
        have hsM1 : Quot.mk (@zgEqv Pg _) [((0, 0), zgEval (fun _ => 1) u)] =
            zgLinExt (fun _ : Pg => [((0, 0), 1)]) u := by
          revert u; refine zg_ind fun L => ?_
          apply Quot.sound; intro p
          rw [p_coeffList_linExtList, p_coeffList_single]
          simp only [zgEval_mkZG]
          by_cases h : ((0 : Int), (0 : Int)) = p
          · rw [if_pos h]
            induction L with
            | nil => rfl
            | cons q t ih =>
              rw [p_evalList_cons, p_evalList_cons, p_coeffList_single, if_pos h, ih]
          · rw [if_neg h]
            have hz : ∀ M : List (Pg × Int),
                evalList (fun _ => coeffList [(((0 : Int), (0 : Int)), (1 : Int))] p) M = 0 := by
              intro M
              induction M with
              | nil => rfl
              | cons q t ih => rw [p_evalList_cons, ih, p_coeffList_single, if_neg h]; omega
            exact (hz L).symm
        rw [hsM1, zgLinExt_comp, zgLinExt_comp, zgAdd_linExt, zgAdd_linExt]
        refine Eq.trans ?_ (zgLinExt_id u)
        apply zgLinExt_eq
        intro g p
        rw [p_coeffList_append, p_coeffList_append,
            coeffList_linExt_pgStep (fun q => pgRangeA q.1) (1, 0) g,
            coeffList_linExt_pgStep (fun q => pgRangeB q.1 q.2) (0, 1) g,
            p_coeffList_single, p_coeffList_single]
        dsimp only []
        rw [coeffList_pgRangeA, coeffList_pgRangeA, coeffList_pgRangeB, coeffList_pgRangeB]
        have hs0 : intSgn 0 = 1 := rfl
        have hsm1 : intSgn (-1) = -1 := rfl
        have hs1 : intSgn 1 = -1 := rfl
        simp only [pgGroup, hs0, hsm1, hs1, Int.one_mul, Int.neg_zero, Int.mul_zero, Int.add_zero]
        have hg : g = p ↔ (p.1 = g.1 ∧ p.2 = g.2) := by
          cases p; cases g; simp; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
        have hz : ((0 : Int), (0 : Int)) = p ↔ (p.1 = 0 ∧ p.2 = 0) := by
          cases p; simp; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
        by_cases hgp : g = p <;> by_cases h0p : ((0 : Int), (0 : Int)) = p
        · have h1 := hg.mp hgp; have h2 := hz.mp h0p
          rw [if_pos hgp, if_pos h0p]; repeat (first | split | omega)
        · have h1 := hg.mp hgp; have h2 : ¬ (p.1 = 0 ∧ p.2 = 0) := mt hz.mpr h0p
          rw [if_pos hgp, if_neg h0p]; repeat (first | split | omega)
        · have h1 : ¬ (p.1 = g.1 ∧ p.2 = g.2) := mt hg.mpr hgp; have h2 := hz.mp h0p
          rw [if_neg hgp, if_pos h0p]; repeat (first | split | omega)
        · have h1 : ¬ (p.1 = g.1 ∧ p.2 = g.2) := mt hg.mpr hgp; have h2 : ¬ (p.1 = 0 ∧ p.2 = 0) := mt hz.mpr h0p
          rw [if_neg hgp, if_neg h0p]; repeat (first | split | omega)
      h1 := pg_h1
      h2 := pg_h2
      h3 := fun _ => rfl }

private theorem pgOrientCocycle_isGHom : IsGHom pgResData.m2 pgSgnMod pgOrientCocycle := by
  constructor
  · intro (u : ZG Pg) (v : ZG Pg); exact zgEval_add _ u v
  · intro g (u : ZG Pg)
    change zgEval (fun h => intSgn h.1) (zgLinExt (fun h => [(pgGroup.mul g h, 1)]) u) =
      intSgn g.1 * zgEval (fun h => intSgn h.1) u
    rw [zgEval_linExt]
    revert u; refine zg_ind fun L => ?_
    simp only [zgEval_mkZG]
    induction L with
    | nil => simp [evalList]
    | cons p t ih =>
      rw [p_evalList_cons, p_evalList_single, p_evalList_cons, Int.one_mul, ih, Int.mul_add]
      simp only [pgGroup, intSgn_add]
      have hm : p.2 * (intSgn g.1 * intSgn p.1.1) = intSgn g.1 * (p.2 * intSgn p.1.1) := by
        rw [← Int.mul_assoc, Int.mul_comm p.2 (intSgn g.1), Int.mul_assoc]
      rw [hm]

private theorem pg_extractBar2_closed (g1 g2 : Pg) :
    extractBar2 pgGroup pgResData pgOrientCocycle g1 g2 = intSgn g1.1 * g1.2 * g2.1 := by
  have hphi1_fst : ∀ g : Pg, (barPhi1 pgResData g).1 = mkZG (pgRangeA g.1) := by
    intro g
    change zgLinExt (fun h => pgRangeA h.1)
      (zgAdd (zgLinExt (fun h => [(pgGroup.mul g h, 1)]) (mkZG [((0, 0), 1)]))
             (zgLinExt (fun h => [(h, -1)]) (mkZG [((0, 0), 1)]))) =
      mkZG (pgRangeA g.1)
    rw [zgLinExt_add, zgLinExt_comp, zgLinExt_comp]
    apply Quot.sound; intro x
    rw [p_coeffList_append, p_coeffList_linExtList, p_coeffList_linExtList]
    rw [p_evalList_single, p_evalList_single, Int.one_mul, Int.one_mul]
    rw [p_coeffList_linExtList, p_coeffList_linExtList, p_evalList_single, p_evalList_single]
    have hz : pgRangeA 0 = [] := rfl
    simp only [pgGroup, intSgn_zero, Int.one_mul, Int.add_zero, Int.mul_zero, hz,
      coeffList, List.foldl_nil]
  unfold extractBar2 barPhi2
  change zgEval (fun q => intSgn q.1)
    (zgLinExt (fun h => pgRangeB h.1 h.2)
      (zgAdd (zgAdd (zgLinExt (fun h => [(pgGroup.mul g1 h, 1)]) (barPhi1 pgResData g2).1)
                    (zgLinExt (fun h => [(h, -1)]) (barPhi1 pgResData (pgGroup.mul g1 g2)).1))
             (barPhi1 pgResData g1).1)) = intSgn g1.1 * g1.2 * g2.1
  rw [hphi1_fst, hphi1_fst, hphi1_fst,
      zgLinExt_add, zgLinExt_add, zgLinExt_comp, zgLinExt_comp,
      zgEval_add, zgEval_add, zgEval_linExt, zgEval_linExt, zgEval_linExt]
  have hzero_rangeA : ∀ x : Int,
      evalList (fun h => evalList (fun q => intSgn q.1) (pgRangeB h.1 h.2)) (pgRangeA x) = 0 := by
    intro x
    cases x with
    | ofNat n =>
      unfold pgRangeA
      exact evalList_map_range_eq n _ 1 _ (fun i _ => by simp [pgRangeB, evalList])
    | negSucc n =>
      unfold pgRangeA
      exact evalList_map_range_eq (n + 1) _ (-1) _ (fun i _ => by simp [pgRangeB, evalList])
  have hzero_neg : ∀ x : Int,
      evalList (fun h => evalList (fun q => intSgn q.1)
        (linExtList (fun r => pgRangeB r.1 r.2) [(h, -1)])) (pgRangeA x) = 0 := by
    intro x
    cases x with
    | ofNat n =>
      unfold pgRangeA
      exact evalList_map_range_eq n _ 1 _ (fun i _ => by simp [linExtList, pgRangeB, evalList])
    | negSucc n =>
      unfold pgRangeA
      exact evalList_map_range_eq (n + 1) _ (-1) _ (fun i _ => by simp [linExtList, pgRangeB, evalList])
  have hmain :
      evalList (fun h => evalList (fun q => intSgn q.1)
        (linExtList (fun r => pgRangeB r.1 r.2) [(pgGroup.mul g1 h, 1)])) (pgRangeA g2.1) =
        intSgn g1.1 * g1.2 * g2.1 := by
    have hpt : ∀ h : Pg, h.2 = 0 →
        evalList (fun q => intSgn q.1)
          (linExtList (fun r => pgRangeB r.1 r.2) [(pgGroup.mul g1 h, 1)]) =
          intSgn g1.1 * g1.2 := by
      intro h hh
      rw [p_evalList_linExtList, p_evalList_single, Int.one_mul, evalList_pgRangeB_sgn]
      simp only [pgGroup, hh, Int.add_zero, intSgn_add]
      calc (intSgn h.1 * g1.2) * (intSgn g1.1 * intSgn h.1)
          = (intSgn h.1 * intSgn h.1) * (intSgn g1.1 * g1.2) := by
              rw [Int.mul_comm (intSgn g1.1) (intSgn h.1), ← Int.mul_assoc,
                  Int.mul_assoc (intSgn h.1) g1.2, Int.mul_comm g1.2 (intSgn h.1),
                  ← Int.mul_assoc, Int.mul_assoc (intSgn h.1 * intSgn h.1),
                  Int.mul_comm g1.2 (intSgn g1.1)]
        _ = intSgn g1.1 * g1.2 := by rw [intSgn_sq, Int.one_mul]
    have hmap_eq : ∀ (n : Nat) (f : Nat → Int) (w : Int),
        evalList (fun h => evalList (fun q => intSgn q.1)
          (linExtList (fun r => pgRangeB r.1 r.2) [(pgGroup.mul g1 h, 1)]))
          ((List.range n).map (fun i => (((f i, (0 : Int)) : Pg), w))) =
        evalList (fun _ => intSgn g1.1 * g1.2)
          ((List.range n).map (fun i => (((f i, (0 : Int)) : Pg), w))) := by
      intro n f w
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, p_evalList_append, p_evalList_append, ih]
        simp only [List.map_cons, List.map_nil]
        rw [p_evalList_single, p_evalList_single, hpt _ rfl]
    have heq : evalList (fun h => evalList (fun q => intSgn q.1)
        (linExtList (fun r => pgRangeB r.1 r.2) [(pgGroup.mul g1 h, 1)])) (pgRangeA g2.1) =
        evalList (fun _ => intSgn g1.1 * g1.2) (pgRangeA g2.1) := by
      cases g2.1 with
      | ofNat n => exact hmap_eq n Int.ofNat 1
      | negSucc n => exact hmap_eq (n + 1) Int.negSucc (-1)
    rw [heq, evalList_pgRangeA_const, Int.mul_comm]
  change (evalList (fun h => evalList (fun q => intSgn q.1)
      (linExtList (fun r => pgRangeB r.1 r.2) [(pgGroup.mul g1 h, 1)])) (pgRangeA g2.1) +
    evalList (fun h => evalList (fun q => intSgn q.1)
      (linExtList (fun r => pgRangeB r.1 r.2) [(h, -1)])) (pgRangeA (pgGroup.mul g1 g2).1)) +
    evalList (fun h => evalList (fun q => intSgn q.1) (pgRangeB h.1 h.2)) (pgRangeA g1.1) =
    intSgn g1.1 * g1.2 * g2.1
  rw [hmain, hzero_neg, hzero_rangeA]
  omega

private theorem pg_infinite_order (m : Int) :
    (∃ h : Pg → Int, ∀ g1 g2,
      m * extractBar2 pgGroup pgResData pgOrientCocycle g1 g2 =
        barDelta1 pgGroup pgSgnMod h g1 g2) ↔ m = 0 := by
  have hneg : ∀ x : Int, Int.neg x = -x := fun _ => rfl
  have hadd : ∀ x y : Int, Int.add x y = x + y := fun _ _ => rfl
  constructor
  · rintro ⟨h, hh⟩
    have h1 := hh (0, 1) (1, 0)
    have h2 := hh (1, -1) (0, 1)
    have hs0 : intSgn 0 = 1 := rfl
    have hs1 : intSgn 1 = -1 := rfl
    rw [pg_extractBar2_closed] at h1 h2
    have hm1 : pgGroup.mul (0, 1) (1, 0) = (1, -1) := rfl
    have hm2 : pgGroup.mul (1, -1) (0, 1) = (1, 0) := rfl
    simp only [barDelta1, gSub, pgSgnMod, hm1, hm2, hs0, hs1, hneg, hadd] at h1 h2
    omega
  · rintro rfl
    refine ⟨fun _ => 0, fun g1 g2 => ?_⟩
    simp [barDelta1, gSub, pgSgnMod, hneg]

/-! ## Part 5: Pillar 4 (Universal Twisted Cyclic Group `C_{2k}`, `k >= 1`) -/

private theorem cyc_isGroup (k : Nat) (hk : 1 ≤ k) : IsGroup (CycEven k) (cycGroup k hk) where
  mul_assoc a b c := by
    apply Fin.ext
    simp only [cycGroup, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    simp only [cycGroup, Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext
    simp only [cycGroup, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  mul_left_inv a := by
    apply Fin.ext
    simp only [cycGroup]
    have ha := a.isLt
    have h1 : ((2 * k - a.val) % (2 * k) + a.val) % (2 * k) = ((2 * k - a.val) + a.val) % (2 * k) :=
      Nat.mod_add_mod _ _ _
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]

private theorem cycSgnMod_isGModule (k : Nat) (hk : 1 ≤ k) :
    IsGModule (CycEven k) Int (cycGroup k hk) (cycSgnMod k) where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg x := Int.add_left_neg x
  act_one x := by simp [cycSgnMod, cycGroup, intSgn_zero]
  act_mul a b x := by
    simp only [cycSgnMod, cycGroup]
    have hmod : intSgn (Int.ofNat ((a.val + b.val) % (2 * k))) =
        intSgn (Int.ofNat a.val) * intSgn (Int.ofNat b.val) := by
      rw [← intSgn_add]
      unfold intSgn
      have h2 : ((a.val + b.val) % (2 * k)) % 2 = (a.val + b.val) % 2 :=
        Nat.mod_mod_of_dvd (a.val + b.val) ⟨k, rfl⟩
      have h3 : ((a.val + b.val) % (2 * k) : Int) % 2 = ((a.val : Int) + (b.val : Int)) % 2 := by
        have hcast : ((a.val + b.val) % (2 * k) : Int) % 2 = ((((a.val + b.val) % (2 * k)) % 2 : Nat) : Int) := by
          exact (Int.natCast_emod ((a.val + b.val) % (2 * k)) 2).symm
        have hcast2 : ((a.val : Int) + (b.val : Int)) % 2 = (((a.val + b.val) % 2 : Nat) : Int) := by
          rw [← Int.natCast_add]
          exact (Int.natCast_emod (a.val + b.val) 2).symm
        rw [hcast, hcast2, h2]
      change (if ((a.val + b.val) % (2 * k) : Int) % 2 = 0 then (1 : Int) else -1) =
        if ((a.val : Int) + (b.val : Int)) % 2 = 0 then 1 else -1
      rw [h3]
    rw [hmod, Int.mul_assoc]
  act_add a x y := by simp [cycSgnMod, Int.mul_add]

private theorem coeffList_cycPrefix (k : Nat) (hk : 1 ≤ k) (r : Nat) (hr : r ≤ 2 * k)
    (x : CycEven k) :
    coeffList (cycPrefix k hk r) x = if x.val < r then 1 else 0 := by
  induction r with
  | zero => simp [cycPrefix, coeffList]
  | succ m ih =>
    unfold cycPrefix
    rw [List.range_succ, List.map_append, p_coeffList_append]
    change coeffList (cycPrefix k hk m) x + _ = _
    rw [ih (by omega)]
    simp only [List.map_cons, List.map_nil]
    rw [p_coeffList_single]
    have hm : m % (2 * k) = m := Nat.mod_eq_of_lt (by omega)
    have hfeq : (⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩ : CycEven k) = x ↔ x.val = m := by
      constructor
      · intro h; have := congrArg Fin.val h; simp [hm] at this; exact this.symm
      · intro h; apply Fin.ext; simp [hm, h]
    by_cases hxm : x.val = m
    · rw [if_pos (hfeq.mpr hxm)]
      have h1 : ¬ x.val < m := by omega
      have h2 : x.val < m + 1 := by omega
      simp [h1, h2]
    · rw [if_neg (mt hfeq.mp hxm)]
      have hiff : x.val < m + 1 ↔ x.val < m := by omega
      by_cases h : x.val < m <;> simp [h, hiff]

private theorem coeffList_cycNorm (k : Nat) (hk : 1 ≤ k) (a x : CycEven k) :
    coeffList ((List.range (2 * k)).map (fun j =>
      ((cycGroup k hk).mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) x = 1 := by
  have hgen : ∀ (r : Nat), r ≤ 2 * k →
      coeffList ((List.range r).map (fun j =>
        ((cycGroup k hk).mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) x =
        if (x.val + (2 * k - a.val)) % (2 * k) < r then 1 else 0 := by
    intro r hr
    induction r with
    | zero => simp [coeffList]
    | succ m ih =>
      rw [List.range_succ, List.map_append, p_coeffList_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil]
      rw [p_coeffList_single]
      have hm : m < 2 * k := by omega
      have ha := a.isLt
      have hx := x.isLt
      have hiff : (cycGroup k hk).mul a ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩ = x ↔
          (x.val + (2 * k - a.val)) % (2 * k) = m := by
        constructor
        · intro heq
          have hv := congrArg Fin.val heq
          simp only [cycGroup, Nat.mod_eq_of_lt hm] at hv
          rw [← hv]
          have h1 : ((a.val + m) % (2 * k) + (2 * k - a.val)) % (2 * k) =
              ((a.val + m) + (2 * k - a.val)) % (2 * k) := Nat.mod_add_mod _ _ _
          rw [h1]
          have h2 : a.val + m + (2 * k - a.val) = m + 2 * k := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · intro heq
          apply Fin.ext
          simp only [cycGroup, Nat.mod_eq_of_lt hm]
          rw [← heq]
          have h1 : (a.val + (x.val + (2 * k - a.val)) % (2 * k)) % (2 * k) =
              (a.val + (x.val + (2 * k - a.val))) % (2 * k) := Nat.add_mod_mod _ _ _
          rw [h1]
          have h2 : a.val + (x.val + (2 * k - a.val)) = x.val + 2 * k := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      by_cases hmeq : (x.val + (2 * k - a.val)) % (2 * k) = m
      · rw [if_pos (hiff.mpr hmeq)]
        have h1 : ¬ (x.val + (2 * k - a.val)) % (2 * k) < m := by omega
        have h2 : (x.val + (2 * k - a.val)) % (2 * k) < m + 1 := by omega
        simp [h1, h2]
      · rw [if_neg (mt hiff.mp hmeq)]
        have heqv : (x.val + (2 * k - a.val)) % (2 * k) < m + 1 ↔
            (x.val + (2 * k - a.val)) % (2 * k) < m := by omega
        by_cases h : (x.val + (2 * k - a.val)) % (2 * k) < m <;> simp [h, heqv]
  rw [hgen (2 * k) (Nat.le_refl _), if_pos (Nat.mod_lt _ (by omega))]

private theorem evalList_cycPrefix_sgn (k : Nat) (hk : 1 ≤ k) (r : Nat) (hr : r ≤ 2 * k) :
    evalList (fun a : CycEven k => intSgn (Int.ofNat a.val)) (cycPrefix k hk r) =
      Int.ofNat (r % 2) := by
  induction r with
  | zero => simp [cycPrefix, evalList]
  | succ m ih =>
    unfold cycPrefix
    rw [List.range_succ, List.map_append, p_evalList_append]
    change evalList _ (cycPrefix k hk m) + _ = _
    rw [ih (by omega)]
    simp only [List.map_cons, List.map_nil]
    rw [p_evalList_single, Int.one_mul]
    simp only [Nat.mod_eq_of_lt (show m < 2 * k by omega), intSgn]
    change ((m % 2 : Nat) : Int) + (if (m : Int) % 2 = 0 then (1 : Int) else -1) = (((m + 1) % 2 : Nat) : Int)
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm with hm | hm
    · have h1 : (m : Int) % 2 = 0 := by omega
      have h2 : (m + 1) % 2 = 1 := by omega
      simp [hm, h1, h2]
    · have h1 : ¬ (m : Int) % 2 = 0 := by omega
      have h2 : (m + 1) % 2 = 0 := by omega
      simp [hm, h1, h2]

private theorem cyc_diff_step (k : Nat) (hk : 1 ≤ k) (x : CycEven k) (L : List (CycEven k × Int)) :
    let grp := cycGroup k hk
    let gen : CycEven k := ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩
    evalList (fun h => coeffList [(grp.mul h gen, (1 : Int)), (h, -1)] x) L =
      coeffList L (grp.mul x (grp.inv gen)) - coeffList L x := by
  intro grp gen
  have hgrp := cyc_isGroup k hk
  have hgen_val : gen.val = 1 := Nat.mod_eq_of_lt (by omega)
  induction L with
  | nil => simp [evalList, coeffList]
  | cons q t ih =>
    rw [p_evalList_cons, p_coeffList_cons, p_coeffList_single, p_coeffList_cons, p_coeffList_cons, ih]
    dsimp only []
    have hiff : grp.mul q.1 gen = x ↔ q.1 = grp.mul x (grp.inv gen) := by
      constructor
      · intro heq
        have hri : grp.mul gen (grp.inv gen) = grp.one := by
          have hinv : grp.inv (grp.inv gen) = gen := by
            apply Fin.ext; simp [grp, cycGroup, hgen_val]
            have hsub : 2 * k - (2 * k - 1) = 1 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)]
          have := hgrp.mul_left_inv (grp.inv gen)
          rwa [hinv] at this
        calc q.1 = grp.mul q.1 grp.one := (hgrp.mul_one _).symm
          _ = grp.mul q.1 (grp.mul gen (grp.inv gen)) := by rw [hri]
          _ = grp.mul (grp.mul q.1 gen) (grp.inv gen) := (hgrp.mul_assoc _ _ _).symm
          _ = grp.mul x (grp.inv gen) := by rw [heq]
      · intro heq; rw [heq, hgrp.mul_assoc, hgrp.mul_left_inv, hgrp.mul_one]
    by_cases c1 : q.1 = grp.mul x (grp.inv gen) <;>
    by_cases c2 : q.1 = x
    · rw [if_pos (hiff.mpr c1), if_pos c1, if_pos c2, if_pos c2]; omega
    · rw [if_pos (hiff.mpr c1), if_pos c1, if_neg c2, if_neg c2]; omega
    · rw [if_neg (mt hiff.mp c1), if_neg c1, if_pos c2, if_pos c2]; omega
    · rw [if_neg (mt hiff.mp c1), if_neg c1, if_neg c2, if_neg c2]; omega

private theorem cycResData_isContracted (k : Nat) (hk : 1 ≤ k) :
    IsContractedResolution (CycEven k) (cycGroup k hk) (cycResData k hk) := by
  have hgrp := cyc_isGroup k hk
  have hm := isGModule_zg (cycGroup k hk) hgrp
  let grp := cycGroup k hk
  let gen : CycEven k := ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hgen_val : gen.val = 1 := Nat.mod_eq_of_lt (by omega)
  have hdiff_hom : IsGHom (zgModuleData grp) (zgModuleData grp) (cycResData k hk).d1 := by
    constructor
    · intro (u : ZG (CycEven k)) (v : ZG (CycEven k)); exact zgLinExt_add _ u v
    · intro g (u : ZG (CycEven k))
      change zgLinExt _ (zgLinExt _ u) = zgLinExt _ (zgLinExt _ u)
      rw [zgLinExt_comp, zgLinExt_comp]
      apply zgLinExt_eq; intro a x
      simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append, Int.one_mul, Int.mul_one]
      have hass : grp.mul (grp.mul g a) gen = grp.mul g (grp.mul a gen) := hgrp.mul_assoc g a gen
      rw [hass]
  have hnorm_hom : IsGHom (zgModuleData grp) (zgModuleData grp) (cycResData k hk).d2 := by
    constructor
    · intro (u : ZG (CycEven k)) (v : ZG (CycEven k)); exact zgLinExt_add _ u v
    · intro g (u : ZG (CycEven k))
      change zgLinExt _ (zgLinExt _ u) = zgLinExt _ (zgLinExt _ u)
      rw [zgLinExt_comp, zgLinExt_comp]
      apply zgLinExt_eq; intro a x
      have hL : coeffList (linExtList (fun h => (List.range (2 * k)).map (fun j =>
          (grp.mul h ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) [(grp.mul g a, 1)]) x = 1 := by
        rw [p_coeffList_linExtList, p_evalList_single, Int.one_mul]
        exact coeffList_cycNorm k hk (grp.mul g a) x
      have hR : coeffList (linExtList (fun h => [(grp.mul g h, (1 : Int))])
          ((List.range (2 * k)).map (fun j =>
            (grp.mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int))))) x = 1 := by
        have heqL : ∀ L : List Nat,
            linExtList (fun h => [(grp.mul g h, (1 : Int))])
              (L.map (fun j => (grp.mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) =
            L.map (fun j => (grp.mul (grp.mul g a) ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int))) := by
          intro L
          induction L with
          | nil => rfl
          | cons j t ih =>
            change (grp.mul g (grp.mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩), (1 : Int) * 1) ::
              linExtList (fun h => [(grp.mul g h, (1 : Int))])
                (t.map (fun j => (grp.mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) = _
            rw [Int.one_mul, ← hgrp.mul_assoc, ih]; rfl
        rw [heqL (List.range (2 * k))]
        exact coeffList_cycNorm k hk (grp.mul g a) x
      exact hL.trans hR.symm
  have hd1_d2 : ∀ (u : ZG (CycEven k)), (cycResData k hk).d1 ((cycResData k hk).d2 u) = zgZero := by
    intro u
    change zgLinExt _ (zgLinExt _ u) = zgZero
    rw [zgLinExt_comp, ← zgLinExt_nil u]
    apply zgLinExt_eq; intro a x
    rw [p_coeffList_linExtList, cyc_diff_step k hk x,
        coeffList_cycNorm k hk a (grp.mul x (grp.inv gen)), coeffList_cycNorm k hk a x]
    simp [coeffList]
  have hd2_d3 : ∀ (u : ZG (CycEven k)), (cycResData k hk).d2 ((cycResData k hk).d3 u) = zgZero := by
    intro u
    change zgLinExt _ (zgLinExt _ u) = zgZero
    rw [zgLinExt_comp, ← zgLinExt_nil u]
    apply zgLinExt_eq; intro a x
    simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [p_coeffList_append, p_coeffList_scale, p_coeffList_scale]
    rw [coeffList_cycNorm k hk (grp.mul a gen) x, coeffList_cycNorm k hk a x]
    simp only [coeffList, List.foldl_nil]
    omega
  have hpred_eq : ∀ x : CycEven k,
      (grp.mul x (grp.inv gen)).val = if x.val = 0 then 2 * k - 1 else x.val - 1 := by
    intro x
    have hx := x.isLt
    simp only [grp, cycGroup, hgen_val]
    rw [Nat.mod_eq_of_lt (show 2 * k - 1 < 2 * k by omega)]
    by_cases hx0 : x.val = 0
    · simp [hx0, Nat.mod_eq_of_lt (show 2 * k - 1 < 2 * k by omega)]
    · simp [hx0]
      have h1 : x.val + (2 * k - 1) = (x.val - 1) + 2 * k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hh0 : ∀ (u : ZG (CycEven k)),
      zgAdd ((cycResData k hk).d1 ((cycResData k hk).s0 u))
        ((cycResData k hk).sM1 ((cycResData k hk).eps u)) = u := by
    intro u
    change zgAdd (zgLinExt _ (zgLinExt _ u))
      (mkZG [(grp.one, zgEval (fun _ => 1) u)]) = u
    have hsM1 : mkZG [(grp.one, zgEval (fun _ => 1) u)] =
        zgLinExt (fun _ : CycEven k => [(grp.one, 1)]) u := by
      revert u; refine zg_ind fun L => ?_
      apply Quot.sound; intro x
      rw [p_coeffList_linExtList, p_coeffList_single]
      simp only [zgEval_mkZG]
      by_cases h : grp.one = x
      · rw [if_pos h]
        induction L with
        | nil => rfl
        | cons q t ih =>
          rw [p_evalList_cons, p_evalList_cons, p_coeffList_single, if_pos h, ih]
      · rw [if_neg h]
        have hz : ∀ M : List (CycEven k × Int),
            evalList (fun _ => coeffList [(grp.one, (1 : Int))] x) M = 0 := by
          intro M
          induction M with
          | nil => rfl
          | cons q t ih => rw [p_evalList_cons, ih, p_coeffList_single, if_neg h]; omega
        exact (hz L).symm
    rw [hsM1, zgLinExt_comp, zgAdd_linExt]
    refine Eq.trans ?_ (zgLinExt_id u)
    apply zgLinExt_eq; intro a x
    rw [p_coeffList_append, p_coeffList_linExtList, cyc_diff_step k hk x,
        coeffList_cycPrefix k hk a.val (by omega), coeffList_cycPrefix k hk a.val (by omega),
        p_coeffList_single, p_coeffList_single, hpred_eq x]
    have hx := x.isLt
    have ha := a.isLt
    have hone : grp.one = x ↔ x.val = 0 := ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
    have hax : a = x ↔ a.val = x.val := ⟨congrArg Fin.val, Fin.ext⟩
    by_cases hx0 : x.val = 0 <;> by_cases haxv : a.val = x.val
    · rw [if_pos (hone.mpr hx0), if_pos (hax.mpr haxv)]; simp only [hx0, ite_true]; repeat (first | split | omega)
    · rw [if_pos (hone.mpr hx0), if_neg (mt hax.mp haxv)]; simp only [hx0, ite_true]; repeat (first | split | omega)
    · rw [if_neg (mt hone.mp hx0), if_pos (hax.mpr haxv)]; simp only [hx0, ite_false]; repeat (first | split | omega)
    · rw [if_neg (mt hone.mp hx0), if_neg (mt hax.mp haxv)]; simp only [hx0, ite_false]; repeat (first | split | omega)
  have hh1 : ∀ (u : ZG (CycEven k)),
      zgAdd ((cycResData k hk).d2 ((cycResData k hk).s1 u))
        ((cycResData k hk).s0 ((cycResData k hk).d1 u)) = u := by
    intro u
    change zgAdd (zgLinExt _ (zgLinExt _ u)) (zgLinExt _ (zgLinExt _ u)) = u
    rw [zgLinExt_comp, zgLinExt_comp, zgAdd_linExt]
    refine Eq.trans ?_ (zgLinExt_id u)
    apply zgLinExt_eq; intro a x
    rw [p_coeffList_append, p_coeffList_single]
    have hpart2 : coeffList (linExtList (fun h => cycPrefix k hk h.val)
        [(grp.mul a gen, (1 : Int)), (a, -1)]) x =
        coeffList (cycPrefix k hk (grp.mul a gen).val) x - coeffList (cycPrefix k hk a.val) x := by
      simp only [linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        p_coeffList_append, p_coeffList_scale]
      omega
    rw [hpart2, coeffList_cycPrefix k hk (grp.mul a gen).val (by omega),
        coeffList_cycPrefix k hk a.val (by omega)]
    have ha := a.isLt
    have hx := x.isLt
    have hsucc : (grp.mul a gen).val = if a.val = 2 * k - 1 then 0 else a.val + 1 := by
      simp only [grp, cycGroup, hgen_val]
      by_cases htop : a.val = 2 * k - 1
      · simp [htop]
        have h1 : 2 * k - 1 + 1 = 2 * k := by omega
        rw [h1, Nat.mod_self]
      · simp [htop, Nat.mod_eq_of_lt (show a.val + 1 < 2 * k by omega)]
    rw [hsucc]
    have hax : a = x ↔ a.val = x.val := ⟨congrArg Fin.val, Fin.ext⟩
    by_cases htop : a.val = 2 * k - 1
    · simp only [htop, ite_true, linExtList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [p_coeffList_scale, Int.one_mul, coeffList_cycNorm k hk grp.one x]
      by_cases haxv : a.val = x.val
      · rw [if_pos (hax.mpr haxv)]; repeat (first | split | omega)
      · rw [if_neg (mt hax.mp haxv)]; repeat (first | split | omega)
    · simp only [htop, ite_false, linExtList, List.flatMap_nil, coeffList, List.foldl_nil, Int.zero_add]
      by_cases haxv : a.val = x.val
      · rw [if_pos (hax.mpr haxv)]; repeat (first | split | omega)
      · rw [if_neg (mt hax.mp haxv)]; repeat (first | split | omega)
  refine
    { isMod0 := hm
      isMod1 := hm
      isMod2 := hm
      isMod3 := hm
      isMod4 := hm
      eps_add := fun u v => zgEval_add _ u v
      eps_act := fun g (u : ZG (CycEven k)) => by
        change zgEval (fun _ => 1) (zgLinExt (fun h => [(grp.mul g h, 1)]) u) = zgEval (fun _ => 1) u
        rw [zgEval_linExt]
        revert u; refine zg_ind fun L => ?_
        simp only [zgEval_mkZG]
        induction L with
        | nil => rfl
        | cons q t ih => rw [p_evalList_cons, p_evalList_single, p_evalList_cons, Int.one_mul, ih]
      d1_hom := hdiff_hom
      d2_hom := hnorm_hom
      d3_hom := hdiff_hom
      d4_hom := hnorm_hom
      eps_d1 := fun (u : ZG (CycEven k)) => by
        change zgEval (fun _ => 1) (zgLinExt _ u) = 0
        rw [zgEval_linExt]
        revert u; refine zg_ind fun L => ?_
        simp only [zgEval_mkZG]
        induction L with
        | nil => rfl
        | cons q t ih =>
          rw [p_evalList_cons, p_evalList_cons, p_evalList_single, ih]
          omega
      d1_d2 := hd1_d2
      d2_d3 := hd2_d3
      d3_d4 := hd1_d2
      sM1_zero := Quot.sound (fun x => by
        rw [p_coeffList_single]; simp [coeffList])
      s0_zero := rfl
      s1_zero := rfl
      s2_zero := rfl
      eps_sM1 := fun c => by simp [cycResData, zgEval, evalList]
      h0 := hh0
      h1 := hh1
      h2 := fun (u : ZG (CycEven k)) => by
        change zgAdd (zgLinExt _ (zgLinExt _ u)) (zgLinExt _ (zgLinExt _ u)) = u
        rw [zgLinExt_comp, zgLinExt_comp, zgAdd_linExt]
        refine Eq.trans ?_ (zgLinExt_id u)
        apply zgLinExt_eq; intro a x
        rw [p_coeffList_append, p_coeffList_linExtList, cyc_diff_step k hk x,
            coeffList_cycPrefix k hk a.val (by omega), coeffList_cycPrefix k hk a.val (by omega)]
        have hs1norm : coeffList (linExtList (fun h => if h.val = 2 * k - 1 then [(grp.one, 1)] else [])
            ((List.range (2 * k)).map (fun j =>
              (grp.mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int))))) x =
            if x.val = 0 then 1 else 0 := by
          rw [p_coeffList_linExtList]
          let htop : CycEven k := ⟨2 * k - 1, by omega⟩
          have hev : ∀ L : List (CycEven k × Int),
              evalList (fun h => coeffList (if h.val = 2 * k - 1 then [(grp.one, (1 : Int))] else []) x) L =
                (if x.val = 0 then 1 else 0) * coeffList L htop := by
            intro L
            induction L with
            | nil => simp [evalList, coeffList]
            | cons q t ih =>
              rw [p_evalList_cons, p_coeffList_cons, ih]
              have hqtop : q.1.val = 2 * k - 1 ↔ q.1 = htop :=
                ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
              have hone : grp.one = x ↔ x.val = 0 :=
                ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
              by_cases hq : q.1 = htop
              · rw [if_pos (hqtop.mpr hq), if_pos hq, p_coeffList_single]
                by_cases hx0 : x.val = 0
                · rw [if_pos (hone.mpr hx0)]; simp [hx0]
                · rw [if_neg (mt hone.mp hx0)]; simp [hx0]
              · rw [if_neg (mt hqtop.mp hq), if_neg hq]
                simp [coeffList]
          rw [hev, coeffList_cycNorm k hk a htop, Int.mul_one]
        rw [hs1norm, hpred_eq x, p_coeffList_single]
        have hx := x.isLt
        have ha := a.isLt
        have hax : a = x ↔ a.val = x.val := ⟨congrArg Fin.val, Fin.ext⟩
        by_cases hx0 : x.val = 0 <;> by_cases haxv : a.val = x.val
        · rw [if_pos (hax.mpr haxv)]; simp only [hx0, ite_true]; repeat (first | split | omega)
        · rw [if_neg (mt hax.mp haxv)]; simp only [hx0, ite_true]; repeat (first | split | omega)
        · rw [if_pos (hax.mpr haxv)]; simp only [hx0, ite_false]; repeat (first | split | omega)
        · rw [if_neg (mt hax.mp haxv)]; simp only [hx0, ite_false]; repeat (first | split | omega)
      h3 := hh1 }

private theorem cycSgnCocycle_isGHom (k : Nat) (hk : 1 ≤ k) :
    IsGHom (cycResData k hk).m1 (cycSgnMod k) (cycSgnCocycle k) := by
  have hm := cycSgnMod_isGModule k hk
  constructor
  · intro (u : ZG (CycEven k)) (v : ZG (CycEven k)); exact zgEval_add _ u v
  · intro g (u : ZG (CycEven k))
    change zgEval (fun a => intSgn (Int.ofNat a.val))
      (zgLinExt (fun h => [((cycGroup k hk).mul g h, 1)]) u) =
      intSgn (Int.ofNat g.val) * zgEval (fun a => intSgn (Int.ofNat a.val)) u
    rw [zgEval_linExt]
    revert u; refine zg_ind fun L => ?_
    simp only [zgEval_mkZG]
    induction L with
    | nil => simp [evalList]
    | cons p t ih =>
      rw [p_evalList_cons, p_evalList_single, p_evalList_cons, Int.one_mul, ih, Int.mul_add]
      have hact := hm.act_mul g p.1 1
      simp only [cycSgnMod, Int.mul_one] at hact
      rw [hact, ← Int.mul_assoc, Int.mul_comm p.2 (intSgn (Int.ofNat g.val)), Int.mul_assoc]

private theorem cycSgnCocycle_d2 (k : Nat) (hk : 1 ≤ k) (u : ZG (CycEven k)) :
    cycSgnCocycle k ((cycResData k hk).d2 u) = 0 := by
  change zgEval (fun x : CycEven k => intSgn (Int.ofNat x.val)) (zgLinExt _ u) = 0
  rw [zgEval_linExt]
  have hnorm0 : ∀ a : CycEven k,
      evalList (fun x : CycEven k => intSgn (Int.ofNat x.val))
        ((List.range (2 * k)).map (fun j =>
          ((cycGroup k hk).mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) = 0 := by
    intro a
    have hmul : ∀ j : Nat,
        intSgn (Int.ofNat ((cycGroup k hk).mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩).val) =
          intSgn (Int.ofNat a.val) * intSgn (Int.ofNat (j % (2 * k))) := by
      intro j
      have h := (cycSgnMod_isGModule k hk).act_mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ 1
      simp only [cycSgnMod, Int.mul_one] at h
      exact h
    have hsum : ∀ n : Nat, n ≤ 2 * k →
        evalList (fun x : CycEven k => intSgn (Int.ofNat x.val))
          ((List.range n).map (fun j =>
            ((cycGroup k hk).mul a ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩, (1 : Int)))) =
          intSgn (Int.ofNat a.val) * Int.ofNat (n % 2) := by
      intro n hn
      induction n with
      | zero => simp [evalList]
      | succ m ih =>
        rw [List.range_succ, List.map_append, p_evalList_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil]
        rw [p_evalList_single, Int.one_mul, hmul m, ← Int.mul_add]
        congr 1
        simp only [Nat.mod_eq_of_lt (show m < 2 * k by omega), intSgn]
        change ((m % 2 : Nat) : Int) + (if (m : Int) % 2 = 0 then (1 : Int) else -1) =
          (((m + 1) % 2 : Nat) : Int)
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm with hm | hm
        · have h1 : (m : Int) % 2 = 0 := by omega
          have h2 : (m + 1) % 2 = 1 := by omega
          simp [hm, h1, h2]
        · have h1 : ¬ (m : Int) % 2 = 0 := by omega
          have h2 : (m + 1) % 2 = 0 := by omega
          simp [hm, h1, h2]
    rw [hsum (2 * k) (Nat.le_refl _)]
    have h2k : (2 * k) % 2 = 0 := by omega
    simp [h2k]
  revert u; refine zg_ind fun L => ?_
  simp only [zgEval_mkZG]
  induction L with
  | nil => rfl
  | cons q t ih => rw [p_evalList_cons, hnorm0 q.1, ih]; omega

private theorem cyc_barPhi1 (k : Nat) (hk : 1 ≤ k) (a : CycEven k) :
    barPhi1 (cycResData k hk) a = mkZG (cycPrefix k hk a.val) := by
  change zgLinExt (fun h => cycPrefix k hk h.val)
    (zgAdd (zgLinExt (fun h => [((cycGroup k hk).mul a h, 1)]) (mkZG [((cycGroup k hk).one, 1)]))
           (zgLinExt (fun h => [(h, -1)]) (mkZG [((cycGroup k hk).one, 1)]))) =
    mkZG (cycPrefix k hk a.val)
  rw [zgLinExt_add, zgLinExt_comp, zgLinExt_comp]
  apply Quot.sound; intro x
  rw [p_coeffList_append, p_coeffList_linExtList, p_coeffList_linExtList,
      p_evalList_single, p_evalList_single, Int.one_mul, Int.one_mul,
      p_coeffList_linExtList, p_coeffList_linExtList, p_evalList_single, p_evalList_single]
  rw [(cyc_isGroup k hk).mul_one]
  simp only [cycGroup, cycPrefix, List.range_zero, List.map_nil, coeffList, List.foldl_nil]
  omega

private theorem cyc_extractBar1_closed (k : Nat) (hk : 1 ≤ k) (a : CycEven k) :
    extractBar1 (cycResData k hk) (cycSgnCocycle k) a = Int.ofNat (a.val % 2) := by
  unfold extractBar1
  rw [cyc_barPhi1 k hk a]
  exact evalList_cycPrefix_sgn k hk a.val (by omega)

private theorem cyc_barPhi2 (k : Nat) (hk : 1 ≤ k) (b c : CycEven k) :
    barPhi2 (cycGroup k hk) (cycResData k hk) b c =
      if 2 * k ≤ b.val + c.val then mkZG [((cycGroup k hk).one, 1)]
      else zgZero := by
  unfold barPhi2
  change zgLinExt (fun h => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
    (zgAdd (zgAdd (zgLinExt (fun h => [((cycGroup k hk).mul b h, 1)]) (barPhi1 (cycResData k hk) c))
                  (zgLinExt (fun h => [(h, -1)]) (barPhi1 (cycResData k hk) ((cycGroup k hk).mul b c))))
           (barPhi1 (cycResData k hk) b)) = _
  rw [cyc_barPhi1 k hk, cyc_barPhi1 k hk, cyc_barPhi1 k hk,
      zgLinExt_add, zgLinExt_add, zgLinExt_comp, zgLinExt_comp]
  have hsTop_prefix : ∀ r : Nat, r < 2 * k →
      ∀ x : CycEven k,
        coeffList (linExtList (fun h : CycEven k => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
          (cycPrefix k hk r)) x = 0 := by
    intro r hr x
    rw [p_coeffList_linExtList]
    unfold cycPrefix
    exact evalList_map_range_eq r _ 1 _ (fun j hj => by
      have hne : j % (2 * k) ≠ 2 * k - 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [hne, coeffList])
  have hsTop_act : ∀ x : CycEven k,
      coeffList (linExtList (fun h : CycEven k => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
        (linExtList (fun h => [((cycGroup k hk).mul b h, 1)]) (cycPrefix k hk c.val))) x =
        if 2 * k ≤ b.val + c.val then coeffList [((cycGroup k hk).one, (1 : Int))] x else 0 := by
    intro x
    rw [p_coeffList_linExtList, p_evalList_linExtList]
    have hgen : ∀ r : Nat, r ≤ c.val →
        evalList (fun h => evalList (fun q => coeffList
          (if q.val = 2 * k - 1 then [((cycGroup k hk).one, (1 : Int))] else []) x)
          [((cycGroup k hk).mul b h, 1)]) (cycPrefix k hk r) =
          if 2 * k ≤ b.val + r then coeffList [((cycGroup k hk).one, (1 : Int))] x else 0 := by
      intro r hr
      induction r with
      | zero =>
        have hlt : ¬ (2 * k ≤ b.val + 0) := by have := b.isLt; omega
        rw [if_neg hlt]; rfl
      | succ m ih =>
        unfold cycPrefix
        rw [List.range_succ, List.map_append, p_evalList_append]
        change evalList _ (cycPrefix k hk m) + _ = _
        rw [ih (by omega)]
        simp only [List.map_cons, List.map_nil]
        rw [p_evalList_single, Int.one_mul, p_evalList_single, Int.one_mul]
        simp only [cycGroup]
        have hb := b.isLt
        have hc := c.isLt
        have hm : m < 2 * k := by omega
        simp only [Nat.mod_eq_of_lt hm]
        by_cases hhit : b.val + m = 2 * k - 1
        · have hmod : (b.val + m) % (2 * k) = 2 * k - 1 := by
            rw [hhit, Nat.mod_eq_of_lt (by omega)]
          have h1 : ¬ (2 * k ≤ b.val + m) := by omega
          have h2 : 2 * k ≤ b.val + (m + 1) := by omega
          simp [hmod, h1, h2]
        · have hmod : (b.val + m) % (2 * k) ≠ 2 * k - 1 := by
            by_cases hle : b.val + m < 2 * k
            · rw [Nat.mod_eq_of_lt hle]; omega
            · have hsub : b.val + m = (b.val + m - 2 * k) + 2 * k := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          have heqv : 2 * k ≤ b.val + (m + 1) ↔ 2 * k ≤ b.val + m := by omega
          simp [hmod, heqv, coeffList]
    exact hgen c.val (Nat.le_refl _)
  have h2_zero : ∀ x : CycEven k,
      coeffList (linExtList (fun h : CycEven k =>
        if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
        (linExtList (fun h => [(h, -1)]) (cycPrefix k hk ((cycGroup k hk).mul b c).val))) x = 0 := by
    intro x
    rw [p_coeffList_linExtList, p_evalList_linExtList]
    unfold cycPrefix
    exact evalList_map_range_eq _ _ 1 _ (fun j hj => by
      have hlt : ((cycGroup k hk).mul b c).val < 2 * k := ((cycGroup k hk).mul b c).isLt
      have hne : j % (2 * k) ≠ 2 * k - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [p_evalList_single]
      simp [hne, coeffList])
  by_cases hcond : 2 * k ≤ b.val + c.val
  · rw [if_pos hcond]
    apply Quot.sound; intro x
    rw [p_coeffList_append, p_coeffList_append, p_coeffList_linExtList, p_coeffList_linExtList,
        ← p_coeffList_linExtList (fun h => linExtList _ _),
        ← p_coeffList_linExtList (fun h => linExtList _ _)]
    have hA : coeffList (linExtList (fun g => linExtList
        (fun h => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
        [((cycGroup k hk).mul b g, 1)]) (cycPrefix k hk c.val)) x =
        coeffList [((cycGroup k hk).one, (1 : Int))] x := by
      have h1 := hsTop_act x
      rw [if_pos hcond] at h1
      rw [p_coeffList_linExtList]
      rw [p_coeffList_linExtList, p_evalList_linExtList] at h1
      simpa only [p_coeffList_linExtList] using h1
    have hB : coeffList (linExtList (fun g => linExtList
        (fun h => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
        [(g, -1)]) (cycPrefix k hk ((cycGroup k hk).mul b c).val)) x = 0 := by
      have h1 := h2_zero x
      rw [p_coeffList_linExtList]
      rw [p_coeffList_linExtList, p_evalList_linExtList] at h1
      simpa only [p_coeffList_linExtList] using h1
    rw [hA, hB, hsTop_prefix b.val b.isLt x]
    omega
  · rw [if_neg hcond]
    apply Quot.sound; intro x
    rw [p_coeffList_append, p_coeffList_append]
    have hA : coeffList (linExtList (fun g => linExtList
        (fun h => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
        [((cycGroup k hk).mul b g, 1)]) (cycPrefix k hk c.val)) x = 0 := by
      have h1 := hsTop_act x
      rw [if_neg hcond] at h1
      rw [p_coeffList_linExtList]
      rw [p_coeffList_linExtList, p_evalList_linExtList] at h1
      simpa only [p_coeffList_linExtList] using h1
    have hB : coeffList (linExtList (fun g => linExtList
        (fun h => if h.val = 2 * k - 1 then [((cycGroup k hk).one, 1)] else [])
        [(g, -1)]) (cycPrefix k hk ((cycGroup k hk).mul b c).val)) x = 0 := by
      have h1 := h2_zero x
      rw [p_coeffList_linExtList]
      rw [p_coeffList_linExtList, p_evalList_linExtList] at h1
      simpa only [p_coeffList_linExtList] using h1
    rw [hA, hB, hsTop_prefix b.val b.isLt x]
    simp [coeffList]

private theorem cyc_extractBar3_closed (k : Nat) (hk : 1 ≤ k) (a b c : CycEven k) :
    extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k) a b c =
      Int.ofNat (a.val % 2) * (if 2 * k ≤ b.val + c.val then 1 else 0) := by
  unfold extractBar3 barPhi3
  change zgEval (fun y => intSgn (Int.ofNat y.val))
    (zgLinExt (fun h => cycPrefix k hk h.val)
      (zgAdd (zgAdd (zgAdd (zgLinExt (fun h => [((cycGroup k hk).mul a h, 1)]) (barPhi2 (cycGroup k hk) (cycResData k hk) b c))
                           (zgLinExt (fun h => [(h, -1)]) (barPhi2 (cycGroup k hk) (cycResData k hk) ((cycGroup k hk).mul a b) c)))
                    (barPhi2 (cycGroup k hk) (cycResData k hk) a ((cycGroup k hk).mul b c)))
             (zgLinExt (fun h => [(h, -1)]) (barPhi2 (cycGroup k hk) (cycResData k hk) a b)))) = _
  rw [cyc_barPhi2 k hk, cyc_barPhi2 k hk, cyc_barPhi2 k hk, cyc_barPhi2 k hk,
      zgLinExt_add, zgLinExt_add, zgLinExt_add, zgLinExt_comp, zgLinExt_comp, zgLinExt_comp,
      zgEval_add, zgEval_add, zgEval_add, zgEval_linExt, zgEval_linExt, zgEval_linExt, zgEval_linExt]
  have hz_one : ∀ u : ZG (CycEven k),
      (u = mkZG [((cycGroup k hk).one, 1)] ∨ u = zgZero) →
      zgEval (fun x => evalList (fun y => intSgn (Int.ofNat y.val)) (cycPrefix k hk x.val)) u = 0 := by
    intro u hu
    rcases hu with rfl | rfl
    · simp [mkZG, zgEval, evalList, cycGroup, cycPrefix]
    · simp [zgZero, zgEval, evalList]
  have hz_neg : ∀ u : ZG (CycEven k),
      (u = mkZG [((cycGroup k hk).one, 1)] ∨ u = zgZero) →
      zgEval (fun x => evalList (fun y => intSgn (Int.ofNat y.val))
        (linExtList (fun h => cycPrefix k hk h.val) [(x, -1)])) u = 0 := by
    intro u hu
    rcases hu with rfl | rfl
    · simp [mkZG, zgEval, evalList, linExtList, cycGroup, cycPrefix]
    · simp [zgZero, zgEval, evalList]
  have hor : ∀ x y : CycEven k,
      (if 2 * k ≤ x.val + y.val then mkZG [((cycGroup k hk).one, 1)]
        else zgZero) = mkZG [((cycGroup k hk).one, 1)] ∨
      (if 2 * k ≤ x.val + y.val then mkZG [((cycGroup k hk).one, 1)]
        else zgZero) = zgZero := by
    intro x y; by_cases h : 2 * k ≤ x.val + y.val <;> simp [h]
  rw [hz_neg _ (hor ((cycGroup k hk).mul a b) c),
      hz_one _ (hor a ((cycGroup k hk).mul b c)),
      hz_neg _ (hor a b)]
  by_cases hbc : 2 * k ≤ b.val + c.val
  · rw [if_pos hbc, if_pos hbc, Int.mul_one, Int.add_zero, Int.add_zero, Int.add_zero]
    change evalList (fun x => evalList (fun y => intSgn (Int.ofNat y.val))
      (linExtList (fun h => cycPrefix k hk h.val) [((cycGroup k hk).mul a x, 1)]))
      [((cycGroup k hk).one, 1)] = Int.ofNat (a.val % 2)
    rw [p_evalList_single, Int.one_mul, p_evalList_linExtList, p_evalList_single, Int.one_mul,
        (cyc_isGroup k hk).mul_one]
    exact evalList_cycPrefix_sgn k hk a.val (by omega)
  · rw [if_neg hbc, if_neg hbc]
    simp [zgZero, zgEval, evalList]

private theorem cyc_deg1_not_coboundary (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ u : Int, ∀ a : CycEven k,
      extractBar1 (cycResData k hk) (cycSgnCocycle k) a = barDelta0 (cycSgnMod k) u a := by
  have hneg : ∀ x : Int, Int.neg x = -x := fun _ => rfl
  have hadd : ∀ x y : Int, Int.add x y = x + y := fun _ _ => rfl
  rintro ⟨u, hu⟩
  have hs1 : intSgn (Int.ofNat 1) = -1 := rfl
  have h1 := hu ⟨1, by omega⟩
  rw [cyc_extractBar1_closed k hk] at h1
  simp only [barDelta0, gSub, cycSgnMod, hs1, hneg, hadd] at h1
  change (1 : Int) = -1 * u + -u at h1
  omega

private theorem cyc_deg1_two_torsion (k : Nat) (hk : 1 ≤ k) :
    ∃ u : Int, ∀ a : CycEven k,
      2 * extractBar1 (cycResData k hk) (cycSgnCocycle k) a = barDelta0 (cycSgnMod k) u a := by
  have hneg : ∀ x : Int, Int.neg x = -x := fun _ => rfl
  have hadd : ∀ x y : Int, Int.add x y = x + y := fun _ _ => rfl
  refine ⟨-1, fun a => ?_⟩
  rw [cyc_extractBar1_closed k hk]
  simp only [barDelta0, gSub, cycSgnMod, intSgn, hneg, hadd]
  change 2 * ((a.val % 2 : Nat) : Int) = (if (a.val : Int) % 2 = 0 then (1 : Int) else -1) * (-1) + -(-1)
  have hm : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
  rcases hm with hm | hm
  · have h1 : (a.val : Int) % 2 = 0 := by omega
    simp [hm, h1]
  · have h1 : ¬ (a.val : Int) % 2 = 0 := by omega
    simp [hm, h1]

private theorem cyc_deg3_not_coboundary (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ h : CycEven k → CycEven k → Int, ∀ a b c : CycEven k,
      extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k) a b c =
        barDelta2 (cycGroup k hk) (cycSgnMod k) h a b c := by
  have hneg : ∀ x : Int, Int.neg x = -x := fun _ => rfl
  have hadd : ∀ x y : Int, Int.add x y = x + y := fun _ _ => rfl
  rintro ⟨h, hh⟩
  let g1 : CycEven k := ⟨1, by omega⟩
  let S : Nat → Int := fun n =>
    sumOver (fun j => h ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range n)
  let T : Nat → Int := fun n =>
    sumOver (fun j => h ⟨(1 + j) % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range n)
  have hsum_app : ∀ (f : Nat → Int) (L1 L2 : List Nat),
      sumOver f (L1 ++ L2) = sumOver f L1 + sumOver f L2 := by
    intro f L1 L2
    induction L1 with
    | nil => simp [sumOver]
    | cons x xs ihL => simp only [List.cons_append, sumOver, ihL]; omega
  have hsum_step : ∀ n : Nat, n ≤ 2 * k →
      sumOver (fun j =>
        extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k)
          g1 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range n) =
      -(S n + T n) +
        sumOver (fun j =>
          h g1 ⟨(j % (2 * k) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ -
          h g1 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩) (List.range n) := by
    intro n hn
    induction n with
    | zero => simp [S, T, sumOver]
    | succ m ih =>
      simp only [S, T, List.range_succ, hsum_app] at ih ⊢
      rw [ih (by omega)]
      simp only [sumOver, Int.add_zero]
      have hpt := hh g1 ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩ g1
      rw [hpt]
      simp only [barDelta2, gSub, cycSgnMod, cycGroup, intSgn, hneg, hadd]
      have h1mod : (g1.val + m % (2 * k)) % (2 * k) = (1 + m) % (2 * k) := Nat.add_mod_mod 1 m (2 * k)
      have hfin1 : (⟨(g1.val + m % (2 * k)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : CycEven k) =
          ⟨(1 + m) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h1mod
      have hfin2 : (⟨(m % (2 * k) + g1.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : CycEven k) =
          ⟨(m % (2 * k) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := rfl
      have hg1sgn : (if Int.ofNat g1.val % 2 = 0 then (1 : Int) else -1) = -1 := rfl
      rw [hfin1, hfin2, hg1sgn]
      omega
  have hS_eq_T : S (2 * k) = T (2 * k) := by
    have hshift : ∀ n : Nat,
        sumOver (fun j => h ⟨(1 + j) % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range n) +
          h ⟨0, by omega⟩ g1 =
        h ⟨n % (2 * k), Nat.mod_lt _ (by omega)⟩ g1 +
          sumOver (fun j => h ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range n) := by
      intro n
      induction n with
      | zero => simp [sumOver]
      | succ m ih =>
        simp only [List.range_succ, hsum_app, sumOver, Int.add_zero]
        have hm1 : (⟨(1 + m) % (2 * k), Nat.mod_lt _ (by omega)⟩ : CycEven k) =
            ⟨(m + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [Nat.add_comm])
        rw [hm1]
        omega
    have h2k := hshift (2 * k)
    simp only [Nat.mod_self] at h2k
    simp only [S, T]
    omega
  have htele : sumOver (fun j =>
      h g1 ⟨(j % (2 * k) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ -
      h g1 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩) (List.range (2 * k)) = 0 := by
    have hgen : ∀ n : Nat,
        sumOver (fun j =>
          h g1 ⟨(j % (2 * k) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ -
          h g1 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩) (List.range n) =
        h g1 ⟨n % (2 * k), Nat.mod_lt _ (by omega)⟩ - h g1 ⟨0, by omega⟩ := by
      intro n
      induction n with
      | zero => simp [sumOver]
      | succ m ih =>
        simp only [List.range_succ, hsum_app, ih, sumOver, Int.add_zero]
        have hm1 : (⟨(m % (2 * k) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : CycEven k) =
            ⟨(m + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.mod_add_mod m (2 * k) 1)
        rw [hm1]
        omega
    have h0 : (⟨(2 * k) % (2 * k), Nat.mod_lt _ (by omega)⟩ : CycEven k) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self _)
    rw [hgen (2 * k), h0]
    omega
  have hlhs : sumOver (fun j =>
      extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k)
        g1 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range (2 * k)) = 1 := by
    have hgen : ∀ n : Nat, n ≤ 2 * k →
        sumOver (fun j =>
          extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k)
            g1 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ g1) (List.range n) =
          if n = 2 * k then 1 else 0 := by
      intro n hn
      induction n with
      | zero => simp [sumOver]; omega
      | succ m ih =>
        simp only [List.range_succ, hsum_app, ih (by omega), sumOver, Int.add_zero]
        rw [cyc_extractBar3_closed k hk]
        simp only [g1, Nat.mod_eq_of_lt (show m < 2 * k by omega)]
        by_cases htop : m + 1 = 2 * k
        · have hne : m ≠ 2 * k := by omega
          have hge : 2 * k ≤ m + 1 := by omega
          simp [htop, hne]
        · have hne : m ≠ 2 * k := by omega
          have hlt : ¬ (2 * k ≤ m + 1) := by omega
          simp [htop, hne, hlt]
    rw [hgen (2 * k) (Nat.le_refl _), if_pos rfl]
  have heq := hsum_step (2 * k) (Nat.le_refl _)
  rw [hlhs, hS_eq_T, htele] at heq
  omega

private theorem cyc_deg3_two_torsion (k : Nat) (hk : 1 ≤ k) :
    ∃ h : CycEven k → CycEven k → Int, ∀ a b c : CycEven k,
      2 * extractBar3 (cycGroup k hk) (cycResData k hk) (cycSgnCocycle k) a b c =
        barDelta2 (cycGroup k hk) (cycSgnMod k) h a b c := by
  have hneg : ∀ x : Int, Int.neg x = -x := fun _ => rfl
  have hadd : ∀ x y : Int, Int.add x y = x + y := fun _ _ => rfl
  refine ⟨fun b c => -(if 2 * k ≤ b.val + c.val then 1 else 0), fun a b c => ?_⟩
  rw [cyc_extractBar3_closed k hk]
  simp only [barDelta2, gSub, cycSgnMod, cycGroup, intSgn, hneg, hadd]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hcarry :
      (if 2 * k ≤ b.val + c.val then (1 : Int) else 0) -
      (if 2 * k ≤ (a.val + b.val) % (2 * k) + c.val then 1 else 0) +
      (if 2 * k ≤ a.val + (b.val + c.val) % (2 * k) then 1 else 0) -
      (if 2 * k ≤ a.val + b.val then 1 else 0) = 0 := by
    by_cases hab : 2 * k ≤ a.val + b.val <;> by_cases hbc : 2 * k ≤ b.val + c.val
    · have h1 : (a.val + b.val) % (2 * k) = a.val + b.val - 2 * k := by
        have hsub : a.val + b.val = (a.val + b.val - 2 * k) + 2 * k := by omega
        calc (a.val + b.val) % (2 * k) = ((a.val + b.val - 2 * k) + 2 * k) % (2 * k) := congrArg (· % (2 * k)) hsub
          _ = (a.val + b.val - 2 * k) % (2 * k) := Nat.add_mod_right _ _
          _ = a.val + b.val - 2 * k := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + c.val) % (2 * k) = b.val + c.val - 2 * k := by
        have hsub : b.val + c.val = (b.val + c.val - 2 * k) + 2 * k := by omega
        calc (b.val + c.val) % (2 * k) = ((b.val + c.val - 2 * k) + 2 * k) % (2 * k) := congrArg (· % (2 * k)) hsub
          _ = (b.val + c.val - 2 * k) % (2 * k) := Nat.add_mod_right _ _
          _ = b.val + c.val - 2 * k := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      by_cases h3 : 2 * k ≤ a.val + b.val - 2 * k + c.val
      · have h4 : 2 * k ≤ a.val + (b.val + c.val - 2 * k) := by omega
        simp [hab, hbc, h3, h4]
      · have h4 : ¬ (2 * k ≤ a.val + (b.val + c.val - 2 * k)) := by omega
        simp [hab, hbc, h3, h4]
    · have h1 : (a.val + b.val) % (2 * k) = a.val + b.val - 2 * k := by
        have hsub : a.val + b.val = (a.val + b.val - 2 * k) + 2 * k := by omega
        calc (a.val + b.val) % (2 * k) = ((a.val + b.val - 2 * k) + 2 * k) % (2 * k) := congrArg (· % (2 * k)) hsub
          _ = (a.val + b.val - 2 * k) % (2 * k) := Nat.add_mod_right _ _
          _ = a.val + b.val - 2 * k := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + c.val) % (2 * k) = b.val + c.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h4 : 2 * k ≤ a.val + (b.val + c.val) := by omega
      have h3 : ¬ (2 * k ≤ a.val + b.val - 2 * k + c.val) := by omega
      simp [hab, hbc, h3, h4]
    · have h1 : (a.val + b.val) % (2 * k) = a.val + b.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + c.val) % (2 * k) = b.val + c.val - 2 * k := by
        have hsub : b.val + c.val = (b.val + c.val - 2 * k) + 2 * k := by omega
        calc (b.val + c.val) % (2 * k) = ((b.val + c.val - 2 * k) + 2 * k) % (2 * k) := congrArg (· % (2 * k)) hsub
          _ = (b.val + c.val - 2 * k) % (2 * k) := Nat.add_mod_right _ _
          _ = b.val + c.val - 2 * k := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : 2 * k ≤ a.val + b.val + c.val := by omega
      have h4 : ¬ (2 * k ≤ a.val + (b.val + c.val - 2 * k)) := by omega
      simp [hab, hbc, h3, h4]
    · have h1 : (a.val + b.val) % (2 * k) = a.val + b.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + c.val) % (2 * k) = b.val + c.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      by_cases h3 : 2 * k ≤ a.val + b.val + c.val
      · have h4 : 2 * k ≤ a.val + (b.val + c.val) := by omega
        simp [hab, hbc, h3, h4]
      · have h4 : ¬ (2 * k ≤ a.val + (b.val + c.val)) := by omega
        simp [hab, hbc, h3, h4]
  change 2 * (((a.val % 2 : Nat) : Int) * (if 2 * k ≤ b.val + c.val then (1 : Int) else 0)) =
    ((if (a.val : Int) % 2 = 0 then (1 : Int) else -1) * -(if 2 * k ≤ b.val + c.val then 1 else 0) +
      - -(if 2 * k ≤ (a.val + b.val) % (2 * k) + c.val then 1 else 0)) +
      -(if 2 * k ≤ a.val + (b.val + c.val) % (2 * k) then 1 else 0) +
      - -(if 2 * k ≤ a.val + b.val then 1 else 0)
  have hm : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
  rcases hm with hm | hm
  · have h1 : (a.val : Int) % 2 = 0 := by omega
    simp only [hm, h1, ite_true]
    by_cases hA : 2 * k ≤ b.val + c.val <;> by_cases hB : 2 * k ≤ (a.val + b.val) % (2 * k) + c.val <;> by_cases hC : 2 * k ≤ a.val + (b.val + c.val) % (2 * k) <;> by_cases hD : 2 * k ≤ a.val + b.val <;> simp only [hA, hB, hC, hD, ite_true, ite_false] at hcarry ⊢ <;> omega
  · have h1 : ¬ (a.val : Int) % 2 = 0 := by omega
    simp only [hm, h1, ite_false]
    by_cases hA : 2 * k ≤ b.val + c.val <;> by_cases hB : 2 * k ≤ (a.val + b.val) % (2 * k) + c.val <;> by_cases hC : 2 * k ≤ a.val + (b.val + c.val) % (2 * k) <;> by_cases hD : 2 * k ≤ a.val + b.val <;> simp only [hA, hB, hC, hD, ite_true, ite_false] at hcarry ⊢ <;> omega

end OMA.S_mo_296247

/-- Verified solution to `mo-296247`. -/
theorem OMA.solution : type_of% @OMA.S_mo_296247.main := by
  open OMA.S_mo_296247 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Pillar 1
    intro G M grp m hgrp hm
    exact ⟨barDelta1_barDelta0 hm, barDelta2_barDelta1 hgrp hm, barDelta3_barDelta2 hgrp hm⟩
  · -- Pillar 2
    intro G M grp m R hgrp hm hR
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨hR.eps_sM1 1, d1_barPhi1 hR, d2_barPhi2 hR, d3_barPhi3 hgrp hR⟩
    · exact ⟨extractBar1_cocycle hm hR, extractBar2_cocycle hgrp hm hR,
        extractBar3_cocycle hgrp hm hR⟩
    · exact ⟨extractBar1_coboundary hm hR, extractBar2_coboundary hm hR,
        extractBar3_coboundary hgrp hm hR⟩
    · intro R' hR' h0 h1 h2 heps hd1 hd2 hm0a hm0p hm1a hm1p
      exact homotopy_independence hm hR hR' h0 h1 h2 heps hd1 hd2 hm0a hm0p hm1a hm1p
  · -- Pillar 3
    refine ⟨pg_isGroup, pgSgnMod_isGModule, pgResData_isContracted, pgOrientCocycle_isGHom,
      pg_extractBar2_closed, ?_, pg_infinite_order⟩
    exact extractBar2_cocycle pg_isGroup pgSgnMod_isGModule pgResData_isContracted
      pgOrientCocycle pgOrientCocycle_isGHom (fun _ => by simp [pgResData, pgOrientCocycle, pgSgnMod, zgZero, zgEval, evalList])
  · -- Pillar 4
    intro k hk
    have hgrp := cyc_isGroup k hk
    have hmod := cycSgnMod_isGModule k hk
    have hres := cycResData_isContracted k hk
    have hhom := cycSgnCocycle_isGHom k hk
    have hd2 := cycSgnCocycle_d2 k hk
    refine ⟨hgrp, hmod, hres, hhom, hd2,
      cyc_extractBar1_closed k hk,
      extractBar1_cocycle hmod hres (cycSgnCocycle k) hhom hd2,
      cyc_deg1_not_coboundary k hk,
      cyc_deg1_two_torsion k hk,
      cyc_extractBar3_closed k hk,
      extractBar3_cocycle hgrp hmod hres (cycSgnCocycle k) hhom hd2,
      cyc_deg3_not_coboundary k hk,
      cyc_deg3_two_torsion k hk⟩
