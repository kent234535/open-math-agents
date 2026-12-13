import OMAStatements.S_mo_292291

namespace OMA.P_mo_292291

open OMA.S_mo_292291

private lemma deg_zero {P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) : deg 0 = 0 :=
  (picZeroZero hdeg).2

private lemma deg_neg {P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) (a : P) : deg (-a) = -deg a := by
  have h1 : deg a + deg (-a) = 0 := by
    rw [← hdeg a (-a), add_neg_cancel, deg_zero hdeg]
  have h2 : deg a + deg (-a) = deg a + -deg a := by
    rw [h1, Int.add_right_neg]
  exact Int.add_left_cancel h2

private lemma deg_sub {P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) (a b : P) : deg (a - b) = deg a - deg b := by
  rw [sub_eq_add_neg, hdeg, deg_neg hdeg, Int.sub_eq_add_neg]

private lemma deg_diff_one {P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) (l1 l2 : PicOne deg) : deg (l2.1 - l1.1) = 0 := by
  rw [deg_sub hdeg, l2.2, l1.2]
  rfl

private lemma iota_picAction {X P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg)
    {iota : X → PicOne deg} {iotaInv : PicOne deg → X}
    (hiso : IsAbelJacobiIso deg iota iotaInv)
    (y : X) (g : PicZero deg) :
    (iota (picAction hdeg iota iotaInv y g)).1 = (iota y).1 + g.1 :=
  congrArg Subtype.val (hiso.2 ⟨(iota y).1 + g.1, _⟩)

private lemma picOne_ext {P : Type} [AddCommGroup P] {deg : P → Int}
    {a b : PicOne deg} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

private lemma picZero_ext {P : Type} [AddCommGroup P] {deg : P → Int}
    {a b : PicZero deg} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

private lemma iota_inj {X P : Type} [AddCommGroup P] {deg : P → Int}
    {iota : X → PicOne deg} {iotaInv : PicOne deg → X}
    (hiso : IsAbelJacobiIso deg iota iotaInv)
    {y1 y2 : X} (h : (iota y1).1 = (iota y2).1) : y1 = y2 := by
  have h1 : iota y1 = iota y2 := picOne_ext h
  have h2 := congrArg iotaInv h1
  rw [hiso.1, hiso.1] at h2
  exact h2

lemma part1_core {X P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg)
    (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (hiso : IsAbelJacobiIso deg iota iotaInv) :
    (∀ y : X, picAction hdeg iota iotaInv y (picZeroZero hdeg) = y) ∧
    (∀ (y : X) (g1 g2 : PicZero deg),
      picAction hdeg iota iotaInv (picAction hdeg iota iotaInv y g1) g2 =
        picAction hdeg iota iotaInv y (picZeroAdd hdeg g1 g2)) ∧
    (∃ psi : X × X → X × PicZero deg,
      (∀ y1 y2 : X, (psi (y1, y2)).1 = y1 ∧ (psi (y1, y2)).2.1 = (iota y2).1 - (iota y1).1) ∧
      (∀ p : X × PicZero deg, psi (shearMap hdeg iota iotaInv p) = p) ∧
      (∀ q : X × X, shearMap hdeg iota iotaInv (psi q) = q)) ∧
    (∀ y1 y2 : X, ∃ g : PicZero deg,
      picAction hdeg iota iotaInv y1 g = y2 ∧
      ∀ g' : PicZero deg, picAction hdeg iota iotaInv y1 g' = y2 → g' = g) ∧
    (∀ act : X → PicZero deg → X,
      (∀ (y : X) (g : PicZero deg), (iota (act y g)).1 = (iota y).1 + g.1) →
      act = picAction hdeg iota iotaInv) := by
  have hzero : ∀ y : X, picAction hdeg iota iotaInv y (picZeroZero hdeg) = y := by
    intro y
    apply iota_inj hiso
    rw [iota_picAction hdeg hiso]
    exact add_zero (iota y).1
  have hmul : ∀ (y : X) (g1 g2 : PicZero deg),
      picAction hdeg iota iotaInv (picAction hdeg iota iotaInv y g1) g2 =
        picAction hdeg iota iotaInv y (picZeroAdd hdeg g1 g2) := by
    intro y g1 g2
    apply iota_inj hiso
    rw [iota_picAction hdeg hiso, iota_picAction hdeg hiso, iota_picAction hdeg hiso]
    exact add_assoc (iota y).1 g1.1 g2.1
  let diffG : X → X → PicZero deg :=
    fun y1 y2 => ⟨(iota y2).1 - (iota y1).1, deg_diff_one hdeg (iota y1) (iota y2)⟩
  let psi : X × X → X × PicZero deg := fun q => (q.1, diffG q.1 q.2)
  have hact_diff : ∀ y1 y2 : X, picAction hdeg iota iotaInv y1 (diffG y1 y2) = y2 := by
    intro y1 y2
    apply iota_inj hiso
    rw [iota_picAction hdeg hiso]
    dsimp only [diffG]
    rw [sub_eq_add_neg, add_comm (iota y2).1 (-(iota y1).1), ← add_assoc,
      add_neg_cancel, zero_add]
  have hdiff_act : ∀ (y : X) (g : PicZero deg),
      diffG y (picAction hdeg iota iotaInv y g) = g := by
    intro y g
    apply picZero_ext
    dsimp only [diffG]
    rw [iota_picAction hdeg hiso, sub_eq_add_neg, add_comm (iota y).1 g.1,
      add_assoc, add_neg_cancel, add_zero]
  refine ⟨hzero, hmul, ?_, ?_, ?_⟩
  · refine ⟨psi, ?_, ?_, ?_⟩
    · intro y1 y2
      exact ⟨rfl, rfl⟩
    · intro ⟨y, g⟩
      unfold shearMap
      dsimp only [psi]
      rw [hdiff_act]
    · intro ⟨y1, y2⟩
      unfold shearMap
      dsimp only [psi]
      rw [hact_diff]
  · intro y1 y2
    refine ⟨diffG y1 y2, hact_diff y1 y2, ?_⟩
    intro g' hg'
    rw [← hg', hdiff_act]
  · intro act hact
    funext y g
    apply iota_inj hiso
    rw [hact y g, iota_picAction hdeg hiso]

lemma part2_core {X1 X2 P1 P2 : Type} [AddCommGroup P1] [AddCommGroup P2]
    {deg1 : P1 → Int} {deg2 : P2 → Int}
    (hdeg1 : IsGradedPic deg1) (hdeg2 : IsGradedPic deg2)
    (iota1 : X1 → PicOne deg1) (iotaInv1 : PicOne deg1 → X1)
    (iota2 : X2 → PicOne deg2) (iotaInv2 : PicOne deg2 → X2)
    (fX : X1 → X2) (fP : P1 → P2)
    (hiso1 : IsAbelJacobiIso deg1 iota1 iotaInv1)
    (hiso2 : IsAbelJacobiIso deg2 iota2 iotaInv2)
    (hfP_add : ∀ a b : P1, fP (a + b) = fP a + fP b)
    (hdegCompat : ∀ a : P1, deg2 (fP a) = deg1 a)
    (hiotaCompat : ∀ y : X1, (iota2 (fX y)).1 = fP (iota1 y).1)
    (y : X1) (g : PicZero deg1) :
    let g2 : PicZero deg2 := ⟨fP g.1, Eq.trans (hdegCompat g.1) g.2⟩
    fX (picAction hdeg1 iota1 iotaInv1 y g) =
      picAction hdeg2 iota2 iotaInv2 (fX y) g2 ∧
    let q := shearMap hdeg1 iota1 iotaInv1 (y, g)
    (fX q.1, fX q.2) = shearMap hdeg2 iota2 iotaInv2 (fX y, g2) := by
  let g2 : PicZero deg2 := ⟨fP g.1, Eq.trans (hdegCompat g.1) g.2⟩
  have hact : fX (picAction hdeg1 iota1 iotaInv1 y g) =
      picAction hdeg2 iota2 iotaInv2 (fX y) g2 := by
    apply iota_inj hiso2
    have hL : (iota2 (fX (picAction hdeg1 iota1 iotaInv1 y g))).1 = fP (iota1 y).1 + fP g.1 := by
      rw [hiotaCompat, iota_picAction hdeg1 hiso1, hfP_add]
    have hR : (iota2 (picAction hdeg2 iota2 iotaInv2 (fX y) g2)).1 = fP (iota1 y).1 + fP g.1 := by
      rw [iota_picAction hdeg2 hiso2, hiotaCompat]
    exact hL.trans hR.symm
  refine ⟨hact, ?_⟩
  unfold shearMap
  dsimp only
  rw [hact]

lemma part3_core {X P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg)
    (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (hiso : IsAbelJacobiIso deg iota iotaInv)
    (e : X) :
    ∃ (trivInv : X → PicZero deg) (addE : X → X → X),
      (∀ y : X, (trivInv y).1 = (iota y).1 - (iota e).1) ∧
      (∀ g : PicZero deg, trivInv (picAction hdeg iota iotaInv e g) = g) ∧
      (∀ y : X, picAction hdeg iota iotaInv e (trivInv y) = y) ∧
      (∀ y1 y2 : X, addE y1 y2 = picAction hdeg iota iotaInv y1 (trivInv y2)) ∧
      (∀ y : X, addE y e = y) ∧
      (∀ y1 y2 : X, addE y1 y2 = addE y2 y1) ∧
      (∀ y1 y2 y3 : X, addE (addE y1 y2) y3 = addE y1 (addE y2 y3)) ∧
      (∀ y : X, ∃ yInv : X, addE y yInv = e) ∧
      (∀ g1 g2 : PicZero deg,
        picAction hdeg iota iotaInv e (picZeroAdd hdeg g1 g2) =
          addE (picAction hdeg iota iotaInv e g1) (picAction hdeg iota iotaInv e g2)) := by
  let trivInv : X → PicZero deg :=
    fun y => ⟨(iota y).1 - (iota e).1, deg_diff_one hdeg (iota e) (iota y)⟩
  let addE : X → X → X :=
    fun y1 y2 => picAction hdeg iota iotaInv y1 (trivInv y2)
  have hiota_addE : ∀ y1 y2 : X,
      (iota (addE y1 y2)).1 = (iota y1).1 + ((iota y2).1 - (iota e).1) := by
    intro y1 y2
    exact iota_picAction hdeg hiso y1 (trivInv y2)
  have htriv_act : ∀ g : PicZero deg, trivInv (picAction hdeg iota iotaInv e g) = g := by
    intro g
    apply picZero_ext
    dsimp only [trivInv]
    rw [iota_picAction hdeg hiso, sub_eq_add_neg, add_comm (iota e).1 g.1,
      add_assoc, add_neg_cancel, add_zero]
  have hact_triv : ∀ y : X, picAction hdeg iota iotaInv e (trivInv y) = y := by
    intro y
    apply iota_inj hiso
    rw [iota_picAction hdeg hiso]
    dsimp only [trivInv]
    rw [sub_eq_add_neg, add_comm (iota y).1 (-(iota e).1), ← add_assoc,
      add_neg_cancel, zero_add]
  refine ⟨trivInv, addE, fun _ => rfl, htriv_act, hact_triv, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    apply iota_inj hiso
    rw [hiota_addE, sub_eq_add_neg, add_neg_cancel, add_zero]
  · intro y1 y2
    apply iota_inj hiso
    rw [hiota_addE, hiota_addE, sub_eq_add_neg, sub_eq_add_neg,
      ← add_assoc, add_comm (iota y1).1 (iota y2).1, add_assoc]
  · intro y1 y2 y3
    apply iota_inj hiso
    rw [hiota_addE, hiota_addE, hiota_addE, hiota_addE]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_assoc, add_assoc, add_assoc, ← add_assoc (-(iota e).1) (iota y3).1,
      add_comm (-(iota e).1) (iota y3).1, add_assoc (iota y3).1, ← add_assoc]
  · intro y
    let negG : PicZero deg :=
      ⟨(iota e).1 - (iota y).1, deg_diff_one hdeg (iota y) (iota e)⟩
    refine ⟨picAction hdeg iota iotaInv e negG, ?_⟩
    apply iota_inj hiso
    rw [hiota_addE, iota_picAction hdeg hiso]
    dsimp only [negG]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (iota e).1 ((iota e).1 + -(iota y).1),
      add_assoc, add_neg_cancel, add_zero, add_comm (iota e).1 (-(iota y).1),
      ← add_assoc, add_neg_cancel, zero_add]
  · intro g1 g2
    apply iota_inj hiso
    rw [hiota_addE, iota_picAction hdeg hiso, iota_picAction hdeg hiso, iota_picAction hdeg hiso]
    dsimp only [picZeroAdd]
    rw [sub_eq_add_neg, add_comm (iota e).1 g2.1, add_assoc g2.1 (iota e).1,
      add_neg_cancel, add_zero, add_assoc]

end OMA.P_mo_292291

theorem OMA.solution : type_of% @OMA.S_mo_292291.main :=
  ⟨fun hdeg iota iotaInv hiso => OMA.P_mo_292291.part1_core hdeg iota iotaInv hiso,
   fun hdeg1 hdeg2 iota1 iotaInv1 iota2 iotaInv2 fX fP hiso1 hiso2 hfP hdegC hiotaC y g =>
     OMA.P_mo_292291.part2_core hdeg1 hdeg2 iota1 iotaInv1 iota2 iotaInv2 fX fP
       hiso1 hiso2 hfP hdegC hiotaC y g,
   fun hdeg iota iotaInv hiso e => OMA.P_mo_292291.part3_core hdeg iota iotaInv hiso e⟩
