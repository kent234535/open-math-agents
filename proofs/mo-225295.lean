import OMAStatements.S_mo_225295

/-!
# Proof of MathOverflow 225295: Non-Algebraic Tensor Products for Algebraic Triangulated Categories

Complete, purely constructive (zero `Classical.choice`) proof of `OMA.S_mo_225295.main`:
1. Universal DG-cone annihilation (Schwede's obstruction) via explicit degree `-1` homotopy `sInc ∘ proj`.
2. Universal graded Eckmann-Hilton for DG-monoidal enhancements via unit conjugation and Koszul interchange.
3. Characteristic-`2` cohomological commutativity of `H^*(End_M(1))`.
4. Concrete characteristic-`2` DG-monoidal enhancement of Morava `K(n)_* = F_2[v_n, v_n^{-1}]`.
5. Concrete non-embeddability of `Z/4` into `H^*(End_C(Cone(2 • id_X)))` and of `M_2(K(n)_*)` into
   `H^*(End_M(1))` for any characteristic-`2` DG-monoidal category `M`.
-/

namespace OMA.P_mo_225295

open OMA.S_mo_225295

/-! ## Section 1: Abelian Group, Degree Transport, and Cochain Helpers -/

private theorem ab_add_right_neg (A : AbGroup) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_unique (A : AbGroup) (x y : A.Carrier) (h : A.add x y = A.zero) :
    y = A.neg x := by
  calc
    y = A.add A.zero y := (A.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.add x y) := A.add_assoc _ _ _
    _ = A.add (A.neg x) A.zero := by rw [h]
    _ = A.neg x := A.add_zero _

private theorem ab_neg_neg (A : AbGroup) (x : A.Carrier) : A.neg (A.neg x) = x := by
  exact (ab_neg_unique A (A.neg x) x (A.add_left_neg x)).symm

private theorem ab_neg_add (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  refine (ab_neg_unique A (A.add x y) (A.add (A.neg x) (A.neg y)) ?_).symm
  calc
    A.add (A.add x y) (A.add (A.neg x) (A.neg y))
        = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
          rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
              ← A.add_assoc x]
    _ = A.add A.zero A.zero := by rw [ab_add_right_neg, ab_add_right_neg]
    _ = A.zero := A.add_zero _

private theorem ab_sub_self (A : AbGroup) (x : A.Carrier) : A.sub x x = A.zero :=
  ab_add_right_neg A x

private theorem ab_add_sub_cancel (A : AbGroup) (x y : A.Carrier) :
    A.add (A.sub x y) y = x := by
  unfold AbGroup.sub
  rw [A.add_assoc, A.add_left_neg, A.add_zero]

private theorem ab_sub_add_sub (A : AbGroup) (x y z : A.Carrier) :
    A.add (A.sub x y) (A.sub y z) = A.sub x z := by
  unfold AbGroup.sub
  rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_left_neg, A.zero_add]

private theorem ab_sub_add_distrib (A : AbGroup) (x1 y1 x2 y2 : A.Carrier) :
    A.sub (A.add x1 x2) (A.add y1 y2) = A.add (A.sub x1 y1) (A.sub x2 y2) := by
  unfold AbGroup.sub
  rw [ab_neg_add, A.add_assoc, ← A.add_assoc x2, A.add_comm x2 (A.neg y1),
      A.add_assoc (A.neg y1), ← A.add_assoc x1]

private theorem ab_sub_sub_distrib (A : AbGroup) (x1 y1 x2 y2 : A.Carrier) :
    A.sub (A.sub x1 x2) (A.sub y1 y2) = A.sub (A.sub x1 y1) (A.sub x2 y2) := by
  unfold AbGroup.sub
  rw [ab_neg_add, ab_neg_neg, ab_neg_add, ab_neg_neg]
  rw [A.add_assoc, ← A.add_assoc (A.neg x2), A.add_comm (A.neg x2) (A.neg y1),
      A.add_assoc (A.neg y1), ← A.add_assoc x1]

private theorem ab_nsmul_add (A : AbGroup) (k : Nat) (x y : A.Carrier) :
    A.nsmul k (A.add x y) = A.add (A.nsmul k x) (A.nsmul k y) := by
  induction k with
  | zero => exact (A.add_zero A.zero).symm
  | succ k ih =>
    simp only [AbGroup.nsmul, ih]
    rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.nsmul k x),
        A.add_assoc (A.nsmul k x), ← A.add_assoc x]

private theorem ab_zsmul_add (A : AbGroup) (n : Int) (x y : A.Carrier) :
    A.zsmul n (A.add x y) = A.add (A.zsmul n x) (A.zsmul n y) := by
  cases n with
  | ofNat k => exact ab_nsmul_add A k x y
  | negSucc k =>
    simp only [AbGroup.zsmul]
    rw [ab_nsmul_add, ab_neg_add]

private theorem ab_zsmul_one (A : AbGroup) (x : A.Carrier) : A.zsmul 1 x = x := by
  change A.add x A.zero = x
  exact A.add_zero x

private theorem ab_zsmul_neg_one (A : AbGroup) (x : A.Carrier) : A.zsmul (-1) x = A.neg x := by
  change A.neg (A.add x A.zero) = A.neg x
  rw [A.add_zero]

private theorem ab_zsmul_two (A : AbGroup) (x : A.Carrier) : A.zsmul 2 x = A.add x x := by
  change A.add x (A.add x A.zero) = A.add x x
  rw [A.add_zero]

private theorem ab_sub_neg_eq_two (A : AbGroup) (x : A.Carrier) :
    A.sub x (A.neg x) = A.zsmul 2 x := by
  unfold AbGroup.sub
  rw [ab_neg_neg, ab_zsmul_two]

private theorem ab_zsmul_signZ_sq (A : AbGroup) (m : Int) (x : A.Carrier) :
    A.zsmul (signZ m) (A.zsmul (signZ m) x) = x := by
  unfold signZ
  split
  · rw [ab_zsmul_one, ab_zsmul_one]
  · rw [ab_zsmul_neg_one, ab_zsmul_neg_one, ab_neg_neg]

private theorem dCast_rfl {F : Int → AbGroup} {i : Int} (x : (F i).Carrier) :
    dCast (F := F) rfl x = x := rfl

private theorem dCast_dCast {F : Int → AbGroup} {i j k : Int}
    (h1 : i = j) (h2 : j = k) (x : (F i).Carrier) :
    dCast (F := F) h2 (dCast (F := F) h1 x) = dCast (F := F) (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem dCast_add {F : Int → AbGroup} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
    dCast (F := F) h ((F i).add x y) = (F j).add (dCast (F := F) h x) (dCast (F := F) h y) := by
  subst h; rfl

private theorem dCast_neg {F : Int → AbGroup} {i j : Int} (h : i = j) (x : (F i).Carrier) :
    dCast (F := F) h ((F i).neg x) = (F j).neg (dCast (F := F) h x) := by
  subst h; rfl

private theorem dCast_zero {F : Int → AbGroup} {i j : Int} (h : i = j) :
    dCast (F := F) h (F i).zero = (F j).zero := by
  subst h; rfl

private theorem dCast_zsmul {F : Int → AbGroup} {i j : Int} (h : i = j) (n : Int)
    (x : (F i).Carrier) :
    dCast (F := F) h ((F i).zsmul n x) = (F j).zsmul n (dCast (F := F) h x) := by
  subst h; rfl

private theorem dCast_d_fn (C : ChZ) {i j : Int} (h : i = j) (x : (C.deg i).Carrier) :
    (C.d j).fn (dCast (F := C.deg) h x) =
      dCast (F := C.deg) (congrArg (· + 1) h) ((C.d i).fn x) := by
  subst h; rfl

private theorem dCast_comp_left (C : DGCat) {X Y Z : C.Obj} {p p' q : Int} (hp : p = p')
    (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p' q (dCast (F := (C.Hom Y Z).deg) hp g) f =
      dCast (F := (C.Hom X Z).deg) (congrArg (· + q) hp) (C.comp p q g f) := by
  subst hp; rfl

private theorem dCast_comp_right (C : DGCat) {X Y Z : C.Obj} {p q q' : Int} (hq : q = q')
    (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q' g (dCast (F := (C.Hom X Y).deg) hq f) =
      dCast (F := (C.Hom X Z).deg) (congrArg (p + ·) hq) (C.comp p q g f) := by
  subst hq; rfl

private theorem dCast_tensorHom_left (M : DGMonCat) {X X' Y Y' : M.toDGCat.Obj}
    {p p' q : Int} (hp : p = p')
    (f : ((M.toDGCat.Hom X X').deg p).Carrier) (g : ((M.toDGCat.Hom Y Y').deg q).Carrier) :
    M.tensorHom p' q (dCast (F := (M.toDGCat.Hom X X').deg) hp f) g =
      dCast (F := (M.toDGCat.Hom (M.tensorObj X Y) (M.tensorObj X' Y')).deg)
        (congrArg (· + q) hp) (M.tensorHom p q f g) := by
  subst hp; rfl

private theorem dCast_tensorHom_right (M : DGMonCat) {X X' Y Y' : M.toDGCat.Obj}
    {p q q' : Int} (hq : q = q')
    (f : ((M.toDGCat.Hom X X').deg p).Carrier) (g : ((M.toDGCat.Hom Y Y').deg q).Carrier) :
    M.tensorHom p q' f (dCast (F := (M.toDGCat.Hom Y Y').deg) hq g) =
      dCast (F := (M.toDGCat.Hom (M.tensorObj X Y) (M.tensorObj X' Y')).deg)
        (congrArg (p + ·) hq) (M.tensorHom p q f g) := by
  subst hq; rfl

private theorem comp_nsmul_left (C : DGCat) {X Y Z : C.Obj} (p q : Int) (k : Nat)
    (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q (((C.Hom Y Z).deg p).nsmul k g) f =
      ((C.Hom X Z).deg (p + q)).nsmul k (C.comp p q g f) := by
  induction k with
  | zero => exact C.comp_zero_left p q f
  | succ k ih =>
    simp only [AbGroup.nsmul]
    rw [C.comp_add_left, ih]

private theorem comp_nsmul_right (C : DGCat) {X Y Z : C.Obj} (p q : Int) (k : Nat)
    (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q g (((C.Hom X Y).deg q).nsmul k f) =
      ((C.Hom X Z).deg (p + q)).nsmul k (C.comp p q g f) := by
  induction k with
  | zero => exact C.comp_zero_right p q g
  | succ k ih =>
    simp only [AbGroup.nsmul]
    rw [C.comp_add_right, ih]

private theorem comp_zsmul_left (C : DGCat) {X Y Z : C.Obj} (p q : Int) (n : Int)
    (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q (((C.Hom Y Z).deg p).zsmul n g) f =
      ((C.Hom X Z).deg (p + q)).zsmul n (C.comp p q g f) := by
  cases n with
  | ofNat k => exact comp_nsmul_left C p q k g f
  | negSucc k =>
    simp only [AbGroup.zsmul]
    rw [C.comp_neg_left, comp_nsmul_left]

private theorem comp_zsmul_right (C : DGCat) {X Y Z : C.Obj} (p q : Int) (n : Int)
    (g : ((C.Hom Y Z).deg p).Carrier) (f : ((C.Hom X Y).deg q).Carrier) :
    C.comp p q g (((C.Hom X Y).deg q).zsmul n f) =
      ((C.Hom X Z).deg (p + q)).zsmul n (C.comp p q g f) := by
  cases n with
  | ofNat k => exact comp_nsmul_right C p q k g f
  | negSucc k =>
    simp only [AbGroup.zsmul]
    rw [C.comp_neg_right, comp_nsmul_right]

private theorem isCoboundary_zero (C : ChZ) (n : Int) : IsCoboundary C n (C.deg n).zero :=
  ⟨(C.deg (n - 1)).zero, by rw [(C.d (n - 1)).map_zero, dCast_zero]⟩

private theorem isCoboundary_add (C : ChZ) (n : Int) {x y : (C.deg n).Carrier}
    (hx : IsCoboundary C n x) (hy : IsCoboundary C n y) :
    IsCoboundary C n ((C.deg n).add x y) := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  refine ⟨(C.deg (n - 1)).add u v, ?_⟩
  rw [(C.d (n - 1)).map_add, dCast_add, hu, hv]

private theorem isCoboundary_neg (C : ChZ) (n : Int) {x : (C.deg n).Carrier}
    (hx : IsCoboundary C n x) : IsCoboundary C n ((C.deg n).neg x) := by
  rcases hx with ⟨u, hu⟩
  refine ⟨(C.deg (n - 1)).neg u, ?_⟩
  rw [(C.d (n - 1)).map_neg, dCast_neg, hu]

private theorem cohomEq_trans (C : ChZ) (n : Int) {x y z : (C.deg n).Carrier}
    (hxy : CohomEq C n x y) (hyz : CohomEq C n y z) : CohomEq C n x z := by
  unfold CohomEq at *
  rw [← ab_sub_add_sub (C.deg n) x y z]
  exact isCoboundary_add C n hxy hyz

private theorem cohomEq_add (C : ChZ) (n : Int) {x1 y1 x2 y2 : (C.deg n).Carrier}
    (h1 : CohomEq C n x1 y1) (h2 : CohomEq C n x2 y2) :
    CohomEq C n ((C.deg n).add x1 x2) ((C.deg n).add y1 y2) := by
  unfold CohomEq at *
  rw [ab_sub_add_distrib]
  exact isCoboundary_add C n h1 h2

private theorem cohomEq_sub (C : ChZ) (n : Int) {x1 y1 x2 y2 : (C.deg n).Carrier}
    (h1 : CohomEq C n x1 y1) (h2 : CohomEq C n x2 y2) :
    CohomEq C n ((C.deg n).sub x1 x2) ((C.deg n).sub y1 y2) := by
  unfold CohomEq at *
  rw [ab_sub_sub_distrib]
  exact isCoboundary_add C n h1 (isCoboundary_neg C n h2)

private theorem isCoboundary_of_cohomEq_coboundary (C : ChZ) (n : Int) {x y : (C.deg n).Carrier}
    (hxy : CohomEq C n x y) (hy : IsCoboundary C n y) : IsCoboundary C n x := by
  rw [← ab_add_sub_cancel (C.deg n) x y]
  exact isCoboundary_add C n hxy hy

/-! ## Section 2: Part 1 — Universal DG-Cone Annihilation (Schwede's Obstruction) -/

private theorem part1_cone_annihilation (C : DGCat) (X : C.Obj) (n : Int)
    (cone : DGConeData C (((C.Hom X X).deg 0).zsmul n (C.id X))) :
    IsCoboundary (C.Hom cone.coneObj cone.coneObj) 0
      (((C.Hom cone.coneObj cone.coneObj).deg 0).zsmul n (C.id cone.coneObj)) := by
  let Z := cone.coneObj
  let f := ((C.Hom X X).deg 0).zsmul n (C.id X)
  have h1 : (-1 : Int) + 0 = 0 - 1 := by omega
  refine ⟨dCast (F := (C.Hom Z Z).deg) h1 (C.comp (-1) 0 cone.sInc cone.proj), ?_⟩
  rw [dCast_d_fn, dCast_dCast]
  rw [C.d_comp (-1) 0 cone.sInc cone.proj, dCast_add, dCast_dCast, dCast_dCast]
  have hterm1 :
      dCast (F := (C.Hom Z Z).deg) (show (-1 + 1) + 0 = 0 by omega)
        (C.comp (-1 + 1) 0 (((C.Hom X Z).d (-1)).fn cone.sInc) cone.proj) =
      ((C.Hom Z Z).deg 0).zsmul n
        (dCast (F := (C.Hom Z Z).deg) (Int.add_zero 0) (C.comp 0 0 cone.inc cone.proj)) := by
    have hs : ((C.Hom X Z).d (-1)).fn cone.sInc =
        dCast (F := (C.Hom X Z).deg) (show (0 : Int) = -1 + 1 by omega)
          (dCast (F := (C.Hom X Z).deg) (Int.add_zero 0) (C.comp 0 0 cone.inc f)) := by
      have h := congrArg (dCast (F := (C.Hom X Z).deg) (show (0 : Int) = -1 + 1 by omega)) cone.d_sInc
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hs, dCast_comp_left, dCast_dCast, dCast_comp_left, dCast_dCast]
    have hcf : C.comp 0 0 cone.inc f =
        ((C.Hom X Z).deg (0 + 0)).zsmul n (C.comp 0 0 cone.inc (C.id X)) :=
      comp_zsmul_right C 0 0 n cone.inc (C.id X)
    rw [hcf, comp_zsmul_left, dCast_zsmul]
    have hcid : C.comp 0 0 cone.inc (C.id X) =
        dCast (F := (C.Hom X Z).deg) (Int.add_zero 0).symm cone.inc := by
      have h := congrArg (dCast (F := (C.Hom X Z).deg) (Int.add_zero 0).symm) (C.comp_id 0 cone.inc)
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hcid, dCast_comp_left, dCast_dCast]
  have hterm2 :
      dCast (F := (C.Hom Z Z).deg) (show (-1 : Int) + (0 + 1) = 0 by omega)
        (((C.Hom Z Z).deg (-1 + (0 + 1))).zsmul (signZ (-1))
          (C.comp (-1) (0 + 1) cone.sInc (((C.Hom Z X).d 0).fn cone.proj))) =
      ((C.Hom Z Z).deg 0).zsmul n
        (dCast (F := (C.Hom Z Z).deg) (show (-1 : Int) + 1 = 0 by omega)
          (C.comp (-1) 1 cone.sInc cone.sProj)) := by
    have hsign : signZ (-1) = -1 := by decide
    rw [hsign, ab_zsmul_neg_one, dCast_neg]
    have hp : ((C.Hom Z X).d 0).fn cone.proj =
        dCast (F := (C.Hom Z X).deg) (Int.zero_add 1).symm
          (((C.Hom Z X).deg 1).neg
            (dCast (F := (C.Hom Z X).deg) (Int.zero_add 1) (C.comp 0 1 f cone.sProj))) := by
      have h := congrArg (dCast (F := (C.Hom Z X).deg) (Int.zero_add 1).symm) cone.d_proj
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hp, dCast_comp_right, dCast_dCast, C.comp_neg_right, dCast_neg, ab_neg_neg]
    rw [dCast_comp_right, dCast_dCast]
    have hfs : C.comp 0 1 f cone.sProj =
        ((C.Hom Z X).deg (0 + 1)).zsmul n (C.comp 0 1 (C.id X) cone.sProj) :=
      comp_zsmul_left C 0 1 n (C.id X) cone.sProj
    rw [hfs, comp_zsmul_right, dCast_zsmul]
    have hid : C.comp 0 1 (C.id X) cone.sProj =
        dCast (F := (C.Hom Z X).deg) (Int.zero_add 1).symm cone.sProj := by
      have h := congrArg (dCast (F := (C.Hom Z X).deg) (Int.zero_add 1).symm) (C.id_comp 1 cone.sProj)
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hid, dCast_comp_right, dCast_dCast]
  rw [hterm1, hterm2, ← ab_zsmul_add, cone.decomp_id]

/-! ## Section 3: Part 2 — Universal Graded Eckmann-Hilton -/

private def unitConj (M : DGMonCat) (r : Int)
    (h : ((M.toDGCat.Hom (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)).deg r).Carrier) :
    ((M.toDGCat.Hom M.unit M.unit).deg r).Carrier :=
  dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (show (0 + r) + 0 = r by omega)
    (M.toDGCat.comp (0 + r) 0 (M.toDGCat.comp 0 r M.unitIso h) M.unitIsoInv)

private theorem unitConj_dCast (M : DGMonCat) {r r' : Int} (hr : r = r')
    (h : ((M.toDGCat.Hom (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)).deg r).Carrier) :
    unitConj M r' (dCast (F := (M.toDGCat.Hom (M.tensorObj M.unit M.unit)
      (M.tensorObj M.unit M.unit)).deg) hr h) =
    dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) hr (unitConj M r h) := by
  subst hr; rfl

private theorem unitConj_zsmul (M : DGMonCat) (r : Int) (n : Int)
    (h : ((M.toDGCat.Hom (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)).deg r).Carrier) :
    unitConj M r (((M.toDGCat.Hom (M.tensorObj M.unit M.unit)
      (M.tensorObj M.unit M.unit)).deg r).zsmul n h) =
    ((M.toDGCat.Hom M.unit M.unit).deg r).zsmul n (unitConj M r h) := by
  unfold unitConj
  rw [comp_zsmul_right, comp_zsmul_left, dCast_zsmul]

private theorem unitConj_comp (M : DGMonCat) (r s : Int)
    (h1 : ((M.toDGCat.Hom (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)).deg r).Carrier)
    (h2 : ((M.toDGCat.Hom (M.tensorObj M.unit M.unit) (M.tensorObj M.unit M.unit)).deg s).Carrier) :
    M.toDGCat.comp r s (unitConj M r h1) (unitConj M s h2) =
      unitConj M (r + s) (M.toDGCat.comp r s h1 h2) := by
  let C := M.toDGCat
  let u := M.unit
  let uu := M.tensorObj u u
  unfold unitConj
  rw [dCast_comp_left, dCast_comp_right, dCast_dCast]
  have hstep1 := C.comp_assoc (0 + r) 0 ((0 + s) + 0)
    (C.comp 0 r M.unitIso h1) M.unitIsoInv
    (C.comp (0 + s) 0 (C.comp 0 s M.unitIso h2) M.unitIsoInv)
  have hstep1' :
      C.comp ((0 + r) + 0) ((0 + s) + 0)
        (C.comp (0 + r) 0 (C.comp 0 r M.unitIso h1) M.unitIsoInv)
        (C.comp (0 + s) 0 (C.comp 0 s M.unitIso h2) M.unitIsoInv) =
      dCast (F := (C.Hom u u).deg) (Int.add_assoc (0 + r) 0 ((0 + s) + 0)).symm
        (C.comp (0 + r) (0 + ((0 + s) + 0))
          (C.comp 0 r M.unitIso h1)
          (C.comp 0 ((0 + s) + 0) M.unitIsoInv
            (C.comp (0 + s) 0 (C.comp 0 s M.unitIso h2) M.unitIsoInv))) := by
    have h := congrArg (dCast (F := (C.Hom u u).deg) (Int.add_assoc (0 + r) 0 ((0 + s) + 0)).symm) hstep1
    rw [dCast_dCast, dCast_rfl] at h
    exact h
  rw [hstep1', dCast_dCast]
  have hmid :
      C.comp 0 ((0 + s) + 0) M.unitIsoInv
        (C.comp (0 + s) 0 (C.comp 0 s M.unitIso h2) M.unitIsoInv) =
      dCast (F := (C.Hom u uu).deg) (show s + 0 = 0 + ((0 + s) + 0) by omega)
        (C.comp s 0 h2 M.unitIsoInv) := by
    have ha1 := (C.comp_assoc 0 (0 + s) 0 M.unitIsoInv (C.comp 0 s M.unitIso h2) M.unitIsoInv).symm
    rw [ha1]
    have ha2 := (C.comp_assoc 0 0 s M.unitIsoInv M.unitIso h2).symm
    rw [ha2, dCast_comp_left, dCast_dCast]
    have hbi : C.comp 0 0 M.unitIsoInv M.unitIso =
        dCast (F := (C.Hom uu uu).deg) (Int.add_zero 0).symm (C.id uu) := by
      have h := congrArg (dCast (F := (C.Hom uu uu).deg) (Int.add_zero 0).symm) M.unit_iso_inv_comp
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hbi, dCast_comp_left, dCast_comp_left, dCast_dCast]
    have hid := C.id_comp s h2
    have hid' : C.comp 0 s (C.id uu) h2 = dCast (F := (C.Hom uu uu).deg) (Int.zero_add s).symm h2 := by
      have h := congrArg (dCast (F := (C.Hom uu uu).deg) (Int.zero_add s).symm) hid
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hid', dCast_comp_left, dCast_dCast]
  rw [hmid, dCast_comp_right, dCast_dCast]
  have ha3 := (C.comp_assoc (0 + r) s 0 (C.comp 0 r M.unitIso h1) h2 M.unitIsoInv).symm
  rw [ha3, dCast_dCast]
  have ha4 := C.comp_assoc 0 r s M.unitIso h1 h2
  have ha4' : C.comp (0 + r) s (C.comp 0 r M.unitIso h1) h2 =
      dCast (F := (C.Hom uu u).deg) (Int.add_assoc 0 r s).symm
        (C.comp 0 (r + s) M.unitIso (C.comp r s h1 h2)) := by
    have h := congrArg (dCast (F := (C.Hom uu u).deg) (Int.add_assoc 0 r s).symm) ha4
    rw [dCast_dCast, dCast_rfl] at h
    exact h
  rw [ha4', dCast_comp_left, dCast_dCast]

private theorem part2_eckmann_hilton (M : DGMonCat) (p q : Int)
    (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
    (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier) :
    M.toDGCat.comp p q f g =
      ((M.toDGCat.Hom M.unit M.unit).deg (p + q)).zsmul (signZ (p * q))
        (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
          (M.toDGCat.comp q p g f)) := by
  let C := M.toDGCat
  let u := M.unit
  let uu := M.tensorObj u u
  have hf : f = dCast (F := (C.Hom u u).deg) (Int.add_zero p)
      (unitConj M (p + 0) (M.tensorHom p 0 f (C.id u))) := by
    unfold unitConj
    rw [dCast_dCast]
    exact (M.unit_left_conj p f).symm
  have hg : g = dCast (F := (C.Hom u u).deg) (Int.zero_add q)
      (unitConj M (0 + q) (M.tensorHom 0 q (C.id u) g)) := by
    unfold unitConj
    rw [dCast_dCast]
    exact (M.unit_right_conj q g).symm
  have hfg : C.comp p q f g = unitConj M (p + q) (M.tensorHom p q f g) := by
    have hsub := congr (congrArg (C.comp p q) hf) hg
    rw [hsub, dCast_comp_left, dCast_comp_right, dCast_dCast, unitConj_comp]
    have hint := M.interchange p 0 0 q f (C.id u) (C.id u) g
    have hsign0 : signZ (0 * 0) = 1 := by decide
    rw [hsign0, ab_zsmul_one] at hint
    have hfid : C.comp p 0 f (C.id u) = dCast (F := (C.Hom u u).deg) (Int.add_zero p).symm f := by
      have h := congrArg (dCast (F := (C.Hom u u).deg) (Int.add_zero p).symm) (C.comp_id p f)
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    have hidg : C.comp 0 q (C.id u) g = dCast (F := (C.Hom u u).deg) (Int.zero_add q).symm g := by
      have h := congrArg (dCast (F := (C.Hom u u).deg) (Int.zero_add q).symm) (C.id_comp q g)
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hfid, hidg, dCast_tensorHom_left, dCast_tensorHom_right, dCast_dCast, dCast_rfl] at hint
    rw [hint, unitConj_dCast, dCast_dCast, dCast_rfl]
  have hgf :
      dCast (F := (C.Hom u u).deg) (Int.add_comm q p) (C.comp q p g f) =
      ((C.Hom u u).deg (p + q)).zsmul (signZ (p * q)) (unitConj M (p + q) (M.tensorHom p q f g)) := by
    have hsub := congrArg (dCast (F := (C.Hom u u).deg) (Int.add_comm q p))
      (congr (congrArg (C.comp q p) hg) hf)
    rw [hsub, dCast_comp_left, dCast_comp_right, dCast_dCast, dCast_dCast, unitConj_comp]
    have hint := M.interchange 0 q p 0 (C.id u) g f (C.id u)
    have hidf : C.comp 0 p (C.id u) f = dCast (F := (C.Hom u u).deg) (Int.zero_add p).symm f := by
      have h := congrArg (dCast (F := (C.Hom u u).deg) (Int.zero_add p).symm) (C.id_comp p f)
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    have hgid : C.comp q 0 g (C.id u) = dCast (F := (C.Hom u u).deg) (Int.add_zero q).symm g := by
      have h := congrArg (dCast (F := (C.Hom u u).deg) (Int.add_zero q).symm) (C.comp_id q g)
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hidf, hgid, dCast_tensorHom_left, dCast_tensorHom_right, dCast_dCast] at hint
    have hint' :
        C.comp (0 + q) (p + 0) (M.tensorHom 0 q (C.id u) g) (M.tensorHom p 0 f (C.id u)) =
        dCast (F := (C.Hom uu uu).deg) (show (0 + p) + (q + 0) = (0 + q) + (p + 0) by omega)
          (((C.Hom uu uu).deg ((0 + p) + (q + 0))).zsmul (signZ (q * p))
            (dCast (F := (C.Hom uu uu).deg) (show p + q = (0 + p) + (q + 0) by omega)
              (M.tensorHom p q f g))) := by
      have h := congrArg (dCast (F := (C.Hom uu uu).deg)
        (show (0 + p) + (q + 0) = (0 + q) + (p + 0) by omega)) hint
      rw [dCast_dCast, dCast_rfl] at h
      exact h
    rw [hint', unitConj_dCast, dCast_dCast, unitConj_zsmul, dCast_zsmul,
        unitConj_dCast, dCast_dCast, dCast_rfl, Int.mul_comm q p]
  rw [hgf, ab_zsmul_signZ_sq, hfg]

/-! ## Section 4: Part 3 — Characteristic-2 Cohomological Commutativity -/

private theorem part3_char2_comm (M : DGMonCat)
    (h2 : IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
      (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)))
    (p q : Int)
    (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
    (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier)
    (hf : IsCocycle (M.toDGCat.Hom M.unit M.unit) p f)
    (hg : IsCocycle (M.toDGCat.Hom M.unit M.unit) q g) :
    CohomEq (M.toDGCat.Hom M.unit M.unit) (p + q)
      (M.toDGCat.comp p q f g)
      (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
        (M.toDGCat.comp q p g f)) := by
  let C := M.toDGCat
  let u := M.unit
  let x := C.comp p q f g
  let y := dCast (F := (C.Hom u u).deg) (Int.add_comm q p) (C.comp q p g f)
  have heh : x = ((C.Hom u u).deg (p + q)).zsmul (signZ (p * q)) y :=
    part2_eckmann_hilton M p q f g
  change IsCoboundary (C.Hom u u) (p + q) (((C.Hom u u).deg (p + q)).sub x y)
  by_cases heven : (p * q) % 2 = 0
  · have hs : signZ (p * q) = 1 := by unfold signZ; rw [if_pos heven]
    rw [hs, ab_zsmul_one] at heh
    rw [heh, ab_sub_self]
    exact isCoboundary_zero (C.Hom u u) (p + q)
  · have hs : signZ (p * q) = -1 := by unfold signZ; rw [if_neg heven]
    rw [hs, ab_zsmul_neg_one] at heh
    have hyx : y = ((C.Hom u u).deg (p + q)).neg x := by
      rw [heh, ab_neg_neg]
    rw [hyx, ab_sub_neg_eq_two]
    have hxcoc : IsCocycle (C.Hom u u) (p + q) x := by
      unfold IsCocycle
      change ((C.Hom u u).d (p + q)).fn (C.comp p q f g) = ((C.Hom u u).deg ((p + q) + 1)).zero
      rw [C.d_comp p q f g, hf, hg, C.comp_zero_left, C.comp_zero_right, dCast_zero]
      have hz : ((C.Hom u u).deg (p + (q + 1))).zsmul (signZ p)
          ((C.Hom u u).deg (p + (q + 1))).zero = ((C.Hom u u).deg (p + (q + 1))).zero := by
        unfold signZ
        split
        · exact ab_zsmul_one _ _
        · rw [ab_zsmul_neg_one, ab_neg_zero]
      rw [hz, dCast_zero, ((C.Hom u u).deg ((p + q) + 1)).add_zero]
    rcases h2 with ⟨h, hh⟩
    refine ⟨dCast (F := (C.Hom u u).deg) (show (0 - 1) + (p + q) = (p + q) - 1 by omega)
      (C.comp (0 - 1) (p + q) h x), ?_⟩
    rw [dCast_d_fn, dCast_dCast, C.d_comp (0 - 1) (p + q) h x, hxcoc, C.comp_zero_right]
    have hz : ((C.Hom u u).deg ((0 - 1) + ((p + q) + 1))).zsmul (signZ (0 - 1))
        ((C.Hom u u).deg ((0 - 1) + ((p + q) + 1))).zero =
        ((C.Hom u u).deg ((0 - 1) + ((p + q) + 1))).zero := by
      unfold signZ
      split
      · exact ab_zsmul_one _ _
      · rw [ab_zsmul_neg_one, ab_neg_zero]
    rw [hz, dCast_zero, ((C.Hom u u).deg (((0 - 1) + (p + q)) + 1)).add_zero, dCast_dCast]
    have hdh : ((C.Hom u u).d (0 - 1)).fn h =
        dCast (F := (C.Hom u u).deg) (show (0 : Int) = (0 - 1) + 1 by omega)
          (((C.Hom u u).deg 0).zsmul 2 (C.id u)) := by
      have h' := congrArg (dCast (F := (C.Hom u u).deg) (show (0 : Int) = (0 - 1) + 1 by omega)) hh
      rw [dCast_dCast, dCast_rfl] at h'
      exact h'
    rw [hdh, dCast_comp_left, dCast_dCast, comp_zsmul_left, dCast_zsmul, C.id_comp]

/-! ## Section 5: Part 4 — Concrete Morava `K(n)_*` DG-Monoidal Enhancement -/

private abbrev f2AbGroup : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl

private abbrev moravaChZ (n : Nat) : ChZ where
  deg k := subAbGroup f2AbGroup (k % moravaPeriod n = 0)
  d _ :=
    { fn := fun _ => ⟨false, Or.inr rfl⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl }
  d_sq _ _ := rfl

private theorem morava_dCast_val (n : Nat) {i j : Int} (h : i = j)
    (x : ((moravaChZ n).deg i).Carrier) :
    (dCast (F := (moravaChZ n).deg) h x).1 = x.1 := by
  subst h; rfl

private abbrev moravaDGCat (n : Nat) : DGCat where
  Obj := Unit
  Hom _ _ := moravaChZ n
  id _ := ⟨true, Or.inl (Int.zero_emod (moravaPeriod n))⟩
  comp p q g f := ⟨g.1 && f.1, by
    rcases g.2 with hp | hg
    · rcases f.2 with hq | hf
      · exact Or.inl (by rw [Int.add_emod, hp, hq]; exact Int.zero_emod _)
      · exact Or.inr (by rw [hf]; cases g.1 <;> rfl)
    · exact Or.inr (by rw [hg]; rfl)⟩
  comp_zero_left _ _ f := Subtype.ext (by change (false && f.1) = false; rfl)
  comp_zero_right _ _ g := Subtype.ext (by change (g.1 && false) = false; cases g.1 <;> rfl)
  comp_add_left _ _ g1 g2 f := Subtype.ext (by
    change ((xor g1.1 g2.1) && f.1) = xor (g1.1 && f.1) (g2.1 && f.1)
    cases g1.1 <;> cases g2.1 <;> cases f.1 <;> rfl)
  comp_add_right _ _ g f1 f2 := Subtype.ext (by
    change (g.1 && (xor f1.1 f2.1)) = xor (g.1 && f1.1) (g.1 && f2.1)
    cases g.1 <;> cases f1.1 <;> cases f2.1 <;> rfl)
  comp_neg_left _ _ _ _ := rfl
  comp_neg_right _ _ _ _ := rfl
  comp_assoc p q r h g f := Subtype.ext (by
    rw [morava_dCast_val n (Int.add_assoc p q r)]
    change ((h.1 && g.1) && f.1) = (h.1 && (g.1 && f.1))
    cases h.1 <;> cases g.1 <;> cases f.1 <;> rfl)
  id_comp q f := Subtype.ext (by
    rw [morava_dCast_val n (Int.zero_add q)]
    change (true && f.1) = f.1; rfl)
  comp_id p f := Subtype.ext (by
    rw [morava_dCast_val n (Int.add_zero p)]
    change (f.1 && true) = f.1; cases f.1 <;> rfl)
  d_id _ := rfl
  d_comp p q g f := Subtype.ext (by
    change false = xor
      (dCast (F := (moravaChZ n).deg) (Int.add_right_comm p 1 q)
        ⟨false && f.1, _⟩).1
      (dCast (F := (moravaChZ n).deg) (Int.add_assoc p q 1).symm
        (((moravaChZ n).deg (p + (q + 1))).zsmul (signZ p) ⟨g.1 && false, _⟩)).1
    rw [morava_dCast_val, morava_dCast_val]
    have h2 : (((moravaChZ n).deg (p + (q + 1))).zsmul (signZ p)
        ⟨g.1 && false, Or.inr (by cases g.1 <;> rfl)⟩).1 = false := by
      unfold signZ
      split
      · rw [ab_zsmul_one]; cases g.1 <;> rfl
      · rw [ab_zsmul_neg_one]; cases g.1 <;> rfl
    rw [h2]; rfl)

private abbrev moravaDGMonCat (n : Nat) : DGMonCat where
  toDGCat := moravaDGCat n
  unit := ()
  tensorObj _ _ := ()
  tensorHom p q f g := (moravaDGCat n).comp p q f g
  interchange p' q' p q f' g' f g := Subtype.ext (by
    rw [morava_dCast_val n]
    have hsign : ∀ (m : Int) (x : ((moravaChZ n).deg ((p' + p) + (q' + q))).Carrier),
        (((moravaChZ n).deg ((p' + p) + (q' + q))).zsmul (signZ m) x).1 = x.1 := by
      intro m x
      unfold signZ
      split
      · rw [ab_zsmul_one]
      · rw [ab_zsmul_neg_one]; rfl
    rw [hsign]
    change ((f'.1 && g'.1) && (f.1 && g.1)) = ((f'.1 && f.1) && (g'.1 && g.1))
    cases f'.1 <;> cases g'.1 <;> cases f.1 <;> cases g.1 <;> rfl)
  unitIso := (moravaDGCat n).id ()
  unitIsoInv := (moravaDGCat n).id ()
  unit_iso_inv_comp := Subtype.ext (by rw [morava_dCast_val n]; rfl)
  unit_left_conj p f := Subtype.ext (by
    rw [morava_dCast_val n]
    change ((true && (f.1 && true)) && true) = f.1
    cases f.1 <;> rfl)
  unit_right_conj q g := Subtype.ext (by
    rw [morava_dCast_val n]
    change ((true && (true && g.1)) && true) = g.1
    cases g.1 <;> rfl)

private theorem part4_morava_enhancement (n : Nat) (_hn : 1 ≤ n) :
    ∃ M : DGMonCat,
      IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
        (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)) ∧
      ∃ v : ((M.toDGCat.Hom M.unit M.unit).deg (moravaPeriod n)).Carrier,
        IsCocycle (M.toDGCat.Hom M.unit M.unit) (moravaPeriod n) v ∧
        ¬ IsCoboundary (M.toDGCat.Hom M.unit M.unit) (moravaPeriod n) v := by
  refine ⟨moravaDGMonCat n, ?_, ⟨true, Or.inl Int.emod_self⟩, rfl, ?_⟩
  · refine ⟨((moravaChZ n).deg (0 - 1)).zero, Subtype.ext ?_⟩
    rw [morava_dCast_val n]
    rfl
  · rintro ⟨y, hy⟩
    have hval := congrArg Subtype.val hy
    rw [morava_dCast_val n] at hval
    exact Bool.false_ne_true hval

/-! ## Section 6: Part 5 — Concrete Non-Algebraic Obstructions -/

private theorem part5a_zmod4_obstruction (C : DGCat) (X : C.Obj)
    (cone : DGConeData C (((C.Hom X X).deg 0).zsmul 2 (C.id X))) :
    ¬ Nonempty (GradedRingEmbedCohom C cone.coneObj zmod4GradedRing) := by
  rintro ⟨E⟩
  let Z := cone.coneObj
  let one4 := zmod4GradedRing.one
  let two4 := (zmod4GradedRing.deg 0).add one4 one4
  have hadd : CohomEq (C.Hom Z Z) 0 (E.toZ 0 two4)
      (((C.Hom Z Z).deg 0).add (E.toZ 0 one4) (E.toZ 0 one4)) :=
    E.map_add 0 one4 one4
  have hone2 : CohomEq (C.Hom Z Z) 0
      (((C.Hom Z Z).deg 0).add (E.toZ 0 one4) (E.toZ 0 one4))
      (((C.Hom Z Z).deg 0).add (C.id Z) (C.id Z)) :=
    cohomEq_add (C.Hom Z Z) 0 E.map_one E.map_one
  have htwo_eq : CohomEq (C.Hom Z Z) 0 (E.toZ 0 two4)
      (((C.Hom Z Z).deg 0).zsmul 2 (C.id Z)) := by
    rw [ab_zsmul_two ((C.Hom Z Z).deg 0) (C.id Z)]
    exact cohomEq_trans (C.Hom Z Z) 0 hadd hone2
  have hcob : IsCoboundary (C.Hom Z Z) 0 (E.toZ 0 two4) :=
    isCoboundary_of_cohomEq_coboundary (C.Hom Z Z) 0 htwo_eq
      (part1_cone_annihilation C X 2 cone)
  have hzero : two4 = (zmod4GradedRing.deg 0).zero := E.reflect_coboundary 0 two4 hcob
  have hval : two4.1.val = ((zmod4GradedRing.deg 0).zero).1.val :=
    congrArg (fun x => x.1.val) hzero
  exact absurd hval (by decide)

private theorem part5b_mat2_morava_obstruction (n : Nat) (M : DGMonCat)
    (h2 : IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
      (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit))) :
    ¬ Nonempty (GradedRingEmbedCohom M.toDGCat M.unit (mat2MoravaRing n)) := by
  rintro ⟨E⟩
  let C := M.toDGCat
  let u := M.unit
  let e12 : ((mat2MoravaRing n).deg 0).Carrier :=
    ⟨((false, true), (false, false)), Or.inl (Int.zero_emod (moravaPeriod n))⟩
  let e21 : ((mat2MoravaRing n).deg 0).Carrier :=
    ⟨((false, false), (true, false)), Or.inl (Int.zero_emod (moravaPeriod n))⟩
  let p12 := (mat2MoravaRing n).mul 0 0 e12 e21
  let p21 := (mat2MoravaRing n).mul 0 0 e21 e12
  let comm := ((mat2MoravaRing n).deg 0).sub p12 p21
  have hsub : CohomEq (C.Hom u u) 0 (E.toZ 0 comm)
      (((C.Hom u u).deg 0).sub (E.toZ 0 p12) (E.toZ 0 p21)) :=
    E.map_sub 0 p12 p21
  have hmul : CohomEq (C.Hom u u) 0
      (((C.Hom u u).deg 0).sub (E.toZ 0 p12) (E.toZ 0 p21))
      (((C.Hom u u).deg 0).sub
        (C.comp 0 0 (E.toZ 0 e12) (E.toZ 0 e21))
        (C.comp 0 0 (E.toZ 0 e21) (E.toZ 0 e12))) :=
    cohomEq_sub (C.Hom u u) 0 (E.map_mul 0 0 e12 e21) (E.map_mul 0 0 e21 e12)
  have hcomm_eq : CohomEq (C.Hom u u) 0 (E.toZ 0 comm)
      (((C.Hom u u).deg 0).sub
        (C.comp 0 0 (E.toZ 0 e12) (E.toZ 0 e21))
        (C.comp 0 0 (E.toZ 0 e21) (E.toZ 0 e12))) :=
    cohomEq_trans (C.Hom u u) 0 hsub hmul
  have hcob_rhs : IsCoboundary (C.Hom u u) 0
      (((C.Hom u u).deg 0).sub
        (C.comp 0 0 (E.toZ 0 e12) (E.toZ 0 e21))
        (C.comp 0 0 (E.toZ 0 e21) (E.toZ 0 e12))) :=
    part3_char2_comm M h2 0 0 (E.toZ 0 e12) (E.toZ 0 e21)
      (E.is_cocycle 0 e12) (E.is_cocycle 0 e21)
  have hcob : IsCoboundary (C.Hom u u) 0 (E.toZ 0 comm) :=
    isCoboundary_of_cohomEq_coboundary (C.Hom u u) 0 hcomm_eq hcob_rhs
  have hzero : comm = ((mat2MoravaRing n).deg 0).zero := E.reflect_coboundary 0 comm hcob
  have hval : comm.1.1.1 = (((mat2MoravaRing n).deg 0).zero).1.1.1 :=
    congrArg (fun x => x.1.1.1) hzero
  exact Bool.false_ne_true hval.symm

end OMA.P_mo_225295

theorem OMA.solution : type_of% @OMA.S_mo_225295.main :=
  ⟨OMA.P_mo_225295.part1_cone_annihilation,
   OMA.P_mo_225295.part2_eckmann_hilton,
   OMA.P_mo_225295.part3_char2_comm,
   OMA.P_mo_225295.part4_morava_enhancement,
   ⟨OMA.P_mo_225295.part5a_zmod4_obstruction,
    OMA.P_mo_225295.part5b_mat2_morava_obstruction⟩⟩
