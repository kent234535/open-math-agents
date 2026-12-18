import OMAStatements.S_mo_395011
import Mathlib.Order.Zorn

namespace OMA.P_mo_395011

open OMA.S_mo_395011

/-! ### Section 1: Abstract Triangulated Category Theorems (Parts 1–3) -/

private def shiftCast (D : TriangCat) {m n : Int} (h : m = n) (X : D.Obj) :
    D.Hom (D.shift m X) (D.shift n X) :=
  h ▸ D.id (D.shift m X)

private theorem shiftCast_symm (D : TriangCat) {m n : Int} (h : m = n) (X : D.Obj) :
    D.comp (shiftCast D h.symm X) (shiftCast D h X) = D.id (D.shift m X) := by
  subst h
  exact D.id_comp _

private theorem shiftCast_nat (D : TriangCat) {m n : Int} (h : m = n) {X Y : D.Obj}
    (f : D.Hom X Y) :
    D.comp (shiftCast D h Y) (D.shiftMap m f) = D.comp (D.shiftMap n f) (shiftCast D h X) := by
  subst h
  dsimp only [shiftCast]
  rw [D.id_comp, D.comp_id]

private def shiftUnitInv (D : TriangCat) (i : Int) (X : D.Obj) :
    D.Hom (D.shift (-i) (D.shift i X)) X :=
  D.comp (D.shiftZeroFwd X)
    (D.comp (shiftCast D (Int.add_left_neg i) X) (D.shiftAddFwd (-i) i X))

private def shiftUnitFwd (D : TriangCat) (i : Int) (X : D.Obj) :
    D.Hom X (D.shift (-i) (D.shift i X)) :=
  D.comp (D.shiftAddInv (-i) i X)
    (D.comp (shiftCast D (Int.add_left_neg i).symm X) (D.shiftZeroInv X))

private theorem shiftUnit_left (D : TriangCat) (i : Int) (X : D.Obj) :
    D.comp (shiftUnitInv D i X) (shiftUnitFwd D i X) = D.id X := by
  dsimp only [shiftUnitInv, shiftUnitFwd]
  rw [D.comp_assoc, D.comp_assoc, ← D.comp_assoc (D.shiftAddFwd (-i) i X),
      D.shiftAdd_right, D.id_comp]
  rw [← D.comp_assoc (shiftCast D (Int.add_left_neg i) X),
      shiftCast_symm D (Int.add_left_neg i).symm X, D.id_comp]
  exact D.shiftZero_right X

private theorem shiftUnit_right (D : TriangCat) (i : Int) (X : D.Obj) :
    D.comp (shiftUnitFwd D i X) (shiftUnitInv D i X) = D.id (D.shift (-i) (D.shift i X)) := by
  dsimp only [shiftUnitInv, shiftUnitFwd]
  rw [D.comp_assoc, D.comp_assoc, ← D.comp_assoc (D.shiftZeroInv X),
      D.shiftZero_left, D.id_comp]
  rw [← D.comp_assoc (shiftCast D (Int.add_left_neg i).symm X),
      shiftCast_symm D (Int.add_left_neg i) X, D.id_comp]
  exact D.shiftAdd_left (-i) i X

private theorem shiftUnit_nat (D : TriangCat) (i : Int) {X Y : D.Obj} (f : D.Hom X Y) :
    D.comp (shiftUnitInv D i Y) (D.shiftMap (-i) (D.shiftMap i f)) =
      D.comp f (shiftUnitInv D i X) := by
  dsimp only [shiftUnitInv]
  rw [D.comp_assoc, D.comp_assoc, D.shiftAdd_nat]
  rw [← D.comp_assoc (shiftCast D (Int.add_left_neg i) Y), shiftCast_nat]
  rw [D.comp_assoc, ← D.comp_assoc (D.shiftZeroFwd Y), D.shiftZero_nat]
  simp only [D.comp_assoc]

private theorem shiftUnitFwd_nat (D : TriangCat) (i : Int) {X Y : D.Obj} (f : D.Hom X Y) :
    D.comp (D.shiftMap (-i) (D.shiftMap i f)) (shiftUnitFwd D i X) =
      D.comp (shiftUnitFwd D i Y) f := by
  calc D.comp (D.shiftMap (-i) (D.shiftMap i f)) (shiftUnitFwd D i X)
      = D.comp (D.id _) (D.comp (D.shiftMap (-i) (D.shiftMap i f)) (shiftUnitFwd D i X)) :=
          (D.id_comp _).symm
    _ = D.comp (D.comp (shiftUnitFwd D i Y) (shiftUnitInv D i Y))
          (D.comp (D.shiftMap (-i) (D.shiftMap i f)) (shiftUnitFwd D i X)) := by
          rw [shiftUnit_right]
    _ = D.comp (shiftUnitFwd D i Y)
          (D.comp (D.comp (shiftUnitInv D i Y) (D.shiftMap (-i) (D.shiftMap i f)))
            (shiftUnitFwd D i X)) := by
          simp only [D.comp_assoc]
    _ = D.comp (shiftUnitFwd D i Y)
          (D.comp (D.comp f (shiftUnitInv D i X)) (shiftUnitFwd D i X)) := by
          rw [shiftUnit_nat]
    _ = D.comp (shiftUnitFwd D i Y) f := by
          rw [D.comp_assoc, shiftUnit_left, D.comp_id]

private theorem shiftMap_inj (D : TriangCat) (n : Int) {X Y : D.Obj}
    {f g : D.Hom X Y} (h : D.shiftMap n f = D.shiftMap n g) : f = g := by
  have h1 := congrArg (fun k => D.comp (shiftUnitInv D n Y) (D.shiftMap (-n) k)) h
  rw [shiftUnit_nat, shiftUnit_nat] at h1
  have h2 := congrArg (fun k => D.comp k (shiftUnitFwd D n X)) h1
  simp only [D.comp_assoc, shiftUnit_left, D.comp_id] at h2
  exact h2

private theorem shiftMap_surj (D : TriangCat) (n : Int) {X Y : D.Obj}
    (u : D.Hom (D.shift n X) (D.shift n Y)) :
    ∃ f : D.Hom X Y, D.shiftMap n f = u := by
  let g : D.Hom X Y :=
    D.comp (shiftUnitInv D n Y) (D.comp (D.shiftMap (-n) u) (shiftUnitFwd D n X))
  refine ⟨g, ?_⟩
  apply shiftMap_inj D (-n)
  calc D.shiftMap (-n) (D.shiftMap n g)
      = D.comp (D.shiftMap (-n) (D.shiftMap n g))
          (D.comp (shiftUnitFwd D n X) (shiftUnitInv D n X)) := by
          rw [shiftUnit_right, D.comp_id]
    _ = D.comp (D.comp (D.shiftMap (-n) (D.shiftMap n g)) (shiftUnitFwd D n X))
          (shiftUnitInv D n X) := (D.comp_assoc _ _ _).symm
    _ = D.comp (D.comp (shiftUnitFwd D n Y) g) (shiftUnitInv D n X) := by
          rw [shiftUnitFwd_nat]
    _ = D.comp (D.comp (shiftUnitFwd D n Y) (shiftUnitInv D n Y))
          (D.comp (D.shiftMap (-n) u) (D.comp (shiftUnitFwd D n X) (shiftUnitInv D n X))) := by
          dsimp only [g]
          simp only [D.comp_assoc]
    _ = D.shiftMap (-n) u := by
          rw [shiftUnit_right, shiftUnit_right, D.id_comp, D.comp_id]

private theorem shift_coprod_iso (D : TriangCat) (i : Int) (I : Type 0) (F : I → D.Obj) :
    ∃ (φ : D.Hom (D.coprod I (fun a => D.shift i (F a))) (D.shift i (D.coprod I F)))
      (ψ : D.Hom (D.shift i (D.coprod I F)) (D.coprod I (fun a => D.shift i (F a)))),
      D.comp φ ψ = D.id (D.shift i (D.coprod I F)) := by
  let C1 := D.coprod I (fun a => D.shift i (F a))
  let C2 := D.coprod I F
  let φ : D.Hom C1 (D.shift i C2) := D.desc (fun a => D.shiftMap i (D.inl a))
  let h : D.Hom C2 (D.shift (-i) C1) :=
    D.desc (fun a => D.comp (D.shiftMap (-i) (D.inl a)) (shiftUnitFwd D i (F a)))
  have hφh : D.comp (D.shiftMap (-i) φ) h = shiftUnitFwd D i C2 := by
    have huniq := D.desc_unique (fun a => D.comp (shiftUnitFwd D i C2) (D.inl a))
    have h1 : D.comp (D.shiftMap (-i) φ) h =
        D.desc (fun a => D.comp (shiftUnitFwd D i C2) (D.inl a)) := by
      apply huniq
      intro a
      rw [D.comp_assoc, D.desc_inl, ← D.comp_assoc, ← D.shiftMap_comp, D.desc_inl]
      exact shiftUnitFwd_nat D i (D.inl a)
    have h2 : shiftUnitFwd D i C2 =
        D.desc (fun a => D.comp (shiftUnitFwd D i C2) (D.inl a)) := by
      apply huniq
      intro a
      rfl
    rw [h1, ← h2]
  rcases shiftMap_surj D (-i) (D.comp h (shiftUnitInv D i C2)) with ⟨ψ, hψ⟩
  refine ⟨φ, ψ, ?_⟩
  apply shiftMap_inj D (-i)
  rw [D.shiftMap_comp, D.shiftMap_id, hψ, ← D.comp_assoc, hφh]
  exact shiftUnit_right D i C2

private theorem silting_self_perp_pos (D : TriangCat) (S : D.Obj) (hsilt : IsSilting D S) :
    Perp D S (fun i => i > 0) S := by
  rcases hsilt.2.2.2 S with ⟨U, V, hU, hV, u, v, w, htri⟩
  have hv0 : D.comp (D.shiftZeroInv V) v = D.zero S (D.shift 0 V) :=
    hV 0 (Int.le_refl 0) (D.comp (D.shiftZeroInv V) v)
  have hv : v = D.zero S V := by
    calc v = D.comp (D.id V) v := (D.id_comp v).symm
      _ = D.comp (D.comp (D.shiftZeroFwd V) (D.shiftZeroInv V)) v := by rw [D.shiftZero_right]
      _ = D.comp (D.shiftZeroFwd V) (D.comp (D.shiftZeroInv V) v) := D.comp_assoc _ _ _
      _ = D.comp (D.shiftZeroFwd V) (D.zero S (D.shift 0 V)) := by rw [hv0]
      _ = D.zero S V := D.comp_zero _
  have hvid : D.comp v (D.id S) = D.zero S V := by
    rw [D.comp_id, hv]
  rcases D.tr_exact_hom htri (D.id S) hvid with ⟨r, hur⟩
  intro i hi f
  have hrf : D.comp (D.shiftMap i r) f = D.zero S (D.shift i U) :=
    hU i hi (D.comp (D.shiftMap i r) f)
  calc f = D.comp (D.id (D.shift i S)) f := (D.id_comp f).symm
    _ = D.comp (D.shiftMap i (D.id S)) f := by rw [D.shiftMap_id]
    _ = D.comp (D.shiftMap i (D.comp u r)) f := by rw [hur]
    _ = D.comp (D.comp (D.shiftMap i u) (D.shiftMap i r)) f := by rw [D.shiftMap_comp]
    _ = D.comp (D.shiftMap i u) (D.comp (D.shiftMap i r) f) := D.comp_assoc _ _ _
    _ = D.comp (D.shiftMap i u) (D.zero S (D.shift i U)) := by rw [hrf]
    _ = D.zero S (D.shift i S) := D.comp_zero _

private theorem compact_silting_tilting_iff (D : TriangCat) (S : D.Obj)
    (hcomp : IsCompactObj D S) (hsilt : IsSilting D S) :
    IsTilting D S ↔
      ∀ i : Int, i < 0 → ∀ f : D.Hom S (D.shift i S), f = D.zero S (D.shift i S) := by
  constructor
  · intro htilt i hi f
    have hSadd : InAdd D S S := by
      refine ⟨PUnit, @D.inl PUnit (fun _ => S) PUnit.unit, D.desc (fun _ => D.id S), ?_⟩
      exact D.desc_inl (fun _ => D.id S) PUnit.unit
    exact htilt.2 S hSadd i (Int.ne_of_lt hi) f
  · intro hneg
    refine ⟨hsilt, ?_⟩
    have hpos := silting_self_perp_pos D S hsilt
    have hne : ∀ i : Int, i ≠ 0 → ∀ f : D.Hom S (D.shift i S), f = D.zero S (D.shift i S) := by
      intro i hi f
      rcases Int.lt_trichotomy i 0 with hlt | heq | hgt
      · exact hneg i hlt f
      · exact False.elim (hi heq)
      · exact hpos i hgt f
    intro X ⟨I, s, r, hrs⟩ i hi f
    rcases shift_coprod_iso D i I (fun _ => S) with ⟨φ, ψ, hφψ⟩
    let f1 : D.Hom S (D.coprod I (fun _ => D.shift i S)) :=
      D.comp ψ (D.comp (D.shiftMap i s) f)
    rcases hcomp I (fun _ => D.shift i S) f1 with ⟨l, g, hg⟩
    rcases D.finCoprod_ext l.length (fun _ => D.shift i S) with ⟨proj, hproj⟩
    have hg0 : g = D.zero S (D.coprod (Fin l.length) (fun _ => D.shift i S)) := by
      apply hproj
      intro k
      exact hne i hi (D.comp (proj k) g)
    have hf1 : f1 = D.zero S (D.coprod I (fun _ => D.shift i S)) := by
      rw [← hg, hg0, D.comp_zero]
    calc f = D.comp (D.id (D.shift i X)) f := (D.id_comp f).symm
      _ = D.comp (D.shiftMap i (D.id X)) f := by rw [D.shiftMap_id]
      _ = D.comp (D.shiftMap i (D.comp r s)) f := by rw [hrs]
      _ = D.comp (D.shiftMap i r) (D.comp (D.shiftMap i s) f) := by
            rw [D.shiftMap_comp, D.comp_assoc]
      _ = D.comp (D.shiftMap i r) (D.comp (D.id _) (D.comp (D.shiftMap i s) f)) := by
            rw [D.id_comp]
      _ = D.comp (D.shiftMap i r) (D.comp (D.comp φ ψ) (D.comp (D.shiftMap i s) f)) := by
            rw [hφψ]
      _ = D.comp (D.shiftMap i r) (D.comp φ f1) := by
            dsimp only [f1]
            simp only [D.comp_assoc]
      _ = D.zero S (D.shift i X) := by
            rw [hf1, D.comp_zero, D.comp_zero]

private theorem heart_eq_perp_ne_zero (D : TriangCat) (S : D.Obj)
    (_hsilt : IsSilting D S) (X : D.Obj) :
    (Perp D S (fun i => i > 0) X ∧ Perp D S (fun i => i ≤ 0) (D.shift (-1) X)) ↔
      Perp D S (fun i => i ≠ 0) X := by
  constructor
  · intro ⟨hpos, hneg⟩ i hi f
    rcases Int.lt_trichotomy i 0 with hlt | heq | hgt
    · have hj : i + 1 ≤ 0 := Int.add_one_le_iff.mpr hlt
      have heq1 : (i + 1) + (-1) = i := by omega
      let g : D.Hom S (D.shift (i + 1) (D.shift (-1) X)) :=
        D.comp (D.shiftAddInv (i + 1) (-1) X) (D.comp (shiftCast D heq1.symm X) f)
      have hg0 : g = D.zero S (D.shift (i + 1) (D.shift (-1) X)) := hneg (i + 1) hj g
      calc f = D.comp (D.id (D.shift i X)) f := (D.id_comp f).symm
        _ = D.comp (shiftCast D heq1 X)
              (D.comp (D.shiftAddFwd (i + 1) (-1) X) g) := by
            dsimp only [g]
            rw [D.id_comp, ← D.comp_assoc (D.shiftAddFwd (i + 1) (-1) X) (D.shiftAddInv (i + 1) (-1) X),
                D.shiftAdd_right, D.id_comp, ← D.comp_assoc (shiftCast D heq1 X),
                shiftCast_symm D heq1.symm X, D.id_comp]
        _ = D.zero S (D.shift i X) := by
            rw [hg0, D.comp_zero, D.comp_zero]
    · exact False.elim (hi heq)
    · exact hpos i hgt f
  · intro hne
    refine ⟨fun i hi f => hne i (Int.ne_of_gt hi) f, fun j hj f => ?_⟩
    have hj1 : j + (-1) ≠ 0 := by omega
    let g : D.Hom S (D.shift (j + (-1)) X) := D.comp (D.shiftAddFwd j (-1) X) f
    have hg0 : g = D.zero S (D.shift (j + (-1)) X) := hne (j + (-1)) hj1 g
    calc f = D.comp (D.id _) f := (D.id_comp f).symm
      _ = D.comp (D.comp (D.shiftAddInv j (-1) X) (D.shiftAddFwd j (-1) X)) f := by
            rw [D.shiftAdd_left]
      _ = D.comp (D.shiftAddInv j (-1) X) g := D.comp_assoc _ _ _
      _ = D.zero S (D.shift j (D.shift (-1) X)) := by
            rw [hg0, D.comp_zero]

/-! ### Section 2: F2-Vector Spaces, Coproducts, and Zorn Linear Lifting -/

private structure F2Vec where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

private theorem F2Vec.add_zero (V : F2Vec) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private theorem F2Vec.add_cancel_left (V : F2Vec) (a b : V.Carrier) :
    V.add a (V.add a b) = b := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

private theorem F2Vec.add_cancel_right (V : F2Vec) (a b : V.Carrier) :
    V.add (V.add a b) b = a := by
  rw [V.add_assoc, V.add_self, V.add_zero]

private theorem F2Vec.add_eq_zero_iff (V : F2Vec) (a b : V.Carrier) :
    V.add a b = V.zero ↔ a = b := by
  constructor
  · intro h
    calc a = V.add a V.zero := (V.add_zero a).symm
      _ = V.add a (V.add a b) := by rw [← h]
      _ = b := V.add_cancel_left a b
  · intro h
    subst h
    exact V.add_self a

private structure F2Lin (V W : F2Vec) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)

private def F2Lin.id (V : F2Vec) : F2Lin V V where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

private def F2Lin.zero (V W : F2Vec) : F2Lin V W where
  toFun := fun _ => W.zero
  map_zero := rfl
  map_add := fun _ _ => (W.zero_add W.zero).symm

private def F2Lin.comp {U V W : F2Vec} (g : F2Lin V W) (f : F2Lin U V) : F2Lin U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun a b => by rw [f.map_add, g.map_add]

private def F2Lin.add {V W : F2Vec} (f g : F2Lin V W) : F2Lin V W where
  toFun := fun x => W.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, W.zero_add]
  map_add := fun a b => by
    rw [f.map_add, g.map_add]
    rw [W.add_assoc, ← W.add_assoc (f.toFun b), W.add_comm (f.toFun b) (g.toFun a),
        W.add_assoc (g.toFun a), ← W.add_assoc]

private theorem F2Lin.ext {V W : F2Vec} {f g : F2Lin V W}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

private def f2Cast {V W : F2Vec} (h : V = W) : F2Lin V W :=
  h ▸ F2Lin.id V

private theorem f2Cast_comp {U V W : F2Vec} (h2 : V = W) (h1 : U = V) (x : U.Carrier) :
    (f2Cast h2).toFun ((f2Cast h1).toFun x) = (f2Cast (h1.trans h2)).toFun x := by
  subst h1; subst h2; rfl

private theorem f2Cast_rfl {V : F2Vec} (h : V = V) (x : V.Carrier) :
    (f2Cast h).toFun x = x := rfl

private theorem f2Cast_nat {V W : Int → F2Vec} (g : ∀ k, F2Lin (V k) (W k))
    {a b : Int} (h : a = b) (x : (V a).Carrier) :
    (g b).toFun ((f2Cast (congrArg V h)).toFun x) = (f2Cast (congrArg W h)).toFun ((g a).toFun x) := by
  subst h; rfl

private theorem f2Cast_nat_d {V : Int → F2Vec} (d : ∀ k, F2Lin (V k) (V (k + 1)))
    {a b : Int} (h : a = b) (h1 : a + 1 = b + 1) (x : (V a).Carrier) :
    (d b).toFun ((f2Cast (congrArg V h)).toFun x) = (f2Cast (congrArg V h1)).toFun ((d a).toFun x) := by
  subst h; rfl

private theorem f2Cast_nat_t {V W : Int → F2Vec} (t : ∀ k, F2Lin (V (k + 1)) (W k))
    {a b : Int} (h : a = b) (h1 : a + 1 = b + 1) (x : (V (a + 1)).Carrier) :
    (t b).toFun ((f2Cast (congrArg V h1)).toFun x) = (f2Cast (congrArg W h)).toFun ((t a).toFun x) := by
  subst h; rfl

private theorem f2Cast_nat_f1 {V W : Int → F2Vec} (f1 : ∀ k, F2Lin (V (k + 1 + 1)) (W k))
    {a b : Int} (h : a = b) (h2 : a + 1 + 1 = b + 1 + 1) (x : (V (a + 1 + 1)).Carrier) :
    (f1 b).toFun ((f2Cast (congrArg V h2)).toFun x) = (f2Cast (congrArg W h)).toFun ((f1 a).toFun x) := by
  subst h; rfl

private theorem f2Cast_nat_h1 {V W : Int → F2Vec} (h1 : ∀ k, F2Lin (V (k + 1 + 1 + 1)) (W k))
    {a b : Int} (h : a = b) (h3 : a + 1 + 1 + 1 = b + 1 + 1 + 1) (x : (V (a + 1 + 1 + 1)).Carrier) :
    (h1 b).toFun ((f2Cast (congrArg V h3)).toFun x) = (f2Cast (congrArg W h)).toFun ((h1 a).toFun x) := by
  subst h; rfl

private def F2Vec.punit : F2Vec where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_self := fun _ => rfl

private def F2Vec.bool : F2Vec where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_self := by intro a; cases a <;> rfl

private def F2Vec.prod (V W : F2Vec) : F2Vec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun p q => (V.add p.1 q.1, W.add p.2 q.2)
  add_assoc := fun _ _ _ => Prod.ext (V.add_assoc _ _ _) (W.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (V.add_comm _ _) (W.add_comm _ _)
  zero_add := fun _ => Prod.ext (V.zero_add _) (W.zero_add _)
  add_self := fun _ => Prod.ext (V.add_self _) (W.add_self _)

private def F2Vec.subspace (V : F2Vec) (P : V.Carrier → Prop)
    (h0 : P V.zero) (hadd : ∀ {a b}, P a → P b → P (V.add a b)) : F2Vec where
  Carrier := { x : V.Carrier // P x }
  zero := ⟨V.zero, h0⟩
  add := fun x y => ⟨V.add x.1 y.1, hadd x.2 y.2⟩
  add_assoc := fun a b c => Subtype.ext (V.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (V.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (V.zero_add a.1)
  add_self := fun a => Subtype.ext (V.add_self a.1)

private def F2Vec.coprod (I : Type 0) (F : I → F2Vec) : F2Vec where
  Carrier := { s : ∀ i, (F i).Carrier // ∃ l : List I, ∀ i, s i ≠ (F i).zero → i ∈ l }
  zero := ⟨fun i => (F i).zero, ⟨[], fun _ h => False.elim (h rfl)⟩⟩
  add := fun x y => ⟨fun i => (F i).add (x.1 i) (y.1 i), by
    rcases x.2 with ⟨lx, hlx⟩
    rcases y.2 with ⟨ly, hly⟩
    refine ⟨lx ++ ly, fun i hi => ?_⟩
    by_cases hx : x.1 i = (F i).zero
    · have hy : y.1 i ≠ (F i).zero := by
        intro hy
        apply hi
        show (F i).add (x.1 i) (y.1 i) = (F i).zero
        rw [hx, hy, (F i).zero_add]
      exact List.mem_append_right lx (hly i hy)
    · exact List.mem_append_left ly (hlx i hx)⟩
  add_assoc := fun a b c => Subtype.ext (funext (fun i => (F i).add_assoc _ _ _))
  add_comm := fun a b => Subtype.ext (funext (fun i => (F i).add_comm _ _))
  zero_add := fun a => Subtype.ext (funext (fun i => (F i).zero_add _))
  add_self := fun a => Subtype.ext (funext (fun i => (F i).add_self _))

private noncomputable def f2CoprodInl {I : Type 0} {F : I → F2Vec} (i : I) :
    F2Lin (F i) (F2Vec.coprod I F) := by
  classical
  exact {
    toFun := fun x =>
      ⟨fun j => if h : j = i then h ▸ x else (F j).zero,
        ⟨[i], fun j hj => by
          by_cases h : j = i
          · subst h; exact List.mem_cons_self ..
          · exfalso; apply hj; show (if h' : j = i then h' ▸ x else (F j).zero) = _; simp [h]⟩⟩
    map_zero := Subtype.ext (funext (fun j => by
      show (if h : j = i then h ▸ (F i).zero else (F j).zero) = (F j).zero
      by_cases h : j = i
      · subst h; simp
      · simp [h]))
    map_add := fun a b => Subtype.ext (funext (fun j => by
      show (if h : j = i then h ▸ ((F i).add a b) else (F j).zero) =
        (F j).add (if h : j = i then h ▸ a else (F j).zero)
                  (if h : j = i then h ▸ b else (F j).zero)
      by_cases h : j = i
      · subst h; simp
      · simp [h, (F j).zero_add]))
  }

private noncomputable def dedupList {I : Type 0} : List I → List I
  | [] => []
  | a :: as =>
    letI := Classical.propDecidable
    if a ∈ as then dedupList as else a :: dedupList as

private theorem mem_dedupList {I : Type 0} (l : List I) (x : I) :
    x ∈ dedupList l ↔ x ∈ l := by
  classical
  induction l with
  | nil => simp [dedupList]
  | cons a as ih =>
    dsimp only [dedupList]
    by_cases h : a ∈ as
    · simp only [h, ↓reduceIte, ih]
      constructor
      · exact List.mem_cons_of_mem a
      · intro hx; rcases List.mem_cons.mp hx with rfl | hx'; exact h; exact hx'
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

private theorem nodup_dedupList {I : Type 0} (l : List I) : (dedupList l).Nodup := by
  classical
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    dsimp only [dedupList]
    by_cases h : a ∈ as
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_dedupList as a).mp hm), ih⟩

private noncomputable def removeElem {I : Type 0} (a : I) : List I → List I
  | [] => []
  | b :: bs =>
    letI := Classical.propDecidable
    if b = a then removeElem a bs else b :: removeElem a bs

private theorem mem_removeElem {I : Type 0} (a x : I) (l : List I) :
    x ∈ removeElem a l ↔ x ≠ a ∧ x ∈ l := by
  classical
  induction l with
  | nil => simp [removeElem]
  | cons b bs ih =>
    dsimp only [removeElem]
    by_cases h : b = a
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro ⟨hne, hm⟩; exact ⟨hne, Or.inr hm⟩
      · intro ⟨hne, hm⟩; rcases hm with rfl | hm'; exact False.elim (hne rfl); exact ⟨hne, hm'⟩
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro hx; rcases hx with rfl | ⟨hne, hm⟩
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hm⟩
      · intro ⟨hne, hm⟩; rcases hm with rfl | hm'
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hm'⟩

private theorem nodup_removeElem {I : Type 0} (a : I) (l : List I) (hnd : l.Nodup) :
    (removeElem a l).Nodup := by
  classical
  induction l with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [removeElem]
    by_cases h : b = a
    · simp only [h, ↓reduceIte]; exact ih hnd'.2
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 ((mem_removeElem a b bs).mp hm).2, ih hnd'.2⟩

private theorem f2Coprod_fold_add {I : Type 0} {F : I → F2Vec} {W : F2Vec}
    (g : ∀ i, F2Lin (F i) W) :
    ∃ desc : F2Lin (F2Vec.coprod I F) W,
      (∀ i x, desc.toFun ((f2CoprodInl i).toFun x) = (g i).toFun x) ∧
      (∀ (h1 h2 : F2Lin (F2Vec.coprod I F) W),
        (∀ i x, h1.toFun ((f2CoprodInl i).toFun x) = h2.toFun ((f2CoprodInl i).toFun x)) →
        ∀ s, h1.toFun s = h2.toFun s) := by
  classical
  let dedupSum (l : List I) (s : ∀ i, (F i).Carrier) : W.Carrier :=
    (dedupList l).foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero
  have hfold_add : ∀ (l : List I) (s1 s2 : ∀ i, (F i).Carrier),
      l.foldr (fun i acc => W.add ((g i).toFun ((F i).add (s1 i) (s2 i))) acc) W.zero =
      W.add (l.foldr (fun i acc => W.add ((g i).toFun (s1 i)) acc) W.zero)
            (l.foldr (fun i acc => W.add ((g i).toFun (s2 i)) acc) W.zero) := by
    intro l s1 s2
    induction l with
    | nil => exact (W.zero_add W.zero).symm
    | cons a as ih =>
      simp only [List.foldr_cons, ih, (g a).map_add]
      rw [W.add_assoc, ← W.add_assoc ((g a).toFun (s2 a)),
          W.add_comm ((g a).toFun (s2 a)), W.add_assoc, ← W.add_assoc]
  have hmem_extract : ∀ (l : List I) (a : I) (s : ∀ i, (F i).Carrier),
      l.Nodup → a ∈ l →
      l.foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero =
      W.add ((g a).toFun (s a))
        ((removeElem a l).foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero) := by
    intro l a s hnd ha
    induction l with
    | nil => exact False.elim (List.not_mem_nil ha)
    | cons b bs ih =>
      have hnd' := List.nodup_cons.mp hnd
      dsimp only [removeElem]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, List.foldr_cons]
        have hrem : removeElem b bs = bs := by
          have haux : ∀ (u : List I), b ∉ u → removeElem b u = u := by
            intro u hu
            induction u with
            | nil => rfl
            | cons x xs ihu =>
              have hxb : x ≠ b := fun h => hu (h ▸ List.mem_cons_self ..)
              have hbx : b ∉ xs := fun h => hu (List.mem_cons_of_mem x h)
              simp [removeElem, hxb, ihu hbx]
          exact haux bs hnd'.1
        rw [hrem]
      · have habs : a ∈ bs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact False.elim (hba rfl)
          · exact h
        simp only [hba, ↓reduceIte, List.foldr_cons, ih hnd'.2 habs]
        rw [← W.add_assoc, W.add_comm ((g b).toFun (s b)), W.add_assoc]
  have hfold_nodup_eq : ∀ (l1 l2 : List I) (s : ∀ i, (F i).Carrier),
      l1.Nodup → l2.Nodup →
      (∀ i, s i ≠ (F i).zero → i ∈ l1) →
      (∀ i, s i ≠ (F i).zero → i ∈ l2) →
      l1.foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero =
      l2.foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 s _ _ h1 _
      have hall : ∀ i, s i = (F i).zero := fun i => by
        by_contra hne
        exact List.not_mem_nil (h1 i hne)
      have hfold2 : ∀ u : List I, u.foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero = W.zero := by
        intro u
        induction u with
        | nil => rfl
        | cons x xs ih2 => simp [hall x, (g x).map_zero, W.zero_add, ih2]
      exact (hfold2 l2).symm
    | cons a as ih =>
      intro l2 s hnd1 hnd2 h1 h2
      have hnd1' := List.nodup_cons.mp hnd1
      by_cases hsa : s a = (F a).zero
      · simp only [List.foldr_cons, hsa, (g a).map_zero, W.zero_add]
        apply ih l2 s hnd1'.2 hnd2
        · intro i hi
          rcases List.mem_cons.mp (h1 i hi) with rfl | hmem
          · exact False.elim (hi hsa)
          · exact hmem
        · exact h2
      · have hal2 : a ∈ l2 := h2 a hsa
        rw [hmem_extract l2 a s hnd2 hal2, List.foldr_cons]
        congr 1
        let s' : ∀ i, (F i).Carrier := fun i => if i = a then (F i).zero else s i
        have haux : ∀ (u : List I), a ∉ u →
            u.foldr (fun i acc => W.add ((g i).toFun (s i)) acc) W.zero =
            u.foldr (fun i acc => W.add ((g i).toFun (s' i)) acc) W.zero := by
          intro u hau
          induction u with
          | nil => rfl
          | cons x xs ihu =>
            have hxa : x ≠ a := fun h => hau (h ▸ List.mem_cons_self ..)
            have hax : a ∉ xs := fun h => hau (List.mem_cons_of_mem x h)
            simp only [List.foldr_cons, ihu hax, s', hxa, ↓reduceIte]
        rw [haux as hnd1'.1, haux (removeElem a l2) (fun hm => ((mem_removeElem a a l2).mp hm).1 rfl)]
        apply ih (removeElem a l2) s' hnd1'.2 (nodup_removeElem a l2 hnd2)
        · intro i hi
          have hia : i ≠ a := by intro h; subst h; exact hi (by simp [s'])
          have hsi : s i ≠ (F i).zero := by simpa [s', hia] using hi
          rcases List.mem_cons.mp (h1 i hsi) with rfl | hmem
          · exact False.elim (hia rfl)
          · exact hmem
        · intro i hi
          have hia : i ≠ a := by intro h; subst h; exact hi (by simp [s'])
          have hsi : s i ≠ (F i).zero := by simpa [s', hia] using hi
          exact (mem_removeElem a i l2).mpr ⟨hia, h2 i hsi⟩
  let descFun (s : (F2Vec.coprod I F).Carrier) : W.Carrier :=
    dedupSum (Classical.choose s.2) s.1
  have hdesc_eq : ∀ (s : (F2Vec.coprod I F).Carrier) (l : List I),
      (∀ i, s.1 i ≠ (F i).zero → i ∈ l) → descFun s = dedupSum l s.1 := by
    intro s l hl
    apply hfold_nodup_eq _ _ s.1 (nodup_dedupList _) (nodup_dedupList _)
    · intro i hi; exact (mem_dedupList _ i).mpr (Classical.choose_spec s.2 i hi)
    · intro i hi; exact (mem_dedupList _ i).mpr (hl i hi)
  refine ⟨{
    toFun := descFun
    map_zero := by
      rw [hdesc_eq (F2Vec.coprod I F).zero [] (fun _ h => False.elim (h rfl))]
      rfl
    map_add := fun a b => by
      rcases a.2 with ⟨la, hla⟩
      rcases b.2 with ⟨lb, hlb⟩
      let lab := la ++ lb
      have hlab : ∀ i, ((F2Vec.coprod I F).add a b).1 i ≠ (F i).zero → i ∈ lab := by
        intro i hi
        by_cases ha : a.1 i = (F i).zero
        · have hb : b.1 i ≠ (F i).zero := by
            intro hb; apply hi; show (F i).add (a.1 i) (b.1 i) = _; rw [ha, hb, (F i).zero_add]
          exact List.mem_append_right la (hlb i hb)
        · exact List.mem_append_left lb (hla i ha)
      rw [hdesc_eq ((F2Vec.coprod I F).add a b) lab hlab]
      rw [hdesc_eq a lab (fun i hi => List.mem_append_left lb (hla i hi))]
      rw [hdesc_eq b lab (fun i hi => List.mem_append_right la (hlb i hi))]
      exact hfold_add (dedupList lab) a.1 b.1
  }, ?_, ?_⟩
  · intro i x
    change descFun ((f2CoprodInl i).toFun x) = (g i).toFun x
    rw [hdesc_eq ((f2CoprodInl i).toFun x) [i] (fun j hj => by
      by_cases h : j = i
      · subst h; exact List.mem_cons_self ..
      · exfalso; apply hj; show (if h' : j = i then h' ▸ x else (F j).zero) = _; simp [h])]
    dsimp only [dedupSum, dedupList]
    simp [f2CoprodInl, W.add_zero]
  · intro h1 h2 heq s
    rcases s.2 with ⟨l, hl⟩
    have hdecomp : ∀ (u : List I) (t : (F2Vec.coprod I F).Carrier),
        u.Nodup → (∀ i, t.1 i ≠ (F i).zero → i ∈ u) →
        h1.toFun t = h2.toFun t := by
      intro u
      induction u with
      | nil =>
        intro t _ ht
        have ht0 : t = (F2Vec.coprod I F).zero := by
          apply Subtype.ext; funext i
          by_contra hne; exact List.not_mem_nil (ht i hne)
        rw [ht0, h1.map_zero, h2.map_zero]
      | cons a as ih =>
        intro t hnd ht
        have hnd' := List.nodup_cons.mp hnd
        let t1 := (f2CoprodInl a).toFun (t.1 a)
        let t2 := (F2Vec.coprod I F).add t t1
        have ht_eq : t = (F2Vec.coprod I F).add t2 t1 :=
          ((F2Vec.coprod I F).add_cancel_right t t1).symm
        have ht2 : ∀ i, t2.1 i ≠ (F i).zero → i ∈ as := by
          intro i hi
          by_cases hia : i = a
          · subst hia
            exfalso; apply hi
            show (F i).add (t.1 i) (if h : i = i then h ▸ t.1 i else (F i).zero) = (F i).zero
            simp [(F i).add_self]
          · have hti : t.1 i ≠ (F i).zero := by
              intro hti; apply hi
              show (F i).add (t.1 i) (if h : i = a then h ▸ t.1 a else (F i).zero) = (F i).zero
              simp [hia, hti, (F i).zero_add]
            rcases List.mem_cons.mp (ht i hti) with rfl | hm
            · exact False.elim (hia rfl)
            · exact hm
        rw [ht_eq, h1.map_add, h2.map_add, ih t2 hnd'.2 ht2, heq a (t.1 a)]
    exact hdecomp (dedupList l) s (nodup_dedupList l) (fun i hi => (mem_dedupList l i).mpr (hl i hi))

/-- Over `F2`, any partial linear lift along an `F2`-linear map `π : E → W`
defined on a subspace `S ⊆ V` extends to a total `F2`-linear lift `V → E`. -/
private theorem f2Coprod_ext {I : Type 0} {F : I → F2Vec} {W : F2Vec}
    (h1 h2 : F2Lin (F2Vec.coprod I F) W)
    (heq : ∀ i x, h1.toFun ((f2CoprodInl i).toFun x) = h2.toFun ((f2CoprodInl i).toFun x)) :
    ∀ s, h1.toFun s = h2.toFun s :=
  (Classical.choose_spec (f2Coprod_fold_add (fun i => F2Lin.comp h1 (f2CoprodInl i)))).2 h1 h2 heq

private theorem f2_lift_extend {V E W : F2Vec}
    (π : F2Lin E W) (f : F2Lin V W)
    (hsurj : ∀ v : V.Carrier, ∃ e : E.Carrier, π.toFun e = f.toFun v)
    (S : V.Carrier → Prop) (hS0 : S V.zero) (hSadd : ∀ {a b}, S a → S b → S (V.add a b))
    (φ : V.Carrier → E.Carrier)
    (hφ0 : φ V.zero = E.zero)
    (hφadd : ∀ {a b}, S a → S b → φ (V.add a b) = E.add (φ a) (φ b))
    (hφlift : ∀ {a}, S a → π.toFun (φ a) = f.toFun a) :
    ∃ g : F2Lin V E, (∀ v, π.toFun (g.toFun v) = f.toFun v) ∧ (∀ v, S v → g.toFun v = φ v) := by
  let IsGood (G : Set (V.Carrier × E.Carrier)) : Prop :=
    (V.zero, E.zero) ∈ G ∧
    (∀ x1 y1 x2 y2, (x1, y1) ∈ G → (x2, y2) ∈ G → (V.add x1 x2, E.add y1 y2) ∈ G) ∧
    (∀ x y1 y2, (x, y1) ∈ G → (x, y2) ∈ G → y1 = y2) ∧
    (∀ x y, (x, y) ∈ G → π.toFun y = f.toFun x) ∧
    (∀ x, S x → (x, φ x) ∈ G)
  let Base : Set (V.Carrier × E.Carrier) := { p | S p.1 ∧ p.2 = φ p.1 }
  have hBase : IsGood Base := by
    refine ⟨⟨hS0, hφ0.symm⟩, ?_, ?_, ?_, ?_⟩
    · intro x1 y1 x2 y2 ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
      dsimp only at hy1 hy2
      exact ⟨hSadd hx1 hx2, by dsimp only; rw [hy1, hy2, hφadd hx1 hx2]⟩
    · intro x y1 y2 ⟨_, hy1⟩ ⟨_, hy2⟩
      dsimp only at hy1 hy2
      rw [hy1, hy2]
    · intro x y ⟨hx, hy⟩
      dsimp only at hy
      rw [hy]
      exact hφlift hx
    · intro x hx
      exact ⟨hx, rfl⟩
  have hZorn := zorn_subset { G | IsGood G } (by
    intro c hc hchain
    by_cases hne : c.Nonempty
    · refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      rcases hne with ⟨G0, hG0⟩
      have hG0good := hc hG0
      refine ⟨⟨G0, hG0, hG0good.1⟩, ?_, ?_, ?_, ?_⟩
      · intro x1 y1 x2 y2 ⟨G1, hG1, h1⟩ ⟨G2, hG2, h2⟩
        rcases hchain.total hG1 hG2 with h12 | h21
        · exact ⟨G2, hG2, (hc hG2).2.1 x1 y1 x2 y2 (h12 h1) h2⟩
        · exact ⟨G1, hG1, (hc hG1).2.1 x1 y1 x2 y2 h1 (h21 h2)⟩
      · intro x y1 y2 ⟨G1, hG1, h1⟩ ⟨G2, hG2, h2⟩
        rcases hchain.total hG1 hG2 with h12 | h21
        · exact (hc hG2).2.2.1 x y1 y2 (h12 h1) h2
        · exact (hc hG1).2.2.1 x y1 y2 h1 (h21 h2)
      · intro x y ⟨G1, hG1, h1⟩
        exact (hc hG1).2.2.2.1 x y h1
      · intro x hx
        exact ⟨G0, hG0, hG0good.2.2.2.2 x hx⟩
    · refine ⟨Base, hBase, fun s hs => False.elim (hne ⟨s, hs⟩)⟩)
  rcases hZorn with ⟨M, hMmax⟩
  have hM : IsGood M := hMmax.prop
  have hdom : ∀ v : V.Carrier, ∃ e : E.Carrier, (v, e) ∈ M := by
    intro v
    by_contra hnot
    rcases hsurj v with ⟨e0, he0⟩
    let M' : Set (V.Carrier × E.Carrier) :=
      { p | p ∈ M ∨ ∃ u e, (u, e) ∈ M ∧ p.1 = V.add v u ∧ p.2 = E.add e0 e }
    have hM' : IsGood M' := by
      refine ⟨Or.inl hM.1, ?_, ?_, ?_, ?_⟩
      · intro x1 y1 x2 y2 h1 h2
        rcases h1 with h1 | ⟨u1, e1, hu1, rfl, rfl⟩
        · rcases h2 with h2 | ⟨u2, e2, hu2, rfl, rfl⟩
          · exact Or.inl (hM.2.1 x1 y1 x2 y2 h1 h2)
          · refine Or.inr ⟨V.add x1 u2, E.add y1 e2, hM.2.1 x1 y1 u2 e2 h1 hu2, ?_, ?_⟩
            · dsimp only; rw [← V.add_assoc, V.add_comm x1 v, V.add_assoc]
            · dsimp only; rw [← E.add_assoc, E.add_comm y1 e0, E.add_assoc]
        · rcases h2 with h2 | ⟨u2, e2, hu2, rfl, rfl⟩
          · refine Or.inr ⟨V.add u1 x2, E.add e1 y2, hM.2.1 u1 e1 x2 y2 hu1 h2, ?_, ?_⟩
            · exact V.add_assoc v u1 x2
            · exact E.add_assoc e0 e1 y2
          · apply Or.inl
            have hvx : V.add (V.add v u1) (V.add v u2) = V.add u1 u2 := by
              rw [V.add_assoc, ← V.add_assoc u1 v u2, V.add_comm u1 v, V.add_assoc v u1 u2,
                  ← V.add_assoc v v, V.add_self, V.zero_add]
            have hey : E.add (E.add e0 e1) (E.add e0 e2) = E.add e1 e2 := by
              rw [E.add_assoc, ← E.add_assoc e1 e0 e2, E.add_comm e1 e0, E.add_assoc e0 e1 e2,
                  ← E.add_assoc e0 e0, E.add_self, E.zero_add]
            rw [hvx, hey]
            exact hM.2.1 u1 e1 u2 e2 hu1 hu2
      · intro x y1 y2 h1 h2
        rcases h1 with h1 | ⟨u1, e1, hu1, hx1, rfl⟩
        · rcases h2 with h2 | ⟨u2, e2, hu2, hx2, rfl⟩
          · exact hM.2.2.1 x y1 y2 h1 h2
          · exfalso
            apply hnot
            refine ⟨E.add y1 e2, ?_⟩
            dsimp only at hx2
            have hv : V.add x u2 = v := by
              rw [hx2, V.add_assoc, V.add_self, V.add_zero]
            rw [← hv]
            exact hM.2.1 x y1 u2 e2 h1 hu2
        · rcases h2 with h2 | ⟨u2, e2, hu2, hx2, rfl⟩
          · exfalso
            apply hnot
            refine ⟨E.add y2 e1, ?_⟩
            dsimp only at hx1
            have hv : V.add x u1 = v := by
              rw [hx1, V.add_assoc, V.add_self, V.add_zero]
            rw [← hv]
            exact hM.2.1 x y2 u1 e1 h2 hu1
          · dsimp only at hx1 hx2
            have hu : u1 = u2 := by
              have hEq : V.add v u1 = V.add v u2 := hx1.symm.trans hx2
              calc u1 = V.add v (V.add v u1) := (V.add_cancel_left v u1).symm
                _ = V.add v (V.add v u2) := by rw [hEq]
                _ = u2 := V.add_cancel_left v u2
            subst hu
            have he : e1 = e2 := hM.2.2.1 u1 e1 e2 hu1 hu2
            rw [he]
      · intro x y h
        rcases h with h | ⟨u, e, hu, rfl, rfl⟩
        · exact hM.2.2.2.1 x y h
        · rw [π.map_add, f.map_add, he0, hM.2.2.2.1 u e hu]
      · intro x hx
        exact Or.inl (hM.2.2.2.2 x hx)
    have hsub : M ⊆ M' := fun p hp => Or.inl hp
    have hMem : (v, e0) ∈ M' :=
      Or.inr ⟨V.zero, E.zero, hM.1, (V.add_zero v).symm, (E.add_zero e0).symm⟩
    have hEq : M' ⊆ M := hMmax.le_of_ge hM' hsub
    exact hnot ⟨e0, hEq hMem⟩
  let gFun : V.Carrier → E.Carrier := fun v => Classical.choose (hdom v)
  have hgMem : ∀ v, (v, gFun v) ∈ M := fun v => Classical.choose_spec (hdom v)
  refine ⟨{
    toFun := gFun
    map_zero := hM.2.2.1 V.zero (gFun V.zero) E.zero (hgMem V.zero) hM.1
    map_add := fun a b =>
      hM.2.2.1 (V.add a b) (gFun (V.add a b)) (E.add (gFun a) (gFun b))
        (hgMem (V.add a b)) (hM.2.1 a (gFun a) b (gFun b) (hgMem a) (hgMem b))
  }, fun v => hM.2.2.2.1 v (gFun v) (hgMem v),
    fun v hv => hM.2.2.1 v (gFun v) (φ v) (hgMem v) (hM.2.2.2.2 v hv)⟩

/-- Over `F2`, any cochain map `f0` inducing `0` on cohomology is null-homotopic. -/
private theorem f2_cochain_null_htpy
    {MV NV : Int → F2Vec}
    (Md : ∀ k, F2Lin (MV k) (MV (k + 1)))
    (Mdd : ∀ k x, (Md (k + 1)).toFun ((Md k).toFun x) = (MV (k + 1 + 1)).zero)
    (Nd : ∀ k, F2Lin (NV k) (NV (k + 1)))
    (f0 : ∀ k, F2Lin (MV k) (NV k))
    (hf0 : ∀ k x, (Nd k).toFun ((f0 k).toFun x) = (f0 (k + 1)).toFun ((Md k).toFun x))
    (hH0 : ∀ k x, (Md (k + 1)).toFun x = (MV (k + 1 + 1)).zero →
      ∃ y : (NV k).Carrier, (Nd k).toFun y = (f0 (k + 1)).toFun x) :
    ∃ h0 : ∀ k, F2Lin (MV (k + 1)) (NV k),
      ∀ k x, (NV (k + 1)).add ((Nd k).toFun ((h0 k).toFun x))
        ((h0 (k + 1)).toFun ((Md (k + 1)).toFun x)) = (f0 (k + 1)).toFun x := by
  classical
  let B (k : Int) : (MV (k + 1)).Carrier → Prop := fun b => ∃ x, (Md k).toFun x = b
  have hB0 : ∀ k, B k (MV (k + 1)).zero := fun k => ⟨(MV k).zero, (Md k).map_zero⟩
  have hBadd : ∀ k {a b}, B k a → B k b → B k ((MV (k + 1)).add a b) := fun k {a b} ⟨x, hx⟩ ⟨y, hy⟩ =>
    ⟨(MV k).add x y, by rw [(Md k).map_add, hx, hy]⟩
  let BVec (k : Int) : F2Vec := F2Vec.subspace (MV (k + 1)) (B k) (hB0 k) (hBadd k)
  have hs_ex : ∀ k, ∃ s : F2Lin (BVec k) (MV k),
      ∀ b : (BVec k).Carrier, (Md k).toFun (s.toFun b) = b.1 := by
    intro k
    let incl : F2Lin (BVec k) (MV (k + 1)) := {
      toFun := fun b => b.1
      map_zero := rfl
      map_add := fun _ _ => rfl
    }
    rcases f2_lift_extend (Md k) incl (fun b => b.2)
        (fun b => b = (BVec k).zero) rfl
        (fun ha hb => by rw [ha, hb, (BVec k).zero_add])
        (fun _ => (MV k).zero) rfl
        (fun _ _ => ((MV k).zero_add _).symm)
        (fun {a} ha => by rw [ha]; exact (Md k).map_zero) with ⟨s, hs, _⟩
    exact ⟨s, hs⟩
  let s (k : Int) : F2Lin (BVec k) (MV k) := Classical.choose (hs_ex k)
  have hs : ∀ k (b : (BVec k).Carrier), (Md k).toFun ((s k).toFun b) = b.1 :=
    fun k => Classical.choose_spec (hs_ex k)
  let Z (k : Int) : (MV (k + 1)).Carrier → Prop :=
    fun z => (Md (k + 1)).toFun z = (MV (k + 1 + 1)).zero
  have hZ0 : ∀ k, Z k (MV (k + 1)).zero := fun k => (Md (k + 1)).map_zero
  have hZadd : ∀ k {a b}, Z k a → Z k b → Z k ((MV (k + 1)).add a b) := fun k {a b} ha hb => by
    dsimp only [Z] at ha hb ⊢
    rw [(Md (k + 1)).map_add, ha, hb, (MV (k + 1 + 1)).zero_add]
  let ZVec (k : Int) : F2Vec := F2Vec.subspace (MV (k + 1)) (Z k) (hZ0 k) (hZadd k)
  have hg_ex : ∀ k, ∃ g : F2Lin (ZVec k) (NV k),
      (∀ z : (ZVec k).Carrier, (Nd k).toFun (g.toFun z) = (f0 (k + 1)).toFun z.1) ∧
      (∀ (b : (BVec k).Carrier) (hz : Z k b.1),
        g.toFun ⟨b.1, hz⟩ = (f0 k).toFun ((s k).toFun b)) := by
    intro k
    let fZ : F2Lin (ZVec k) (NV (k + 1)) := {
      toFun := fun z => (f0 (k + 1)).toFun z.1
      map_zero := (f0 (k + 1)).map_zero
      map_add := fun a b => (f0 (k + 1)).map_add a.1 b.1
    }
    let subB : (ZVec k).Carrier → Prop := fun z => B k z.1
    let φ : (ZVec k).Carrier → (NV k).Carrier := fun z =>
      if hz : B k z.1 then (f0 k).toFun ((s k).toFun ⟨z.1, hz⟩) else (NV k).zero
    have hφ0 : φ (ZVec k).zero = (NV k).zero := by
      dsimp only [φ, ZVec, F2Vec.subspace]
      rw [dif_pos (hB0 k)]
      exact Eq.trans (congrArg (f0 k).toFun (s k).map_zero) (f0 k).map_zero
    have hφadd : ∀ {a b : (ZVec k).Carrier}, subB a → subB b →
        φ ((ZVec k).add a b) = (NV k).add (φ a) (φ b) := by
      intro a b ha hb
      dsimp only [φ, ZVec, F2Vec.subspace]
      rw [dif_pos (hBadd k ha hb), dif_pos ha, dif_pos hb]
      have hseq : (s k).toFun ⟨(MV (k + 1)).add a.1 b.1, hBadd k ha hb⟩ =
          (MV k).add ((s k).toFun ⟨a.1, ha⟩) ((s k).toFun ⟨b.1, hb⟩) :=
        (s k).map_add ⟨a.1, ha⟩ ⟨b.1, hb⟩
      rw [hseq, (f0 k).map_add]
    have hφlift : ∀ {a : (ZVec k).Carrier}, subB a →
        (Nd k).toFun (φ a) = fZ.toFun a := by
      intro a ha
      dsimp only [φ, fZ]
      rw [dif_pos ha, hf0 k ((s k).toFun ⟨a.1, ha⟩), hs k ⟨a.1, ha⟩]
    rcases f2_lift_extend (Nd k) fZ (fun z => hH0 k z.1 z.2)
        subB (hB0 k) (fun ha hb => hBadd k ha hb) φ hφ0 hφadd hφlift with ⟨g, hglift, hgext⟩
    refine ⟨g, hglift, fun b hz => ?_⟩
    have := hgext ⟨b.1, hz⟩ b.2
    dsimp only [φ] at this
    rw [dif_pos b.2] at this
    exact this
  let g (k : Int) : F2Lin (ZVec k) (NV k) := Classical.choose (hg_ex k)
  have hg_lift : ∀ k (z : (ZVec k).Carrier),
      (Nd k).toFun ((g k).toFun z) = (f0 (k + 1)).toFun z.1 :=
    fun k => (Classical.choose_spec (hg_ex k)).1
  have hg_ext : ∀ k (b : (BVec k).Carrier) (hz : Z k b.1),
      (g k).toFun ⟨b.1, hz⟩ = (f0 k).toFun ((s k).toFun b) :=
    fun k => (Classical.choose_spec (hg_ex k)).2
  let p (k : Int) : F2Lin (MV (k + 1)) (ZVec k) := {
    toFun := fun x =>
      ⟨(MV (k + 1)).add x ((s (k + 1)).toFun ⟨(Md (k + 1)).toFun x, ⟨x, rfl⟩⟩), by
        show (Md (k + 1)).toFun ((MV (k + 1)).add x _) = (MV (k + 1 + 1)).zero
        rw [(Md (k + 1)).map_add, hs (k + 1) ⟨(Md (k + 1)).toFun x, ⟨x, rfl⟩⟩,
            (MV (k + 1 + 1)).add_self]⟩
    map_zero := by
      apply Subtype.ext
      show (MV (k + 1)).add (MV (k + 1)).zero ((s (k + 1)).toFun ⟨(Md (k + 1)).toFun _, _⟩) = (MV (k + 1)).zero
      have h0 : (⟨(Md (k + 1)).toFun (MV (k + 1)).zero, ⟨_, rfl⟩⟩ : (BVec (k + 1)).Carrier) =
          (BVec (k + 1)).zero := Subtype.ext (Md (k + 1)).map_zero
      rw [h0, (s (k + 1)).map_zero, (MV (k + 1)).zero_add]
    map_add := fun a b => by
      apply Subtype.ext
      have hbd : (⟨(Md (k + 1)).toFun ((MV (k + 1)).add a b), ⟨_, rfl⟩⟩ : (BVec (k + 1)).Carrier) =
          (BVec (k + 1)).add ⟨(Md (k + 1)).toFun a, ⟨a, rfl⟩⟩ ⟨(Md (k + 1)).toFun b, ⟨b, rfl⟩⟩ :=
        Subtype.ext ((Md (k + 1)).map_add a b)
      show (MV (k + 1)).add ((MV (k + 1)).add a b) ((s (k + 1)).toFun _) =
        (MV (k + 1)).add ((MV (k + 1)).add a _) ((MV (k + 1)).add b _)
      have hsadd := (s (k + 1)).map_add ⟨(Md (k + 1)).toFun a, ⟨a, rfl⟩⟩ ⟨(Md (k + 1)).toFun b, ⟨b, rfl⟩⟩
      rw [hbd, hsadd]
      rw [(MV (k + 1)).add_assoc, ← (MV (k + 1)).add_assoc b,
          (MV (k + 1)).add_comm b, (MV (k + 1)).add_assoc, ← (MV (k + 1)).add_assoc]
  }
  refine ⟨fun k => F2Lin.comp (g k) (p k), fun k x => ?_⟩
  have h1 : (Nd k).toFun ((g k).toFun ((p k).toFun x)) =
      (NV (k + 1)).add ((f0 (k + 1)).toFun x)
        ((f0 (k + 1)).toFun ((s (k + 1)).toFun ⟨(Md (k + 1)).toFun x, ⟨x, rfl⟩⟩)) := by
    rw [hg_lift k ((p k).toFun x)]
    exact (f0 (k + 1)).map_add x _
  have hp_dx : (p (k + 1)).toFun ((Md (k + 1)).toFun x) =
      ⟨(Md (k + 1)).toFun x, Mdd (k + 1) x⟩ := by
    apply Subtype.ext
    show (MV (k + 1 + 1)).add ((Md (k + 1)).toFun x)
      ((s (k + 1 + 1)).toFun ⟨(Md (k + 1 + 1)).toFun ((Md (k + 1)).toFun x), _⟩) = (Md (k + 1)).toFun x
    have h0 : (⟨(Md (k + 1 + 1)).toFun ((Md (k + 1)).toFun x), ⟨_, rfl⟩⟩ : (BVec (k + 1 + 1)).Carrier) =
        (BVec (k + 1 + 1)).zero := Subtype.ext (Mdd (k + 1) x)
    rw [h0, (s (k + 1 + 1)).map_zero, (MV (k + 1 + 1)).add_zero]
  have h2 : (g (k + 1)).toFun ((p (k + 1)).toFun ((Md (k + 1)).toFun x)) =
      (f0 (k + 1)).toFun ((s (k + 1)).toFun ⟨(Md (k + 1)).toFun x, ⟨x, rfl⟩⟩) := by
    rw [hp_dx]
    exact hg_ext (k + 1) ⟨(Md (k + 1)).toFun x, ⟨x, rfl⟩⟩ (Mdd (k + 1) x)
  show (NV (k + 1)).add ((Nd k).toFun ((g k).toFun ((p k).toFun x)))
    ((g (k + 1)).toFun ((p (k + 1)).toFun ((Md (k + 1)).toFun x))) = (f0 (k + 1)).toFun x
  rw [h1, h2, (NV (k + 1)).add_cancel_right]

/-! ### Section 3: Derived Category `D(F2[t])` (`deg t = -1`) — Silting, Non-Tilting Witness -/

private structure DgMod where
  V : Int → F2Vec
  d : ∀ k, F2Lin (V k) (V (k + 1))
  dd : ∀ k x, (d (k + 1)).toFun ((d k).toFun x) = (V (k + 1 + 1)).zero
  t : ∀ k, F2Lin (V (k + 1)) (V k)
  dt : ∀ k x, (d k).toFun ((t k).toFun x) = (t (k + 1)).toFun ((d (k + 1)).toFun x)

private structure AInfMap (M N : DgMod) where
  f0 : ∀ k, F2Lin (M.V k) (N.V k)
  f1 : ∀ k, F2Lin (M.V (k + 1 + 1)) (N.V k)
  df0 : ∀ k x, (N.d k).toFun ((f0 k).toFun x) = (f0 (k + 1)).toFun ((M.d k).toFun x)
  df1 : ∀ k x,
    (N.V (k + 1)).add ((N.d k).toFun ((f1 k).toFun x))
      ((f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun x)) =
    (N.V (k + 1)).add ((N.t (k + 1)).toFun ((f0 (k + 1 + 1)).toFun x))
      ((f0 (k + 1)).toFun ((M.t (k + 1)).toFun x))

private def AInfMap.id (M : DgMod) : AInfMap M M where
  f0 := fun k => F2Lin.id (M.V k)
  f1 := fun k => F2Lin.zero (M.V (k + 1 + 1)) (M.V k)
  df0 := fun _ _ => rfl
  df1 := fun k x => by
    show (M.V (k + 1)).add ((M.d k).toFun (M.V k).zero) (M.V (k + 1)).zero =
      (M.V (k + 1)).add ((M.t (k + 1)).toFun x) ((M.t (k + 1)).toFun x)
    rw [(M.d k).map_zero, (M.V (k + 1)).zero_add, (M.V (k + 1)).add_self]

private def AInfMap.zero (M N : DgMod) : AInfMap M N where
  f0 := fun k => F2Lin.zero (M.V k) (N.V k)
  f1 := fun k => F2Lin.zero (M.V (k + 1 + 1)) (N.V k)
  df0 := fun k _ => (N.d k).map_zero
  df1 := fun k _ => by
    show (N.V (k + 1)).add ((N.d k).toFun (N.V k).zero) (N.V (k + 1)).zero =
      (N.V (k + 1)).add ((N.t (k + 1)).toFun (N.V (k + 1 + 1)).zero) (N.V (k + 1)).zero
    rw [(N.d k).map_zero, (N.t (k + 1)).map_zero]

private def AInfMap.add {M N : DgMod} (f g : AInfMap M N) : AInfMap M N where
  f0 := fun k => F2Lin.add (f.f0 k) (g.f0 k)
  f1 := fun k => F2Lin.add (f.f1 k) (g.f1 k)
  df0 := fun k x => by
    show (N.d k).toFun ((N.V k).add ((f.f0 k).toFun x) ((g.f0 k).toFun x)) =
      (N.V (k + 1)).add ((f.f0 (k + 1)).toFun ((M.d k).toFun x)) ((g.f0 (k + 1)).toFun ((M.d k).toFun x))
    rw [(N.d k).map_add, f.df0, g.df0]
  df1 := fun k x => by
    show (N.V (k + 1)).add ((N.d k).toFun ((N.V k).add ((f.f1 k).toFun x) ((g.f1 k).toFun x)))
      ((N.V (k + 1)).add ((f.f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun x))
        ((g.f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun x))) =
      (N.V (k + 1)).add
        ((N.t (k + 1)).toFun ((N.V (k + 1 + 1)).add ((f.f0 (k + 1 + 1)).toFun x) ((g.f0 (k + 1 + 1)).toFun x)))
        ((N.V (k + 1)).add ((f.f0 (k + 1)).toFun ((M.t (k + 1)).toFun x))
          ((g.f0 (k + 1)).toFun ((M.t (k + 1)).toFun x)))
    rw [(N.d k).map_add, (N.t (k + 1)).map_add]
    have h4 : ∀ a b c d : (N.V (k + 1)).Carrier,
        (N.V (k + 1)).add ((N.V (k + 1)).add a b) ((N.V (k + 1)).add c d) =
        (N.V (k + 1)).add ((N.V (k + 1)).add a c) ((N.V (k + 1)).add b d) := by
      intro a b c d
      rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc b c d,
          (N.V (k + 1)).add_comm b c, (N.V (k + 1)).add_assoc c b d,
          ← (N.V (k + 1)).add_assoc]
    rw [h4, h4 ((N.t (k + 1)).toFun ((f.f0 (k + 1 + 1)).toFun x)), f.df1, g.df1]

private def AInfMap.comp {K M N : DgMod} (g : AInfMap M N) (f : AInfMap K M) : AInfMap K N where
  f0 := fun k => F2Lin.comp (g.f0 k) (f.f0 k)
  f1 := fun k => F2Lin.add (F2Lin.comp (g.f1 k) (f.f0 (k + 1 + 1)))
    (F2Lin.comp (g.f0 k) (f.f1 k))
  df0 := fun k x => by
    show (N.d k).toFun ((g.f0 k).toFun ((f.f0 k).toFun x)) =
      (g.f0 (k + 1)).toFun ((f.f0 (k + 1)).toFun ((K.d k).toFun x))
    rw [g.df0, f.df0]
  df1 := fun k x => by
    show (N.V (k + 1)).add
      ((N.d k).toFun ((N.V k).add ((g.f1 k).toFun ((f.f0 (k + 1 + 1)).toFun x))
        ((g.f0 k).toFun ((f.f1 k).toFun x))))
      ((N.V (k + 1)).add ((g.f1 (k + 1)).toFun ((f.f0 (k + 1 + 1 + 1)).toFun ((K.d (k + 1 + 1)).toFun x)))
        ((g.f0 (k + 1)).toFun ((f.f1 (k + 1)).toFun ((K.d (k + 1 + 1)).toFun x)))) =
      (N.V (k + 1)).add ((N.t (k + 1)).toFun ((g.f0 (k + 1 + 1)).toFun ((f.f0 (k + 1 + 1)).toFun x)))
        ((g.f0 (k + 1)).toFun ((f.f0 (k + 1)).toFun ((K.t (k + 1)).toFun x)))
    rw [(N.d k).map_add, g.df0, ← f.df0 (k + 1 + 1) x]
    have hrearr : ∀ a b c d : (N.V (k + 1)).Carrier,
        (N.V (k + 1)).add ((N.V (k + 1)).add a b) ((N.V (k + 1)).add c d) =
        (N.V (k + 1)).add ((N.V (k + 1)).add a c) ((N.V (k + 1)).add b d) := by
      intro a b c d
      rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc b c d,
          (N.V (k + 1)).add_comm b c, (N.V (k + 1)).add_assoc c b d,
          ← (N.V (k + 1)).add_assoc]
    rw [hrearr, g.df1 k ((f.f0 (k + 1 + 1)).toFun x), ← (g.f0 (k + 1)).map_add, f.df1 k x,
        (g.f0 (k + 1)).map_add]
    rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc ((g.f0 (k + 1)).toFun _),
        (N.V (k + 1)).add_self, (N.V (k + 1)).zero_add]

private def AInfHtpy {M N : DgMod} (f g : AInfMap M N) : Prop :=
  ∃ (h0 : ∀ k, F2Lin (M.V (k + 1)) (N.V k))
    (h1 : ∀ k, F2Lin (M.V (k + 1 + 1 + 1)) (N.V k)),
    (∀ k x, (N.V (k + 1)).add ((f.f0 (k + 1)).toFun x) ((g.f0 (k + 1)).toFun x) =
      (N.V (k + 1)).add ((N.d k).toFun ((h0 k).toFun x))
        ((h0 (k + 1)).toFun ((M.d (k + 1)).toFun x))) ∧
    (∀ k x, (N.V (k + 1)).add ((f.f1 (k + 1)).toFun x) ((g.f1 (k + 1)).toFun x) =
      (N.V (k + 1)).add
        ((N.V (k + 1)).add ((N.d k).toFun ((h1 k).toFun x))
          ((h1 (k + 1)).toFun ((M.d (k + 1 + 1 + 1)).toFun x)))
        ((N.V (k + 1)).add ((N.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun x))
          ((h0 (k + 1)).toFun ((M.t (k + 1 + 1)).toFun x))))

private theorem ainfHtpy_refl {M N : DgMod} (f : AInfMap M N) : AInfHtpy f f := by
  refine ⟨fun k => F2Lin.zero _ _, fun k => F2Lin.zero _ _, fun k _ => ?_, fun k _ => ?_⟩
  · show (N.V (k + 1)).add _ _ = (N.V (k + 1)).add ((N.d k).toFun (N.V k).zero) (N.V (k + 1)).zero
    rw [(N.V (k + 1)).add_self, (N.d k).map_zero, (N.V (k + 1)).zero_add]
  · show (N.V (k + 1)).add _ _ =
      (N.V (k + 1)).add ((N.V (k + 1)).add ((N.d k).toFun (N.V k).zero) (N.V (k + 1)).zero)
        ((N.V (k + 1)).add ((N.t (k + 1)).toFun (N.V (k + 1 + 1)).zero) (N.V (k + 1)).zero)
    rw [(N.V (k + 1)).add_self, (N.d k).map_zero, (N.t (k + 1)).map_zero,
        (N.V (k + 1)).zero_add, (N.V (k + 1)).zero_add]

private theorem ainfHtpy_symm {M N : DgMod} {f g : AInfMap M N} (h : AInfHtpy f g) :
    AInfHtpy g f := by
  rcases h with ⟨h0, h1, hh0, hh1⟩
  refine ⟨h0, h1, fun k x => ?_, fun k x => ?_⟩
  · rw [(N.V (k + 1)).add_comm]; exact hh0 k x
  · rw [(N.V (k + 1)).add_comm]; exact hh1 k x

private theorem ainfHtpy_trans {M N : DgMod} {f g k : AInfMap M N}
    (h1 : AInfHtpy f g) (h2 : AInfHtpy g k) : AInfHtpy f k := by
  rcases h1 with ⟨a0, a1, ha0, ha1⟩
  rcases h2 with ⟨b0, b1, hb0, hb1⟩
  refine ⟨fun n => F2Lin.add (a0 n) (b0 n), fun n => F2Lin.add (a1 n) (b1 n),
    fun n x => ?_, fun n x => ?_⟩
  · have hsum : (N.V (n + 1)).add ((f.f0 (n + 1)).toFun x) ((k.f0 (n + 1)).toFun x) =
        (N.V (n + 1)).add
          ((N.V (n + 1)).add ((f.f0 (n + 1)).toFun x) ((g.f0 (n + 1)).toFun x))
          ((N.V (n + 1)).add ((g.f0 (n + 1)).toFun x) ((k.f0 (n + 1)).toFun x)) := by
      rw [(N.V (n + 1)).add_assoc, ← (N.V (n + 1)).add_assoc ((g.f0 (n + 1)).toFun x),
          (N.V (n + 1)).add_self, (N.V (n + 1)).zero_add]
    rw [hsum, ha0 n x, hb0 n x]
    show (N.V (n + 1)).add _ _ =
      (N.V (n + 1)).add ((N.d n).toFun ((N.V n).add ((a0 n).toFun x) ((b0 n).toFun x)))
        ((N.V (n + 1)).add ((a0 (n + 1)).toFun ((M.d (n + 1)).toFun x))
          ((b0 (n + 1)).toFun ((M.d (n + 1)).toFun x)))
    rw [(N.d n).map_add]
    rw [(N.V (n + 1)).add_assoc, ← (N.V (n + 1)).add_assoc ((a0 (n + 1)).toFun _),
        (N.V (n + 1)).add_comm ((a0 (n + 1)).toFun _) ((N.d n).toFun ((b0 n).toFun x)),
        (N.V (n + 1)).add_assoc, ← (N.V (n + 1)).add_assoc]
  · have hsum : (N.V (n + 1)).add ((f.f1 (n + 1)).toFun x) ((k.f1 (n + 1)).toFun x) =
        (N.V (n + 1)).add
          ((N.V (n + 1)).add ((f.f1 (n + 1)).toFun x) ((g.f1 (n + 1)).toFun x))
          ((N.V (n + 1)).add ((g.f1 (n + 1)).toFun x) ((k.f1 (n + 1)).toFun x)) := by
      rw [(N.V (n + 1)).add_assoc, ← (N.V (n + 1)).add_assoc ((g.f1 (n + 1)).toFun x),
          (N.V (n + 1)).add_self, (N.V (n + 1)).zero_add]
    rw [hsum, ha1 n x, hb1 n x]
    show (N.V (n + 1)).add _ _ =
      (N.V (n + 1)).add
        ((N.V (n + 1)).add ((N.d n).toFun ((N.V n).add ((a1 n).toFun x) ((b1 n).toFun x)))
          ((N.V (n + 1)).add ((a1 (n + 1)).toFun ((M.d (n + 1 + 1 + 1)).toFun x))
            ((b1 (n + 1)).toFun ((M.d (n + 1 + 1 + 1)).toFun x))))
        ((N.V (n + 1)).add ((N.t (n + 1)).toFun ((N.V (n + 1 + 1)).add ((a0 (n + 1 + 1)).toFun x) ((b0 (n + 1 + 1)).toFun x)))
          ((N.V (n + 1)).add ((a0 (n + 1)).toFun ((M.t (n + 1 + 1)).toFun x))
            ((b0 (n + 1)).toFun ((M.t (n + 1 + 1)).toFun x))))
    rw [(N.d n).map_add, (N.t (n + 1)).map_add]
    have h4 : ∀ p q r s : (N.V (n + 1)).Carrier,
        (N.V (n + 1)).add ((N.V (n + 1)).add p q) ((N.V (n + 1)).add r s) =
        (N.V (n + 1)).add ((N.V (n + 1)).add p r) ((N.V (n + 1)).add q s) := by
      intro p q r s
      rw [(N.V (n + 1)).add_assoc, ← (N.V (n + 1)).add_assoc q r s,
          (N.V (n + 1)).add_comm q r, (N.V (n + 1)).add_assoc r q s,
          ← (N.V (n + 1)).add_assoc]
    rw [h4, h4 ((N.d n).toFun ((a1 n).toFun x)), h4 ((N.t (n + 1)).toFun ((a0 (n + 1 + 1)).toFun x))]

private def ainfSetoid (M N : DgMod) : Setoid (AInfMap M N) where
  r := AInfHtpy
  iseqv := ⟨ainfHtpy_refl, ainfHtpy_symm, ainfHtpy_trans⟩

private abbrev DgHom (M N : DgMod) : Type 0 := Quotient (ainfSetoid M N)

private theorem ainfHtpy_comp_left {K M N : DgMod} (g : AInfMap M N) {f1 f2 : AInfMap K M}
    (h : AInfHtpy f1 f2) : AInfHtpy (AInfMap.comp g f1) (AInfMap.comp g f2) := by
  rcases h with ⟨h0, h1, hh0, hh1⟩
  refine ⟨fun k => F2Lin.comp (g.f0 k) (h0 k),
    fun k => F2Lin.add (F2Lin.comp (g.f0 k) (h1 k)) (F2Lin.comp (g.f1 k) (h0 (k + 1 + 1))),
    fun k x => ?_, fun k x => ?_⟩
  · show (N.V (k + 1)).add ((g.f0 (k + 1)).toFun ((f1.f0 (k + 1)).toFun x))
      ((g.f0 (k + 1)).toFun ((f2.f0 (k + 1)).toFun x)) =
      (N.V (k + 1)).add ((N.d k).toFun ((g.f0 k).toFun ((h0 k).toFun x)))
        ((g.f0 (k + 1)).toFun ((h0 (k + 1)).toFun ((K.d (k + 1)).toFun x)))
    rw [← (g.f0 (k + 1)).map_add, hh0 k x, (g.f0 (k + 1)).map_add, g.df0]
  · show (N.V (k + 1)).add
      ((N.V (k + 1)).add ((g.f1 (k + 1)).toFun ((f1.f0 (k + 1 + 1 + 1)).toFun x))
        ((g.f0 (k + 1)).toFun ((f1.f1 (k + 1)).toFun x)))
      ((N.V (k + 1)).add ((g.f1 (k + 1)).toFun ((f2.f0 (k + 1 + 1 + 1)).toFun x))
        ((g.f0 (k + 1)).toFun ((f2.f1 (k + 1)).toFun x))) =
      (N.V (k + 1)).add
        ((N.V (k + 1)).add
          ((N.d k).toFun ((N.V k).add ((g.f0 k).toFun ((h1 k).toFun x))
            ((g.f1 k).toFun ((h0 (k + 1 + 1)).toFun x))))
          ((N.V (k + 1)).add ((g.f0 (k + 1)).toFun ((h1 (k + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)))
            ((g.f1 (k + 1)).toFun ((h0 (k + 1 + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)))))
        ((N.V (k + 1)).add ((N.t (k + 1)).toFun ((g.f0 (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x)))
          ((g.f0 (k + 1)).toFun ((h0 (k + 1)).toFun ((K.t (k + 1 + 1)).toFun x))))
    have h4 : ∀ a b c d : (N.V (k + 1)).Carrier,
        (N.V (k + 1)).add ((N.V (k + 1)).add a b) ((N.V (k + 1)).add c d) =
        (N.V (k + 1)).add ((N.V (k + 1)).add a c) ((N.V (k + 1)).add b d) := by
      intro a b c d
      rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc b c d,
          (N.V (k + 1)).add_comm b c, (N.V (k + 1)).add_assoc c b d,
          ← (N.V (k + 1)).add_assoc]
    rw [h4, ← (g.f1 (k + 1)).map_add, ← (g.f0 (k + 1)).map_add]
    have hf0_add := hh0 (k + 1 + 1) x
    rw [hf0_add, (g.f1 (k + 1)).map_add, hh1 k x, (g.f0 (k + 1)).map_add,
        (g.f0 (k + 1)).map_add, (g.f0 (k + 1)).map_add]
    rw [(N.d k).map_add, g.df0, h4 ((g.f0 (k + 1)).toFun ((M.d k).toFun ((h1 k).toFun x)))]
    have hgd := g.df1 k ((h0 (k + 1 + 1)).toFun x)
    have hgd' : (N.d k).toFun ((g.f1 k).toFun ((h0 (k + 1 + 1)).toFun x)) =
        (N.V (k + 1)).add ((g.f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x)))
          ((N.V (k + 1)).add ((N.t (k + 1)).toFun ((g.f0 (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x)))
            ((g.f0 (k + 1)).toFun ((M.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun x)))) := by
      calc (N.d k).toFun ((g.f1 k).toFun ((h0 (k + 1 + 1)).toFun x))
          = (N.V (k + 1)).add
              ((N.V (k + 1)).add ((N.d k).toFun ((g.f1 k).toFun ((h0 (k + 1 + 1)).toFun x)))
                ((g.f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x))))
              ((g.f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x))) :=
              ((N.V (k + 1)).add_cancel_right _ _).symm
        _ = (N.V (k + 1)).add
              ((N.V (k + 1)).add ((N.t (k + 1)).toFun ((g.f0 (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x)))
                ((g.f0 (k + 1)).toFun ((M.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun x))))
              ((g.f1 (k + 1)).toFun ((M.d (k + 1 + 1)).toFun ((h0 (k + 1 + 1)).toFun x))) := by rw [hgd]
        _ = _ := (N.V (k + 1)).add_comm _ _
    rw [hgd']
    have halg : ∀ a1 a2 b1 b2 c1 c2 t1 : (N.V (k + 1)).Carrier,
        (N.V (k + 1)).add ((N.V (k + 1)).add a1 a2)
          ((N.V (k + 1)).add ((N.V (k + 1)).add b1 c1) ((N.V (k + 1)).add b2 c2)) =
        (N.V (k + 1)).add
          ((N.V (k + 1)).add
            ((N.V (k + 1)).add b1 ((N.V (k + 1)).add a1 ((N.V (k + 1)).add t1 c1)))
            ((N.V (k + 1)).add b2 a2))
          ((N.V (k + 1)).add t1 c2) := by
      intro a1 a2 b1 b2 c1 c2 t1
      rw [h4 b1 c1 b2 c2, h4 b1 ((N.V (k + 1)).add a1 ((N.V (k + 1)).add t1 c1)) b2 a2]
      have hcancel : (N.V (k + 1)).add
          ((N.V (k + 1)).add ((N.V (k + 1)).add a1 ((N.V (k + 1)).add t1 c1)) a2)
          ((N.V (k + 1)).add t1 c2) =
          (N.V (k + 1)).add ((N.V (k + 1)).add a1 a2) ((N.V (k + 1)).add c1 c2) := by
        rw [(N.V (k + 1)).add_assoc a1, (N.V (k + 1)).add_comm ((N.V (k + 1)).add t1 c1) a2,
            ← (N.V (k + 1)).add_assoc a1 a2, (N.V (k + 1)).add_assoc ((N.V (k + 1)).add a1 a2),
            h4 t1 c1 t1 c2, (N.V (k + 1)).add_self, (N.V (k + 1)).zero_add]
      rw [(N.V (k + 1)).add_assoc ((N.V (k + 1)).add b1 b2), hcancel]
      rw [← (N.V (k + 1)).add_assoc ((N.V (k + 1)).add a1 a2),
          (N.V (k + 1)).add_comm ((N.V (k + 1)).add a1 a2) ((N.V (k + 1)).add b1 b2),
          (N.V (k + 1)).add_assoc]
    exact halg _ _ _ _ _ _ _

private theorem ainfHtpy_comp_right {K M N : DgMod} {g1 g2 : AInfMap M N} (f : AInfMap K M)
    (h : AInfHtpy g1 g2) : AInfHtpy (AInfMap.comp g1 f) (AInfMap.comp g2 f) := by
  rcases h with ⟨h0, h1, hh0, hh1⟩
  refine ⟨fun k => F2Lin.comp (h0 k) (f.f0 (k + 1)),
    fun k => F2Lin.add (F2Lin.comp (h1 k) (f.f0 (k + 1 + 1 + 1))) (F2Lin.comp (h0 k) (f.f1 (k + 1))),
    fun k x => ?_, fun k x => ?_⟩
  · show (N.V (k + 1)).add ((g1.f0 (k + 1)).toFun ((f.f0 (k + 1)).toFun x))
      ((g2.f0 (k + 1)).toFun ((f.f0 (k + 1)).toFun x)) =
      (N.V (k + 1)).add ((N.d k).toFun ((h0 k).toFun ((f.f0 (k + 1)).toFun x)))
        ((h0 (k + 1)).toFun ((f.f0 (k + 1 + 1)).toFun ((K.d (k + 1)).toFun x)))
    rw [← f.df0 (k + 1) x, hh0 k ((f.f0 (k + 1)).toFun x)]
  · show (N.V (k + 1)).add
      ((N.V (k + 1)).add ((g1.f1 (k + 1)).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x))
        ((g1.f0 (k + 1)).toFun ((f.f1 (k + 1)).toFun x)))
      ((N.V (k + 1)).add ((g2.f1 (k + 1)).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x))
        ((g2.f0 (k + 1)).toFun ((f.f1 (k + 1)).toFun x))) =
      (N.V (k + 1)).add
        ((N.V (k + 1)).add
          ((N.d k).toFun ((N.V k).add ((h1 k).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x))
            ((h0 k).toFun ((f.f1 (k + 1)).toFun x))))
          ((N.V (k + 1)).add ((h1 (k + 1)).toFun ((f.f0 (k + 1 + 1 + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)))
            ((h0 (k + 1)).toFun ((f.f1 (k + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)))))
        ((N.V (k + 1)).add ((N.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x)))
          ((h0 (k + 1)).toFun ((f.f0 (k + 1 + 1)).toFun ((K.t (k + 1 + 1)).toFun x))))
    have h4 : ∀ a b c d : (N.V (k + 1)).Carrier,
        (N.V (k + 1)).add ((N.V (k + 1)).add a b) ((N.V (k + 1)).add c d) =
        (N.V (k + 1)).add ((N.V (k + 1)).add a c) ((N.V (k + 1)).add b d) := by
      intro a b c d
      rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc b c d,
          (N.V (k + 1)).add_comm b c, (N.V (k + 1)).add_assoc c b d,
          ← (N.V (k + 1)).add_assoc]
    rw [h4, hh1 k ((f.f0 (k + 1 + 1 + 1)).toFun x), hh0 k ((f.f1 (k + 1)).toFun x)]
    rw [(N.d k).map_add, ← f.df0 (k + 1 + 1 + 1) x,
        h4 ((N.d k).toFun ((h1 k).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x)))]
    have hfd := f.df1 (k + 1) x
    have hfd' : (M.d (k + 1)).toFun ((f.f1 (k + 1)).toFun x) =
        (M.V (k + 1 + 1)).add ((f.f1 (k + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x))
          ((M.V (k + 1 + 1)).add ((M.t (k + 1 + 1)).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x))
            ((f.f0 (k + 1 + 1)).toFun ((K.t (k + 1 + 1)).toFun x))) := by
      calc (M.d (k + 1)).toFun ((f.f1 (k + 1)).toFun x)
          = (M.V (k + 1 + 1)).add
              ((M.V (k + 1 + 1)).add ((M.d (k + 1)).toFun ((f.f1 (k + 1)).toFun x))
                ((f.f1 (k + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)))
              ((f.f1 (k + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)) :=
              ((M.V (k + 1 + 1)).add_cancel_right _ _).symm
        _ = (M.V (k + 1 + 1)).add
              ((M.V (k + 1 + 1)).add ((M.t (k + 1 + 1)).toFun ((f.f0 (k + 1 + 1 + 1)).toFun x))
                ((f.f0 (k + 1 + 1)).toFun ((K.t (k + 1 + 1)).toFun x)))
              ((f.f1 (k + 1 + 1)).toFun ((K.d (k + 1 + 1 + 1)).toFun x)) := by rw [hfd]
        _ = _ := (M.V (k + 1 + 1)).add_comm _ _
    rw [hfd', (h0 (k + 1)).map_add, (h0 (k + 1)).map_add]
    have halg : ∀ a1 a2 b1 b2 c1 c2 c3 : (N.V (k + 1)).Carrier,
        (N.V (k + 1)).add
          ((N.V (k + 1)).add ((N.V (k + 1)).add a1 b1) ((N.V (k + 1)).add a2 b2))
          ((N.V (k + 1)).add c1 ((N.V (k + 1)).add c2 ((N.V (k + 1)).add b2 c3))) =
        (N.V (k + 1)).add
          ((N.V (k + 1)).add ((N.V (k + 1)).add a1 c1) ((N.V (k + 1)).add a2 c2))
          ((N.V (k + 1)).add b1 c3) := by
      intro a1 a2 b1 b2 c1 c2 c3
      rw [h4 a1 b1 a2 b2, h4 a1 c1 a2 c2]
      rw [(N.V (k + 1)).add_assoc ((N.V (k + 1)).add a1 a2),
          (N.V (k + 1)).add_assoc ((N.V (k + 1)).add a1 a2)]
      congr 1
      rw [← (N.V (k + 1)).add_assoc c1 c2 ((N.V (k + 1)).add b2 c3),
          (N.V (k + 1)).add_comm ((N.V (k + 1)).add b1 b2),
          (N.V (k + 1)).add_assoc ((N.V (k + 1)).add c1 c2)]
      congr 1
      rw [(N.V (k + 1)).add_comm b2 c3, h4 c3 b2 b1 b2,
          (N.V (k + 1)).add_self, (N.V (k + 1)).add_zero, (N.V (k + 1)).add_comm]
    exact halg _ _ _ _ _ _ _

private def dgComp {K M N : DgMod} : DgHom M N → DgHom K M → DgHom K N :=
  Quotient.lift₂ (fun g f => Quotient.mk _ (AInfMap.comp g f)) (fun _ _ _ _ hg hf =>
    Quotient.sound (ainfHtpy_trans (ainfHtpy_comp_right _ hg) (ainfHtpy_comp_left _ hf)))

private theorem AInfMap.ext {M N : DgMod} {f g : AInfMap M N}
    (h0 : ∀ k x, (f.f0 k).toFun x = (g.f0 k).toFun x)
    (h1 : ∀ k x, (f.f1 k).toFun x = (g.f1 k).toFun x) : f = g := by
  cases f; cases g
  congr
  · funext k; exact F2Lin.ext (h0 k)
  · funext k; exact F2Lin.ext (h1 k)

private def dgShift (n : Int) (M : DgMod) : DgMod where
  V := fun k => M.V (k + n)
  d := fun k => F2Lin.comp (f2Cast (congrArg M.V (by omega))) (M.d (k + n))
  dd := fun k x => by
    dsimp only [F2Lin.comp]
    have h1 := f2Cast_nat_d M.d (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1) ((M.d (k + n)).toFun x)
    rw [h1, f2Cast_comp, M.dd (k + n) x, (f2Cast _).map_zero]
  t := fun k => F2Lin.comp (M.t (k + n)) (f2Cast (congrArg M.V (by omega)))
  dt := fun k x => by
    dsimp only [F2Lin.comp]
    rw [M.dt, f2Cast_comp]
    have hd := f2Cast_nat_d M.d (by omega : k + 1 + n = k + n + 1) (by omega : k + 1 + n + 1 = k + n + 1 + 1) x
    have ht := f2Cast_nat_t M.t (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
      ((M.d (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x))
    rw [← ht, hd, f2Cast_comp]

private def dgShiftMap (n : Int) {M N : DgMod} (f : AInfMap M N) :
    AInfMap (dgShift n M) (dgShift n N) where
  f0 := fun k => f.f0 (k + n)
  f1 := fun k => F2Lin.comp (f.f1 (k + n)) (f2Cast (congrArg M.V (by omega)))
  df0 := fun k x => by
    dsimp only [dgShift, F2Lin.comp]
    rw [f.df0 (k + n) x, f2Cast_nat f.f0 (by omega : k + n + 1 = k + 1 + n)]
  df1 := fun k x => by
    dsimp only [dgShift, F2Lin.comp]
    have hL2 : (f.f1 (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + n + 1 + 1))).toFun
          ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n + 1 = k + 1 + 1 + 1 + n))).toFun ((M.d (k + 1 + 1 + n)).toFun x))) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((f.f1 (k + n + 1)).toFun ((M.d (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x))) := by
      have hd := f2Cast_nat_d M.d (by omega : k + 1 + 1 + n = k + n + 1 + 1) (by omega : k + 1 + 1 + n + 1 = k + n + 1 + 1 + 1) x
      have hf1 := f2Cast_nat_f1 f.f1 (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 + 1 = k + 1 + n + 1 + 1)
        ((M.d (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x))
      rw [f2Cast_comp, ← hf1, hd, f2Cast_comp]
    have hR1 : (N.t (k + 1 + n)).toFun ((f2Cast (congrArg N.V (by omega : k + 1 + 1 + n = k + 1 + n + 1))).toFun ((f.f0 (k + 1 + 1 + n)).toFun x)) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((N.t (k + n + 1)).toFun ((f.f0 (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x))) := by
      have hf0 := f2Cast_nat f.f0 (by omega : k + 1 + 1 + n = k + n + 1 + 1) x
      have ht := f2Cast_nat_t N.t (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
        ((f.f0 (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x))
      rw [← ht, hf0, f2Cast_comp]
    have hR2 : (f.f0 (k + 1 + n)).toFun ((M.t (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + 1 + n + 1))).toFun x)) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((f.f0 (k + n + 1)).toFun ((M.t (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x))) := by
      have hxc : (f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + 1 + n + 1))).toFun x =
          (f2Cast (congrArg M.V (by omega : k + n + 1 + 1 = k + 1 + n + 1))).toFun
            ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x) :=
        (f2Cast_comp _ _ x).symm
      have ht := f2Cast_nat_t M.t (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
        ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x)
      have hf0 := f2Cast_nat f.f0 (by omega : k + n + 1 = k + 1 + n)
        ((M.t (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + n + 1 + 1))).toFun x))
      rw [hxc, ht, hf0]
    rw [hL2, hR1, hR2, ← (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add,
        ← (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add, f.df1 (k + n)]

private theorem dgShiftMap_htpy (n : Int) {M N : DgMod} {f g : AInfMap M N}
    (h : AInfHtpy f g) : AInfHtpy (dgShiftMap n f) (dgShiftMap n g) := by
  rcases h with ⟨h0, h1, hh0, hh1⟩
  refine ⟨fun k => F2Lin.comp (h0 (k + n)) (f2Cast (congrArg M.V (by omega))),
    fun k => F2Lin.comp (h1 (k + n)) (f2Cast (congrArg M.V (by omega))),
    fun k x => ?_, fun k x => ?_⟩
  · dsimp only [dgShift, dgShiftMap, F2Lin.comp]
    have hL : (N.V (k + 1 + n)).add ((f.f0 (k + 1 + n)).toFun x) ((g.f0 (k + 1 + n)).toFun x) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((N.V (k + n + 1)).add ((f.f0 (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x))
            ((g.f0 (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x))) := by
      have hf0 := f2Cast_nat f.f0 (by omega : k + 1 + n = k + n + 1) x
      have hg0 := f2Cast_nat g.f0 (by omega : k + 1 + n = k + n + 1) x
      rw [(f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add, hf0, hg0,
          f2Cast_comp, f2Cast_comp, f2Cast_rfl, f2Cast_rfl]
    have hR2 : (h0 (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + 1 + n + 1))).toFun
          ((f2Cast (congrArg M.V (by omega : k + 1 + n + 1 = k + 1 + 1 + n))).toFun ((M.d (k + 1 + n)).toFun x))) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((h0 (k + n + 1)).toFun ((M.d (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x))) := by
      have hd := f2Cast_nat_d M.d (by omega : k + 1 + n = k + n + 1) (by omega : k + 1 + n + 1 = k + n + 1 + 1) x
      have hh := f2Cast_nat_t h0 (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
        ((M.d (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x))
      rw [f2Cast_comp, ← hh, hd, f2Cast_comp]
    rw [hL, hR2, ← (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add, hh0 (k + n)]
  · dsimp only [dgShift, dgShiftMap, F2Lin.comp]
    have hL : (N.V (k + 1 + n)).add
        ((f.f1 (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + n + 1 + 1))).toFun x))
        ((g.f1 (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + n + 1 + 1))).toFun x)) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((N.V (k + n + 1)).add
            ((f.f1 (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))
            ((g.f1 (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))) := by
      have hxc : (f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + n + 1 + 1))).toFun x =
          (f2Cast (congrArg M.V (by omega : k + n + 1 + 1 + 1 = k + 1 + n + 1 + 1))).toFun
            ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x) :=
        (f2Cast_comp _ _ x).symm
      have hf1 := f2Cast_nat_f1 f.f1 (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 + 1 = k + 1 + n + 1 + 1)
        ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x)
      have hg1 := f2Cast_nat_f1 g.f1 (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 + 1 = k + 1 + n + 1 + 1)
        ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x)
      rw [(f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add, hxc, hf1, hg1]
    have hR12 : (h1 (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + 1 + n = k + 1 + n + 1 + 1 + 1))).toFun
          ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n + 1 = k + 1 + 1 + 1 + 1 + n))).toFun ((M.d (k + 1 + 1 + 1 + n)).toFun x))) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((h1 (k + n + 1)).toFun ((M.d (k + n + 1 + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))) := by
      have hd := f2Cast_nat_d M.d (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1) (by omega : k + 1 + 1 + 1 + n + 1 = k + n + 1 + 1 + 1 + 1) x
      have hh := f2Cast_nat_h1 h1 (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 + 1 + 1 = k + 1 + n + 1 + 1 + 1)
        ((M.d (k + n + 1 + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))
      rw [f2Cast_comp, ← hh, hd, f2Cast_comp]
    have hR21 : (N.t (k + 1 + n)).toFun ((f2Cast (congrArg N.V (by omega : k + 1 + 1 + n = k + 1 + n + 1))).toFun
          ((h0 (k + 1 + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + 1 + n + 1))).toFun x))) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((N.t (k + n + 1)).toFun ((h0 (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))) := by
      have hxc : (f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + 1 + n + 1))).toFun x =
          (f2Cast (congrArg M.V (by omega : k + n + 1 + 1 + 1 = k + 1 + 1 + n + 1))).toFun
            ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x) :=
        (f2Cast_comp _ _ x).symm
      have hh := f2Cast_nat_t h0 (by omega : k + n + 1 + 1 = k + 1 + 1 + n) (by omega : k + n + 1 + 1 + 1 = k + 1 + 1 + n + 1)
        ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x)
      have ht := f2Cast_nat_t N.t (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
        ((h0 (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))
      rw [hxc, hh, f2Cast_comp, ht]
    have hR22 : (h0 (k + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + n = k + 1 + n + 1))).toFun
          ((M.t (k + 1 + 1 + n)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + 1 + n + 1))).toFun x))) =
        (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun
          ((h0 (k + n + 1)).toFun ((M.t (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))) := by
      have hxc : (f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + 1 + 1 + n + 1))).toFun x =
          (f2Cast (congrArg M.V (by omega : k + n + 1 + 1 + 1 = k + 1 + 1 + n + 1))).toFun
            ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x) :=
        (f2Cast_comp _ _ x).symm
      have ht := f2Cast_nat_t M.t (by omega : k + n + 1 + 1 = k + 1 + 1 + n) (by omega : k + n + 1 + 1 + 1 = k + 1 + 1 + n + 1)
        ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x)
      have hh := f2Cast_nat_t h0 (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
        ((M.t (k + n + 1 + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 + n = k + n + 1 + 1 + 1))).toFun x))
      rw [hxc, ht, f2Cast_comp, hh]
    rw [hL, hR12, hR21, hR22,
        ← (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add,
        ← (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add,
        ← (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).map_add,
        hh1 (k + n)]

private def dgShiftZeroFwd (M : DgMod) : AInfMap (dgShift 0 M) M where
  f0 := fun k => f2Cast (congrArg M.V (Int.add_zero k))
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k x => by
    dsimp only [dgShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_zero k) (by omega : k + 0 + 1 = k + 1) x
    rw [f2Cast_comp, hd]
  df1 := fun k x => by
    dsimp only [dgShift, F2Lin.comp, F2Lin.zero] at x ⊢
    have ht := f2Cast_nat_t M.t (Int.add_zero (k + 1)) (by omega : k + 1 + 0 + 1 = k + 1 + 1)
      ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 0 = k + 1 + 0 + 1))).toFun x)
    rw [← ht, f2Cast_comp, (M.d k).map_zero, (M.V (k + 1)).zero_add, (M.V (k + 1)).add_self]

private def dgShiftZeroInv (M : DgMod) : AInfMap M (dgShift 0 M) where
  f0 := fun k => f2Cast (congrArg M.V (Int.add_zero k).symm)
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k x => by
    dsimp only [dgShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_zero k).symm (by omega : k + 1 = k + 0 + 1) x
    rw [hd, f2Cast_comp]
  df1 := fun k x => by
    dsimp only [dgShift, F2Lin.comp, F2Lin.zero]
    have ht := f2Cast_nat_t M.t (Int.add_zero (k + 1)).symm (by omega : k + 1 + 1 = k + 1 + 0 + 1) x
    rw [f2Cast_comp, ht, (M.d (k + 0)).map_zero, (f2Cast _).map_zero,
        (M.V (k + 1 + 0)).zero_add, (M.V (k + 1 + 0)).add_self]

private def dgShiftAddFwd (m n : Int) (M : DgMod) :
    AInfMap (dgShift m (dgShift n M)) (dgShift (m + n) M) where
  f0 := fun k => f2Cast (congrArg M.V (Int.add_assoc k m n))
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k x => by
    dsimp only [dgShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_assoc k m n) (by omega : k + m + n + 1 = k + (m + n) + 1) x
    rw [hd, f2Cast_comp, f2Cast_comp, f2Cast_comp]
  df1 := fun k x => by
    dsimp only [dgShift, F2Lin.comp, F2Lin.zero] at x ⊢
    have ht := f2Cast_nat_t M.t (Int.add_assoc (k + 1) m n) (by omega : k + 1 + m + n + 1 = k + 1 + (m + n) + 1)
      ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + m + n = k + 1 + m + n + 1))).toFun x)
    rw [f2Cast_comp, f2Cast_comp, ← ht, f2Cast_comp,
        (M.d (k + (m + n))).map_zero, (f2Cast _).map_zero,
        (M.V (k + 1 + (m + n))).zero_add, (M.V (k + 1 + (m + n))).add_self]

private def dgShiftAddInv (m n : Int) (M : DgMod) :
    AInfMap (dgShift (m + n) M) (dgShift m (dgShift n M)) where
  f0 := fun k => f2Cast (congrArg M.V (Int.add_assoc k m n).symm)
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k x => by
    dsimp only [dgShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_assoc k m n).symm (by omega : k + (m + n) + 1 = k + m + n + 1) x
    rw [hd, f2Cast_comp, f2Cast_comp, f2Cast_comp]
  df1 := fun k x => by
    dsimp only [dgShift, F2Lin.comp, F2Lin.zero] at x ⊢
    have ht := f2Cast_nat_t M.t (Int.add_assoc (k + 1) m n).symm (by omega : k + 1 + (m + n) + 1 = k + 1 + m + n + 1)
      ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + (m + n) = k + 1 + (m + n) + 1))).toFun x)
    rw [f2Cast_comp, f2Cast_comp, ← ht, f2Cast_comp, f2Cast_comp,
        (M.d (k + m + n)).map_zero, (f2Cast _).map_zero,
        (M.V (k + 1 + m + n)).zero_add, (M.V (k + 1 + m + n)).add_self]

private def dgCoprod (I : Type 0) (F : I → DgMod) : DgMod where
  V := fun k => F2Vec.coprod I (fun i => (F i).V k)
  d := fun k => {
    toFun := fun s => ⟨fun i => ((F i).d k).toFun (s.1 i), by
      rcases s.2 with ⟨l, hl⟩
      refine ⟨l, fun i hi => hl i (fun h0 => hi ?_)⟩
      dsimp only; rw [h0]; exact ((F i).d k).map_zero⟩
    map_zero := Subtype.ext (funext (fun i => ((F i).d k).map_zero))
    map_add := fun a b => Subtype.ext (funext (fun i => ((F i).d k).map_add _ _))
  }
  dd := fun k s => Subtype.ext (funext (fun i => (F i).dd k (s.1 i)))
  t := fun k => {
    toFun := fun s => ⟨fun i => ((F i).t k).toFun (s.1 i), by
      rcases s.2 with ⟨l, hl⟩
      refine ⟨l, fun i hi => hl i (fun h0 => hi ?_)⟩
      dsimp only; rw [h0]; exact ((F i).t k).map_zero⟩
    map_zero := Subtype.ext (funext (fun i => ((F i).t k).map_zero))
    map_add := fun a b => Subtype.ext (funext (fun i => ((F i).t k).map_add _ _))
  }
  dt := fun k s => Subtype.ext (funext (fun i => (F i).dt k (s.1 i)))

private noncomputable def dgInl {I : Type 0} {F : I → DgMod} (i : I) :
    AInfMap (F i) (dgCoprod I F) where
  f0 := fun k => f2CoprodInl (F := fun j => (F j).V k) i
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k x => Subtype.ext (funext (fun j => by
    classical
    show ((F j).d k).toFun (((f2CoprodInl (F := fun m => (F m).V k) i).toFun x).1 j) =
      ((f2CoprodInl (F := fun m => (F m).V (k + 1)) i).toFun (((F i).d k).toFun x)).1 j
    dsimp only [f2CoprodInl]
    by_cases h : j = i
    · subst h; simp
    · simp [h, ((F j).d k).map_zero]))
  df1 := fun k x => Subtype.ext (funext (fun j => by
    classical
    change ((F j).V (k + 1)).add (((F j).d k).toFun ((F j).V k).zero) ((F j).V (k + 1)).zero =
      ((F j).V (k + 1)).add
        (((F j).t (k + 1)).toFun (((f2CoprodInl (F := fun m => (F m).V (k + 1 + 1)) i).toFun x).1 j))
        (((f2CoprodInl (F := fun m => (F m).V (k + 1)) i).toFun (((F i).t (k + 1)).toFun x)).1 j)
    dsimp only [f2CoprodInl]
    by_cases h : j = i
    · subst h
      simp [((F j).d k).map_zero, ((F j).V (k + 1)).zero_add, ((F j).V (k + 1)).add_self]
    · simp [h, ((F j).d k).map_zero, ((F j).t (k + 1)).map_zero]))

private noncomputable def dgDesc {I : Type 0} {F : I → DgMod} {Y : DgMod}
    (g : ∀ i, AInfMap (F i) Y) : AInfMap (dgCoprod I F) Y where
  f0 := fun k => Classical.choose (f2Coprod_fold_add (fun i => (g i).f0 k))
  f1 := fun k => Classical.choose (f2Coprod_fold_add (fun i => (g i).f1 k))
  df0 := fun k s => by
    let φ0 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f0 k))
    let φ1 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f0 (k + 1)))
    have hφ0 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f0 k))).1
    have hφ1 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f0 (k + 1)))).1
    exact f2Coprod_ext (F2Lin.comp (Y.d k) φ0) (F2Lin.comp φ1 ((dgCoprod I F).d k)) (fun i x => by
      show (Y.d k).toFun (φ0.toFun ((f2CoprodInl i).toFun x)) =
        φ1.toFun (((dgCoprod I F).d k).toFun ((f2CoprodInl i).toFun x))
      have hinl : ((dgCoprod I F).d k).toFun ((f2CoprodInl (F := fun m => (F m).V k) i).toFun x) =
          (f2CoprodInl (F := fun m => (F m).V (k + 1)) i).toFun (((F i).d k).toFun x) :=
        (dgInl i).df0 k x
      rw [hφ0, hinl, hφ1, (g i).df0]) s
  df1 := fun k s => by
    let ψ0 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f1 k))
    let ψ1 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f1 (k + 1)))
    let φ1 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f0 (k + 1)))
    let φ2 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f0 (k + 1 + 1)))
    have hψ0 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f1 k))).1
    have hψ1 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f1 (k + 1)))).1
    have hφ1 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f0 (k + 1)))).1
    have hφ2 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f0 (k + 1 + 1)))).1
    let lhs := F2Lin.add (F2Lin.comp (Y.d k) ψ0) (F2Lin.comp ψ1 ((dgCoprod I F).d (k + 1 + 1)))
    let rhs := F2Lin.add (F2Lin.comp (Y.t (k + 1)) φ2) (F2Lin.comp φ1 ((dgCoprod I F).t (k + 1)))
    exact f2Coprod_ext lhs rhs (fun i x => by
      classical
      show (Y.V (k + 1)).add ((Y.d k).toFun (ψ0.toFun ((f2CoprodInl i).toFun x)))
        (ψ1.toFun (((dgCoprod I F).d (k + 1 + 1)).toFun ((f2CoprodInl i).toFun x))) =
        (Y.V (k + 1)).add ((Y.t (k + 1)).toFun (φ2.toFun ((f2CoprodInl i).toFun x)))
          (φ1.toFun (((dgCoprod I F).t (k + 1)).toFun ((f2CoprodInl i).toFun x)))
      have hinld : ((dgCoprod I F).d (k + 1 + 1)).toFun ((f2CoprodInl (F := fun m => (F m).V (k + 1 + 1)) i).toFun x) =
          (f2CoprodInl (F := fun m => (F m).V (k + 1 + 1 + 1)) i).toFun (((F i).d (k + 1 + 1)).toFun x) :=
        (dgInl i).df0 (k + 1 + 1) x
      have hinlt : ((dgCoprod I F).t (k + 1)).toFun ((f2CoprodInl (F := fun m => (F m).V (k + 1 + 1)) i).toFun x) =
          (f2CoprodInl (F := fun m => (F m).V (k + 1)) i).toFun (((F i).t (k + 1)).toFun x) := by
        apply Subtype.ext; funext j
        dsimp only [dgCoprod, f2CoprodInl]
        by_cases h : j = i
        · subst h; simp
        · simp [h, ((F j).t (k + 1)).map_zero]
      rw [hψ0, hinld, hψ1, hφ2, hinlt, hφ1, (g i).df1]) s

private def dgCone {X Y : DgMod} (f : AInfMap X Y) : DgMod where
  V := fun k => F2Vec.prod (X.V (k + 1)) (Y.V k)
  d := fun k => {
    toFun := fun p => ((X.d (k + 1)).toFun p.1,
      (Y.V (k + 1)).add ((f.f0 (k + 1)).toFun p.1) ((Y.d k).toFun p.2))
    map_zero := Prod.ext (X.d (k + 1)).map_zero (by
      show (Y.V (k + 1)).add ((f.f0 (k + 1)).toFun (X.V (k + 1)).zero) ((Y.d k).toFun (Y.V k).zero) = (Y.V (k + 1)).zero
      rw [(f.f0 (k + 1)).map_zero, (Y.d k).map_zero, (Y.V (k + 1)).zero_add])
    map_add := fun a b => Prod.ext ((X.d (k + 1)).map_add a.1 b.1) (by
      show (Y.V (k + 1)).add ((f.f0 (k + 1)).toFun ((X.V (k + 1)).add a.1 b.1)) ((Y.d k).toFun ((Y.V k).add a.2 b.2)) =
        (Y.V (k + 1)).add ((Y.V (k + 1)).add ((f.f0 (k + 1)).toFun a.1) ((Y.d k).toFun a.2))
          ((Y.V (k + 1)).add ((f.f0 (k + 1)).toFun b.1) ((Y.d k).toFun b.2))
      rw [(f.f0 (k + 1)).map_add, (Y.d k).map_add]
      rw [(Y.V (k + 1)).add_assoc, ← (Y.V (k + 1)).add_assoc ((f.f0 (k + 1)).toFun b.1),
          (Y.V (k + 1)).add_comm ((f.f0 (k + 1)).toFun b.1),
          (Y.V (k + 1)).add_assoc, ← (Y.V (k + 1)).add_assoc])
  }
  dd := fun k p => Prod.ext (X.dd (k + 1) p.1) (by
    show (Y.V (k + 1 + 1)).add ((f.f0 (k + 1 + 1)).toFun ((X.d (k + 1)).toFun p.1))
      ((Y.d (k + 1)).toFun ((Y.V (k + 1)).add ((f.f0 (k + 1)).toFun p.1) ((Y.d k).toFun p.2))) = (Y.V (k + 1 + 1)).zero
    rw [(Y.d (k + 1)).map_add, f.df0, Y.dd, (Y.V (k + 1 + 1)).add_zero, (Y.V (k + 1 + 1)).add_self])
  t := fun k => {
    toFun := fun p => ((X.t (k + 1)).toFun p.1,
      (Y.V k).add ((f.f1 k).toFun p.1) ((Y.t k).toFun p.2))
    map_zero := Prod.ext (X.t (k + 1)).map_zero (by
      show (Y.V k).add ((f.f1 k).toFun (X.V (k + 1 + 1)).zero) ((Y.t k).toFun (Y.V (k + 1)).zero) = (Y.V k).zero
      rw [(f.f1 k).map_zero, (Y.t k).map_zero, (Y.V k).zero_add])
    map_add := fun a b => Prod.ext ((X.t (k + 1)).map_add a.1 b.1) (by
      show (Y.V k).add ((f.f1 k).toFun ((X.V (k + 1 + 1)).add a.1 b.1)) ((Y.t k).toFun ((Y.V (k + 1)).add a.2 b.2)) =
        (Y.V k).add ((Y.V k).add ((f.f1 k).toFun a.1) ((Y.t k).toFun a.2))
          ((Y.V k).add ((f.f1 k).toFun b.1) ((Y.t k).toFun b.2))
      rw [(f.f1 k).map_add, (Y.t k).map_add]
      rw [(Y.V k).add_assoc, ← (Y.V k).add_assoc ((f.f1 k).toFun b.1),
          (Y.V k).add_comm ((f.f1 k).toFun b.1), (Y.V k).add_assoc, ← (Y.V k).add_assoc])
  }
  dt := fun k p => Prod.ext (X.dt (k + 1) p.1) (by
    show (Y.V (k + 1)).add ((f.f0 (k + 1)).toFun ((X.t (k + 1)).toFun p.1))
      ((Y.d k).toFun ((Y.V k).add ((f.f1 k).toFun p.1) ((Y.t k).toFun p.2))) =
      (Y.V (k + 1)).add ((f.f1 (k + 1)).toFun ((X.d (k + 1 + 1)).toFun p.1))
        ((Y.t (k + 1)).toFun ((Y.V (k + 1 + 1)).add ((f.f0 (k + 1 + 1)).toFun p.1) ((Y.d (k + 1)).toFun p.2)))
    rw [(Y.d k).map_add, (Y.t (k + 1)).map_add, Y.dt]
    rw [← (Y.V (k + 1)).add_assoc, ← (Y.V (k + 1)).add_assoc]
    congr 1
    have h := f.df1 k p.1
    calc (Y.V (k + 1)).add ((f.f0 (k + 1)).toFun ((X.t (k + 1)).toFun p.1))
          ((Y.d k).toFun ((f.f1 k).toFun p.1))
        = (Y.V (k + 1)).add
            ((Y.V (k + 1)).add ((f.f0 (k + 1)).toFun ((X.t (k + 1)).toFun p.1))
              ((Y.V (k + 1)).add ((Y.d k).toFun ((f.f1 k).toFun p.1))
                ((f.f1 (k + 1)).toFun ((X.d (k + 1 + 1)).toFun p.1))))
            ((f.f1 (k + 1)).toFun ((X.d (k + 1 + 1)).toFun p.1)) := by
            rw [← (Y.V (k + 1)).add_assoc, (Y.V (k + 1)).add_cancel_right]
      _ = (Y.V (k + 1)).add
            ((Y.V (k + 1)).add ((f.f0 (k + 1)).toFun ((X.t (k + 1)).toFun p.1))
              ((Y.V (k + 1)).add ((Y.t (k + 1)).toFun ((f.f0 (k + 1 + 1)).toFun p.1))
                ((f.f0 (k + 1)).toFun ((X.t (k + 1)).toFun p.1))))
            ((f.f1 (k + 1)).toFun ((X.d (k + 1 + 1)).toFun p.1)) := by rw [h]
      _ = (Y.V (k + 1)).add ((f.f1 (k + 1)).toFun ((X.d (k + 1 + 1)).toFun p.1))
            ((Y.t (k + 1)).toFun ((f.f0 (k + 1 + 1)).toFun p.1)) := by
            rw [(Y.V (k + 1)).add_comm ((Y.t (k + 1)).toFun _),
                (Y.V (k + 1)).add_cancel_left, (Y.V (k + 1)).add_comm])

private def dgConeInl {X Y : DgMod} (f : AInfMap X Y) : AInfMap Y (dgCone f) where
  f0 := fun k => {
    toFun := fun y => ((X.V (k + 1)).zero, y)
    map_zero := rfl
    map_add := fun _ _ => Prod.ext ((X.V (k + 1)).zero_add _).symm rfl
  }
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k y => Prod.ext (X.d (k + 1)).map_zero (by
    show (Y.V (k + 1)).add ((f.f0 (k + 1)).toFun (X.V (k + 1)).zero) ((Y.d k).toFun y) = (Y.d k).toFun y
    rw [(f.f0 (k + 1)).map_zero, (Y.V (k + 1)).zero_add])
  df1 := fun k y => Prod.ext (by
    show (X.V (k + 1 + 1)).add ((X.d (k + 1)).toFun (X.V (k + 1)).zero) (X.V (k + 1 + 1)).zero =
      (X.V (k + 1 + 1)).add ((X.t (k + 1 + 1)).toFun (X.V (k + 1 + 1 + 1)).zero) (X.V (k + 1 + 1)).zero
    rw [(X.d (k + 1)).map_zero, (X.t (k + 1 + 1)).map_zero]) (by
    show (Y.V (k + 1)).add
      ((Y.V (k + 1)).add ((f.f0 (k + 1)).toFun (X.V (k + 1)).zero) ((Y.d k).toFun (Y.V k).zero))
      (Y.V (k + 1)).zero =
      (Y.V (k + 1)).add
        ((Y.V (k + 1)).add ((f.f1 (k + 1)).toFun (X.V (k + 1 + 1 + 1)).zero) ((Y.t (k + 1)).toFun y))
        ((Y.t (k + 1)).toFun y)
    rw [(f.f0 (k + 1)).map_zero, (Y.d k).map_zero, (f.f1 (k + 1)).map_zero,
        (Y.V (k + 1)).zero_add, (Y.V (k + 1)).zero_add, (Y.V (k + 1)).zero_add,
        (Y.V (k + 1)).add_self])

private def dgConeProj {X Y : DgMod} (f : AInfMap X Y) : AInfMap (dgCone f) (dgShift 1 X) where
  f0 := fun k => {
    toFun := fun p => p.1
    map_zero := rfl
    map_add := fun _ _ => rfl
  }
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k p => by
    show (f2Cast (congrArg X.V (by omega))).toFun ((X.d (k + 1)).toFun p.1) = (X.d (k + 1)).toFun p.1
    exact f2Cast_rfl _ _
  df1 := fun k p => by
    show (X.V (k + 1 + 1)).add
      ((f2Cast (congrArg X.V (by omega))).toFun ((X.d (k + 1)).toFun (X.V (k + 1)).zero))
      (X.V (k + 1 + 1)).zero =
      (X.V (k + 1 + 1)).add
        ((X.t (k + 1 + 1)).toFun ((f2Cast (congrArg X.V (by omega))).toFun p.1))
        ((X.t (k + 1 + 1)).toFun p.1)
    rw [f2Cast_rfl, (X.d (k + 1)).map_zero, f2Cast_rfl,
        (X.V (k + 1 + 1)).zero_add, (X.V (k + 1 + 1)).add_self]

private def dgShiftHom (n : Int) {M N : DgMod} : DgHom M N → DgHom (dgShift n M) (dgShift n N) :=
  Quotient.lift (fun f => Quotient.mk _ (dgShiftMap n f))
    (fun _ _ h => Quotient.sound (dgShiftMap_htpy n h))

private def dgDistTriangle (X Y Z : DgMod)
    (u : DgHom X Y) (v : DgHom Y Z) (w : DgHom Z (dgShift 1 X)) : Prop :=
  ∃ (A B : DgMod) (f : AInfMap A B)
    (α : DgHom A X) (αi : DgHom X A)
    (β : DgHom B Y) (βi : DgHom Y B)
    (γ : DgHom (dgCone f) Z) (γi : DgHom Z (dgCone f)),
    dgComp α αi = Quotient.mk _ (AInfMap.id X) ∧
    dgComp αi α = Quotient.mk _ (AInfMap.id A) ∧
    dgComp β βi = Quotient.mk _ (AInfMap.id Y) ∧
    dgComp βi β = Quotient.mk _ (AInfMap.id B) ∧
    dgComp γ γi = Quotient.mk _ (AInfMap.id Z) ∧
    dgComp γi γ = Quotient.mk _ (AInfMap.id (dgCone f)) ∧
    dgComp u α = dgComp β (Quotient.mk _ f) ∧
    dgComp v β = dgComp γ (Quotient.mk _ (dgConeInl f)) ∧
    dgComp w γ = dgComp (dgShiftHom 1 α) (Quotient.mk _ (dgConeProj f))

private theorem dgComp_id_left {M N : DgMod} (a : DgHom M N) :
    dgComp (Quotient.mk _ (AInfMap.id N)) a = a :=
  Quotient.inductionOn a (fun a' => Quotient.sound (by
    have heq : AInfMap.comp (AInfMap.id N) a' = a' :=
      AInfMap.ext (fun _ _ => rfl) (fun k x => (N.V k).zero_add _)
    rw [heq]; exact ainfHtpy_refl _))

private theorem dgComp_id_right {M N : DgMod} (a : DgHom M N) :
    dgComp a (Quotient.mk _ (AInfMap.id M)) = a :=
  Quotient.inductionOn a (fun a' => Quotient.sound (by
    have heq : AInfMap.comp a' (AInfMap.id M) = a' :=
      AInfMap.ext (fun _ _ => rfl) (fun k x => by
        show (N.V k).add ((a'.f1 k).toFun x) ((a'.f0 k).toFun (M.V k).zero) = (a'.f1 k).toFun x
        rw [(a'.f0 k).map_zero, (N.V k).add_zero])
    rw [heq]; exact ainfHtpy_refl _))

private theorem dgComp_assoc {K L M N : DgMod} (c : DgHom M N) (b : DgHom L M) (a : DgHom K L) :
    dgComp (dgComp c b) a = dgComp c (dgComp b a) :=
  Quotient.inductionOn₃ c b a (fun c' b' a' => Quotient.sound (by
    have heq : AInfMap.comp (AInfMap.comp c' b') a' = AInfMap.comp c' (AInfMap.comp b' a') :=
      AInfMap.ext (fun _ _ => rfl) (fun k x => by
        show (N.V k).add ((N.V k).add _ _) _ = (N.V k).add _ ((c'.f0 k).toFun ((M.V k).add _ _))
        rw [(c'.f0 k).map_add, (N.V k).add_assoc]; rfl)
    rw [heq]; exact ainfHtpy_refl _))

private theorem dgComp_zero_right {K M N : DgMod} (a : DgHom M N) :
    dgComp a (Quotient.mk _ (AInfMap.zero K M)) = Quotient.mk _ (AInfMap.zero K N) :=
  Quotient.inductionOn a (fun a' => Quotient.sound (by
    have heq : AInfMap.comp a' (AInfMap.zero K M) = AInfMap.zero K N :=
      AInfMap.ext (fun k _ => (a'.f0 k).map_zero) (fun k _ => by
        show (N.V k).add ((a'.f1 k).toFun (M.V (k + 1 + 1)).zero) ((a'.f0 k).toFun (M.V k).zero) = (N.V k).zero
        rw [(a'.f1 k).map_zero, (a'.f0 k).map_zero, (N.V k).zero_add])
    rw [heq]; exact ainfHtpy_refl _))

private theorem dgComp_zero_left {K M N : DgMod} (a : DgHom K M) :
    dgComp (Quotient.mk _ (AInfMap.zero M N)) a = Quotient.mk _ (AInfMap.zero K N) :=
  Quotient.inductionOn a (fun a' => Quotient.sound (by
    have heq : AInfMap.comp (AInfMap.zero M N) a' = AInfMap.zero K N :=
      AInfMap.ext (fun _ _ => rfl) (fun k _ => (N.V k).zero_add _)
    rw [heq]; exact ainfHtpy_refl _))

private theorem dgShiftHom_id (n : Int) (M : DgMod) :
    dgShiftHom n (Quotient.mk _ (AInfMap.id M)) = Quotient.mk _ (AInfMap.id (dgShift n M)) :=
  Quotient.sound (by
    have heq : dgShiftMap n (AInfMap.id M) = AInfMap.id (dgShift n M) :=
      AInfMap.ext (fun _ _ => rfl) (fun _ _ => rfl)
    rw [heq]; exact ainfHtpy_refl _)

private theorem dgShiftHom_comp (n : Int) {K M N : DgMod} (b : DgHom M N) (a : DgHom K M) :
    dgShiftHom n (dgComp b a) = dgComp (dgShiftHom n b) (dgShiftHom n a) :=
  Quotient.inductionOn₂ b a (fun b' a' => Quotient.sound (by
    have heq : dgShiftMap n (AInfMap.comp b' a') =
        AInfMap.comp (dgShiftMap n b') (dgShiftMap n a') :=
      AInfMap.ext (fun _ _ => rfl) (fun k x => by
        show (N.V (k + n)).add
          ((b'.f1 (k + n)).toFun ((a'.f0 (k + n + 1 + 1)).toFun ((f2Cast (congrArg K.V (by omega))).toFun x)))
          ((b'.f0 (k + n)).toFun ((a'.f1 (k + n)).toFun ((f2Cast (congrArg K.V (by omega))).toFun x))) =
          (N.V (k + n)).add
            ((b'.f1 (k + n)).toFun ((f2Cast (congrArg M.V (by omega))).toFun ((a'.f0 (k + 1 + 1 + n)).toFun x)))
            ((b'.f0 (k + n)).toFun ((a'.f1 (k + n)).toFun ((f2Cast (congrArg K.V (by omega))).toFun x)))
        have hf0 := f2Cast_nat a'.f0 (by omega : k + 1 + 1 + n = k + n + 1 + 1) x
        rw [hf0])
    rw [heq]; exact ainfHtpy_refl _))

private theorem dgCone_dist {X Y : DgMod} (f : AInfMap X Y) :
    dgDistTriangle X Y (dgCone f)
      (Quotient.mk _ f) (Quotient.mk _ (dgConeInl f)) (Quotient.mk _ (dgConeProj f)) :=
  ⟨X, Y, f,
    Quotient.mk _ (AInfMap.id X), Quotient.mk _ (AInfMap.id X),
    Quotient.mk _ (AInfMap.id Y), Quotient.mk _ (AInfMap.id Y),
    Quotient.mk _ (AInfMap.id (dgCone f)), Quotient.mk _ (AInfMap.id (dgCone f)),
    dgComp_id_left _, dgComp_id_left _,
    dgComp_id_left _, dgComp_id_left _,
    dgComp_id_left _, dgComp_id_left _,
    (dgComp_id_right _).trans (dgComp_id_left _).symm,
    (dgComp_id_right _).trans (dgComp_id_left _).symm,
    (dgComp_id_right _).trans (by
      show Quotient.mk _ (dgConeProj f) = dgComp (dgShiftHom 1 (Quotient.mk _ (AInfMap.id X))) _
      rw [dgShiftHom_id, dgComp_id_left])⟩

private noncomputable def dgPolyTriang : TriangCat where
  Obj := DgMod
  Hom := DgHom
  id := fun M => Quotient.mk _ (AInfMap.id M)
  comp := dgComp
  id_comp := dgComp_id_left
  comp_id := dgComp_id_right
  comp_assoc := dgComp_assoc
  zero := fun M N => Quotient.mk _ (AInfMap.zero M N)
  comp_zero := dgComp_zero_right
  zero_comp := dgComp_zero_left
  shift := dgShift
  shiftMap := dgShiftHom
  shiftMap_id := dgShiftHom_id
  shiftMap_comp := dgShiftHom_comp
  shiftMap_zero := fun n M N => Quotient.sound (by
    have heq : dgShiftMap n (AInfMap.zero M N) = AInfMap.zero (dgShift n M) (dgShift n N) :=
      AInfMap.ext (fun _ _ => rfl) (fun _ _ => rfl)
    rw [heq]; exact ainfHtpy_refl _)
  shiftZeroFwd := fun M => Quotient.mk _ (dgShiftZeroFwd M)
  shiftZeroInv := fun M => Quotient.mk _ (dgShiftZeroInv M)
  shiftZero_left := fun M => Quotient.sound (by
    have heq : AInfMap.comp (dgShiftZeroInv M) (dgShiftZeroFwd M) = AInfMap.id (dgShift 0 M) :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftZeroInv, dgShiftZeroFwd, AInfMap.id, F2Lin.comp, F2Lin.id, dgShift] at x ⊢
          rw [f2Cast_comp, f2Cast_rfl])
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftZeroInv, dgShiftZeroFwd, AInfMap.id, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift] at x ⊢
          rw [(f2Cast _).map_zero, (M.V (k + 0)).zero_add])
    rw [heq]; exact ainfHtpy_refl _)
  shiftZero_right := fun M => Quotient.sound (by
    have heq : AInfMap.comp (dgShiftZeroFwd M) (dgShiftZeroInv M) = AInfMap.id M :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftZeroInv, dgShiftZeroFwd, AInfMap.id, F2Lin.comp, F2Lin.id, dgShift]
          rw [f2Cast_comp, f2Cast_rfl])
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftZeroInv, dgShiftZeroFwd, AInfMap.id, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift]
          rw [(f2Cast _).map_zero, (M.V k).zero_add])
    rw [heq]; exact ainfHtpy_refl _)
  shiftZero_nat := fun {X Y} f => Quotient.inductionOn f (fun a => Quotient.sound (by
    have heq : AInfMap.comp (dgShiftZeroFwd Y) (dgShiftMap 0 a) =
        AInfMap.comp a (dgShiftZeroFwd X) :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftZeroFwd, dgShiftMap, F2Lin.comp, dgShift] at x ⊢
          exact (f2Cast_nat a.f0 (Int.add_zero k) x).symm)
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftZeroFwd, dgShiftMap, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift] at x ⊢
          rw [(Y.V k).zero_add, (a.f0 k).map_zero, (Y.V k).add_zero]
          have hf1 := f2Cast_nat_f1 a.f1 (Int.add_zero k) (by omega : k + 0 + 1 + 1 = k + 1 + 1)
            ((f2Cast (congrArg X.V (by omega : k + 1 + 1 + 0 = k + 0 + 1 + 1))).toFun x)
          rw [← hf1, f2Cast_comp])
    rw [heq]; exact ainfHtpy_refl _))
  shiftAddFwd := fun m n M => Quotient.mk _ (dgShiftAddFwd m n M)
  shiftAddInv := fun m n M => Quotient.mk _ (dgShiftAddInv m n M)
  shiftAdd_left := fun m n M => Quotient.sound (by
    have heq : AInfMap.comp (dgShiftAddInv m n M) (dgShiftAddFwd m n M) =
        AInfMap.id (dgShift m (dgShift n M)) :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftAddInv, dgShiftAddFwd, AInfMap.id, F2Lin.comp, F2Lin.id, dgShift] at x ⊢
          rw [f2Cast_comp, f2Cast_rfl])
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftAddInv, dgShiftAddFwd, AInfMap.id, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift] at x ⊢
          rw [(f2Cast _).map_zero, (M.V (k + m + n)).zero_add])
    rw [heq]; exact ainfHtpy_refl _)
  shiftAdd_right := fun m n M => Quotient.sound (by
    have heq : AInfMap.comp (dgShiftAddFwd m n M) (dgShiftAddInv m n M) =
        AInfMap.id (dgShift (m + n) M) :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftAddInv, dgShiftAddFwd, AInfMap.id, F2Lin.comp, F2Lin.id, dgShift] at x ⊢
          rw [f2Cast_comp, f2Cast_rfl])
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftAddInv, dgShiftAddFwd, AInfMap.id, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift] at x ⊢
          rw [(f2Cast _).map_zero, (M.V (k + (m + n))).zero_add])
    rw [heq]; exact ainfHtpy_refl _)
  shiftAdd_nat := fun m n {X Y} f => Quotient.inductionOn f (fun a => Quotient.sound (by
    have heq : AInfMap.comp (dgShiftAddFwd m n Y) (dgShiftMap m (dgShiftMap n a)) =
        AInfMap.comp (dgShiftMap (m + n) a) (dgShiftAddFwd m n X) :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftAddFwd, dgShiftMap, F2Lin.comp, dgShift] at x ⊢
          exact (f2Cast_nat a.f0 (Int.add_assoc k m n) x).symm)
        (fun k x => by
          dsimp only [AInfMap.comp, dgShiftAddFwd, dgShiftMap, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift] at x ⊢
          rw [(Y.V (k + (m + n))).zero_add, (a.f0 (k + (m + n))).map_zero, (Y.V (k + (m + n))).add_zero]
          have hf1 := f2Cast_nat_f1 a.f1 (Int.add_assoc k m n) (by omega : k + m + n + 1 + 1 = k + (m + n) + 1 + 1)
            ((f2Cast (congrArg X.V (by omega : k + 1 + 1 + m + n = k + m + n + 1 + 1))).toFun x)
          rw [f2Cast_comp, f2Cast_comp, ← hf1, f2Cast_comp])
    rw [heq]; exact ainfHtpy_refl _))
  coprod := dgCoprod
  inl := fun i => Quotient.mk _ (dgInl i)
  desc := fun f => Quotient.mk _ (dgDesc (fun i => Quotient.out (f i)))
  desc_inl := fun {I F Y} f i => by
    have heq : AInfMap.comp (dgDesc (fun j => Quotient.out (f j))) (dgInl i) =
        Quotient.out (f i) :=
      AInfMap.ext
        (fun k x => by
          dsimp only [AInfMap.comp, dgDesc, dgInl, F2Lin.comp]
          exact (Classical.choose_spec (f2Coprod_fold_add (fun j => (Quotient.out (f j)).f0 k))).1 i x)
        (fun k x => by
          dsimp only [AInfMap.comp, dgDesc, dgInl, dgCoprod, F2Lin.comp, F2Lin.add, F2Lin.zero]
          rw [(Classical.choose_spec (f2Coprod_fold_add (fun j => (Quotient.out (f j)).f1 k))).1 i x,
              (Classical.choose (f2Coprod_fold_add (fun j => (Quotient.out (f j)).f0 k))).map_zero,
              (Y.V k).add_zero])
    show Quotient.mk _ (AInfMap.comp (dgDesc (fun j => Quotient.out (f j))) (dgInl i)) = f i
    rw [heq]
    exact Quotient.out_eq (f i)
  desc_unique := fun {I F Y} f g hg => by
    refine Quotient.inductionOn g (fun gRep hg => ?_) hg
    apply Quotient.sound
    have hcomp_i : ∀ i, AInfHtpy (AInfMap.comp gRep (dgInl i)) (Quotient.out (f i)) := by
      intro i
      have hgi : Quotient.mk (ainfSetoid _ _) (AInfMap.comp gRep (dgInl i)) =
          Quotient.mk (ainfSetoid _ _) (Quotient.out (f i)) := by
        rw [Quotient.out_eq (f i)]
        exact hg i
      exact Quotient.exact hgi
    let h0i (i : I) := Classical.choose (hcomp_i i)
    let h1i (i : I) := Classical.choose (Classical.choose_spec (hcomp_i i))
    have hspec (i : I) := Classical.choose_spec (Classical.choose_spec (hcomp_i i))
    let H0 (k : Int) := Classical.choose (f2Coprod_fold_add (fun i => h0i i k))
    let H1 (k : Int) := Classical.choose (f2Coprod_fold_add (fun i => h1i i k))
    have hH0 (k : Int) := (Classical.choose_spec (f2Coprod_fold_add (fun i => h0i i k))).1
    have hH1 (k : Int) := (Classical.choose_spec (f2Coprod_fold_add (fun i => h1i i k))).1
    refine ⟨H0, H1, fun k s => ?_, fun k s => ?_⟩
    · let lhs := F2Lin.add (gRep.f0 (k + 1)) ((dgDesc (fun i => Quotient.out (f i))).f0 (k + 1))
      let rhs := F2Lin.add (F2Lin.comp (Y.d k) (H0 k)) (F2Lin.comp (H0 (k + 1)) ((dgCoprod I F).d (k + 1)))
      exact f2Coprod_ext lhs rhs (fun i x => by
        show (Y.V (k + 1)).add ((gRep.f0 (k + 1)).toFun ((f2CoprodInl i).toFun x))
          (((dgDesc (fun j => Quotient.out (f j))).f0 (k + 1)).toFun ((f2CoprodInl i).toFun x)) =
          (Y.V (k + 1)).add ((Y.d k).toFun ((H0 k).toFun ((f2CoprodInl i).toFun x)))
            ((H0 (k + 1)).toFun (((dgCoprod I F).d (k + 1)).toFun ((f2CoprodInl i).toFun x)))
        have hd := (Classical.choose_spec (f2Coprod_fold_add (fun j => (Quotient.out (f j)).f0 (k + 1)))).1 i x
        have hinld : ((dgCoprod I F).d (k + 1)).toFun ((f2CoprodInl (F := fun m => (F m).V (k + 1)) i).toFun x) =
            (f2CoprodInl (F := fun m => (F m).V (k + 1 + 1)) i).toFun (((F i).d (k + 1)).toFun x) :=
          (dgInl i).df0 (k + 1) x
        rw [hinld]; dsimp only [dgDesc, dgCoprod]; rw [hd, hH0 k, hH0 (k + 1)]
        exact (hspec i).1 k x) s
    · let lhs := F2Lin.add (gRep.f1 (k + 1)) ((dgDesc (fun i => Quotient.out (f i))).f1 (k + 1))
      let rhs := F2Lin.add
        (F2Lin.add (F2Lin.comp (Y.d k) (H1 k)) (F2Lin.comp (H1 (k + 1)) ((dgCoprod I F).d (k + 1 + 1 + 1))))
        (F2Lin.add (F2Lin.comp (Y.t (k + 1)) (H0 (k + 1 + 1))) (F2Lin.comp (H0 (k + 1)) ((dgCoprod I F).t (k + 1 + 1))))
      exact f2Coprod_ext lhs rhs (fun i x => by
        classical
        have hd := (Classical.choose_spec (f2Coprod_fold_add (fun j => (Quotient.out (f j)).f1 (k + 1)))).1 i x
        have hinld : ((dgCoprod I F).d (k + 1 + 1 + 1)).toFun ((f2CoprodInl (F := fun m => (F m).V (k + 1 + 1 + 1)) i).toFun x) =
            (f2CoprodInl (F := fun m => (F m).V (k + 1 + 1 + 1 + 1)) i).toFun (((F i).d (k + 1 + 1 + 1)).toFun x) :=
          (dgInl i).df0 (k + 1 + 1 + 1) x
        have hinlt : ((dgCoprod I F).t (k + 1 + 1)).toFun ((f2CoprodInl (F := fun m => (F m).V (k + 1 + 1 + 1)) i).toFun x) =
            (f2CoprodInl (F := fun m => (F m).V (k + 1 + 1)) i).toFun (((F i).t (k + 1 + 1)).toFun x) := by
          apply Subtype.ext; funext j
          dsimp only [dgCoprod, f2CoprodInl]
          by_cases h : j = i
          · subst h; simp
          · simp [h, ((F j).t (k + 1 + 1)).map_zero]
        show (Y.V (k + 1)).add ((gRep.f1 (k + 1)).toFun ((f2CoprodInl i).toFun x))
          (((dgDesc (fun j => Quotient.out (f j))).f1 (k + 1)).toFun ((f2CoprodInl i).toFun x)) =
          (Y.V (k + 1)).add
            ((Y.V (k + 1)).add ((Y.d k).toFun ((H1 k).toFun ((f2CoprodInl i).toFun x)))
              ((H1 (k + 1)).toFun (((dgCoprod I F).d (k + 1 + 1 + 1)).toFun ((f2CoprodInl i).toFun x))))
            ((Y.V (k + 1)).add ((Y.t (k + 1)).toFun ((H0 (k + 1 + 1)).toFun ((f2CoprodInl i).toFun x)))
              ((H0 (k + 1)).toFun (((dgCoprod I F).t (k + 1 + 1)).toFun ((f2CoprodInl i).toFun x))))
        rw [hinld, hinlt]; dsimp only [dgDesc, dgCoprod]; rw [hd, hH1 k, hH1 (k + 1), hH0 (k + 1 + 1), hH0 (k + 1)]
        have hcomp1 := (hspec i).2 k x
        dsimp only [AInfMap.comp, dgInl, F2Lin.add, F2Lin.comp, F2Lin.zero] at hcomp1
        rw [(gRep.f0 (k + 1)).map_zero, (Y.V (k + 1)).add_zero] at hcomp1
        exact hcomp1) s
  finCoprod_ext := fun n F => by
    let proj (j : Fin n) : AInfMap (dgCoprod (Fin n) F) (F j) := {
      f0 := fun k => {
        toFun := fun s => s.1 j
        map_zero := rfl
        map_add := fun _ _ => rfl
      }
      f1 := fun k => F2Lin.zero _ _
      df0 := fun _ _ => rfl
      df1 := fun k s => by
        show ((F j).V (k + 1)).add (((F j).d k).toFun ((F j).V k).zero) ((F j).V (k + 1)).zero =
          ((F j).V (k + 1)).add (((F j).t (k + 1)).toFun (s.1 j)) (((F j).t (k + 1)).toFun (s.1 j))
        rw [((F j).d k).map_zero, ((F j).V (k + 1)).zero_add, ((F j).V (k + 1)).add_self]
    }
    refine ⟨fun j => Quotient.mk _ (proj j), fun W f hf => ?_⟩
    refine Quotient.inductionOn f (fun fRep hf => ?_) hf
    apply Quotient.sound
    have hcomp_j : ∀ j : Fin n, AInfHtpy (AInfMap.comp (proj j) fRep) (AInfMap.zero W (F j)) :=
      fun j => Quotient.exact (hf j)
    let h0j (j : Fin n) := Classical.choose (hcomp_j j)
    let h1j (j : Fin n) := Classical.choose (Classical.choose_spec (hcomp_j j))
    have hspec (j : Fin n) := Classical.choose_spec (Classical.choose_spec (hcomp_j j))
    refine ⟨fun k => {
      toFun := fun w => ⟨fun j => (h0j j k).toFun w, ⟨List.finRange n, fun j _ => List.mem_finRange j⟩⟩
      map_zero := Subtype.ext (funext (fun j => (h0j j k).map_zero))
      map_add := fun a b => Subtype.ext (funext (fun j => (h0j j k).map_add a b))
    }, fun k => {
      toFun := fun w => ⟨fun j => (h1j j k).toFun w, ⟨List.finRange n, fun j _ => List.mem_finRange j⟩⟩
      map_zero := Subtype.ext (funext (fun j => (h1j j k).map_zero))
      map_add := fun a b => Subtype.ext (funext (fun j => (h1j j k).map_add a b))
    }, fun k w => Subtype.ext (funext (fun j => by
      have hj := (hspec j).1 k w
      dsimp only [AInfMap.comp, AInfMap.zero, proj, F2Lin.comp, F2Lin.zero] at hj
      exact hj)),
    fun k w => Subtype.ext (funext (fun j => by
      have hj := (hspec j).2 k w
      dsimp only [AInfMap.comp, AInfMap.zero, proj, F2Lin.comp, F2Lin.add, F2Lin.zero] at hj
      rw [((F j).V (k + 1)).zero_add] at hj
      exact hj))⟩
  DistTriangle := dgDistTriangle
  tr1_cone := fun f => Quotient.inductionOn f (fun fRep =>
    ⟨dgCone fRep, Quotient.mk _ (dgConeInl fRep), Quotient.mk _ (dgConeProj fRep), dgCone_dist fRep⟩)
  tr2_rot := fun {X Y Z u v w} htri => by
    rcases htri with ⟨A, B, f, α, αi, β, βi, γ, γi,
      hα1, hα2, hβ1, hβ2, hγ1, hγ2, hu, hv, hw⟩
    let C1 := dgCone f
    let ι := dgConeInl f
    let C2 := dgCone ι
    let Φ : AInfMap C2 (dgShift 1 A) := {
      f0 := fun k => {
        toFun := fun p => p.2.1
        map_zero := rfl
        map_add := fun _ _ => rfl
      }
      f1 := fun k => F2Lin.zero _ _
      df0 := fun k p => by
        dsimp only [dgShift, C2, C1, ι, dgCone, dgConeInl, F2Lin.comp, F2Vec.prod]
        rw [f2Cast_rfl, (A.V (k + 1 + 1)).zero_add]
      df1 := fun k p => by
        dsimp only [dgShift, C2, C1, ι, dgCone, dgConeInl, F2Lin.comp, F2Lin.zero, F2Vec.prod]
        rw [f2Cast_rfl, (A.d (k + 1)).map_zero, f2Cast_rfl,
            (A.V (k + 1 + 1)).zero_add, (A.V (k + 1 + 1)).zero_add, (A.V (k + 1 + 1)).add_self]
    }
    let Ψ : AInfMap (dgShift 1 A) C2 := {
      f0 := fun k => {
        toFun := fun a => ((f.f0 (k + 1)).toFun a, (a, (B.V k).zero))
        map_zero := Prod.ext (f.f0 (k + 1)).map_zero rfl
        map_add := fun a b => Prod.ext ((f.f0 (k + 1)).map_add a b)
          (Prod.ext rfl ((B.V k).zero_add _).symm)
      }
      f1 := fun k => {
        toFun := fun a => ((f.f1 (k + 1)).toFun a, ((A.V (k + 1)).zero, (B.V k).zero))
        map_zero := Prod.ext (f.f1 (k + 1)).map_zero rfl
        map_add := fun a b => Prod.ext ((f.f1 (k + 1)).map_add a b)
          (Prod.ext ((A.V (k + 1)).zero_add _).symm ((B.V k).zero_add _).symm)
      }
      df0 := fun k a => by
        dsimp only [dgShift, C2, C1, ι, dgCone, dgConeInl, F2Lin.comp, F2Vec.prod]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [f2Cast_rfl, f.df0 (k + 1) a]
        · rw [(A.V (k + 1 + 1)).zero_add, f2Cast_rfl]
        · rw [(B.d k).map_zero, (B.V (k + 1)).add_zero, (B.V (k + 1)).add_self]
      df1 := fun k a => by
        dsimp only [dgShift, C2, C1, ι, dgCone, dgConeInl, F2Lin.comp, F2Lin.zero, F2Vec.prod] at a ⊢
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; simp only [f2Cast_rfl]; exact f.df1 (k + 1) a
        · dsimp only; rw [f2Cast_rfl, (A.d (k + 1)).map_zero, (A.V (k + 1 + 1)).zero_add,
              (A.V (k + 1 + 1)).zero_add, (A.V (k + 1 + 1)).zero_add, (A.V (k + 1 + 1)).add_self]
        · dsimp only; simp only [(f.f0 (k + 1)).map_zero, (B.d k).map_zero, (B.t (k + 1)).map_zero,
              (B.V (k + 1)).zero_add, (B.V (k + 1)).add_zero]
    }
    have hΦΨ : AInfHtpy (AInfMap.comp Φ Ψ) (AInfMap.id (dgShift 1 A)) := by
      have heq : AInfMap.comp Φ Ψ = AInfMap.id (dgShift 1 A) :=
        AInfMap.ext (fun _ _ => rfl) (fun k _ => (A.V (k + 1)).zero_add _)
      rw [heq]; exact ainfHtpy_refl _
    have hΨΦ : AInfHtpy (AInfMap.comp Ψ Φ) (AInfMap.id C2) := by
      refine ⟨fun k => {
        toFun := fun p => (p.2.2, ((A.V (k + 1)).zero, (B.V k).zero))
        map_zero := rfl
        map_add := fun _ _ => Prod.ext rfl
          (Prod.ext ((A.V (k + 1)).zero_add _).symm ((B.V k).zero_add _).symm)
      }, fun k => F2Lin.zero _ _, fun k p => ?_, fun k p => ?_⟩
      · dsimp only [AInfMap.comp, AInfMap.id, Ψ, Φ, C2, C1, ι, dgCone, dgConeInl, dgShift,
            F2Lin.comp, F2Lin.add, F2Lin.zero, F2Lin.id, F2Vec.prod]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [(B.V (k + 1 + 1)).add_comm p.1,
              (B.V (k + 1 + 1)).add_assoc ((f.f0 (k + 1 + 1)).toFun p.2.1),
              (B.V (k + 1 + 1)).add_comm ((B.d (k + 1)).toFun p.2.2) p.1,
              ← (B.V (k + 1 + 1)).add_assoc ((f.f0 (k + 1 + 1)).toFun p.2.1),
              (B.V (k + 1 + 1)).add_comm ((B.d (k + 1)).toFun p.2.2),
              (B.V (k + 1 + 1)).add_cancel_right]
        · simp only [(A.V (k + 1 + 1)).add_self, (A.d (k + 1)).map_zero]
        · simp only [(B.V (k + 1)).zero_add, (f.f0 (k + 1)).map_zero, (B.d k).map_zero,
              (B.V (k + 1)).add_zero]
      · dsimp only [AInfMap.comp, AInfMap.id, Ψ, Φ, C2, C1, ι, dgCone, dgConeInl, dgShift,
            F2Lin.comp, F2Lin.add, F2Lin.zero, F2Lin.id, F2Vec.prod]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [(f.f0 (k + 1 + 1)).map_zero, (B.d (k + 1)).map_zero,
              (B.V (k + 1 + 1)).zero_add, (B.V (k + 1 + 1)).add_zero]
          rw [(B.V (k + 1 + 1)).add_comm ((f.f1 (k + 1 + 1)).toFun p.2.1),
              (B.V (k + 1 + 1)).add_cancel_left]
        · simp only [(A.d (k + 1)).map_zero, (A.t (k + 1 + 1)).map_zero, (A.V (k + 1 + 1)).zero_add]
        · simp only [(f.f0 (k + 1)).map_zero, (B.d k).map_zero, (f.f1 (k + 1)).map_zero,
              (B.t (k + 1)).map_zero, (B.V (k + 1)).zero_add]
    have h1 : dgComp (Quotient.mk _ Φ) (Quotient.mk _ Ψ) = Quotient.mk _ (AInfMap.id (dgShift 1 A)) :=
      Quotient.sound hΦΨ
    have h2 : dgComp (Quotient.mk _ Ψ) (Quotient.mk _ Φ) = Quotient.mk _ (AInfMap.id C2) :=
      Quotient.sound hΨΦ
    refine ⟨B, C1, ι, β, βi, γ, γi,
      dgComp (dgShiftHom 1 α) (Quotient.mk _ Φ), dgComp (Quotient.mk _ Ψ) (dgShiftHom 1 αi),
      hβ1, hβ2, hγ1, hγ2, ?_, ?_, hv, ?_, ?_⟩
    · rw [dgComp_assoc, ← dgComp_assoc (Quotient.mk _ Φ), h1, dgComp_id_left,
          ← dgShiftHom_comp, hα1, dgShiftHom_id]
    · rw [dgComp_assoc, ← dgComp_assoc (dgShiftHom 1 αi), ← dgShiftHom_comp, hα2,
          dgShiftHom_id, dgComp_id_left, h2]
    · rw [hw, dgComp_assoc]
      congr 1
      have hΦinl : AInfMap.comp Φ (dgConeInl ι) = dgConeProj f :=
        AInfMap.ext (fun _ _ => rfl) (fun k _ => (A.V (k + 1)).zero_add _)
      exact Quotient.sound (by rw [hΦinl]; exact ainfHtpy_refl _)
    · have hπΨ : AInfMap.comp (dgConeProj ι) Ψ = dgShiftMap 1 f :=
        AInfMap.ext (fun _ _ => rfl) (fun k a => by
          dsimp only [AInfMap.comp, dgConeProj, Ψ, dgShiftMap, F2Lin.comp, F2Lin.add, F2Lin.zero, dgShift] at a ⊢
          rw [f2Cast_rfl, (B.V (k + 1)).zero_add])
      have hπ_eq : dgComp (Quotient.mk _ (dgShiftMap 1 f)) (Quotient.mk _ Φ) =
          Quotient.mk _ (dgConeProj ι) := by
        calc dgComp (Quotient.mk _ (dgShiftMap 1 f)) (Quotient.mk _ Φ)
            = dgComp (dgComp (Quotient.mk _ (dgConeProj ι)) (Quotient.mk _ Ψ)) (Quotient.mk _ Φ) := by
                rw [← hπΨ]; rfl
          _ = dgComp (Quotient.mk _ (dgConeProj ι)) (dgComp (Quotient.mk _ Ψ) (Quotient.mk _ Φ)) :=
                dgComp_assoc _ _ _
          _ = Quotient.mk _ (dgConeProj ι) := by rw [h2, dgComp_id_right]
      calc dgComp (dgShiftHom 1 u) (dgComp (dgShiftHom 1 α) (Quotient.mk _ Φ))
          = dgComp (dgComp (dgShiftHom 1 u) (dgShiftHom 1 α)) (Quotient.mk _ Φ) := (dgComp_assoc _ _ _).symm
        _ = dgComp (dgShiftHom 1 (dgComp u α)) (Quotient.mk _ Φ) := by rw [← dgShiftHom_comp]
        _ = dgComp (dgShiftHom 1 (dgComp β (Quotient.mk _ f))) (Quotient.mk _ Φ) := by rw [hu]
        _ = dgComp (dgComp (dgShiftHom 1 β) (Quotient.mk _ (dgShiftMap 1 f))) (Quotient.mk _ Φ) := by
              rw [dgShiftHom_comp]; rfl
        _ = dgComp (dgShiftHom 1 β) (dgComp (Quotient.mk _ (dgShiftMap 1 f)) (Quotient.mk _ Φ)) :=
              dgComp_assoc _ _ _
        _ = dgComp (dgShiftHom 1 β) (Quotient.mk _ (dgConeProj ι)) := by rw [hπ_eq]
  tr_exact_hom := fun {X Y Z W u v w} htri g hvg => by
    rcases htri with ⟨A, B, f, α, αi, β, βi, γ, γi,
      hα1, hα2, hβ1, hβ2, hγ1, hγ2, hu, hv, _⟩
    let gB : DgHom W B := dgComp βi g
    have hιgB : dgComp (Quotient.mk _ (dgConeInl f)) gB = Quotient.mk _ (AInfMap.zero W (dgCone f)) := by
      calc dgComp (Quotient.mk _ (dgConeInl f)) gB
          = dgComp (Quotient.mk _ (AInfMap.id (dgCone f))) (dgComp (Quotient.mk _ (dgConeInl f)) gB) :=
              (dgComp_id_left _).symm
        _ = dgComp (dgComp γi γ) (dgComp (Quotient.mk _ (dgConeInl f)) gB) := by rw [hγ2]
        _ = dgComp γi (dgComp (dgComp γ (Quotient.mk _ (dgConeInl f))) gB) := by
              rw [dgComp_assoc, ← dgComp_assoc γ]
        _ = dgComp γi (dgComp (dgComp v β) gB) := by rw [← hv]
        _ = dgComp γi (dgComp v (dgComp (dgComp β βi) g)) := by
              dsimp only [gB]; rw [dgComp_assoc, dgComp_assoc, ← dgComp_assoc β]
        _ = dgComp γi (dgComp v g) := by rw [hβ1, dgComp_id_left]
        _ = Quotient.mk _ (AInfMap.zero W (dgCone f)) := by rw [hvg, dgComp_zero_right]
    have hliftA : ∃ hA : DgHom W A, dgComp (Quotient.mk _ f) hA = gB := by
      refine Quotient.inductionOn gB (fun gRep hι => ?_) hιgB
      have hhtpy : AInfHtpy (AInfMap.comp (dgConeInl f) gRep) (AInfMap.zero W (dgCone f)) :=
        Quotient.exact hι
      rcases hhtpy with ⟨h0, h1, hh0, hh1⟩
      let h0_1 (k : Int) : F2Lin (W.V (k + 1)) (A.V (k + 1)) := {
        toFun := fun x => ((h0 k).toFun x).1
        map_zero := congrArg Prod.fst (h0 k).map_zero
        map_add := fun x y => congrArg Prod.fst ((h0 k).map_add x y)
      }
      let h1_1 (k : Int) : F2Lin (W.V (k + 1 + 1 + 1)) (A.V (k + 1)) := {
        toFun := fun x => ((h1 k).toFun x).1
        map_zero := congrArg Prod.fst (h1 k).map_zero
        map_add := fun x y => congrArg Prod.fst ((h1 k).map_add x y)
      }
      let a0 (k : Int) : F2Lin (W.V k) (A.V k) :=
        F2Lin.comp (f2Cast (congrArg A.V (by omega : k - 1 + 1 = k)))
          (F2Lin.comp (h0_1 (k - 1)) (f2Cast (congrArg W.V (by omega : k = k - 1 + 1))))
      let a1 (k : Int) : F2Lin (W.V (k + 1 + 1)) (A.V k) :=
        F2Lin.comp (f2Cast (congrArg A.V (by omega : k - 1 + 1 = k)))
          (F2Lin.comp (h1_1 (k - 1)) (f2Cast (congrArg W.V (by omega : k + 1 + 1 = k - 1 + 1 + 1 + 1))))
      have ha0_succ : ∀ k x, (a0 (k + 1)).toFun x = ((h0 k).toFun x).1 := by
        intro k x
        dsimp only [a0, h0_1, F2Lin.comp]
        have hkm : k + 1 - 1 = k := by omega
        -- Use subst on k + 1 - 1 = k cleanly via a helper
        have hgen : ∀ (m : Int) (hm : m = k) (h1 : m + 1 = k + 1) (h2 : k + 1 = m + 1),
            (f2Cast (congrArg A.V h1)).toFun (((h0 m).toFun ((f2Cast (congrArg W.V h2)).toFun x)).1) =
              ((h0 k).toFun x).1 := by
          intro m hm _ _; subst hm; rfl
        exact hgen (k + 1 - 1) hkm (by omega) (by omega)
      have ha1_succ : ∀ k x, (a1 (k + 1)).toFun x = ((h1 k).toFun x).1 := by
        intro k x
        dsimp only [a1, h1_1, F2Lin.comp]
        have hgen : ∀ (m : Int) (hm : m = k) (heq1 : m + 1 = k + 1) (heq2 : k + 1 + 1 + 1 = m + 1 + 1 + 1),
            (f2Cast (congrArg A.V heq1)).toFun (((h1 m).toFun ((f2Cast (congrArg W.V heq2)).toFun x)).1) =
              ((h1 k).toFun x).1 := by
          intro m hm _ _; subst hm; rfl
        exact hgen (k + 1 - 1) (by omega) (by omega) (by omega)
      let ha_map : AInfMap W A := {
        f0 := a0
        f1 := a1
        df0 := fun k x => by
          have hgen : ∀ (m : Int) (x' : (W.V (m + 1)).Carrier),
              (A.d (m + 1)).toFun ((a0 (m + 1)).toFun x') = (a0 (m + 1 + 1)).toFun ((W.d (m + 1)).toFun x') := by
            intro m x'
            rw [ha0_succ m x', ha0_succ (m + 1) ((W.d (m + 1)).toFun x')]
            have heq := congrArg Prod.fst (hh0 m x')
            dsimp only [AInfMap.comp, AInfMap.zero, dgConeInl, dgCone, F2Lin.comp, F2Lin.zero, F2Vec.prod] at heq
            rw [(A.V (m + 1 + 1)).zero_add] at heq
            exact ((A.V (m + 1 + 1)).add_eq_zero_iff _ _).mp heq.symm
          generalize hm : k - 1 = m
          have hk : k = m + 1 := by omega
          subst hk; exact hgen m x
        df1 := fun k x => by
          have hgen : ∀ (m : Int) (x' : (W.V (m + 1 + 1 + 1)).Carrier),
              (A.V (m + 1 + 1)).add ((A.d (m + 1)).toFun ((a1 (m + 1)).toFun x'))
                ((a1 (m + 1 + 1)).toFun ((W.d (m + 1 + 1 + 1)).toFun x')) =
              (A.V (m + 1 + 1)).add ((A.t (m + 1 + 1)).toFun ((a0 (m + 1 + 1 + 1)).toFun x'))
                ((a0 (m + 1 + 1)).toFun ((W.t (m + 1 + 1)).toFun x')) := by
            intro m x'
            rw [ha1_succ m x', ha1_succ (m + 1) _, ha0_succ (m + 1 + 1) x', ha0_succ (m + 1) _]
            have heq := congrArg Prod.fst (hh1 m x')
            dsimp only [AInfMap.comp, AInfMap.zero, dgConeInl, dgCone, F2Lin.comp, F2Lin.add, F2Lin.zero, F2Vec.prod] at heq
            rw [(A.V (m + 1 + 1)).zero_add, (A.V (m + 1 + 1)).zero_add] at heq
            exact ((A.V (m + 1 + 1)).add_eq_zero_iff _ _).mp heq.symm
          generalize hm : k - 1 = m
          have hk : k = m + 1 := by omega
          subst hk; exact hgen m x
      }
      refine ⟨Quotient.mk _ ha_map, Quotient.sound ?_⟩
      refine ⟨fun k => {
        toFun := fun x => ((h0 k).toFun x).2
        map_zero := congrArg Prod.snd (h0 k).map_zero
        map_add := fun x y => congrArg Prod.snd ((h0 k).map_add x y)
      }, fun k => {
        toFun := fun x => ((h1 k).toFun x).2
        map_zero := congrArg Prod.snd (h1 k).map_zero
        map_add := fun x y => congrArg Prod.snd ((h1 k).map_add x y)
      }, fun k x => ?_, fun k x => ?_⟩
      · have h2 := congrArg Prod.snd (hh0 k x)
        show (B.V (k + 1)).add ((f.f0 (k + 1)).toFun ((a0 (k + 1)).toFun x))
          ((gRep.f0 (k + 1)).toFun x) =
          (B.V (k + 1)).add ((B.d k).toFun ((h0 k).toFun x).2)
            ((h0 (k + 1)).toFun ((W.d (k + 1)).toFun x)).2
        rw [ha0_succ k x]
        dsimp only [AInfMap.comp, AInfMap.zero, dgConeInl, dgCone, F2Lin.comp, F2Lin.zero, F2Vec.prod] at h2
        rw [(B.V (k + 1)).add_zero] at h2
        rw [h2, (B.V (k + 1)).add_assoc ((f.f0 (k + 1)).toFun _),
            ← (B.V (k + 1)).add_assoc ((f.f0 (k + 1)).toFun _),
            (B.V (k + 1)).add_self, (B.V (k + 1)).zero_add]
      · have h2 := congrArg Prod.snd (hh1 k x)
        show (B.V (k + 1)).add
          ((B.V (k + 1)).add ((f.f1 (k + 1)).toFun ((a0 (k + 1 + 1 + 1)).toFun x))
            ((f.f0 (k + 1)).toFun ((a1 (k + 1)).toFun x)))
          ((gRep.f1 (k + 1)).toFun x) =
          (B.V (k + 1)).add
            ((B.V (k + 1)).add ((B.d k).toFun ((h1 k).toFun x).2)
              ((h1 (k + 1)).toFun ((W.d (k + 1 + 1 + 1)).toFun x)).2)
            ((B.V (k + 1)).add ((B.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun x).2)
              ((h0 (k + 1)).toFun ((W.t (k + 1 + 1)).toFun x)).2)
        rw [ha1_succ k x, ha0_succ (k + 1 + 1) x]
        dsimp only [AInfMap.comp, AInfMap.zero, dgConeInl, dgCone, F2Lin.comp, F2Lin.add, F2Lin.zero, F2Vec.prod] at h2
        rw [(B.V (k + 1)).zero_add, (B.V (k + 1)).add_zero] at h2
        rw [h2]
        have halg : ∀ p1 p2 q1 q2 r1 r2 : (B.V (k + 1)).Carrier,
            (B.V (k + 1)).add ((B.V (k + 1)).add p1 p2)
              ((B.V (k + 1)).add
                ((B.V (k + 1)).add ((B.V (k + 1)).add p2 q1) q2)
                ((B.V (k + 1)).add ((B.V (k + 1)).add p1 r1) r2)) =
              (B.V (k + 1)).add ((B.V (k + 1)).add q1 q2) ((B.V (k + 1)).add r1 r2) := by
          intro p1 p2 q1 q2 r1 r2
          have h4 : ∀ a b c d : (B.V (k + 1)).Carrier,
              (B.V (k + 1)).add ((B.V (k + 1)).add a b) ((B.V (k + 1)).add c d) =
              (B.V (k + 1)).add ((B.V (k + 1)).add a c) ((B.V (k + 1)).add b d) := by
            intro a b c d
            rw [(B.V (k + 1)).add_assoc, ← (B.V (k + 1)).add_assoc b c d,
                (B.V (k + 1)).add_comm b c, (B.V (k + 1)).add_assoc c b d,
                ← (B.V (k + 1)).add_assoc]
          rw [(B.V (k + 1)).add_assoc p2 q1 q2, (B.V (k + 1)).add_assoc p1 r1 r2,
              h4 p2 ((B.V (k + 1)).add q1 q2) p1 ((B.V (k + 1)).add r1 r2),
              (B.V (k + 1)).add_comm p2 p1, (B.V (k + 1)).add_cancel_left]
        exact halg _ _ _ _ _ _
    rcases hliftA with ⟨hA, hhA⟩
    refine ⟨dgComp α hA, ?_⟩
    calc dgComp u (dgComp α hA)
        = dgComp (dgComp u α) hA := (dgComp_assoc _ _ _).symm
      _ = dgComp (dgComp β (Quotient.mk _ f)) hA := by rw [hu]
      _ = dgComp β (dgComp (Quotient.mk _ f) hA) := dgComp_assoc _ _ _
      _ = dgComp β gB := by rw [hhA]
      _ = dgComp (dgComp β βi) g := (dgComp_assoc _ _ _).symm
      _ = g := by rw [hβ1, dgComp_id_left]

/-- The sphere-spectrum algebraic model `A = F2[t]` (`deg t = -1`, `d = 0`). -/
private abbrev sphereV (k : Int) : F2Vec := if k ≤ 0 then F2Vec.bool else F2Vec.punit

private def sphereModel : DgMod where
  V := sphereV
  d := fun _ => F2Lin.zero _ _
  dd := fun _ _ => rfl
  t := fun k =>
    if h1 : k + 1 ≤ 0 then
      F2Lin.comp
        (f2Cast (show F2Vec.bool = sphereV k by dsimp only [sphereV]; rw [if_pos (by omega)]))
        (f2Cast (show sphereV (k + 1) = F2Vec.bool by dsimp only [sphereV]; rw [if_pos h1]))
    else F2Lin.zero _ _
  dt := fun k _ => by
    dsimp only [F2Lin.zero]
    by_cases h1 : k + 1 + 1 ≤ 0
    · simp only [dif_pos h1, F2Lin.comp, (f2Cast _).map_zero]
    · simp only [dif_neg h1]

private def sphereGen (k : Int) (hk : k ≤ 0) : (sphereModel.V k).Carrier :=
  (f2Cast (show F2Vec.bool = sphereV k by dsimp only [sphereV]; rw [if_pos hk])).toFun (true : F2Vec.bool.Carrier)

private def sphereEval (k : Int) (hk : k ≤ 0) (x : (sphereModel.V k).Carrier) : Bool :=
  (f2Cast (show sphereV k = F2Vec.bool by dsimp only [sphereV]; rw [if_pos hk])).toFun x

private theorem sphereEval_zero (k : Int) (hk : k ≤ 0) :
    sphereEval k hk (sphereModel.V k).zero = false :=
  (f2Cast _).map_zero

private theorem sphereEval_add (k : Int) (hk : k ≤ 0) (x y : (sphereModel.V k).Carrier) :
    sphereEval k hk ((sphereModel.V k).add x y) = xor (sphereEval k hk x) (sphereEval k hk y) :=
  (f2Cast _).map_add x y

private theorem sphereEval_gen (k : Int) (hk : k ≤ 0) :
    sphereEval k hk (sphereGen k hk) = true := by
  dsimp only [sphereEval, sphereGen]
  exact (f2Cast_comp (U := F2Vec.bool) _ _ true).trans (f2Cast_rfl (V := F2Vec.bool) _ true)

private theorem sphere_eq_of_eval_false (k : Int) (hk : k ≤ 0) (x : (sphereModel.V k).Carrier)
    (h : sphereEval k hk x = false) : x = (sphereModel.V k).zero := by
  have h1 : (f2Cast (show F2Vec.bool = sphereV k by dsimp only [sphereV]; rw [if_pos hk])).toFun
      (sphereEval k hk x) = x := by
    dsimp only [sphereEval, sphereModel] at x ⊢; rw [f2Cast_comp, f2Cast_rfl]
  rw [← h1, h]
  exact (f2Cast _).map_zero

private theorem sphere_eq_of_eval_true (k : Int) (hk : k ≤ 0) (x : (sphereModel.V k).Carrier)
    (h : sphereEval k hk x = true) : x = sphereGen k hk := by
  have h1 : (f2Cast (show F2Vec.bool = sphereV k by dsimp only [sphereV]; rw [if_pos hk])).toFun
      (sphereEval k hk x) = x := by
    dsimp only [sphereEval, sphereModel] at x ⊢; rw [f2Cast_comp, f2Cast_rfl]
  rw [← h1, h]; rfl

private theorem sphere_eq_zero_of_pos (k : Int) (hk : ¬ k ≤ 0) (x : (sphereModel.V k).Carrier) :
    x = (sphereModel.V k).zero := by
  have h1 : (f2Cast (show F2Vec.punit = sphereModel.V k by dsimp only [sphereModel, sphereV]; rw [if_neg hk])).toFun
      ((f2Cast (show sphereModel.V k = F2Vec.punit by dsimp only [sphereModel, sphereV]; rw [if_neg hk])).toFun x) = x := by
    rw [f2Cast_comp, f2Cast_rfl]
  rw [← h1]
  have hp : (f2Cast (show sphereModel.V k = F2Vec.punit by dsimp only [sphereModel, sphereV]; rw [if_neg hk])).toFun x = PUnit.unit := rfl
  rw [hp]
  exact (f2Cast _).map_zero

private theorem sphere_cast_gen {a b : Int} (h : a = b) (ha : a ≤ 0) (hb : b ≤ 0) :
    (f2Cast (congrArg sphereModel.V h)).toFun (sphereGen a ha) = sphereGen b hb := by
  subst h; exact f2Cast_rfl _ _

private theorem sphere_t_gen (k : Int) (hk1 : k + 1 ≤ 0) :
    (sphereModel.t k).toFun (sphereGen (k + 1) hk1) = sphereGen k (by omega) := by
  dsimp only [sphereModel, sphereGen]
  rw [dif_pos hk1]
  dsimp only [F2Lin.comp]
  congr 1
  exact (f2Cast_comp (U := F2Vec.bool) (V := sphereV (k + 1)) (W := F2Vec.bool) _ _ true).trans
    (f2Cast_rfl (V := F2Vec.bool) _ true)

private theorem sphere_eval_t (k : Int) (hk1 : k + 1 ≤ 0) (x : (sphereModel.V (k + 1)).Carrier) :
    sphereEval k (by omega) ((sphereModel.t k).toFun x) = sphereEval (k + 1) hk1 x := by
  dsimp only [sphereModel, sphereEval] at x ⊢
  rw [dif_pos hk1]
  dsimp only [F2Lin.comp]
  rw [f2Cast_comp (U := F2Vec.bool) (V := sphereV k) (W := F2Vec.bool), f2Cast_rfl (V := F2Vec.bool)]

private def sphereUnit : (sphereModel.V 0).Carrier := sphereGen 0 (Int.le_refl 0)

private def sphereNullSeq {M : DgMod} (fRep : AInfMap sphereModel M)
    (u0 : (M.V (-1)).Carrier) : ∀ m : Nat, (M.V (-((m + 1 : Nat) : Int))).Carrier
  | 0 => u0
  | n + 1 =>
    (M.V (-((n + 1 + 1 : Nat) : Int))).add
      ((fRep.f1 (-((n + 1 + 1 : Nat) : Int))).toFun (sphereGen (-((n + 1 + 1 : Nat) : Int) + 1 + 1) (by omega)))
      ((M.t (-((n + 1 + 1 : Nat) : Int))).toFun
        ((f2Cast (congrArg M.V (by omega : -((n + 1 : Nat) : Int) = -((n + 1 + 1 : Nat) : Int) + 1))).toFun
          (sphereNullSeq fRep u0 n)))

/-- Constructive null-homotopy for any `fRep : AInfMap sphereModel M` whose `f0 0 sphereUnit`
is a coboundary `M.d (-1) u0`. -/
private theorem sphereModel_null_htpy_of_cobdry {M : DgMod} (fRep : AInfMap sphereModel M)
    (u0 : (M.V (-1)).Carrier)
    (hu0 : (M.d (-1)).toFun u0 = (f2Cast (congrArg M.V (by omega : (0 : Int) = -1 + 1))).toFun ((fRep.f0 0).toFun sphereUnit)) :
    AInfHtpy fRep (AInfMap.zero sphereModel M) := by
  have hu_d : ∀ m : Nat,
      (M.d (-((m + 1 : Nat) : Int))).toFun (sphereNullSeq fRep u0 m) =
      (f2Cast (congrArg M.V (by omega : -(m : Int) = -((m + 1 : Nat) : Int) + 1))).toFun
        ((fRep.f0 (-(m : Int))).toFun (sphereGen (-(m : Int)) (by omega))) := by
    intro m
    induction m with
    | zero => exact hu0
    | succ n ih =>
      dsimp only [sphereNullSeq]
      rw [(M.d _).map_add, M.dt]
      have hdf1 := fRep.df1 (-((n + 1 + 1 : Nat) : Int)) (sphereGen (-((n + 1 + 1 : Nat) : Int) + 1 + 1) (by omega))
      have hdn : (sphereModel.d (-((n + 1 + 1 : Nat) : Int) + 1 + 1)).toFun
          (sphereGen (-((n + 1 + 1 : Nat) : Int) + 1 + 1) (by omega)) =
          (sphereModel.V (-((n + 1 + 1 : Nat) : Int) + 1 + 1 + 1)).zero := rfl
      rw [hdn, (fRep.f1 _).map_zero, (M.V _).add_zero] at hdf1
      rw [hdf1]
      have hhd := f2Cast_nat_d M.d
        (by omega : -((n + 1 : Nat) : Int) = -((n + 1 + 1 : Nat) : Int) + 1)
        (by omega : -((n + 1 : Nat) : Int) + 1 = -((n + 1 + 1 : Nat) : Int) + 1 + 1) (sphereNullSeq fRep u0 n)
      rw [hhd, ih, f2Cast_comp]
      have hf0_cast := f2Cast_nat fRep.f0 (by omega : -(n : Int) = -((n + 1 + 1 : Nat) : Int) + 1 + 1)
        (sphereGen (-(n : Int)) (by omega))
      rw [← hf0_cast, sphere_cast_gen (by omega) (by omega) (by omega),
          (M.V _).add_comm ((M.t _).toFun _), (M.V _).add_cancel_right,
          sphere_t_gen (-((n + 1 + 1 : Nat) : Int) + 1) (by omega)]
      have hf0_cast2 := f2Cast_nat fRep.f0
        (by omega : -((n + 1 : Nat) : Int) = -((n + 1 + 1 : Nat) : Int) + 1)
        (sphereGen (-((n + 1 : Nat) : Int)) (by omega))
      rw [← sphere_cast_gen (by omega : -((n + 1 : Nat) : Int) = -((n + 1 + 1 : Nat) : Int) + 1)
            (by omega) (by omega), hf0_cast2]
  let h0 (k : Int) : F2Lin (sphereModel.V (k + 1)) (M.V k) := {
    toFun := fun x =>
      if hk : k + 1 ≤ 0 then
        if sphereEval (k + 1) hk x then
          (f2Cast (congrArg M.V (by omega : -(((k + 1).natAbs + 1 : Nat) : Int) = k))).toFun (sphereNullSeq fRep u0 (k + 1).natAbs)
        else (M.V k).zero
      else (M.V k).zero
    map_zero := by
      by_cases hk : k + 1 ≤ 0
      · simp only [dif_pos hk, sphereEval_zero]; rfl
      · simp only [dif_neg hk]
    map_add := fun a b => by
      by_cases hk : k + 1 ≤ 0
      · simp only [dif_pos hk, sphereEval_add]
        cases sphereEval (k + 1) hk a <;> cases sphereEval (k + 1) hk b <;>
          simp [(M.V k).zero_add, (M.V k).add_zero, (M.V k).add_self]
      · simp only [dif_neg hk, (M.V k).zero_add]
  }
  refine ⟨h0, fun k => F2Lin.zero _ _, fun k x => ?_, fun k x => ?_⟩
  · show (M.V (k + 1)).add ((fRep.f0 (k + 1)).toFun x) (M.V (k + 1)).zero =
      (M.V (k + 1)).add ((M.d k).toFun ((h0 k).toFun x))
        ((h0 (k + 1)).toFun (sphereModel.V (k + 1 + 1)).zero)
    rw [(M.V (k + 1)).add_zero, (h0 (k + 1)).map_zero, (M.V (k + 1)).add_zero]
    dsimp only [h0]
    by_cases hk : k + 1 ≤ 0
    · simp only [dif_pos hk]
      cases hb : sphereEval (k + 1) hk x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sphere_eq_of_eval_false (k + 1) hk x hb, (fRep.f0 (k + 1)).map_zero, (M.d k).map_zero]
      · simp only [↓reduceIte]
        rw [sphere_eq_of_eval_true (k + 1) hk x hb]
        have hhd := f2Cast_nat_d M.d
          (by omega : -(((k + 1).natAbs + 1 : Nat) : Int) = k)
          (by omega : -(((k + 1).natAbs + 1 : Nat) : Int) + 1 = k + 1) (sphereNullSeq fRep u0 (k + 1).natAbs)
        rw [hhd, hu_d (k + 1).natAbs, f2Cast_comp]
        have hf0_c := f2Cast_nat fRep.f0 (by omega : -((k + 1).natAbs : Int) = k + 1)
          (sphereGen (-((k + 1).natAbs : Int)) (by omega))
        rw [← hf0_c, sphere_cast_gen (by omega) (by omega) (by omega)]
    · simp only [dif_neg hk]
      rw [sphere_eq_zero_of_pos (k + 1) hk x, (fRep.f0 (k + 1)).map_zero, (M.d k).map_zero]
  · show (M.V (k + 1)).add ((fRep.f1 (k + 1)).toFun x) (M.V (k + 1)).zero =
      (M.V (k + 1)).add
        ((M.V (k + 1)).add ((M.d k).toFun (M.V k).zero) (M.V (k + 1)).zero)
        ((M.V (k + 1)).add ((M.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun x))
          ((h0 (k + 1)).toFun ((sphereModel.t (k + 1 + 1)).toFun x)))
    rw [(M.V (k + 1)).add_zero, (M.d k).map_zero, (M.V (k + 1)).zero_add, (M.V (k + 1)).zero_add]
    dsimp only [h0]
    by_cases hk3 : k + 1 + 1 + 1 ≤ 0
    · have hk2 : k + 1 + 1 ≤ 0 := by omega
      simp only [dif_pos hk3, dif_pos hk2, sphere_eval_t (k + 1 + 1) hk3 x]
      cases hb : sphereEval (k + 1 + 1 + 1) hk3 x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sphere_eq_of_eval_false (k + 1 + 1 + 1) hk3 x hb,
            (fRep.f1 (k + 1)).map_zero, (M.t (k + 1)).map_zero, (M.V (k + 1)).zero_add]
      · simp only [↓reduceIte]
        rw [sphere_eq_of_eval_true (k + 1 + 1 + 1) hk3 x hb]
        have hcast_u : ∀ (a b : Nat) (hab : a = b)
            (ha : -((a + 1 : Nat) : Int) = k + 1) (hb' : -((b + 1 : Nat) : Int) = k + 1),
            (f2Cast (congrArg M.V ha)).toFun (sphereNullSeq fRep u0 a) =
            (f2Cast (congrArg M.V hb')).toFun (sphereNullSeq fRep u0 b) := by
          intro a b hab _ _; subst hab; rfl
        rw [hcast_u (k + 1 + 1).natAbs ((k + 1 + 1 + 1).natAbs + 1) (by omega)
              (by omega) (by omega)]
        dsimp only [sphereNullSeq]
        rw [(f2Cast _).map_add]
        have hht := f2Cast_nat_t M.t
          (by omega : -(((k + 1 + 1 + 1).natAbs + 1 + 1 : Nat) : Int) = k + 1)
          (by omega : -(((k + 1 + 1 + 1).natAbs + 1 + 1 : Nat) : Int) + 1 = k + 1 + 1)
          ((f2Cast (congrArg M.V (by omega : -(((k + 1 + 1 + 1).natAbs + 1 : Nat) : Int) = -(((k + 1 + 1 + 1).natAbs + 1 + 1 : Nat) : Int) + 1))).toFun (sphereNullSeq fRep u0 (k + 1 + 1 + 1).natAbs))
        rw [← hht, f2Cast_comp]
        have hf1_c := f2Cast_nat_f1 fRep.f1
          (by omega : -(((k + 1 + 1 + 1).natAbs + 1 + 1 : Nat) : Int) = k + 1)
          (by omega : -(((k + 1 + 1 + 1).natAbs + 1 + 1 : Nat) : Int) + 1 + 1 = k + 1 + 1 + 1)
          (sphereGen (-(((k + 1 + 1 + 1).natAbs + 1 + 1 : Nat) : Int) + 1 + 1) (by omega))
        rw [← hf1_c, sphere_cast_gen (by omega) (by omega) (by omega),
            (M.V (k + 1)).add_comm ((M.t (k + 1)).toFun _), (M.V (k + 1)).add_cancel_right]
    · rw [sphere_eq_zero_of_pos (k + 1 + 1 + 1) hk3 x, (fRep.f1 (k + 1)).map_zero,
          dif_neg hk3, (M.t (k + 1)).map_zero, (M.V (k + 1)).zero_add]
      have ht0 : (sphereModel.t (k + 1 + 1)).toFun (sphereModel.V (k + 1 + 1 + 1)).zero =
          (sphereModel.V (k + 1 + 1)).zero := (sphereModel.t (k + 1 + 1)).map_zero
      rw [ht0]
      by_cases hk2 : k + 1 + 1 ≤ 0
      · simp only [dif_pos hk2, sphereEval_zero]; rfl
      · simp only [dif_neg hk2]

private def sphereIterT {M : DgMod} (z : (M.V 0).Carrier) : ∀ n : Nat, (M.V (-(n : Int))).Carrier
  | 0 => z
  | m + 1 =>
    (M.t (-((m + 1 : Nat) : Int))).toFun
      ((f2Cast (congrArg M.V (by omega : -(m : Int) = -((m + 1 : Nat) : Int) + 1))).toFun (sphereIterT z m))

/-- Construct an `AInfMap sphereModel M` sending `sphereUnit` to any 0-cocycle `z : (M.V 0).Carrier`. -/
private def sphereModel_mkMap {M : DgMod} (z : (M.V 0).Carrier)
    (hz : (M.d 0).toFun z = (M.V 1).zero) : AInfMap sphereModel M :=
  have hiterT_d : ∀ n : Nat, (M.d (-(n : Int))).toFun (sphereIterT z n) = (M.V (-(n : Int) + 1)).zero := by
    intro n
    induction n with
    | zero => exact hz
    | succ m ih =>
      dsimp only [sphereIterT]
      rw [M.dt]
      have hhd := f2Cast_nat_d M.d
        (by omega : -(m : Int) = -((m + 1 : Nat) : Int) + 1)
        (by omega : -(m : Int) + 1 = -((m + 1 : Nat) : Int) + 1 + 1) (sphereIterT z m)
      rw [hhd, ih, (f2Cast _).map_zero, (M.t _).map_zero]
  { f0 := fun k => {
      toFun := fun x =>
        if hk : k ≤ 0 then
          if sphereEval k hk x then
            (f2Cast (congrArg M.V (by omega : -(k.natAbs : Int) = k))).toFun (sphereIterT z k.natAbs)
          else (M.V k).zero
        else (M.V k).zero
      map_zero := by
        by_cases hk : k ≤ 0
        · simp only [dif_pos hk, sphereEval_zero]; rfl
        · simp only [dif_neg hk]
      map_add := fun a b => by
        by_cases hk : k ≤ 0
        · simp only [dif_pos hk, sphereEval_add]
          cases sphereEval k hk a <;> cases sphereEval k hk b <;>
            simp [(M.V k).zero_add, (M.V k).add_zero, (M.V k).add_self]
        · simp only [dif_neg hk, (M.V k).zero_add]
    }
    f1 := fun k => F2Lin.zero _ _
    df0 := fun k x => by
      have hd0 : (sphereModel.d k).toFun x = (sphereModel.V (k + 1)).zero := rfl
      rw [hd0]
      have hrhs : (if hk1 : k + 1 ≤ 0 then
          if sphereEval (k + 1) hk1 (sphereModel.V (k + 1)).zero then
            (f2Cast (congrArg M.V (by omega : -((k + 1).natAbs : Int) = k + 1))).toFun (sphereIterT z (k + 1).natAbs)
          else (M.V (k + 1)).zero
        else (M.V (k + 1)).zero) = (M.V (k + 1)).zero := by
        by_cases hk1 : k + 1 ≤ 0
        · simp only [dif_pos hk1, sphereEval_zero]; rfl
        · simp only [dif_neg hk1]
      dsimp only
      rw [hrhs]
      by_cases hk : k ≤ 0
      · simp only [dif_pos hk]
        cases sphereEval k hk x
        · exact (M.d k).map_zero
        · simp only [↓reduceIte]
          have hhd := f2Cast_nat_d M.d
            (by omega : -(k.natAbs : Int) = k)
            (by omega : -(k.natAbs : Int) + 1 = k + 1) (sphereIterT z k.natAbs)
          rw [hhd, hiterT_d k.natAbs, (f2Cast _).map_zero]
      · simp only [dif_neg hk, (M.d k).map_zero]
    df1 := fun k x => by
      dsimp only [F2Lin.zero]
      rw [(M.d k).map_zero, (M.V (k + 1)).zero_add]
      symm; rw [(M.V (k + 1)).add_eq_zero_iff]
      by_cases hk2 : k + 1 + 1 ≤ 0
      · have hk1 : k + 1 ≤ 0 := by omega
        simp only [dif_pos hk2, dif_pos hk1, sphere_eval_t (k + 1) hk2 x]
        cases sphereEval (k + 1 + 1) hk2 x
        · exact (M.t (k + 1)).map_zero
        · simp only [↓reduceIte]
          have hcast_t : ∀ (a b : Nat) (hab : a = b)
              (ha : -(a : Int) = k + 1) (hb' : -(b : Int) = k + 1),
              (f2Cast (congrArg M.V ha)).toFun (sphereIterT z a) =
              (f2Cast (congrArg M.V hb')).toFun (sphereIterT z b) := by
            intro a b hab _ _; subst hab; rfl
          rw [hcast_t (k + 1).natAbs ((k + 1 + 1).natAbs + 1) (by omega)
                (by omega) (by omega)]
          dsimp only [sphereIterT]
          have hht := f2Cast_nat_t M.t
            (by omega : -(((k + 1 + 1).natAbs + 1 : Nat) : Int) = k + 1)
            (by omega : -(((k + 1 + 1).natAbs + 1 : Nat) : Int) + 1 = k + 1 + 1)
            ((f2Cast (congrArg M.V (by omega : -((k + 1 + 1).natAbs : Int) = -(((k + 1 + 1).natAbs + 1 : Nat) : Int) + 1))).toFun (sphereIterT z (k + 1 + 1).natAbs))
          rw [← hht, f2Cast_comp]
      · by_cases hk1 : k + 1 ≤ 0
        · simp only [dif_neg hk2, dif_pos hk1, (M.t (k + 1)).map_zero]
          have hx0 := sphere_eq_zero_of_pos (k + 1 + 1) hk2 x
          rw [hx0, (sphereModel.t (k + 1)).map_zero, sphereEval_zero]; rfl
        · simp only [dif_neg hk2, dif_neg hk1, (M.t (k + 1)).map_zero] }

private theorem sphereModel_mkMap_unit {M : DgMod} (z : (M.V 0).Carrier)
    (hz : (M.d 0).toFun z = (M.V 1).zero) :
    ((sphereModel_mkMap z hz).f0 0).toFun sphereUnit = z := by
  dsimp only [sphereModel_mkMap, sphereUnit]
  rw [dif_pos (Int.le_refl 0), sphereEval_gen]
  exact f2Cast_rfl _ z

/-- Key cohomology computation: `Hom_{D(F2[t])}(A, M) = 0 ↔ H^0(M) = 0`. -/
private theorem sphereModel_hom_zero_iff (M : DgMod) :
    (∀ f : DgHom sphereModel M, f = Quotient.mk _ (AInfMap.zero sphereModel M)) ↔
      (∀ z : (M.V 0).Carrier, (M.d 0).toFun z = (M.V 1).zero →
        ∃ y : (M.V (-1)).Carrier, (M.d (-1)).toFun y =
          (f2Cast (congrArg M.V (by omega : (0 : Int) = -1 + 1))).toFun z) := by
  constructor
  · intro hzero z hz
    let fz := sphereModel_mkMap z hz
    have hhtpy : AInfHtpy fz (AInfMap.zero sphereModel M) := Quotient.exact (hzero (Quotient.mk _ fz))
    rcases hhtpy with ⟨h0, _, hh0, _⟩
    have h00 := hh0 (-1) (sphereGen (-1 + 1) (by omega))
    refine ⟨(h0 (-1)).toFun (sphereGen (-1 + 1) (by omega)), ?_⟩
    have hfz0 : (fz.f0 (-1 + 1)).toFun (sphereGen (-1 + 1) (by omega)) =
        (f2Cast (congrArg M.V (by omega : (0 : Int) = -1 + 1))).toFun z := by
      have hc := f2Cast_nat fz.f0 (by omega : (0 : Int) = -1 + 1) sphereUnit
      have hs := sphere_cast_gen (by omega : (0 : Int) = -1 + 1) (Int.le_refl 0) (by omega)
      change (fz.f0 (-1 + 1)).toFun (sphereGen (-1 + 1) (by omega)) = _
      rw [← hs]
      exact hc.trans (congrArg _ (sphereModel_mkMap_unit z hz))
    have hd0 : (sphereModel.d (-1 + 1)).toFun (sphereGen (-1 + 1) (by omega)) =
        (sphereModel.V (-1 + 1 + 1)).zero := rfl
    dsimp only [AInfMap.zero, F2Lin.zero] at h00
    rw [hfz0, (M.V (-1 + 1)).add_zero, hd0, (h0 (-1 + 1)).map_zero, (M.V (-1 + 1)).add_zero] at h00
    exact h00.symm
  · intro hH0 f
    refine Quotient.inductionOn f (fun fRep => Quotient.sound ?_)
    have hz0 : (M.d 0).toFun ((fRep.f0 0).toFun sphereUnit) = (M.V 1).zero := by
      rw [fRep.df0]; exact (fRep.f0 1).map_zero
    rcases hH0 ((fRep.f0 0).toFun sphereUnit) hz0 with ⟨u0, hu0⟩
    exact sphereModel_null_htpy_of_cobdry fRep u0 hu0

/-- Good truncation `τ_{≤0} M` of a dg-`F2[t]`-module `M`. -/
private abbrev truncKer (M : DgMod) : F2Vec :=
  F2Vec.subspace (M.V 0) (fun z => (M.d 0).toFun z = (M.V (0 + 1)).zero)
    (M.d 0).map_zero (fun ha hb => by rw [(M.d 0).map_add, ha, hb, (M.V (0 + 1)).zero_add])

private abbrev truncV (M : DgMod) (k : Int) : F2Vec :=
  if k < 0 then M.V k else if k = 0 then truncKer M else F2Vec.punit

private def truncToNeg (M : DgMod) {k : Int} (hk : k < 0) : F2Lin (truncV M k) (M.V k) :=
  f2Cast (by dsimp only [truncV]; rw [if_pos hk])

private def truncOfNeg (M : DgMod) {k : Int} (hk : k < 0) : F2Lin (M.V k) (truncV M k) :=
  f2Cast (show M.V k = truncV M k by dsimp only [truncV]; rw [if_pos hk])

private def truncToZero (M : DgMod) {k : Int} (hk : k = 0) : F2Lin (truncV M k) (truncKer M) :=
  f2Cast (by dsimp only [truncV]; rw [if_neg (by omega), if_pos hk])

private def truncOfZero (M : DgMod) {k : Int} (hk : k = 0) : F2Lin (truncKer M) (truncV M k) :=
  f2Cast (show truncKer M = truncV M k by dsimp only [truncV]; rw [if_neg (by omega), if_pos hk])

private def truncKerIncl (M : DgMod) : F2Lin (truncKer M) (M.V 0) where
  toFun := Subtype.val
  map_zero := rfl
  map_add := fun _ _ => rfl

private def truncToKer (M : DgMod) {k : Int} (hk : k + 1 = 0) : F2Lin (M.V k) (truncKer M) where
  toFun := fun x => ⟨(f2Cast (congrArg M.V hk)).toFun ((M.d k).toFun x), by
    dsimp only
    have hd := f2Cast_nat_d M.d hk (by omega : k + 1 + 1 = 0 + 1) ((M.d k).toFun x)
    rw [hd, M.dd, (f2Cast _).map_zero]⟩
  map_zero := Subtype.ext (by
    show (f2Cast (congrArg M.V hk)).toFun ((M.d k).toFun (M.V k).zero) = (M.V 0).zero
    rw [(M.d k).map_zero, (f2Cast _).map_zero])
  map_add := fun a b => Subtype.ext (by
    show (f2Cast (congrArg M.V hk)).toFun ((M.d k).toFun ((M.V k).add a b)) =
      (M.V 0).add ((f2Cast (congrArg M.V hk)).toFun ((M.d k).toFun a))
        ((f2Cast (congrArg M.V hk)).toFun ((M.d k).toFun b))
    rw [(M.d k).map_add, (f2Cast _).map_add])

private def dgTruncLE0 (M : DgMod) : DgMod where
  V := truncV M
  d := fun k =>
    if hk : k < 0 then
      if hk1 : k + 1 < 0 then
        F2Lin.comp (truncOfNeg M hk1) (F2Lin.comp (M.d k) (truncToNeg M hk))
      else
        F2Lin.comp (truncOfZero M (by omega)) (F2Lin.comp (truncToKer M (by omega)) (truncToNeg M hk))
    else F2Lin.zero _ _
  dd := fun k x => by
    by_cases hk : k < 0
    · by_cases hk1 : k + 1 < 0
      · by_cases hk2 : k + 1 + 1 < 0
        · simp only [dif_pos hk, dif_pos hk1, dif_pos hk2, F2Lin.comp, truncToNeg, truncOfNeg]
          rw [f2Cast_comp, f2Cast_rfl, M.dd, (f2Cast _).map_zero]
        · simp only [dif_pos hk, dif_pos hk1, dif_neg hk2, F2Lin.comp, truncToNeg, truncOfNeg, truncOfZero]
          rw [f2Cast_comp, f2Cast_rfl]
          have hz : (truncToKer M (by omega : k + 1 + 1 = 0)).toFun
              ((M.d k).toFun ((truncToNeg M hk).toFun x)) = (truncKer M).zero := Subtype.ext (by
            dsimp only [truncToKer]; rw [M.dd, (f2Cast _).map_zero]; rfl)
          dsimp only [truncToNeg] at hz
          rw [hz, (f2Cast _).map_zero]
      · simp only [dif_pos hk, dif_neg hk1, F2Lin.zero]
    · have hk1 : ¬ k + 1 < 0 := by omega
      simp only [dif_neg hk, dif_neg hk1, F2Lin.zero]
  t := fun k =>
    if hk1 : k + 1 < 0 then
      F2Lin.comp (truncOfNeg M (by omega)) (F2Lin.comp (M.t k) (truncToNeg M hk1))
    else if hk10 : k + 1 = 0 then
      F2Lin.comp (truncOfNeg M (by omega))
        (F2Lin.comp (M.t k) (F2Lin.comp (f2Cast (congrArg M.V hk10.symm))
          (F2Lin.comp (truncKerIncl M) (truncToZero M hk10))))
    else F2Lin.zero _ _
  dt := fun k x => by
    by_cases hk1 : k + 1 < 0
    · have hk : k < 0 := by omega
      by_cases hk2 : k + 1 + 1 < 0
      · simp only [dif_pos hk, dif_pos hk1, dif_pos hk2, F2Lin.comp, truncToNeg, truncOfNeg]
        rw [f2Cast_comp, f2Cast_rfl, f2Cast_comp, f2Cast_rfl, M.dt]
      · have hk20 : k + 1 + 1 = 0 := by omega
        simp only [dif_pos hk, dif_pos hk1, dif_neg hk2, dif_pos hk20, F2Lin.comp,
          truncToNeg, truncOfNeg, truncToZero, truncOfZero]
        rw [f2Cast_comp, f2Cast_rfl, f2Cast_comp, f2Cast_rfl]
        dsimp only [truncKerIncl, truncToKer]
        rw [f2Cast_comp, f2Cast_rfl, M.dt]
    · by_cases hk10 : k + 1 = 0
      · have hk : k < 0 := by omega
        have hk2 : ¬ k + 1 + 1 < 0 := by omega
        have hk20 : k + 1 + 1 ≠ 0 := by omega
        simp only [dif_pos hk, dif_neg hk1, dif_pos hk10, dif_neg hk2, dif_neg hk20, F2Lin.comp, F2Lin.zero,
          truncToNeg, truncOfNeg, truncOfZero]
        rw [f2Cast_comp, f2Cast_rfl]
        have hz : (truncToKer M hk10).toFun ((M.t k).toFun ((f2Cast (congrArg M.V hk10.symm)).toFun
            ((truncKerIncl M).toFun ((truncToZero M hk10).toFun x)))) = (truncKer M).zero := Subtype.ext (by
          dsimp only [truncToKer, truncKerIncl]
          rw [M.dt]
          have hd := f2Cast_nat_d M.d hk10.symm (by omega : (0 : Int) + 1 = k + 1 + 1)
            (((truncToZero M hk10).toFun x).1)
          rw [hd, ((truncToZero M hk10).toFun x).2, (f2Cast _).map_zero, (M.t (k + 1)).map_zero, (f2Cast _).map_zero]
          rfl)
        rw [hz, (f2Cast _).map_zero]
      · have hk : ¬ k < 0 := by omega
        have hk2 : ¬ k + 1 + 1 < 0 := by omega
        have hk20 : k + 1 + 1 ≠ 0 := by omega
        simp only [dif_neg hk, dif_neg hk1, dif_neg hk10, dif_neg hk2, dif_neg hk20, F2Lin.zero]

private def dgTruncIncl (M : DgMod) : AInfMap (dgTruncLE0 M) M where
  f0 := fun k =>
    if hk : k < 0 then truncToNeg M hk
    else if hk0 : k = 0 then
      F2Lin.comp (f2Cast (congrArg M.V hk0.symm)) (F2Lin.comp (truncKerIncl M) (truncToZero M hk0))
    else F2Lin.zero _ _
  f1 := fun k => F2Lin.zero _ _
  df0 := fun k x => by
    dsimp only [dgTruncLE0]
    by_cases hk : k < 0
    · by_cases hk1 : k + 1 < 0
      · simp only [dif_pos hk, dif_pos hk1, F2Lin.comp, truncToNeg, truncOfNeg]
        rw [f2Cast_comp, f2Cast_rfl]
      · have hk10 : k + 1 = 0 := by omega
        simp only [dif_pos hk, dif_neg hk1, dif_pos hk10, F2Lin.comp, truncToNeg, truncToZero, truncOfZero]
        rw [f2Cast_comp, f2Cast_rfl]
        dsimp only [truncKerIncl, truncToKer]
        rw [f2Cast_comp, f2Cast_rfl]
    · by_cases hk0 : k = 0
      · have hk1 : ¬ k + 1 < 0 := by omega
        have hk10 : k + 1 ≠ 0 := by omega
        simp only [dif_neg hk, dif_pos hk0, dif_neg hk1, dif_neg hk10, F2Lin.comp, F2Lin.zero]
        dsimp only [truncKerIncl]
        have hd := f2Cast_nat_d M.d hk0.symm (by omega : (0 : Int) + 1 = k + 1)
          (((truncToZero M hk0).toFun x).1)
        rw [hd, ((truncToZero M hk0).toFun x).2, (f2Cast _).map_zero]
      · have hk1 : ¬ k + 1 < 0 := by omega
        have hk10 : k + 1 ≠ 0 := by omega
        simp only [dif_neg hk, dif_neg hk0, dif_neg hk1, dif_neg hk10, F2Lin.zero, (M.d k).map_zero]
  df1 := fun k x => by
    dsimp only [dgTruncLE0, F2Lin.zero]
    rw [(M.d k).map_zero, (M.V (k + 1)).zero_add]
    symm; rw [(M.V (k + 1)).add_eq_zero_iff]
    by_cases hk2 : k + 1 + 1 < 0
    · have hk1 : k + 1 < 0 := by omega
      simp only [dif_pos hk2, dif_pos hk1, F2Lin.comp, truncToNeg, truncOfNeg]
      rw [f2Cast_comp, f2Cast_rfl]
    · by_cases hk20 : k + 1 + 1 = 0
      · have hk1 : k + 1 < 0 := by omega
        simp only [dif_neg hk2, dif_pos hk20, dif_pos hk1, F2Lin.comp, truncToNeg, truncOfNeg]
        rw [f2Cast_comp, f2Cast_rfl]
      · by_cases hk1 : k + 1 < 0
        · omega
        · by_cases hk10 : k + 1 = 0
          · simp only [dif_neg hk2, dif_neg hk20, dif_neg hk1, dif_pos hk10, F2Lin.comp,
              (M.t (k + 1)).map_zero, (truncToZero M hk10).map_zero, (truncKerIncl M).map_zero, (f2Cast _).map_zero]
          · simp only [dif_neg hk2, dif_neg hk20, dif_neg hk1, dif_neg hk10, (M.t (k + 1)).map_zero]

private theorem sphereModel_isCompact : IsCompactObj dgPolyTriang sphereModel := by
  classical
  intro I (F : I → DgMod) f
  dsimp only [dgPolyTriang] at f ⊢
  refine Quotient.inductionOn f (fun fRep => ?_)
  let z0 := (fRep.f0 0).toFun sphereUnit
  rcases z0.2 with ⟨l, hl⟩
  have hdz0 : ((dgCoprod I F).d 0).toFun z0 = ((dgCoprod I F).V 1).zero := by
    dsimp only [z0]; rw [fRep.df0]; exact (fRep.f0 1).map_zero
  let Fsub : Fin l.length → DgMod := fun k => F (l.get k)
  let Msub := dgCoprod (Fin l.length) Fsub
  let w0 : (Msub.V 0).Carrier :=
    ⟨fun k => if ∀ j : Fin l.length, j.val < k.val → l.get j ≠ l.get k then z0.1 (l.get k) else ((F (l.get k)).V 0).zero,
      ⟨List.finRange l.length, fun k _ => List.mem_finRange k⟩⟩
  have hdw0 : (Msub.d 0).toFun w0 = (Msub.V 1).zero := by
    apply Subtype.ext; funext k
    show ((F (l.get k)).d 0).toFun (w0.1 k) = ((F (l.get k)).V 1).zero
    dsimp only [w0]
    by_cases hfirst : ∀ j : Fin l.length, j.val < k.val → l.get j ≠ l.get k
    · rw [if_pos hfirst]; exact congrFun (congrArg Subtype.val hdz0) (l.get k)
    · rw [if_neg hfirst]; exact ((F (l.get k)).d 0).map_zero
  let gRep : AInfMap sphereModel Msub := sphereModel_mkMap w0 hdw0
  refine ⟨l, Quotient.mk _ gRep, ?_⟩
  let descExact : AInfMap Msub (dgCoprod I F) := dgDesc (fun k : Fin l.length => dgInl (l.get k))
  have hdesc_eq : dgPolyTriang.desc (fun k : Fin l.length => dgPolyTriang.inl (l.get k)) =
      Quotient.mk _ descExact := by
    symm
    apply dgPolyTriang.desc_unique
    intro k
    have hcomp : AInfMap.comp descExact (dgInl k) = dgInl (l.get k) :=
      AInfMap.ext
        (fun m x => by
          dsimp only [AInfMap.comp, descExact, dgDesc, dgInl, F2Lin.comp]
          exact (Classical.choose_spec (f2Coprod_fold_add (fun j : Fin l.length => (dgInl (F := F) (l.get j)).f0 m))).1 k x)
        (fun m x => by
          change ((dgCoprod I F).V m).add
            ((descExact.f1 m).toFun ((f2CoprodInl (F := fun j => (Fsub j).V (m + 1 + 1)) k).toFun x))
            ((descExact.f0 m).toFun ((Msub.V m).zero)) = ((dgCoprod I F).V m).zero
          have h : (descExact.f1 m).toFun ((f2CoprodInl (F := fun j => (Fsub j).V (m + 1 + 1)) k).toFun x) =
              ((dgInl (F := F) (l.get k)).f1 m).toFun x :=
            (Classical.choose_spec (f2Coprod_fold_add (F := fun j => (Fsub j).V (m + 1 + 1))
              (fun j : Fin l.length => (dgInl (F := F) (l.get j)).f1 m))).1 k x
          rw [h, (descExact.f0 m).map_zero, ((dgCoprod I F).V m).add_zero]; rfl)
    exact Quotient.sound (show AInfHtpy (AInfMap.comp descExact (dgInl k)) (dgInl (l.get k)) by rw [hcomp]; exact ainfHtpy_refl _)
  dsimp only [dgPolyTriang] at hdesc_eq
  rw [hdesc_eq]
  -- Now show AInfMap.comp descExact gRep ~ fRep via their sum sending sphereUnit to 0!
  have hval_eq : ((AInfMap.comp descExact gRep).f0 0).toFun sphereUnit = z0 := by
    have hg0 : (gRep.f0 0).toFun sphereUnit = w0 := sphereModel_mkMap_unit w0 hdw0
    show (descExact.f0 0).toFun ((gRep.f0 0).toFun sphereUnit) = z0
    rw [hg0]
    -- Compare each coordinate i : I using the uniqueness of F2-linear maps out of Msub.V 0!
    apply Subtype.ext; funext i
    let evalI : F2Lin ((dgCoprod I F).V 0) ((F i).V 0) := {
      toFun := fun s => s.1 i
      map_zero := rfl
      map_add := fun _ _ => rfl
    }
    let foldI : F2Lin (Msub.V 0) ((F i).V 0) := {
      toFun := fun s => (List.finRange l.length).foldr
        (fun k acc => (F i).V 0 |>.add (if h : l.get k = i then h ▸ (s.1 k) else ((F i).V 0).zero) acc)
        ((F i).V 0).zero
      map_zero := by
        have haux : ∀ (u : List (Fin l.length)),
            u.foldr (fun k acc => ((F i).V 0).add (if h : l.get k = i then h ▸ ((F (l.get k)).V 0).zero else ((F i).V 0).zero) acc)
              ((F i).V 0).zero = ((F i).V 0).zero := by
          intro u; induction u with
          | nil => rfl
          | cons a as ih =>
            simp only [List.foldr_cons, ih, ((F i).V 0).add_zero]
            by_cases h : l.get a = i
            · subst h; rw [dif_pos rfl]
            · simp only [dif_neg h]
        exact haux (List.finRange l.length)
      map_add := fun a b => by
        have haux : ∀ (u : List (Fin l.length)),
            u.foldr (fun k acc => ((F i).V 0).add (if h : l.get k = i then h ▸ ((F (l.get k)).V 0).add (a.1 k) (b.1 k) else ((F i).V 0).zero) acc)
              ((F i).V 0).zero =
            ((F i).V 0).add
              (u.foldr (fun k acc => ((F i).V 0).add (if h : l.get k = i then h ▸ (a.1 k) else ((F i).V 0).zero) acc) ((F i).V 0).zero)
              (u.foldr (fun k acc => ((F i).V 0).add (if h : l.get k = i then h ▸ (b.1 k) else ((F i).V 0).zero) acc) ((F i).V 0).zero) := by
          intro u; induction u with
          | nil => exact (((F i).V 0).zero_add _).symm
          | cons k ks ih =>
            simp only [List.foldr_cons, ih]
            have hite : (if h : l.get k = i then h ▸ ((F (l.get k)).V 0).add (a.1 k) (b.1 k) else ((F i).V 0).zero) =
                ((F i).V 0).add (if h : l.get k = i then h ▸ (a.1 k) else ((F i).V 0).zero)
                                (if h : l.get k = i then h ▸ (b.1 k) else ((F i).V 0).zero) := by
              by_cases h : l.get k = i
              · subst h; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
              · simp only [dif_neg h, ((F i).V 0).zero_add]
            rw [hite, ((F i).V 0).add_assoc, ← ((F i).V 0).add_assoc (if h : l.get k = i then h ▸ (b.1 k) else _),
                ((F i).V 0).add_comm (if h : l.get k = i then h ▸ (b.1 k) else _),
                ((F i).V 0).add_assoc, ← ((F i).V 0).add_assoc]
        exact haux (List.finRange l.length)
    }
    have heq_lin : (F2Lin.comp evalI (descExact.f0 0)).toFun w0 = foldI.toFun w0 := by
      refine f2Coprod_ext (F2Lin.comp evalI (descExact.f0 0)) foldI (fun k x => ?_) w0
      have hd : (descExact.f0 0).toFun ((f2CoprodInl (F := fun j => (Fsub j).V 0) k).toFun x) =
          ((dgInl (F := F) (l.get k)).f0 0).toFun x :=
        (Classical.choose_spec (f2Coprod_fold_add (F := fun j => (Fsub j).V 0)
          (fun j : Fin l.length => (dgInl (F := F) (l.get j)).f0 0))).1 k x
      show ((descExact.f0 0).toFun ((f2CoprodInl (F := fun j => (Fsub j).V 0) k).toFun x)).1 i =
        foldI.toFun ((f2CoprodInl (F := fun j => (Fsub j).V 0) k).toFun x)
      rw [hd]
      -- Compute foldI on f2CoprodInl k x
      have hfold_single : ∀ (u : List (Fin l.length)), u.Nodup →
          u.foldr (fun j acc => ((F i).V 0).add
            (if h : l.get j = i then h ▸ ((f2CoprodInl (F := fun m => (F (l.get m)).V 0) k).toFun x).1 j else ((F i).V 0).zero) acc)
            ((F i).V 0).zero =
          if k ∈ u then (if h : l.get k = i then h ▸ x else ((F i).V 0).zero) else ((F i).V 0).zero := by
        intro u hnd
        induction u with
        | nil => simp
        | cons a as ih =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, ih hnd'.2]
          by_cases hak : a = k
          · subst hak
            have hknot : a ∉ as := hnd'.1
            simp only [hknot, ↓reduceIte, List.mem_cons_self, ((F i).V 0).add_zero]
            by_cases h : l.get a = i
            · subst h; simp [f2CoprodInl]
            · rw [dif_neg h, dif_neg h]
          · have hterm : (if h : l.get a = i then h ▸ ((f2CoprodInl (F := fun m => (F (l.get m)).V 0) k).toFun x).1 a else ((F i).V 0).zero) = ((F i).V 0).zero := by
              by_cases h : l.get a = i
              · subst h; simp [f2CoprodInl, hak]
              · rw [dif_neg h]
            rw [hterm, ((F i).V 0).zero_add]
            have hmem : (k ∈ a :: as) ↔ (k ∈ as) := by
              simp [List.mem_cons, Ne.symm hak]
            simp [hmem]
      dsimp only [foldI]
      rw [hfold_single (List.finRange l.length) (List.nodup_finRange l.length)]
      simp only [List.mem_finRange, ↓reduceIte]
      show (if h : i = l.get k then h ▸ x else ((F i).V 0).zero) =
        if h : l.get k = i then h ▸ x else ((F i).V 0).zero
      by_cases h : l.get k = i
      · subst h; simp
      · have h' : i ≠ l.get k := Ne.symm h
        rw [dif_neg h', dif_neg h]
    show (F2Lin.comp evalI (descExact.f0 0)).toFun w0 = z0.1 i
    rw [heq_lin]
    dsimp only [foldI]
    by_cases hzi : z0.1 i = ((F i).V 0).zero
    · have hall0 : ∀ (u : List (Fin l.length)),
          u.foldr (fun k acc => ((F i).V 0).add (if h : l.get k = i then h ▸ (w0.1 k) else ((F i).V 0).zero) acc)
            ((F i).V 0).zero = ((F i).V 0).zero := by
        intro u; induction u with
        | nil => rfl
        | cons a as ih =>
          simp only [List.foldr_cons, ih, ((F i).V 0).add_zero]
          by_cases h : l.get a = i
          · subst h; dsimp only [w0]; rw [dif_pos rfl]; split_ifs <;> [exact hzi; rfl]
          · simp only [dif_neg h]
      rw [hall0, hzi]
    · have hil : i ∈ l := hl i hzi
      -- There exists a unique minimal index k0 : Fin l.length with l.get k0 = i
      have hex_min : ∃ k0 : Fin l.length, l.get k0 = i ∧ ∀ j : Fin l.length, j.val < k0.val → l.get j ≠ i := by
        have haux : ∀ n : Nat, (∃ k : Fin l.length, k.val ≤ n ∧ l.get k = i) →
            ∃ k0 : Fin l.length, l.get k0 = i ∧ ∀ j : Fin l.length, j.val < k0.val → l.get j ≠ i := by
          intro n; induction n with
          | zero =>
            rintro ⟨k, hk, hget⟩
            exact ⟨k, hget, fun j hj => by omega⟩
          | succ m ih =>
            intro hex
            by_cases hm : ∃ k : Fin l.length, k.val ≤ m ∧ l.get k = i
            · exact ih hm
            · rcases hex with ⟨k, hk, hget⟩
              refine ⟨k, hget, fun j hj hji => hm ⟨j, by omega, hji⟩⟩
        rcases List.mem_iff_get.mp hil with ⟨k, hk⟩
        exact haux k.val ⟨k, Nat.le_refl _, hk⟩
      rcases hex_min with ⟨k0, hk0, hmin⟩
      have hfold_k0 : ∀ (u : List (Fin l.length)), u.Nodup →
          u.foldr (fun k acc => ((F i).V 0).add (if h : l.get k = i then h ▸ (w0.1 k) else ((F i).V 0).zero) acc)
            ((F i).V 0).zero = if k0 ∈ u then z0.1 i else ((F i).V 0).zero := by
        intro u hnd
        induction u with
        | nil => simp
        | cons a as ih =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, ih hnd'.2]
          by_cases hak : a = k0
          · subst hak
            have hnot : a ∉ as := hnd'.1
            simp only [hnot, ↓reduceIte, List.mem_cons_self, ((F i).V 0).add_zero]
            have hfirst : ∀ j : Fin l.length, j.val < a.val → l.get j ≠ l.get a := by
              intro j hj; rw [hk0]; exact hmin j hj
            rw [dif_pos hk0]
            dsimp only [w0]
            rw [if_pos hfirst]
            cases hk0; rfl
          · have hterm : (if h : l.get a = i then h ▸ (w0.1 a) else ((F i).V 0).zero) = ((F i).V 0).zero := by
              by_cases h : l.get a = i
              · have hnotfirst : ¬ ∀ j : Fin l.length, j.val < a.val → l.get j ≠ l.get a := by
                  intro hfirst
                  have hlt : k0.val < a.val := by
                    by_contra hle
                    have hgt : a.val < k0.val := by
                      have hne : a.val ≠ k0.val := fun heq => hak (Fin.ext heq)
                      omega
                    exact hmin a hgt h
                  exact hfirst k0 hlt (hk0.trans h.symm)
                rw [dif_pos h]
                dsimp only [w0]
                simp only [hnotfirst, ↓reduceIte]
                cases h; rfl
              · simp only [dif_neg h]
            rw [hterm, ((F i).V 0).zero_add]
            have hmem : (k0 ∈ a :: as) ↔ (k0 ∈ as) := by simp [List.mem_cons, Ne.symm hak]
            simp [hmem]
      rw [hfold_k0 (List.finRange l.length) (List.nodup_finRange l.length)]
      simp [List.mem_finRange]
  -- Apply sphereModel_null_htpy_of_cobdry to AInfMap.add (AInfMap.comp descExact gRep) fRep with u0 = 0!
  let diff := AInfMap.add (AInfMap.comp descExact gRep) fRep
  have hdiff0 : (diff.f0 0).toFun sphereUnit = ((dgCoprod I F).V 0).zero := by
    show ((dgCoprod I F).V 0).add (((AInfMap.comp descExact gRep).f0 0).toFun sphereUnit)
      ((fRep.f0 0).toFun sphereUnit) = ((dgCoprod I F).V 0).zero
    rw [hval_eq]
    exact ((dgCoprod I F).V 0).add_self z0
  have hnull : AInfHtpy diff (AInfMap.zero sphereModel (dgCoprod I F)) := by
    apply sphereModel_null_htpy_of_cobdry diff (((dgCoprod I F).V (-1)).zero)
    rw [((dgCoprod I F).d (-1)).map_zero, hdiff0, (f2Cast _).map_zero]
  apply Quotient.sound
  rcases hnull with ⟨h0, h1, hh0, hh1⟩
  refine ⟨h0, h1, fun k x => ?_, fun k x => ?_⟩
  · have h := hh0 k x
    dsimp only [diff, AInfMap.add, AInfMap.zero, F2Lin.add, F2Lin.zero] at h
    rw [((dgCoprod I F).V (k + 1)).add_zero] at h
    exact h
  · have h := hh1 k x
    dsimp only [diff, AInfMap.add, AInfMap.zero, F2Lin.add, F2Lin.zero] at h
    rw [((dgCoprod I F).V (k + 1)).add_zero] at h
    exact h

private theorem sphereModel_isSilting : IsSilting dgPolyTriang sphereModel := by
  have hperp_char : ∀ (M : DgMod) (i : Int),
      (∀ f : DgHom sphereModel (dgShift i M), f = Quotient.mk _ (AInfMap.zero sphereModel (dgShift i M))) ↔
      (∀ z : (M.V i).Carrier, (M.d i).toFun z = (M.V (i + 1)).zero →
        ∃ y : (M.V (i - 1)).Carrier, (M.d (i - 1)).toFun y =
          (f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun z) := by
    intro M i
    rw [sphereModel_hom_zero_iff (dgShift i M)]
    constructor
    · intro h z hz
      let z' : ((dgShift i M).V 0).Carrier := (f2Cast (congrArg M.V (by omega : i = 0 + i))).toFun z
      have hz' : ((dgShift i M).d 0).toFun z' = ((dgShift i M).V 1).zero := by
        dsimp only [dgShift, z', F2Lin.comp]
        have hd := f2Cast_nat_d M.d (by omega : i = 0 + i) (by omega : i + 1 = 0 + i + 1) z
        rw [hd, hz, (f2Cast _).map_zero, (f2Cast _).map_zero]; rfl
      rcases h z' hz' with ⟨y, hy⟩
      refine ⟨(f2Cast (congrArg M.V (by omega : -1 + i = i - 1))).toFun y, ?_⟩
      dsimp only [dgShift, z', F2Lin.comp] at y hy ⊢
      change (f2Cast (congrArg M.V (by omega : -1 + i + 1 = -1 + 1 + i))).toFun ((M.d (-1 + i)).toFun y) =
        (f2Cast (congrArg M.V (by omega : 0 + i = -1 + 1 + i))).toFun
          ((f2Cast (congrArg M.V (by omega : i = 0 + i))).toFun z) at hy
      have hd := f2Cast_nat_d M.d (by omega : -1 + i = i - 1) (by omega : -1 + i + 1 = i - 1 + 1) y
      rw [hd]
      have hhy := congrArg (f2Cast (congrArg M.V (by omega : -1 + 1 + i = i - 1 + 1))).toFun hy
      rw [f2Cast_comp, f2Cast_comp, f2Cast_comp] at hhy
      exact hhy
    · intro h z hz
      dsimp only [dgShift, F2Lin.comp] at z hz
      let z' : (M.V i).Carrier := (f2Cast (congrArg M.V (by omega : 0 + i = i))).toFun z
      have hz' : (M.d i).toFun z' = (M.V (i + 1)).zero := by
        dsimp only [z']
        have hd := f2Cast_nat_d M.d (by omega : 0 + i = i) (by omega : 0 + i + 1 = i + 1) z
        rw [hd]
        have hhz := congrArg (f2Cast (congrArg M.V (by omega : 1 + i = i + 1))).toFun hz
        rw [f2Cast_comp, (f2Cast _).map_zero] at hhz
        exact hhz
      rcases h z' hz' with ⟨y, hy⟩
      refine ⟨(f2Cast (congrArg M.V (by omega : i - 1 = -1 + i))).toFun y, ?_⟩
      dsimp only [dgShift, F2Lin.comp]
      have hd := f2Cast_nat_d M.d (by omega : i - 1 = -1 + i) (by omega : i - 1 + 1 = -1 + i + 1) y
      rw [hd, hy, f2Cast_comp, f2Cast_comp]
      dsimp only [z']; rw [f2Cast_comp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM i hi f
    have hgt : i + 1 > 0 := by omega
    let g := dgPolyTriang.comp (dgPolyTriang.shiftAddFwd i 1 M) f
    have hg0 := hM (i + 1) hgt g
    calc f = dgPolyTriang.comp (dgPolyTriang.id _) f := (dgPolyTriang.id_comp f).symm
      _ = dgPolyTriang.comp (dgPolyTriang.comp (dgPolyTriang.shiftAddInv i 1 M) (dgPolyTriang.shiftAddFwd i 1 M)) f := by
            rw [dgPolyTriang.shiftAdd_left]
      _ = dgPolyTriang.comp (dgPolyTriang.shiftAddInv i 1 M) g := dgPolyTriang.comp_assoc _ _ _
      _ = dgPolyTriang.zero _ _ := by rw [hg0]; exact dgPolyTriang.comp_zero _
  · intro M hM i hi f
    have hle : i + (-1) ≤ 0 := by omega
    let g := dgPolyTriang.comp (dgPolyTriang.shiftAddFwd i (-1) M) f
    have hg0 := hM (i + (-1)) hle g
    calc f = dgPolyTriang.comp (dgPolyTriang.id _) f := (dgPolyTriang.id_comp f).symm
      _ = dgPolyTriang.comp (dgPolyTriang.comp (dgPolyTriang.shiftAddInv i (-1) M) (dgPolyTriang.shiftAddFwd i (-1) M)) f := by
            rw [dgPolyTriang.shiftAdd_left]
      _ = dgPolyTriang.comp (dgPolyTriang.shiftAddInv i (-1) M) g := dgPolyTriang.comp_assoc _ _ _
      _ = dgPolyTriang.zero _ _ := by rw [hg0]; exact dgPolyTriang.comp_zero _
  · intro (M : DgMod) (N : DgMod) hM hN f
    refine Quotient.inductionOn f (fun fRep => Quotient.sound ?_)
    have hHM : ∀ k : Int, k > 0 → ∀ z : (M.V k).Carrier, (M.d k).toFun z = (M.V (k + 1)).zero →
        ∃ y : (M.V (k - 1)).Carrier, (M.d (k - 1)).toFun y =
          (f2Cast (congrArg M.V (by omega : k = k - 1 + 1))).toFun z :=
      fun k hk => (hperp_char M k).mp (hM k hk)
    have hHN : ∀ k : Int, k ≤ 0 → ∀ z : (N.V k).Carrier, (N.d k).toFun z = (N.V (k + 1)).zero →
        ∃ y : (N.V (k - 1)).Carrier, (N.d (k - 1)).toFun y =
          (f2Cast (congrArg N.V (by omega : k = k - 1 + 1))).toFun z :=
      fun k hk => (hperp_char N k).mp (hN k hk)
    have hH0_f0 : ∀ k x, (M.d (k + 1)).toFun x = (M.V (k + 1 + 1)).zero →
        ∃ y : (N.V k).Carrier, (N.d k).toFun y = (fRep.f0 (k + 1)).toFun x := by
      intro k x hx
      by_cases hk : k + 1 ≤ 0
      · have hdz : (N.d (k + 1)).toFun ((fRep.f0 (k + 1)).toFun x) = (N.V (k + 1 + 1)).zero := by
          rw [fRep.df0, hx, (fRep.f0 (k + 1 + 1)).map_zero]
        rcases hHN (k + 1) hk ((fRep.f0 (k + 1)).toFun x) hdz with ⟨y, hy⟩
        refine ⟨(f2Cast (congrArg N.V (by omega : k + 1 - 1 = k))).toFun y, ?_⟩
        have hd := f2Cast_nat_d N.d (by omega : k + 1 - 1 = k) (by omega : k + 1 - 1 + 1 = k + 1) y
        rw [hd, hy, f2Cast_comp, f2Cast_rfl]
      · have hgt : k + 1 > 0 := by omega
        rcases hHM (k + 1) hgt x hx with ⟨y, hy⟩
        refine ⟨(fRep.f0 k).toFun ((f2Cast (congrArg M.V (by omega : k + 1 - 1 = k))).toFun y), ?_⟩
        rw [fRep.df0]
        have hd := f2Cast_nat_d M.d (by omega : k + 1 - 1 = k) (by omega : k + 1 - 1 + 1 = k + 1) y
        rw [hd, hy, f2Cast_comp, f2Cast_rfl]
    rcases f2_cochain_null_htpy M.d M.dd N.d fRep.f0 fRep.df0 hH0_f0 with ⟨h0, hh0⟩
    let M2 : Int → F2Vec := fun k => M.V (k + 1 + 1)
    let M2d (k : Int) : F2Lin (M2 k) (M2 (k + 1)) := M.d (k + 1 + 1)
    have hM2dd : ∀ k x, (M2d (k + 1)).toFun ((M2d k).toFun x) = (M2 (k + 1 + 1)).zero :=
      fun k x => M.dd (k + 1 + 1) x
    let g0 (k : Int) : F2Lin (M2 k) (N.V k) :=
      F2Lin.add (fRep.f1 k)
        (F2Lin.add (F2Lin.comp (N.t k) (h0 (k + 1))) (F2Lin.comp (h0 k) (M.t (k + 1))))
    have hdg0 : ∀ k x, (N.d k).toFun ((g0 k).toFun x) = (g0 (k + 1)).toFun ((M2d k).toFun x) := by
      intro k x
      dsimp only [g0, M2d, F2Lin.add, F2Lin.comp]
      rw [(N.d k).map_add, (N.d k).map_add, N.dt]
      rw [← (N.V (k + 1)).add_eq_zero_iff]
      have hAA' := fRep.df1 k x
      have hBB' : (N.V (k + 1)).add
          ((N.t (k + 1)).toFun ((N.d (k + 1)).toFun ((h0 (k + 1)).toFun x)))
          ((N.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun ((M.d (k + 1 + 1)).toFun x))) =
          (N.t (k + 1)).toFun ((fRep.f0 (k + 1 + 1)).toFun x) := by
        rw [← (N.t (k + 1)).map_add, hh0 (k + 1) x]
      have hCC' : (N.V (k + 1)).add
          ((N.d k).toFun ((h0 k).toFun ((M.t (k + 1)).toFun x)))
          ((h0 (k + 1)).toFun ((M.t (k + 1 + 1)).toFun ((M.d (k + 1 + 1)).toFun x))) =
          (fRep.f0 (k + 1)).toFun ((M.t (k + 1)).toFun x) := by
        rw [← M.dt (k + 1) x, hh0 k ((M.t (k + 1)).toFun x)]
      have halg : ∀ a b c a' b' c' t1 t2 : (N.V (k + 1)).Carrier,
          (N.V (k + 1)).add a a' = (N.V (k + 1)).add t1 t2 →
          (N.V (k + 1)).add b b' = t1 →
          (N.V (k + 1)).add c c' = t2 →
          (N.V (k + 1)).add ((N.V (k + 1)).add a ((N.V (k + 1)).add b c))
            ((N.V (k + 1)).add a' ((N.V (k + 1)).add b' c')) = (N.V (k + 1)).zero := by
        intro a b c a' b' c' t1 t2 ha hb hc
        have h4 : ∀ p q r s : (N.V (k + 1)).Carrier,
            (N.V (k + 1)).add ((N.V (k + 1)).add p q) ((N.V (k + 1)).add r s) =
            (N.V (k + 1)).add ((N.V (k + 1)).add p r) ((N.V (k + 1)).add q s) := by
          intro p q r s
          rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc q r s,
              (N.V (k + 1)).add_comm q r, (N.V (k + 1)).add_assoc r q s,
              ← (N.V (k + 1)).add_assoc]
        rw [h4, h4 b c b' c', ha, hb, hc, (N.V (k + 1)).add_self]
      exact halg _ _ _ _ _ _ _ _ hAA' hBB' hCC'
    have hH0_g0 : ∀ k x, (M2d (k + 1)).toFun x = (M2 (k + 1 + 1)).zero →
        ∃ y : (N.V k).Carrier, (N.d k).toFun y = (g0 (k + 1)).toFun x := by
      intro k x hx
      by_cases hk : k + 1 ≤ 0
      · have hdz : (N.d (k + 1)).toFun ((g0 (k + 1)).toFun x) = (N.V (k + 1 + 1)).zero := by
          rw [hdg0, hx, (g0 (k + 1 + 1)).map_zero]
        rcases hHN (k + 1) hk ((g0 (k + 1)).toFun x) hdz with ⟨y, hy⟩
        refine ⟨(f2Cast (congrArg N.V (by omega : k + 1 - 1 = k))).toFun y, ?_⟩
        have hd := f2Cast_nat_d N.d (by omega : k + 1 - 1 = k) (by omega : k + 1 - 1 + 1 = k + 1) y
        rw [hd, hy, f2Cast_comp, f2Cast_rfl]
      · have hgt : k + 1 + 1 + 1 > 0 := by omega
        rcases hHM (k + 1 + 1 + 1) hgt x hx with ⟨y, hy⟩
        refine ⟨(g0 k).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + 1 + 1 - 1 = k + 1 + 1))).toFun y), ?_⟩
        rw [hdg0]
        dsimp only [M2d]
        have hd := f2Cast_nat_d M.d
          (by omega : k + 1 + 1 + 1 - 1 = k + 1 + 1)
          (by omega : k + 1 + 1 + 1 - 1 + 1 = k + 1 + 1 + 1) y
        rw [hd, hy, f2Cast_comp, f2Cast_rfl]
    rcases f2_cochain_null_htpy M2d hM2dd N.d g0 hdg0 hH0_g0 with ⟨h1, hh1⟩
    refine ⟨h0, h1, fun k x => ?_, fun k x => ?_⟩
    · show (N.V (k + 1)).add ((fRep.f0 (k + 1)).toFun x) (N.V (k + 1)).zero = _
      rw [(N.V (k + 1)).add_zero, hh0 k x]
    · show (N.V (k + 1)).add ((fRep.f1 (k + 1)).toFun x) (N.V (k + 1)).zero = _
      rw [(N.V (k + 1)).add_zero]
      have h1k := hh1 k x
      dsimp only [g0, M2d, F2Lin.add, F2Lin.comp] at h1k
      have htmp := congrArg (fun u => (N.V (k + 1)).add u
        ((N.V (k + 1)).add ((N.t (k + 1)).toFun ((h0 (k + 1 + 1)).toFun x))
          ((h0 (k + 1)).toFun ((M.t (k + 1 + 1)).toFun x)))) h1k
      rw [(N.V (k + 1)).add_cancel_right] at htmp
      exact htmp.symm
  · intro (M : DgMod)
    refine ⟨dgTruncLE0 M, dgCone (dgTruncIncl M), ?_, ?_,
      Quotient.mk _ (dgTruncIncl M), Quotient.mk _ (dgConeInl (dgTruncIncl M)),
      Quotient.mk _ (dgConeProj (dgTruncIncl M)), dgCone_dist (dgTruncIncl M)⟩
    · intro i hi
      dsimp only [Perp, dgPolyTriang]
      rw [hperp_char (dgTruncLE0 M) i]
      intro z _
      have hi1 : ¬ i < 0 := by omega
      have hi0 : i ≠ 0 := by omega
      refine ⟨((dgTruncLE0 M).V (i - 1)).zero, ?_⟩
      rw [((dgTruncLE0 M).d (i - 1)).map_zero]
      have hz0 : z = ((dgTruncLE0 M).V i).zero := by
        have h1 : (f2Cast (show F2Vec.punit = (dgTruncLE0 M).V i by
            dsimp only [dgTruncLE0, truncV]; rw [if_neg hi1, if_neg hi0])).toFun
          ((f2Cast (show (dgTruncLE0 M).V i = F2Vec.punit by
            dsimp only [dgTruncLE0, truncV]; rw [if_neg hi1, if_neg hi0])).toFun z) = z := by
          rw [f2Cast_comp, f2Cast_rfl]
        rw [← h1]
        have hp : (f2Cast (show (dgTruncLE0 M).V i = F2Vec.punit by
            dsimp only [dgTruncLE0, truncV]; rw [if_neg hi1, if_neg hi0])).toFun z = PUnit.unit := rfl
        rw [hp]
        exact (f2Cast _).map_zero
      rw [hz0, (f2Cast _).map_zero]
    · intro i hi
      dsimp only [Perp, dgPolyTriang]
      rw [hperp_char (dgCone (dgTruncIncl M)) i]
      intro p hp
      have hp2 : (M.V (i + 1)).add (((dgTruncIncl M).f0 (i + 1)).toFun p.1) ((M.d i).toFun p.2) = (M.V (i + 1)).zero :=
        congrArg Prod.snd hp
      by_cases hi0 : i < 0
      · have hpi0 : i - 1 + 1 < 0 := by omega
        let q1 : ((dgTruncLE0 M).V (i - 1 + 1)).Carrier :=
          (truncOfNeg M hpi0).toFun ((f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun p.2)
        refine ⟨(q1, (M.V (i - 1)).zero), ?_⟩
        have hcast_prod : ∀ (x : ((dgCone (dgTruncIncl M)).V i).Carrier),
            (f2Cast (congrArg (dgCone (dgTruncIncl M)).V (by omega : i = i - 1 + 1))).toFun x =
            ((f2Cast (congrArg (dgTruncLE0 M).V (by omega : i + 1 = i - 1 + 1 + 1))).toFun x.1,
             (f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun x.2) := by
          intro x
          have hgen : ∀ (a b : Int) (hab : a = b) (x' : ((dgCone (dgTruncIncl M)).V a).Carrier),
              (f2Cast (congrArg (dgCone (dgTruncIncl M)).V hab)).toFun x' =
              ((f2Cast (congrArg (dgTruncLE0 M).V (by omega : a + 1 = b + 1))).toFun x'.1,
               (f2Cast (congrArg M.V hab)).toFun x'.2) := by
            intro a b hab x'; subst hab; exact Prod.ext rfl rfl
          exact hgen i (i - 1 + 1) (by omega) x
        rw [hcast_prod p]
        apply Prod.ext
        · have h1 : ((dgTruncIncl M).f0 (i + 1)).toFun p.1 = (M.d i).toFun p.2 :=
            ((M.V (i + 1)).add_eq_zero_iff _ _).mp hp2
          dsimp only [dgCone, dgTruncLE0, q1]
          by_cases hi1 : i + 1 < 0
          · have hpi1 : i - 1 + 1 + 1 < 0 := by omega
            simp only [dif_pos hpi0, dif_pos hpi1, F2Lin.comp, truncToNeg, truncOfNeg]
            rw [f2Cast_comp, f2Cast_rfl]
            have hd := f2Cast_nat_d M.d (by omega : i = i - 1 + 1) (by omega : i + 1 = i - 1 + 1 + 1) p.2
            rw [hd, ← h1]
            dsimp only [dgTruncIncl, dgTruncLE0]
            rw [dif_pos hi1]
            dsimp only [truncToNeg]
            rw [f2Cast_comp, f2Cast_comp]
          · have hi10 : i + 1 = 0 := by omega
            have hpi1 : ¬ i - 1 + 1 + 1 < 0 := by omega
            simp only [dif_pos hpi0, dif_neg hpi1, F2Lin.comp, truncToNeg, truncOfNeg, truncOfZero]
            rw [f2Cast_comp, f2Cast_rfl]
            have hker : (truncToKer M (by omega : i - 1 + 1 + 1 = 0)).toFun
                ((f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun p.2) =
                (truncToZero M hi10).toFun p.1 := Subtype.ext (by
              dsimp only [truncToKer]
              have hd := f2Cast_nat_d M.d (by omega : i = i - 1 + 1) (by omega : i + 1 = i - 1 + 1 + 1) p.2
              rw [hd, f2Cast_comp, ← h1]
              dsimp only [dgTruncIncl, dgTruncLE0]
              rw [dif_neg hi1, dif_pos hi10]
              dsimp only [F2Lin.comp, truncKerIncl]
              rw [f2Cast_comp, f2Cast_rfl])
            rw [hker]
            dsimp only [truncToZero, dgTruncLE0]
            rw [f2Cast_comp]
        · dsimp only [dgCone, dgTruncIncl, dgTruncLE0, q1]
          rw [(M.d (i - 1)).map_zero, (M.V (i - 1 + 1)).add_zero, dif_pos hpi0]
          dsimp only [truncToNeg, truncOfNeg]
          rw [f2Cast_comp, f2Cast_rfl]
      · have hi_eq : i = 0 := by omega
        subst hi_eq
        have h1 : ¬ ((0 : Int) + 1 < 0) := by omega
        have h2 : (0 : Int) + 1 ≠ 0 := by omega
        have hlt0 : ¬ ((0 : Int) - 1 + 1 < 0) := by omega
        have heq0 : (0 : Int) - 1 + 1 = 0 := by omega
        have hp2_0 : (M.d 0).toFun p.2 = (M.V (0 + 1)).zero := by
          have hf0 : ((dgTruncIncl M).f0 (0 + 1)).toFun p.1 = (M.V (0 + 1)).zero := by
            dsimp only [dgTruncIncl, dgTruncLE0]
            rw [dif_neg h1, dif_neg h2]; rfl
          rw [hf0, (M.V (0 + 1)).zero_add] at hp2; exact hp2
        let q1 : (truncV M ((0 : Int) - 1 + 1)).Carrier :=
          (truncOfZero M heq0).toFun ⟨p.2, hp2_0⟩
        refine ⟨(q1, (M.V ((0 : Int) - 1)).zero), ?_⟩
        have hcast_prod : ∀ (x : ((dgCone (dgTruncIncl M)).V 0).Carrier),
            (f2Cast (congrArg (dgCone (dgTruncIncl M)).V (by omega : (0 : Int) = 0 - 1 + 1))).toFun x =
            ((f2Cast (congrArg (dgTruncLE0 M).V (by omega : (0 : Int) + 1 = 0 - 1 + 1 + 1))).toFun x.1,
             (f2Cast (congrArg M.V (by omega : (0 : Int) = 0 - 1 + 1))).toFun x.2) := by
          intro x
          have hgen : ∀ (a b : Int) (hab : a = b) (x' : ((dgCone (dgTruncIncl M)).V a).Carrier),
              (f2Cast (congrArg (dgCone (dgTruncIncl M)).V hab)).toFun x' =
              ((f2Cast (congrArg (dgTruncLE0 M).V (by omega : a + 1 = b + 1))).toFun x'.1,
               (f2Cast (congrArg M.V hab)).toFun x'.2) := by
            intro a b hab x'; subst hab; exact Prod.ext rfl rfl
          exact hgen 0 ((0 : Int) - 1 + 1) (by omega) x
        rw [hcast_prod p]
        apply Prod.ext
        · dsimp only [dgCone, dgTruncLE0]
          rw [dif_neg hlt0]
          have hp10 : p.1 = (truncV M (0 + 1)).zero := by
            let p1 : (truncV M (0 + 1)).Carrier := p.1
            have h1' : (f2Cast (show F2Vec.punit = truncV M (0 + 1) by
                dsimp only [truncV]; rw [if_neg h1, if_neg h2])).toFun
              ((f2Cast (show truncV M (0 + 1) = F2Vec.punit by
                dsimp only [truncV]; rw [if_neg h1, if_neg h2])).toFun p1) = p1 := by
              rw [f2Cast_comp, f2Cast_rfl]
            change p1 = (truncV M (0 + 1)).zero
            rw [← h1']
            have hp' : (f2Cast (show truncV M (0 + 1) = F2Vec.punit by
                dsimp only [truncV]; rw [if_neg h1, if_neg h2])).toFun p1 = PUnit.unit := rfl
            rw [hp']; exact (f2Cast _).map_zero
          change (F2Lin.zero (truncV M (0 - 1 + 1)) (truncV M (0 - 1 + 1 + 1))).toFun q1 =
            (f2Cast (congrArg (truncV M) (by omega : (0 : Int) + 1 = 0 - 1 + 1 + 1))).toFun p.1
          rw [hp10, (f2Cast _).map_zero]; rfl
        · dsimp only [dgCone, dgTruncIncl, dgTruncLE0, q1]
          rw [(M.d ((0 : Int) - 1)).map_zero, (M.V ((0 : Int) - 1 + 1)).add_zero,
              dif_neg hlt0, dif_pos heq0]
          dsimp only [F2Lin.comp, truncKerIncl, truncToZero, truncOfZero]
          have hround : (f2Cast (show truncV M ((0 : Int) - 1 + 1) = truncKer M by
              dsimp only [truncV]; rw [if_neg hlt0, if_pos heq0])).toFun
            ((f2Cast (show truncKer M = truncV M ((0 : Int) - 1 + 1) by
              dsimp only [truncV]; rw [if_neg hlt0, if_pos heq0])).toFun ⟨p.2, hp2_0⟩) = ⟨p.2, hp2_0⟩ :=
            (f2Cast_comp _ _ _).trans (f2Cast_rfl _ _)
          rw [hround]

private theorem sphereModel_not_isTilting : ¬ IsTilting dgPolyTriang sphereModel := by
  intro htilt
  have hneg := (compact_silting_tilting_iff dgPolyTriang sphereModel
    sphereModel_isCompact sphereModel_isSilting).mp htilt (-1) (by omega)
  have hzero := (sphereModel_hom_zero_iff (dgShift (-1) sphereModel)).mp hneg
  let z : ((dgShift (-1) sphereModel).V 0).Carrier := sphereGen (0 + (-1)) (by omega)
  have hz : ((dgShift (-1) sphereModel).d 0).toFun z = ((dgShift (-1) sphereModel).V 1).zero := by
    dsimp only [dgShift, sphereModel, F2Lin.comp, F2Lin.zero]
    exact (f2Cast _).map_zero
  rcases hzero z hz with ⟨y, hy⟩
  have hdy : ((dgShift (-1) sphereModel).d (-1)).toFun y = ((dgShift (-1) sphereModel).V (-1 + 1)).zero := by
    dsimp only [dgShift, sphereModel, F2Lin.comp, F2Lin.zero]
    exact (f2Cast _).map_zero
  rw [hdy] at hy
  have hfalse : (false : Bool) = true := by
    dsimp only [dgShift] at hy
    have hev := congrArg (sphereEval (-1 + 1 + (-1)) (by omega)) hy
    rw [sphereEval_zero] at hev
    dsimp only [z] at hev
    have hcast : (f2Cast (congrArg (fun k => sphereModel.V (k + -1)) (by omega : (0 : Int) = -1 + 1))).toFun
        (sphereGen (0 + (-1)) (by omega)) = sphereGen (-1 + 1 + (-1)) (by omega) :=
      sphere_cast_gen (by omega : 0 + (-1) = -1 + 1 + (-1)) (by omega) (by omega)
    rw [hcast, sphereEval_gen] at hev
    exact hev
  exact Bool.false_ne_true hfalse

/-! ### Section 4: Derived Category `D(F2)` — Nonzero Silting & Tilting Witness -/

private structure ChF2 where
  V : Int → F2Vec
  d : ∀ n, F2Lin (V n) (V (n + 1))
  dd : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (V (n + 1 + 1)).zero

private structure ChMap (M N : ChF2) where
  f : ∀ n, F2Lin (M.V n) (N.V n)
  df : ∀ n x, (N.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((M.d n).toFun x)

private theorem ChMap.ext {M N : ChF2} {a b : ChMap M N}
    (hf : ∀ k x, (a.f k).toFun x = (b.f k).toFun x) : a = b := by
  cases a; cases b; congr; funext k; exact F2Lin.ext (hf k)

private def ChMap.id (M : ChF2) : ChMap M M where
  f := fun k => F2Lin.id (M.V k)
  df := fun _ _ => rfl

private def ChMap.zero (M N : ChF2) : ChMap M N where
  f := fun k => F2Lin.zero (M.V k) (N.V k)
  df := fun k _ => (N.d k).map_zero

private def ChMap.add {M N : ChF2} (a b : ChMap M N) : ChMap M N where
  f := fun k => F2Lin.add (a.f k) (b.f k)
  df := fun k x => by
    dsimp only [F2Lin.add]; rw [(N.d k).map_add, a.df, b.df]

private def ChMap.comp {L M N : ChF2} (b : ChMap M N) (a : ChMap L M) : ChMap L N where
  f := fun k => F2Lin.comp (b.f k) (a.f k)
  df := fun k x => by
    dsimp only [F2Lin.comp]; rw [b.df, a.df]

private def ChHtpy {M N : ChF2} (a b : ChMap M N) : Prop :=
  ∃ h : ∀ k, F2Lin (M.V (k + 1)) (N.V k),
    ∀ k x, (N.V (k + 1)).add ((a.f (k + 1)).toFun x) ((b.f (k + 1)).toFun x) =
      (N.V (k + 1)).add ((N.d k).toFun ((h k).toFun x))
        ((h (k + 1)).toFun ((M.d (k + 1)).toFun x))

private theorem chHtpy_refl {M N : ChF2} (a : ChMap M N) : ChHtpy a a :=
  ⟨fun k => F2Lin.zero (M.V (k + 1)) (N.V k), fun k x => by
    dsimp only [F2Lin.zero]
    rw [(N.V (k + 1)).add_self, (N.d k).map_zero, (N.V (k + 1)).add_zero]⟩

private theorem chHtpy_symm {M N : ChF2} {a b : ChMap M N} (hab : ChHtpy a b) : ChHtpy b a := by
  rcases hab with ⟨h, hh⟩
  exact ⟨h, fun k x => by rw [(N.V (k + 1)).add_comm, hh]⟩

private theorem chHtpy_trans {M N : ChF2} {a b c : ChMap M N}
    (hab : ChHtpy a b) (hbc : ChHtpy b c) : ChHtpy a c := by
  rcases hab with ⟨h₁, hh₁⟩
  rcases hbc with ⟨h₂, hh₂⟩
  refine ⟨fun k => F2Lin.add (h₁ k) (h₂ k), fun k x => ?_⟩
  dsimp only [F2Lin.add]
  have hL : (N.V (k + 1)).add ((a.f (k + 1)).toFun x) ((c.f (k + 1)).toFun x) =
      (N.V (k + 1)).add
        ((N.V (k + 1)).add ((a.f (k + 1)).toFun x) ((b.f (k + 1)).toFun x))
        ((N.V (k + 1)).add ((b.f (k + 1)).toFun x) ((c.f (k + 1)).toFun x)) := by
    rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc ((b.f (k + 1)).toFun x),
        (N.V (k + 1)).add_self, (N.V (k + 1)).zero_add]
  rw [hL, hh₁ k x, hh₂ k x, (N.d k).map_add]
  rw [(N.V (k + 1)).add_assoc, ← (N.V (k + 1)).add_assoc ((h₁ (k + 1)).toFun _),
      (N.V (k + 1)).add_comm ((h₁ (k + 1)).toFun _),
      (N.V (k + 1)).add_assoc ((N.d k).toFun _), ← (N.V (k + 1)).add_assoc]

private def chSetoid (M N : ChF2) : Setoid (ChMap M N) where
  r := ChHtpy
  iseqv := ⟨chHtpy_refl, chHtpy_symm, chHtpy_trans⟩

private abbrev ChHom (M N : ChF2) : Type 0 := Quotient (chSetoid M N)

private theorem chHtpy_comp_left {L M N : ChF2} (c : ChMap M N) {a b : ChMap L M}
    (hab : ChHtpy a b) : ChHtpy (ChMap.comp c a) (ChMap.comp c b) := by
  rcases hab with ⟨h, hh⟩
  refine ⟨fun k => F2Lin.comp (c.f k) (h k), fun k x => ?_⟩
  dsimp only [ChMap.comp, F2Lin.comp]
  rw [← (c.f (k + 1)).map_add, hh k x, (c.f (k + 1)).map_add, c.df]

private theorem chHtpy_comp_right {L M N : ChF2} {b c : ChMap M N}
    (hbc : ChHtpy b c) (a : ChMap L M) : ChHtpy (ChMap.comp b a) (ChMap.comp c a) := by
  rcases hbc with ⟨h, hh⟩
  refine ⟨fun k => F2Lin.comp (h k) (a.f (k + 1)), fun k x => ?_⟩
  dsimp only [ChMap.comp, F2Lin.comp]
  rw [hh k ((a.f (k + 1)).toFun x), a.df]

private def chComp {L M N : ChF2} : ChHom M N → ChHom L M → ChHom L N :=
  Quotient.lift₂ (fun b a => Quotient.mk _ (ChMap.comp b a))
    (fun _ a₁ b₂ _ hb ha => Quotient.sound
      (chHtpy_trans (chHtpy_comp_right hb a₁) (chHtpy_comp_left b₂ ha)))

private theorem chComp_id_left {M N : ChF2} (f : ChHom M N) :
    chComp (Quotient.mk _ (ChMap.id N)) f = f :=
  Quotient.inductionOn f (fun a => Quotient.sound (by
    have h : ChMap.comp (ChMap.id N) a = a := ChMap.ext (fun _ _ => rfl)
    rw [h]; exact chHtpy_refl _))

private theorem chComp_id_right {M N : ChF2} (f : ChHom M N) :
    chComp f (Quotient.mk _ (ChMap.id M)) = f :=
  Quotient.inductionOn f (fun a => Quotient.sound (by
    have h : ChMap.comp a (ChMap.id M) = a := ChMap.ext (fun _ _ => rfl)
    rw [h]; exact chHtpy_refl _))

private theorem chComp_assoc {K L M N : ChF2} (h : ChHom M N) (g : ChHom L M) (f : ChHom K L) :
    chComp (chComp h g) f = chComp h (chComp g f) :=
  Quotient.inductionOn₃ h g f (fun c b a => Quotient.sound (by
    have heq : ChMap.comp (ChMap.comp c b) a = ChMap.comp c (ChMap.comp b a) :=
      ChMap.ext (fun _ _ => rfl)
    rw [heq]; exact chHtpy_refl _))

private theorem chComp_zero_left {L M N : ChF2} (f : ChHom L M) :
    chComp (Quotient.mk _ (ChMap.zero M N)) f = Quotient.mk _ (ChMap.zero L N) :=
  Quotient.inductionOn f (fun a => Quotient.sound (by
    have heq : ChMap.comp (ChMap.zero M N) a = ChMap.zero L N := ChMap.ext (fun _ _ => rfl)
    rw [heq]; exact chHtpy_refl _))

private theorem chComp_zero_right {L M N : ChF2} (f : ChHom M N) :
    chComp f (Quotient.mk _ (ChMap.zero L M)) = Quotient.mk _ (ChMap.zero L N) :=
  Quotient.inductionOn f (fun b => Quotient.sound (by
    have heq : ChMap.comp b (ChMap.zero L M) = ChMap.zero L N :=
      ChMap.ext (fun k _ => (b.f k).map_zero)
    rw [heq]; exact chHtpy_refl _))

private def chShift (n : Int) (M : ChF2) : ChF2 where
  V := fun k => M.V (k + n)
  d := fun k => F2Lin.comp (f2Cast (congrArg M.V (by omega : k + n + 1 = k + 1 + n))) (M.d (k + n))
  dd := fun k x => by
    dsimp only [F2Lin.comp]
    have h1 := f2Cast_nat_d M.d (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1) ((M.d (k + n)).toFun x)
    rw [h1, M.dd, (f2Cast _).map_zero, (f2Cast _).map_zero]

private def chShiftMap (n : Int) {M N : ChF2} (a : ChMap M N) : ChMap (chShift n M) (chShift n N) where
  f := fun k => a.f (k + n)
  df := fun k x => by
    dsimp only [chShift, F2Lin.comp]
    rw [a.df (k + n) x, f2Cast_nat a.f (by omega : k + n + 1 = k + 1 + n)]

private theorem chShiftMap_htpy (n : Int) {M N : ChF2} {a b : ChMap M N}
    (hab : ChHtpy a b) : ChHtpy (chShiftMap n a) (chShiftMap n b) := by
  rcases hab with ⟨h, hh⟩
  refine ⟨fun k => F2Lin.comp (h (k + n)) (f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))), fun k x => ?_⟩
  dsimp only [chShiftMap, chShift, F2Lin.comp] at x ⊢
  have hf := f2Cast_nat a.f (by omega : k + 1 + n = k + n + 1) x
  have hg := f2Cast_nat b.f (by omega : k + 1 + n = k + n + 1) x
  have h1 := hh (k + n) ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x)
  have h2 := congrArg (f2Cast (congrArg N.V (by omega : k + n + 1 = k + 1 + n))).toFun h1
  rw [(f2Cast _).map_add, (f2Cast _).map_add, hf, hg, f2Cast_comp, f2Cast_rfl,
      f2Cast_comp, f2Cast_rfl] at h2
  rw [h2]
  congr 1
  have hd := f2Cast_nat_d M.d (by omega : k + 1 + n = k + n + 1) (by omega : k + 1 + n + 1 = k + n + 1 + 1) x
  have hh' := f2Cast_nat_t h (by omega : k + n + 1 = k + 1 + n) (by omega : k + n + 1 + 1 = k + 1 + n + 1)
    ((M.d (k + n + 1)).toFun ((f2Cast (congrArg M.V (by omega : k + 1 + n = k + n + 1))).toFun x))
  rw [← hh', hd, f2Cast_comp, f2Cast_comp]

private def chShiftHom (n : Int) {M N : ChF2} : ChHom M N → ChHom (chShift n M) (chShift n N) :=
  Quotient.lift (fun a => Quotient.mk _ (chShiftMap n a))
    (fun _ _ hab => Quotient.sound (chShiftMap_htpy n hab))

private theorem chShiftHom_id (n : Int) (M : ChF2) :
    chShiftHom n (Quotient.mk _ (ChMap.id M)) = Quotient.mk _ (ChMap.id (chShift n M)) :=
  Quotient.sound (by
    have h : chShiftMap n (ChMap.id M) = ChMap.id (chShift n M) := ChMap.ext (fun _ _ => rfl)
    rw [h]; exact chHtpy_refl _)

private theorem chShiftHom_comp (n : Int) {L M N : ChF2} (g : ChHom M N) (f : ChHom L M) :
    chShiftHom n (chComp g f) = chComp (chShiftHom n g) (chShiftHom n f) :=
  Quotient.inductionOn₂ g f (fun b a => Quotient.sound (by
    have h : chShiftMap n (ChMap.comp b a) = ChMap.comp (chShiftMap n b) (chShiftMap n a) :=
      ChMap.ext (fun _ _ => rfl)
    rw [h]; exact chHtpy_refl _))

private def chShiftZeroFwd (M : ChF2) : ChMap (chShift 0 M) M where
  f := fun k => f2Cast (congrArg M.V (Int.add_zero k))
  df := fun k x => by
    dsimp only [chShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_zero k) (by omega : k + 0 + 1 = k + 1) x
    rw [hd, f2Cast_comp]

private def chShiftZeroInv (M : ChF2) : ChMap M (chShift 0 M) where
  f := fun k => f2Cast (congrArg M.V (Int.add_zero k).symm)
  df := fun k x => by
    dsimp only [chShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_zero k).symm (by omega : k + 1 = k + 0 + 1) x
    rw [hd, f2Cast_comp]

private def chShiftAddFwd (m n : Int) (M : ChF2) : ChMap (chShift m (chShift n M)) (chShift (m + n) M) where
  f := fun k => f2Cast (congrArg M.V (Int.add_assoc k m n))
  df := fun k x => by
    dsimp only [chShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_assoc k m n) (by omega : k + m + n + 1 = k + (m + n) + 1) x
    rw [hd, f2Cast_comp, f2Cast_comp, f2Cast_comp]

private def chShiftAddInv (m n : Int) (M : ChF2) : ChMap (chShift (m + n) M) (chShift m (chShift n M)) where
  f := fun k => f2Cast (congrArg M.V (Int.add_assoc k m n).symm)
  df := fun k x => by
    dsimp only [chShift, F2Lin.comp]
    have hd := f2Cast_nat_d M.d (Int.add_assoc k m n).symm (by omega : k + (m + n) + 1 = k + m + n + 1) x
    rw [hd, f2Cast_comp, f2Cast_comp, f2Cast_comp]

private def chCoprod (I : Type 0) (F : I → ChF2) : ChF2 where
  V := fun k => F2Vec.coprod I (fun i => (F i).V k)
  d := fun k => {
    toFun := fun s => ⟨fun i => ((F i).d k).toFun (s.1 i), by
      rcases s.2 with ⟨l, hl⟩
      exact ⟨l, fun i hi => hl i (fun h0 => hi (by dsimp only; rw [h0, ((F i).d k).map_zero]))⟩⟩
    map_zero := Subtype.ext (funext fun i => ((F i).d k).map_zero)
    map_add := fun x y => Subtype.ext (funext fun i => ((F i).d k).map_add _ _)
  }
  dd := fun k s => Subtype.ext (funext fun i => (F i).dd k (s.1 i))

private noncomputable def chInl {I : Type 0} {F : I → ChF2} (i : I) :
    ChMap (F i) (chCoprod I F) where
  f := fun k => f2CoprodInl (F := fun j => (F j).V k) i
  df := fun k x => Subtype.ext (funext fun j => by
    dsimp only [chCoprod, f2CoprodInl]
    by_cases h : j = i
    · subst h; rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg h, ((F j).d k).map_zero])

private noncomputable def chDesc {I : Type 0} {F : I → ChF2} {Y : ChF2}
    (g : ∀ i, ChMap (F i) Y) : ChMap (chCoprod I F) Y where
  f := fun k => Classical.choose (f2Coprod_fold_add (fun i => (g i).f k))
  df := fun k => by
    let φ0 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f k))
    let φ1 := Classical.choose (f2Coprod_fold_add (fun i => (g i).f (k + 1)))
    have hφ0 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f k))).1
    have hφ1 := (Classical.choose_spec (f2Coprod_fold_add (fun i => (g i).f (k + 1)))).1
    exact f2Coprod_ext (F2Lin.comp (Y.d k) φ0) (F2Lin.comp φ1 ((chCoprod I F).d k)) (fun i x => by
      dsimp only [F2Lin.comp]
      rw [hφ0 i x, (g i).df k x]
      have hinl : ((chCoprod I F).d k).toFun ((f2CoprodInl (F := fun j => (F j).V k) i).toFun x) =
          (f2CoprodInl (F := fun j => (F j).V (k + 1)) i).toFun (((F i).d k).toFun x) := (chInl (F := F) i).df k x
      rw [hinl, hφ1 i _])

private def chCone {X Y : ChF2} (f : ChMap X Y) : ChF2 where
  V := fun k => F2Vec.prod (X.V (k + 1)) (Y.V k)
  d := fun k => {
    toFun := fun p =>
      ((X.d (k + 1)).toFun p.1,
       (Y.V (k + 1)).add ((f.f (k + 1)).toFun p.1) ((Y.d k).toFun p.2))
    map_zero := Prod.ext (X.d (k + 1)).map_zero (by
      dsimp only [F2Vec.prod]
      rw [(f.f (k + 1)).map_zero, (Y.d k).map_zero, (Y.V (k + 1)).add_zero])
    map_add := fun p q => Prod.ext ((X.d (k + 1)).map_add p.1 q.1) (by
      dsimp only [F2Vec.prod]
      rw [(f.f (k + 1)).map_add, (Y.d k).map_add]
      rw [(Y.V (k + 1)).add_assoc, ← (Y.V (k + 1)).add_assoc ((f.f (k + 1)).toFun q.1),
          (Y.V (k + 1)).add_comm ((f.f (k + 1)).toFun q.1),
          (Y.V (k + 1)).add_assoc ((Y.d k).toFun p.2), ← (Y.V (k + 1)).add_assoc])
  }
  dd := fun k p => Prod.ext (X.dd (k + 1) p.1) (by
    dsimp only [F2Vec.prod]
    rw [(Y.d (k + 1)).map_add, f.df, Y.dd, (Y.V (k + 1 + 1)).add_zero, (Y.V (k + 1 + 1)).add_self])

private def chConeInl {X Y : ChF2} (f : ChMap X Y) : ChMap Y (chCone f) where
  f := fun k => {
    toFun := fun y => ((X.V (k + 1)).zero, y)
    map_zero := rfl
    map_add := fun _ _ => Prod.ext ((X.V (k + 1)).add_zero _).symm rfl
  }
  df := fun k y => Prod.ext (X.d (k + 1)).map_zero (by
    dsimp only [chCone, F2Vec.prod]
    rw [(f.f (k + 1)).map_zero, (Y.V (k + 1)).zero_add])

private def chConeProj {X Y : ChF2} (f : ChMap X Y) : ChMap (chCone f) (chShift 1 X) where
  f := fun k => {
    toFun := fun p => p.1
    map_zero := rfl
    map_add := fun _ _ => rfl
  }
  df := fun k p => by
    dsimp only [chShift, chCone, F2Lin.comp]
    rw [f2Cast_rfl]

private def chDistTriangle (X Y Z : ChF2) (u : ChHom X Y) (v : ChHom Y Z)
    (w : ChHom Z (chShift 1 X)) : Prop :=
  ∃ (X' Y' : ChF2) (f : ChMap X' Y')
    (α : ChHom X X') (αi : ChHom X' X)
    (β : ChHom Y Y') (βi : ChHom Y' Y)
    (γ : ChHom Z (chCone f)) (γi : ChHom (chCone f) Z),
    chComp αi α = Quotient.mk _ (ChMap.id X) ∧
    chComp α αi = Quotient.mk _ (ChMap.id X') ∧
    chComp βi β = Quotient.mk _ (ChMap.id Y) ∧
    chComp β βi = Quotient.mk _ (ChMap.id Y') ∧
    chComp γi γ = Quotient.mk _ (ChMap.id Z) ∧
    chComp γ γi = Quotient.mk _ (ChMap.id (chCone f)) ∧
    chComp β u = chComp (Quotient.mk _ f) α ∧
    chComp γ v = chComp (Quotient.mk _ (chConeInl f)) β ∧
    chComp (chShiftHom 1 α) w = chComp (Quotient.mk _ (chConeProj f)) γ

private theorem chCone_dist {X Y : ChF2} (f : ChMap X Y) :
    chDistTriangle X Y (chCone f) (Quotient.mk _ f) (Quotient.mk _ (chConeInl f))
      (Quotient.mk _ (chConeProj f)) :=
  ⟨X, Y, f,
    Quotient.mk _ (ChMap.id X), Quotient.mk _ (ChMap.id X),
    Quotient.mk _ (ChMap.id Y), Quotient.mk _ (ChMap.id Y),
    Quotient.mk _ (ChMap.id (chCone f)), Quotient.mk _ (ChMap.id (chCone f)),
    chComp_id_left _, chComp_id_left _,
    chComp_id_left _, chComp_id_left _,
    chComp_id_left _, chComp_id_left _,
    (chComp_id_left _).trans (chComp_id_right _).symm,
    (chComp_id_left _).trans (chComp_id_right _).symm,
    (chComp_id_right _).trans (by
      show Quotient.mk _ (chConeProj f) = chComp (chShiftHom 1 (Quotient.mk _ (ChMap.id X))) (Quotient.mk _ (chConeProj f))
      rw [chShiftHom_id, chComp_id_left])⟩

private noncomputable def dgFieldTriang : TriangCat where
  Obj := ChF2
  Hom := ChHom
  id := fun M => Quotient.mk _ (ChMap.id M)
  comp := chComp
  id_comp := chComp_id_left
  comp_id := chComp_id_right
  comp_assoc := chComp_assoc
  zero := fun M N => Quotient.mk _ (ChMap.zero M N)
  comp_zero := chComp_zero_right
  zero_comp := chComp_zero_left
  shift := chShift
  shiftMap := chShiftHom
  shiftMap_id := chShiftHom_id
  shiftMap_comp := chShiftHom_comp
  shiftMap_zero := fun n M N => Quotient.sound (by
    have h : chShiftMap n (ChMap.zero M N) = ChMap.zero (chShift n M) (chShift n N) :=
      ChMap.ext (fun _ _ => rfl)
    rw [h]; exact chHtpy_refl _)
  shiftZeroFwd := fun M => Quotient.mk _ (chShiftZeroFwd M)
  shiftZeroInv := fun M => Quotient.mk _ (chShiftZeroInv M)
  shiftZero_left := fun M => Quotient.sound (by
    have h : ChMap.comp (chShiftZeroInv M) (chShiftZeroFwd M) = ChMap.id (chShift 0 M) :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chShiftZeroInv, chShiftZeroFwd, ChMap.id, F2Lin.comp, F2Lin.id, chShift] at x ⊢
        rw [f2Cast_comp, f2Cast_rfl])
    rw [h]; exact chHtpy_refl _)
  shiftZero_right := fun M => Quotient.sound (by
    have h : ChMap.comp (chShiftZeroFwd M) (chShiftZeroInv M) = ChMap.id M :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chShiftZeroInv, chShiftZeroFwd, ChMap.id, F2Lin.comp, F2Lin.id, chShift]
        rw [f2Cast_comp, f2Cast_rfl])
    rw [h]; exact chHtpy_refl _)
  shiftZero_nat := fun {X Y} f => Quotient.inductionOn f (fun a => Quotient.sound (by
    have h : ChMap.comp (chShiftZeroFwd Y) (chShiftMap 0 a) = ChMap.comp a (chShiftZeroFwd X) :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chShiftZeroFwd, chShiftMap, F2Lin.comp, chShift] at x ⊢
        exact (f2Cast_nat a.f (Int.add_zero k) x).symm)
    rw [h]; exact chHtpy_refl _))
  shiftAddFwd := fun m n M => Quotient.mk _ (chShiftAddFwd m n M)
  shiftAddInv := fun m n M => Quotient.mk _ (chShiftAddInv m n M)
  shiftAdd_left := fun m n M => Quotient.sound (by
    have h : ChMap.comp (chShiftAddInv m n M) (chShiftAddFwd m n M) = ChMap.id (chShift m (chShift n M)) :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chShiftAddInv, chShiftAddFwd, ChMap.id, F2Lin.comp, F2Lin.id, chShift] at x ⊢
        rw [f2Cast_comp, f2Cast_rfl])
    rw [h]; exact chHtpy_refl _)
  shiftAdd_right := fun m n M => Quotient.sound (by
    have h : ChMap.comp (chShiftAddFwd m n M) (chShiftAddInv m n M) = ChMap.id (chShift (m + n) M) :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chShiftAddInv, chShiftAddFwd, ChMap.id, F2Lin.comp, F2Lin.id, chShift] at x ⊢
        rw [f2Cast_comp, f2Cast_rfl])
    rw [h]; exact chHtpy_refl _)
  shiftAdd_nat := fun m n {X Y} f => Quotient.inductionOn f (fun a => Quotient.sound (by
    have h : ChMap.comp (chShiftAddFwd m n Y) (chShiftMap m (chShiftMap n a)) =
        ChMap.comp (chShiftMap (m + n) a) (chShiftAddFwd m n X) :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chShiftAddFwd, chShiftMap, F2Lin.comp, chShift] at x ⊢
        exact (f2Cast_nat a.f (Int.add_assoc k m n) x).symm)
    rw [h]; exact chHtpy_refl _))
  coprod := chCoprod
  inl := fun i => Quotient.mk _ (chInl i)
  desc := fun {I F Y} f => Quotient.mk _ (chDesc (fun i => Quotient.out (f i)))
  desc_inl := fun {I F Y} f i => by
    have hcomp : ChMap.comp (chDesc (fun j => Quotient.out (f j))) (chInl i) = Quotient.out (f i) :=
      ChMap.ext (fun k x => by
        dsimp only [ChMap.comp, chDesc, chInl, F2Lin.comp]
        exact (Classical.choose_spec (f2Coprod_fold_add (fun j => (Quotient.out (f j)).f k))).1 i x)
    calc chComp (Quotient.mk _ (chDesc (fun j => Quotient.out (f j)))) (Quotient.mk _ (chInl i))
      _ = Quotient.mk _ (Quotient.out (f i)) := Quotient.sound (by rw [hcomp]; exact chHtpy_refl _)
      _ = f i := Quotient.out_eq (f i)
  desc_unique := fun {I F Y} f g hg => by
    refine Quotient.inductionOn g (fun gRep hgRep => Quotient.sound ?_) hg
    let dRep := chDesc (fun i => Quotient.out (f i))
    have hi : ∀ i, ChHtpy (ChMap.comp gRep (chInl i)) (Quotient.out (f i)) := fun i => by
      have h1 : Quotient.mk (chSetoid (F i) Y) (ChMap.comp gRep (chInl i)) =
          Quotient.mk (chSetoid (F i) Y) (Quotient.out (f i)) :=
        (hgRep i).trans (Quotient.out_eq (f i)).symm
      exact Quotient.exact h1
    let H : ∀ i, ∀ k, F2Lin ((F i).V (k + 1)) (Y.V k) := fun i => Classical.choose (hi i)
    have hH : ∀ i k x,
        (Y.V (k + 1)).add ((gRep.f (k + 1)).toFun ((f2CoprodInl (F := fun j => (F j).V (k + 1)) i).toFun x))
          (((Quotient.out (f i)).f (k + 1)).toFun x) =
        (Y.V (k + 1)).add ((Y.d k).toFun ((H i k).toFun x))
          ((H i (k + 1)).toFun (((F i).d (k + 1)).toFun x)) :=
      fun i => Classical.choose_spec (hi i)
    let h0 : ∀ k, F2Lin ((chCoprod I F).V (k + 1)) (Y.V k) :=
      fun k => Classical.choose (f2Coprod_fold_add (fun i => H i k))
    have hh0 : ∀ k i x, (h0 k).toFun ((f2CoprodInl i).toFun x) = (H i k).toFun x :=
      fun k => (Classical.choose_spec (f2Coprod_fold_add (fun i => H i k))).1
    refine ⟨h0, fun k => ?_⟩
    let lhs : F2Lin ((chCoprod I F).V (k + 1)) (Y.V (k + 1)) :=
      F2Lin.add (gRep.f (k + 1)) (dRep.f (k + 1))
    let rhs : F2Lin ((chCoprod I F).V (k + 1)) (Y.V (k + 1)) :=
      F2Lin.add (F2Lin.comp (Y.d k) (h0 k)) (F2Lin.comp (h0 (k + 1)) ((chCoprod I F).d (k + 1)))
    exact f2Coprod_ext lhs rhs (fun i x => by
      dsimp only [lhs, rhs, dRep, chDesc, F2Lin.add, F2Lin.comp]
      have hd : (dRep.f (k + 1)).toFun ((f2CoprodInl (F := fun j => (F j).V (k + 1)) i).toFun x) =
          ((Quotient.out (f i)).f (k + 1)).toFun x :=
        (Classical.choose_spec (f2Coprod_fold_add (F := fun j => (F j).V (k + 1))
          (fun j => (Quotient.out (f j)).f (k + 1)))).1 i x
      dsimp only [dRep, chDesc] at hd
      have hinl : ((chCoprod I F).d (k + 1)).toFun ((f2CoprodInl (F := fun j => (F j).V (k + 1)) i).toFun x) =
          (f2CoprodInl (F := fun j => (F j).V (k + 1 + 1)) i).toFun (((F i).d (k + 1)).toFun x) := (chInl (F := F) i).df (k + 1) x
      rw [hd, hh0 k i x, hinl, hh0 (k + 1) i _, hH i k x])
  finCoprod_ext := fun n F => by
    let projMap (j : Fin n) : ChMap (chCoprod (Fin n) F) (F j) := {
      f := fun k => {
        toFun := fun s => s.1 j
        map_zero := rfl
        map_add := fun _ _ => rfl
      }
      df := fun _ _ => rfl
    }
    refine ⟨fun j => Quotient.mk _ (projMap j), fun W g hg => ?_⟩
    refine Quotient.inductionOn g (fun gRep hgRep => Quotient.sound ?_) hg
    have hj : ∀ j : Fin n, ChHtpy (ChMap.comp (projMap j) gRep) (ChMap.zero W (F j)) :=
      fun j => Quotient.exact (hgRep j)
    let H : ∀ j : Fin n, ∀ k, F2Lin (W.V (k + 1)) ((F j).V k) := fun j => Classical.choose (hj j)
    have hH : ∀ (j : Fin n) k x,
        ((gRep.f (k + 1)).toFun x).1 j =
        ((F j).V (k + 1)).add (((F j).d k).toFun ((H j k).toFun x))
          ((H j (k + 1)).toFun ((W.d (k + 1)).toFun x)) := by
      intro j k x
      have h := Classical.choose_spec (hj j) k x
      dsimp only [ChMap.comp, ChMap.zero, projMap, F2Lin.comp, F2Lin.zero] at h
      rw [((F j).V (k + 1)).add_zero] at h
      exact h
    let h0 (k : Int) : F2Lin (W.V (k + 1)) ((chCoprod (Fin n) F).V k) := {
      toFun := fun x => ⟨fun j => (H j k).toFun x, ⟨List.finRange n, fun j _ => List.mem_finRange j⟩⟩
      map_zero := Subtype.ext (funext fun j => (H j k).map_zero)
      map_add := fun x y => Subtype.ext (funext fun j => (H j k).map_add x y)
    }
    refine ⟨h0, fun k x => Subtype.ext (funext fun j => ?_)⟩
    show ((F j).V (k + 1)).add (((gRep.f (k + 1)).toFun x).1 j) ((F j).V (k + 1)).zero =
      ((F j).V (k + 1)).add (((F j).d k).toFun ((H j k).toFun x))
        ((H j (k + 1)).toFun ((W.d (k + 1)).toFun x))
    rw [((F j).V (k + 1)).add_zero, hH j k x]
  DistTriangle := chDistTriangle
  tr1_cone := fun {X Y} f => Quotient.inductionOn f (fun fRep =>
    ⟨chCone fRep, Quotient.mk _ (chConeInl fRep), Quotient.mk _ (chConeProj fRep), chCone_dist fRep⟩)
  tr2_rot := fun {X Y Z u v w} hdist => by
    rcases hdist with ⟨X', Y', f, α, αi, β, βi, γ, γi, hα1, hα2, hβ1, hβ2, hγ1, hγ2, hsq1, hsq2, hsq3⟩
    let j := chConeInl f
    let θ : ChMap (chShift 1 X') (chCone j) := {
      f := fun k => {
        toFun := fun x => ((f.f (k + 1)).toFun x, (x, (Y'.V k).zero))
        map_zero := Prod.ext (f.f (k + 1)).map_zero rfl
        map_add := fun a b => Prod.ext ((f.f (k + 1)).map_add a b)
          (Prod.ext rfl ((Y'.V k).add_zero _).symm)
      }
      df := fun k x => by
        dsimp only [chCone, chShift, j, chConeInl, F2Lin.comp, F2Vec.prod]
        apply Prod.ext
        · rw [f.df (k + 1) x, f2Cast_rfl]
        · apply Prod.ext
          · rw [(X'.V (k + 1 + 1)).zero_add, f2Cast_rfl]
          · rw [(Y'.d k).map_zero, (Y'.V (k + 1)).add_zero, (Y'.V (k + 1)).add_self]
    }
    let θi : ChMap (chCone j) (chShift 1 X') := {
      f := fun k => {
        toFun := fun q => q.2.1
        map_zero := rfl
        map_add := fun _ _ => rfl
      }
      df := fun k q => by
        dsimp only [chCone, chShift, j, chConeInl, F2Lin.comp, F2Vec.prod]
        rw [(X'.V (k + 1 + 1)).zero_add, f2Cast_rfl]
    }
    have hθ_left : chComp (Quotient.mk _ θi) (Quotient.mk _ θ) = Quotient.mk _ (ChMap.id (chShift 1 X')) :=
      Quotient.sound (by
        have h : ChMap.comp θi θ = ChMap.id (chShift 1 X') := ChMap.ext (fun _ _ => rfl)
        rw [h]; exact chHtpy_refl _)
    have hθ_right : chComp (Quotient.mk _ θ) (Quotient.mk _ θi) = Quotient.mk _ (ChMap.id (chCone j)) :=
      Quotient.sound ⟨fun k => {
        toFun := fun q => (q.2.2, ((X'.V (k + 1)).zero, (Y'.V k).zero))
        map_zero := rfl
        map_add := fun _ _ => Prod.ext rfl (Prod.ext ((X'.V (k + 1)).add_zero _).symm
          ((Y'.V k).add_zero _).symm)
      }, fun k q => by
        dsimp only [ChMap.comp, ChMap.id, θ, θi, chCone, j, chConeInl, F2Lin.comp, F2Lin.id, F2Vec.prod]
        apply Prod.ext
        · dsimp only
          have halg : ∀ a b c : (Y'.V (k + 1 + 1)).Carrier,
              (Y'.V (k + 1 + 1)).add a b =
              (Y'.V (k + 1 + 1)).add c ((Y'.V (k + 1 + 1)).add b ((Y'.V (k + 1 + 1)).add a c)) := by
            intro a b c
            rw [(Y'.V (k + 1 + 1)).add_comm a c, ← (Y'.V (k + 1 + 1)).add_assoc b c a,
                (Y'.V (k + 1 + 1)).add_comm b c, (Y'.V (k + 1 + 1)).add_assoc c b a,
                ← (Y'.V (k + 1 + 1)).add_assoc c c, (Y'.V (k + 1 + 1)).add_self,
                (Y'.V (k + 1 + 1)).zero_add, (Y'.V (k + 1 + 1)).add_comm]
          exact halg _ _ _
        · apply Prod.ext
          · rw [(X'.V (k + 1 + 1)).add_self, (X'.d (k + 1)).map_zero,
                (X'.V (k + 1 + 1)).zero_add, (X'.V (k + 1 + 1)).add_zero]
          · rw [(f.f (k + 1)).map_zero, (Y'.d k).map_zero, (Y'.V (k + 1)).add_zero,
                (Y'.V (k + 1)).add_zero, (Y'.V (k + 1)).zero_add, (Y'.V (k + 1)).add_zero]⟩
    have hsq_rot2 : chComp (Quotient.mk _ θ) (Quotient.mk _ (chConeProj f)) =
        Quotient.mk _ (chConeInl j) :=
      Quotient.sound ⟨fun k => {
        toFun := fun p => (p.2, ((X'.V (k + 1)).zero, (Y'.V k).zero))
        map_zero := rfl
        map_add := fun _ _ => Prod.ext rfl (Prod.ext ((X'.V (k + 1)).add_zero _).symm
          ((Y'.V k).add_zero _).symm)
      }, fun k p => by
        dsimp only [ChMap.comp, θ, chConeProj, chConeInl, chCone, j, F2Lin.comp, F2Vec.prod]
        apply Prod.ext
        · rw [(Y'.V (k + 1 + 1)).add_zero, (Y'.V (k + 1 + 1)).add_comm ((f.f (k + 1 + 1)).toFun p.1),
              ← (Y'.V (k + 1 + 1)).add_assoc, (Y'.V (k + 1 + 1)).add_self, (Y'.V (k + 1 + 1)).zero_add]
        · apply Prod.ext
          · rw [(X'.V (k + 1 + 1)).add_self, (X'.d (k + 1)).map_zero,
                (X'.V (k + 1 + 1)).zero_add, (X'.V (k + 1 + 1)).add_zero]
          · rw [(f.f (k + 1)).map_zero, (Y'.d k).map_zero, (Y'.V (k + 1)).add_zero,
                (Y'.V (k + 1)).add_zero, (Y'.V (k + 1)).zero_add, (Y'.V (k + 1)).add_zero]⟩
    have hsq_rot3 : chComp (Quotient.mk _ (chConeProj j)) (Quotient.mk _ θ) =
        Quotient.mk _ (chShiftMap 1 f) :=
      Quotient.sound (by
        have h : ChMap.comp (chConeProj j) θ = chShiftMap 1 f := ChMap.ext (fun _ _ => rfl)
        rw [h]; exact chHtpy_refl _)
    refine ⟨Y', chCone f, j,
      β, βi, γ, γi,
      chComp (Quotient.mk _ θ) (chShiftHom 1 α),
      chComp (chShiftHom 1 αi) (Quotient.mk _ θi),
      hβ1, hβ2, hγ1, hγ2, ?_, ?_, hsq2, ?_, ?_⟩
    · rw [chComp_assoc, ← chComp_assoc (Quotient.mk _ θi), hθ_left, chComp_id_left,
          ← chShiftHom_comp, hα1, chShiftHom_id]
    · rw [chComp_assoc, ← chComp_assoc (chShiftHom 1 α), ← chShiftHom_comp, hα2,
          chShiftHom_id, chComp_id_left, hθ_right]
    · rw [chComp_assoc, hsq3, ← chComp_assoc, hsq_rot2]
    · calc chComp (chShiftHom 1 β) (chShiftHom 1 u)
        _ = chShiftHom 1 (chComp β u) := (chShiftHom_comp 1 β u).symm
        _ = chShiftHom 1 (chComp (Quotient.mk _ f) α) := by rw [hsq1]
        _ = chComp (Quotient.mk _ (chShiftMap 1 f)) (chShiftHom 1 α) := chShiftHom_comp 1 _ α
        _ = chComp (chComp (Quotient.mk _ (chConeProj j)) (Quotient.mk _ θ)) (chShiftHom 1 α) := by rw [hsq_rot3]
        _ = chComp (Quotient.mk _ (chConeProj j)) (chComp (Quotient.mk _ θ) (chShiftHom 1 α)) := chComp_assoc _ _ _
  tr_exact_hom := fun {X Y Z W u v w} hdist g hg => by
    rcases hdist with ⟨X', Y', f, α, αi, β, βi, γ, γi, _, hα2, hβ1, _, _, _, hsq1, hsq2, _⟩
    have hg' : chComp (Quotient.mk _ (chConeInl f)) (chComp β g) = Quotient.mk _ (ChMap.zero W (chCone f)) := by
      rw [← chComp_assoc, ← hsq2, chComp_assoc, hg, chComp_zero_right]
    have hlift : ∃ h' : ChHom W X', chComp (Quotient.mk _ f) h' = chComp β g := by
      refine Quotient.inductionOn (chComp β g) (fun gRep hgRep => ?_) hg'
      rcases Quotient.exact hgRep with ⟨H, hH⟩
      let hMap : ChMap W X' := {
        f := fun k => {
          toFun := fun x =>
            (f2Cast (congrArg X'.V (by omega : k - 1 + 1 = k))).toFun
              ((H (k - 1)).toFun ((f2Cast (congrArg W.V (by omega : k = k - 1 + 1))).toFun x)).1
          map_zero := by rw [(f2Cast _).map_zero, (H (k - 1)).map_zero]; exact (f2Cast _).map_zero
          map_add := fun a b => by
            rw [(f2Cast _).map_add, (H (k - 1)).map_add]
            exact (f2Cast _).map_add _ _
        }
        df := fun k x => by
          have hdX := f2Cast_nat_d X'.d (by omega : k - 1 + 1 = k) (by omega : k - 1 + 1 + 1 = k + 1)
            ((H (k - 1)).toFun ((f2Cast (congrArg W.V (by omega : k = k - 1 + 1))).toFun x)).1
          rw [hdX]
          have h1' := congrArg Prod.fst (hH (k - 1) ((f2Cast (congrArg W.V (by omega : k = k - 1 + 1))).toFun x))
          dsimp only [ChMap.comp, ChMap.zero, chConeInl, chCone, F2Lin.comp, F2Lin.zero, F2Vec.prod] at h1'
          rw [(X'.V (k - 1 + 1 + 1)).add_zero] at h1'
          have heq' := ((X'.V (k - 1 + 1 + 1)).add_eq_zero_iff _ _).mp h1'.symm
          have h2' := congrArg (f2Cast (congrArg X'.V (by omega : k - 1 + 1 + 1 = k + 1))).toFun heq'
          have hstep : ∀ (a b : Int) (hak : a = k) (hab : a = b) (v : (W.V (a + 1)).Carrier),
              (f2Cast (congrArg X'.V (by omega : a + 1 = k + 1))).toFun ((H a).toFun v).1 =
              (f2Cast (congrArg X'.V (by omega : b + 1 = k + 1))).toFun
                ((H b).toFun ((f2Cast (congrArg W.V (by omega : a + 1 = b + 1))).toFun v)).1 := by
            intro a b hak hab v; subst hab; rfl
          have hdW := f2Cast_nat_d W.d (by omega : k = k - 1 + 1) (by omega : k + 1 = k - 1 + 1 + 1) x
          rw [h2', hstep (k - 1 + 1) (k + 1 - 1) (by omega) (by omega), hdW, f2Cast_comp]
      }
      refine ⟨Quotient.mk _ hMap, Quotient.sound ⟨fun k => {
        toFun := fun x => ((H k).toFun x).2
        map_zero := by rw [(H k).map_zero]; rfl
        map_add := fun a b => by rw [(H k).map_add]; rfl
      }, fun k x => ?_⟩⟩
      have h2 := congrArg Prod.snd (hH k x)
      dsimp only [ChMap.comp, ChMap.zero, chConeInl, chCone, F2Lin.comp, F2Lin.zero, F2Vec.prod] at h2
      rw [(Y'.V (k + 1)).add_zero] at h2
      have hstep : (f.f (k + 1)).toFun ((hMap.f (k + 1)).toFun x) =
          (f.f (k + 1)).toFun ((H k).toFun x).1 := by
        dsimp only [hMap]
        have hgen : ∀ (a b : Int) (hab : a = b) (u : (W.V (a + 1)).Carrier),
            (f2Cast (congrArg X'.V (by omega : b + 1 = a + 1))).toFun
              ((H b).toFun ((f2Cast (congrArg W.V (by omega : a + 1 = b + 1))).toFun u)).1 =
            ((H a).toFun u).1 := by
          intro a b hab u; subst hab; rfl
        rw [hgen k (k + 1 - 1) (by omega) x]
      dsimp only [ChMap.comp, F2Lin.comp]
      rw [hstep, h2]
      have halg : ∀ a b c : (Y'.V (k + 1)).Carrier,
          (Y'.V (k + 1)).add a ((Y'.V (k + 1)).add ((Y'.V (k + 1)).add a b) c) =
          (Y'.V (k + 1)).add b c := by
        intro a b c
        rw [← (Y'.V (k + 1)).add_assoc, ← (Y'.V (k + 1)).add_assoc,
            (Y'.V (k + 1)).add_self, (Y'.V (k + 1)).zero_add]
      exact halg _ _ _
    rcases hlift with ⟨h', hh'⟩
    refine ⟨chComp αi h', ?_⟩
    calc chComp u (chComp αi h')
      _ = chComp (chComp βi β) (chComp u (chComp αi h')) := by rw [hβ1, chComp_id_left]
      _ = chComp βi (chComp (chComp β u) (chComp αi h')) := by rw [chComp_assoc, chComp_assoc]
      _ = chComp βi (chComp (chComp (Quotient.mk _ f) α) (chComp αi h')) := by rw [hsq1]
      _ = chComp βi (chComp (Quotient.mk _ f) (chComp (chComp α αi) h')) := by
            rw [chComp_assoc, ← chComp_assoc α]
      _ = chComp βi (chComp (Quotient.mk _ f) h') := by rw [hα2, chComp_id_left]
      _ = chComp βi (chComp β g) := by rw [hh']
      _ = chComp (chComp βi β) g := (chComp_assoc _ _ _).symm
      _ = g := by rw [hβ1, chComp_id_left]

private abbrev fieldV (n : Int) : F2Vec :=
  if n = 0 then F2Vec.bool else F2Vec.punit

private def fieldModel : ChF2 where
  V := fieldV
  d := fun n => F2Lin.zero (fieldV n) (fieldV (n + 1))
  dd := fun _ _ => rfl

private def fieldUnit : (fieldV 0).Carrier := true

private def fieldToBool {n : Int} (hn : n = 0) : F2Lin (fieldV n) F2Vec.bool :=
  f2Cast (by dsimp only [fieldV]; rw [if_pos hn])

private def fieldOfBool {n : Int} (hn : n = 0) : F2Lin F2Vec.bool (fieldV n) :=
  f2Cast (by dsimp only [fieldV]; rw [if_pos hn])

private def f2BoolLin {V : F2Vec} (z : V.Carrier) : F2Lin F2Vec.bool V where
  toFun := fun b => match (b : Bool) with | true => z | false => V.zero
  map_zero := rfl
  map_add := fun a b => by
    cases a <;> cases b
    · exact (V.add_zero _).symm
    · exact (V.zero_add _).symm
    · exact (V.add_zero _).symm
    · exact (V.add_self z).symm

private def fieldModel_mkMap {M : ChF2} (z0 : (M.V 0).Carrier)
    (hz0 : (M.d 0).toFun z0 = (M.V 1).zero) : ChMap fieldModel M where
  f := fun n =>
    if hn : n = 0 then
      F2Lin.comp (f2Cast (congrArg M.V hn.symm)) (F2Lin.comp (f2BoolLin z0) (fieldToBool hn))
    else
      F2Lin.zero (fieldV n) (M.V n)
  df := fun n x => by
    dsimp only [fieldModel]
    by_cases hn : n = 0
    · subst hn
      have h1 : (0 : Int) + 1 ≠ 0 := by omega
      rw [dif_pos rfl, dif_neg h1]
      dsimp only [F2Lin.comp, F2Lin.zero, fieldToBool, f2BoolLin]
      rw [f2Cast_rfl]
      change (M.d 0).toFun (match (x : Bool) with | true => z0 | false => (M.V 0).zero) = (M.V 1).zero
      cases x
      · exact (M.d 0).map_zero
      · exact hz0
    · by_cases hn1 : n + 1 = 0
      · rw [dif_neg hn, dif_pos hn1]
        dsimp only [F2Lin.comp, F2Lin.zero]
        rw [(M.d n).map_zero, (fieldToBool hn1).map_zero, (f2BoolLin z0).map_zero]
        exact (f2Cast _).map_zero.symm
      · rw [dif_neg hn, dif_neg hn1]
        exact (M.d n).map_zero

private theorem fieldModel_mkMap_unit {M : ChF2} (z0 : (M.V 0).Carrier)
    (hz0 : (M.d 0).toFun z0 = (M.V 1).zero) :
    ((fieldModel_mkMap z0 hz0).f 0).toFun fieldUnit = z0 := by
  dsimp only [fieldModel_mkMap, fieldModel]
  rw [dif_pos rfl]
  rfl

private theorem fieldModel_hom_zero_iff (M : ChF2) :
    (∀ f : ChHom fieldModel M, f = Quotient.mk _ (ChMap.zero fieldModel M)) ↔
    (∀ z : (M.V 0).Carrier, (M.d 0).toFun z = (M.V 1).zero →
      ∃ y : (M.V (-1)).Carrier, (M.d (-1)).toFun y =
        (f2Cast (congrArg M.V (by omega : (0 : Int) = -1 + 1))).toFun z) := by
  constructor
  · intro h z hz
    let fz := fieldModel_mkMap z hz
    rcases Quotient.exact (h (Quotient.mk _ fz)) with ⟨h0, hh0⟩
    have hneg := hh0 (-1) ((f2Cast (congrArg fieldV (by omega : (0 : Int) = -1 + 1))).toFun fieldUnit)
    dsimp only [ChMap.zero, F2Lin.zero, fieldModel] at hneg
    have h0z : (h0 (-1 + 1)).toFun (fieldV (-1 + 1 + 1)).zero = (M.V (-1 + 1)).zero := (h0 (-1 + 1)).map_zero
    rw [(M.V (-1 + 1)).add_zero, h0z, (M.V (-1 + 1)).add_zero] at hneg
    have hcast : (fz.f (-1 + 1)).toFun
        ((f2Cast (congrArg fieldV (by omega : (0 : Int) = -1 + 1))).toFun fieldUnit) =
        (f2Cast (congrArg M.V (by omega : (0 : Int) = -1 + 1))).toFun z := by
      have hc := f2Cast_nat (V := fieldV) fz.f (by omega : (0 : Int) = -1 + 1) fieldUnit
      rw [hc, fieldModel_mkMap_unit z hz]
    rw [hcast] at hneg
    exact ⟨(h0 (-1)).toFun ((f2Cast (congrArg fieldV (by omega : (0 : Int) = -1 + 1))).toFun fieldUnit), hneg.symm⟩
  · intro h f
    refine Quotient.inductionOn f (fun fRep => Quotient.sound ?_)
    have hz : (M.d 0).toFun ((fRep.f 0).toFun fieldUnit) = (M.V 1).zero := by
      rw [fRep.df 0 fieldUnit]; exact (fRep.f 1).map_zero
    rcases h ((fRep.f 0).toFun fieldUnit) hz with ⟨y, hy⟩
    refine ⟨fun k =>
      if hk : k + 1 = 0 then
        F2Lin.comp (f2Cast (congrArg M.V (by omega : (-1 : Int) = k)))
          (F2Lin.comp (f2BoolLin y) (fieldToBool hk))
      else
        F2Lin.zero (fieldV (k + 1)) (M.V k),
      fun k x => ?_⟩
    dsimp only [ChMap.zero, F2Lin.zero, fieldModel]
    rw [(M.V (k + 1)).add_zero]
    by_cases hk : k + 1 = 0
    · have hk1 : k + 1 + 1 ≠ 0 := by omega
      simp only [dif_pos hk, dif_neg hk1, F2Lin.comp]
      rw [(M.V (k + 1)).add_zero]
      have hd := f2Cast_nat_d M.d (by omega : (-1 : Int) = k) (by omega : (-1 : Int) + 1 = k + 1)
        ((f2BoolLin y).toFun ((fieldToBool hk).toFun x))
      rw [hd]
      let x' : (fieldV (k + 1)).Carrier := x
      have hx : x' = (fieldOfBool hk).toFun ((fieldToBool hk).toFun x') := by
        dsimp only [fieldOfBool, fieldToBool]
        rw [f2Cast_comp, f2Cast_rfl]
      cases hb : (fieldToBool hk).toFun x'
      · rw [hb] at hx
        have hx0 : x = (fieldModel.V (k + 1)).zero := by
          change x' = (fieldV (k + 1)).zero; rw [hx]; exact (fieldOfBool hk).map_zero
        rw [hx0, (fRep.f (k + 1)).map_zero]
        dsimp only [f2BoolLin]
        rw [(M.d (-1)).map_zero, (f2Cast _).map_zero]
      · rw [hb] at hx
        have hx1 : x = (f2Cast (congrArg fieldModel.V hk.symm)).toFun fieldUnit := by
          change x' = (f2Cast (congrArg fieldV hk.symm)).toFun fieldUnit; rw [hx]; rfl
        rw [hx1, f2Cast_nat fRep.f hk.symm fieldUnit]
        dsimp only [f2BoolLin]
        rw [hy, f2Cast_comp]
    · have hx0 : x = (fieldModel.V (k + 1)).zero := by
        have h1 : (f2Cast (show F2Vec.punit = fieldModel.V (k + 1) by dsimp only [fieldModel, fieldV]; rw [if_neg hk])).toFun
          ((f2Cast (show fieldModel.V (k + 1) = F2Vec.punit by dsimp only [fieldModel, fieldV]; rw [if_neg hk])).toFun x) = x := by
          rw [f2Cast_comp, f2Cast_rfl]
        rw [← h1]
        have hp : (f2Cast (show fieldModel.V (k + 1) = F2Vec.punit by dsimp only [fieldModel, fieldV]; rw [if_neg hk])).toFun x = PUnit.unit := rfl
        rw [hp]; exact (f2Cast _).map_zero
      rw [hx0, (fRep.f (k + 1)).map_zero]
      rw [dif_neg hk]
      dsimp only [F2Lin.zero]
      rw [(M.d k).map_zero, (M.V (k + 1)).zero_add]
      by_cases hk1 : k + 1 + 1 = 0
      · rw [dif_pos hk1]
        dsimp only [F2Lin.comp, fieldToBool]
        rw [(f2Cast _).map_zero, (f2BoolLin y).map_zero]; exact (f2Cast _).map_zero.symm
      · rw [dif_neg hk1]

private abbrev chTruncKer (M : ChF2) : F2Vec :=
  F2Vec.subspace (M.V 0) (fun z => (M.d 0).toFun z = (M.V (0 + 1)).zero)
    (M.d 0).map_zero (fun ha hb => by rw [(M.d 0).map_add, ha, hb, (M.V (0 + 1)).zero_add])

private abbrev chTruncV (M : ChF2) (k : Int) : F2Vec :=
  if k < 0 then M.V k else if k = 0 then chTruncKer M else F2Vec.punit

private def chTruncToNeg (M : ChF2) {k : Int} (hk : k < 0) : F2Lin (chTruncV M k) (M.V k) :=
  f2Cast (by dsimp only [chTruncV]; rw [if_pos hk])

private def chTruncOfNeg (M : ChF2) {k : Int} (hk : k < 0) : F2Lin (M.V k) (chTruncV M k) :=
  f2Cast (by dsimp only [chTruncV]; rw [if_pos hk])

private def chTruncToZero (M : ChF2) {k : Int} (hk : k = 0) : F2Lin (chTruncV M k) (chTruncKer M) :=
  f2Cast (by dsimp only [chTruncV]; rw [if_neg (by omega : ¬ k < 0), if_pos hk])

private def chTruncOfZero (M : ChF2) {k : Int} (hk : k = 0) : F2Lin (chTruncKer M) (chTruncV M k) :=
  f2Cast (by dsimp only [chTruncV]; rw [if_neg (by omega : ¬ k < 0), if_pos hk])

private def chTruncKerIncl (M : ChF2) : F2Lin (chTruncKer M) (M.V 0) where
  toFun := fun x => x.1
  map_zero := rfl
  map_add := fun _ _ => rfl

private def chTruncToKer (M : ChF2) {k : Int} (hk : k + 1 = 0) : F2Lin (M.V k) (chTruncKer M) where
  toFun := fun x => ⟨(f2Cast (congrArg M.V hk)).toFun ((M.d k).toFun x), by
    dsimp only
    have hd := f2Cast_nat_d M.d hk (by omega : k + 1 + 1 = 0 + 1) ((M.d k).toFun x)
    rw [hd, M.dd, (f2Cast _).map_zero]⟩
  map_zero := Subtype.ext (by dsimp only; rw [(M.d k).map_zero, (f2Cast _).map_zero]; rfl)
  map_add := fun a b => Subtype.ext (by dsimp only; rw [(M.d k).map_add, (f2Cast _).map_add]; rfl)

private def chTruncLE0 (M : ChF2) : ChF2 where
  V := chTruncV M
  d := fun k =>
    if hk : k < 0 then
      if hk1 : k + 1 < 0 then
        F2Lin.comp (chTruncOfNeg M hk1) (F2Lin.comp (M.d k) (chTruncToNeg M hk))
      else
        F2Lin.comp (chTruncOfZero M (by omega : k + 1 = 0))
          (F2Lin.comp (chTruncToKer M (by omega : k + 1 = 0)) (chTruncToNeg M hk))
    else
      F2Lin.zero (chTruncV M k) (chTruncV M (k + 1))
  dd := fun k x => by
    by_cases hk : k < 0
    · by_cases hk1 : k + 1 < 0
      · by_cases hk2 : k + 1 + 1 < 0
        · simp only [dif_pos hk, dif_pos hk1, dif_pos hk2, F2Lin.comp, chTruncToNeg, chTruncOfNeg]
          rw [f2Cast_comp, f2Cast_rfl, M.dd, (f2Cast _).map_zero]
        · simp only [dif_pos hk, dif_pos hk1, dif_neg hk2, F2Lin.comp, chTruncToNeg, chTruncOfNeg, chTruncOfZero]
          rw [f2Cast_comp, f2Cast_rfl]
          have h0 : (chTruncToKer M (by omega : k + 1 + 1 = 0)).toFun
              ((M.d k).toFun ((chTruncToNeg M hk).toFun x)) = (chTruncKer M).zero :=
            Subtype.ext (by dsimp only [chTruncToKer]; rw [M.dd, (f2Cast _).map_zero]; rfl)
          dsimp only [chTruncToNeg] at h0
          rw [h0, (f2Cast _).map_zero]
      · have hk1' : ¬ (k + 1 < 0) := hk1
        simp only [dif_pos hk, dif_neg hk1', F2Lin.zero]
    · have hk1 : ¬ (k + 1 < 0) := by omega
      simp only [dif_neg hk, dif_neg hk1, F2Lin.zero]

private def chTruncIncl (M : ChF2) : ChMap (chTruncLE0 M) M where
  f := fun k =>
    if hk : k < 0 then chTruncToNeg M hk
    else if hk0 : k = 0 then
      F2Lin.comp (f2Cast (congrArg M.V hk0.symm)) (F2Lin.comp (chTruncKerIncl M) (chTruncToZero M hk0))
    else F2Lin.zero (chTruncV M k) (M.V k)
  df := fun k x => by
    dsimp only [chTruncLE0] at x ⊢
    by_cases hk : k < 0
    · by_cases hk1 : k + 1 < 0
      · simp only [dif_pos hk, dif_pos hk1, F2Lin.comp, chTruncToNeg, chTruncOfNeg]
        rw [f2Cast_comp, f2Cast_rfl]
      · have hk10 : k + 1 = 0 := by omega
        simp only [dif_pos hk, dif_neg hk1, dif_pos hk10, F2Lin.comp, chTruncToNeg,
                   chTruncToZero, chTruncOfZero, chTruncKerIncl]
        have hround : ∀ u : (chTruncKer M).Carrier,
            (f2Cast (show chTruncV M (k + 1) = chTruncKer M by dsimp only [chTruncV]; rw [if_neg hk1, if_pos hk10])).toFun
              ((f2Cast (show chTruncKer M = chTruncV M (k + 1) by dsimp only [chTruncV]; rw [if_neg hk1, if_pos hk10])).toFun u) = u :=
          fun u => (f2Cast_comp _ _ u).trans (f2Cast_rfl _ u)
        rw [hround]
        dsimp only [chTruncToKer]
        rw [f2Cast_comp, f2Cast_rfl]
    · by_cases hk0 : k = 0
      · have hk1 : ¬ (k + 1 < 0) := by omega
        have hk10 : k + 1 ≠ 0 := by omega
        simp only [dif_neg hk, dif_pos hk0, dif_neg hk1, dif_neg hk10, F2Lin.comp, F2Lin.zero, chTruncKerIncl]
        have hd := f2Cast_nat_d M.d hk0.symm (by omega : (0 : Int) + 1 = k + 1) ((chTruncToZero M hk0).toFun x).1
        rw [hd, ((chTruncToZero M hk0).toFun x).2, (f2Cast _).map_zero]
      · have hk1 : ¬ (k + 1 < 0) := by omega
        have hk10 : k + 1 ≠ 0 := by omega
        simp only [dif_neg hk, dif_neg hk0, dif_neg hk1, dif_neg hk10, F2Lin.zero]
        exact (M.d k).map_zero

private theorem fieldModel_isCompact : IsCompactObj dgFieldTriang fieldModel := by
  classical
  intro I (F : I → ChF2) f
  dsimp only [dgFieldTriang] at f ⊢
  refine Quotient.inductionOn f (fun fRep => ?_)
  let z0 : ((chCoprod I F).V 0).Carrier := (fRep.f 0).toFun fieldUnit
  rcases z0.2 with ⟨l, hl⟩
  have hdz0 : ((chCoprod I F).d 0).toFun z0 = ((chCoprod I F).V 1).zero := by
    dsimp only [z0]; rw [fRep.df 0 fieldUnit]; exact (fRep.f 1).map_zero
  let Fsub : Fin l.length → ChF2 := fun k => F (l.get k)
  let Msub := chCoprod (Fin l.length) Fsub
  let w0 : (Msub.V 0).Carrier :=
    ⟨fun k => if ∀ j : Fin l.length, j.val < k.val → l.get j ≠ l.get k then z0.1 (l.get k) else ((F (l.get k)).V 0).zero,
      ⟨List.finRange l.length, fun k _ => List.mem_finRange k⟩⟩
  have hdw0 : (Msub.d 0).toFun w0 = (Msub.V 1).zero := by
    apply Subtype.ext; funext k
    show ((F (l.get k)).d 0).toFun (w0.1 k) = ((F (l.get k)).V 1).zero
    dsimp only [w0]
    by_cases hfirst : ∀ j : Fin l.length, j.val < k.val → l.get j ≠ l.get k
    · rw [if_pos hfirst]; exact congrFun (congrArg Subtype.val hdz0) (l.get k)
    · rw [if_neg hfirst]; exact ((F (l.get k)).d 0).map_zero
  let gRep : ChMap fieldModel Msub := fieldModel_mkMap w0 hdw0
  refine ⟨l, Quotient.mk _ gRep, ?_⟩
  let descExact : ChMap Msub (chCoprod I F) := chDesc (fun k : Fin l.length => chInl (l.get k))
  have hdesc_eq : dgFieldTriang.desc (fun k : Fin l.length => dgFieldTriang.inl (l.get k)) =
      Quotient.mk _ descExact := by
    symm
    apply dgFieldTriang.desc_unique
    intro k
    have hcomp : ChMap.comp descExact (chInl k) = chInl (l.get k) :=
      ChMap.ext (fun m x => by
        dsimp only [ChMap.comp, descExact, chDesc, chInl, F2Lin.comp]
        exact (Classical.choose_spec (f2Coprod_fold_add (fun j : Fin l.length => (chInl (F := F) (l.get j)).f m))).1 k x)
    exact Quotient.sound (show ChHtpy (ChMap.comp descExact (chInl k)) (chInl (l.get k)) by rw [hcomp]; exact chHtpy_refl _)
  dsimp only [dgFieldTriang] at hdesc_eq
  rw [hdesc_eq]
  have hval_eq : ((ChMap.comp descExact gRep).f 0).toFun fieldUnit = z0 := by
    have hg0 : (gRep.f 0).toFun fieldUnit = w0 := fieldModel_mkMap_unit w0 hdw0
    show (descExact.f 0).toFun ((gRep.f 0).toFun fieldUnit) = z0
    rw [hg0]
    apply Subtype.ext; funext i
    let evalI : F2Lin ((chCoprod I F).V 0) ((F i).V 0) := {
      toFun := fun s => s.1 i
      map_zero := rfl
      map_add := fun _ _ => rfl
    }
    have hfold_exists : ∃ ψ : F2Lin (Msub.V 0) ((F i).V 0),
        ∀ s : (Msub.V 0).Carrier, ψ.toFun s =
          (List.finRange l.length).foldr
            (fun k acc => ((F i).V 0).add
              (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (s.1 k)
               else ((F i).V 0).zero) acc)
            ((F i).V 0).zero := by
      refine ⟨{
        toFun := fun s =>
          (List.finRange l.length).foldr
            (fun k acc => ((F i).V 0).add
              (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (s.1 k)
               else ((F i).V 0).zero) acc)
            ((F i).V 0).zero
        map_zero := by
          have hrec : ∀ ks : List (Fin l.length),
              ks.foldr (fun k acc => ((F i).V 0).add
                (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun ((F (l.get k)).V 0).zero
                 else ((F i).V 0).zero) acc) ((F i).V 0).zero = ((F i).V 0).zero := by
            intro ks; induction ks with
            | nil => rfl
            | cons a as ih =>
              dsimp only [List.foldr]; rw [ih, ((F i).V 0).add_zero]
              by_cases hki : l.get a = i
              · rw [dif_pos hki, (f2Cast _).map_zero]
              · rw [dif_neg hki]
          exact hrec (List.finRange l.length)
        map_add := fun a b => by
          have hrec : ∀ ks : List (Fin l.length),
              ks.foldr (fun k acc => ((F i).V 0).add
                (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (((F (l.get k)).V 0).add (a.1 k) (b.1 k))
                 else ((F i).V 0).zero) acc) ((F i).V 0).zero =
              ((F i).V 0).add
                (ks.foldr (fun k acc => ((F i).V 0).add
                  (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (a.1 k)
                   else ((F i).V 0).zero) acc) ((F i).V 0).zero)
                (ks.foldr (fun k acc => ((F i).V 0).add
                  (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (b.1 k)
                   else ((F i).V 0).zero) acc) ((F i).V 0).zero) := by
            intro ks; induction ks with
            | nil => exact (((F i).V 0).add_zero _).symm
            | cons k ks ih =>
              dsimp only [List.foldr]; rw [ih]
              have hterm : (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (((F (l.get k)).V 0).add (a.1 k) (b.1 k))
                            else ((F i).V 0).zero) =
                  ((F i).V 0).add
                    (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (a.1 k) else ((F i).V 0).zero)
                    (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (b.1 k) else ((F i).V 0).zero) := by
                by_cases hki : l.get k = i
                · rw [dif_pos hki, dif_pos hki, dif_pos hki, (f2Cast _).map_add]
                · rw [dif_neg hki, dif_neg hki, dif_neg hki, ((F i).V 0).add_zero]
              rw [hterm]
              have h4 : ∀ p q r s : ((F i).V 0).Carrier,
                  ((F i).V 0).add (((F i).V 0).add p q) (((F i).V 0).add r s) =
                  ((F i).V 0).add (((F i).V 0).add p r) (((F i).V 0).add q s) := by
                intro p q r s
                rw [((F i).V 0).add_assoc, ← ((F i).V 0).add_assoc q r s,
                    ((F i).V 0).add_comm q r, ((F i).V 0).add_assoc r q s,
                    ← ((F i).V 0).add_assoc]
              exact h4 _ _ _ _
          exact hrec (List.finRange l.length)
      }, fun _ => rfl⟩
    rcases hfold_exists with ⟨foldI, hfoldI⟩
    have heval_eq : (evalI.toFun ((descExact.f 0).toFun w0)) = foldI.toFun w0 := by
      refine f2Coprod_ext (F2Lin.comp evalI (descExact.f 0)) foldI (fun k x => ?_) w0
      dsimp only [F2Lin.comp, descExact, chDesc]
      have hdesc_k : (descExact.f 0).toFun ((f2CoprodInl (F := fun j => (Fsub j).V 0) k).toFun x) =
          ((chInl (F := F) (l.get k)).f 0).toFun x :=
        (Classical.choose_spec (f2Coprod_fold_add (F := fun j => (Fsub j).V 0)
          (fun j : Fin l.length => (chInl (F := F) (l.get j)).f 0))).1 k x
      dsimp only [descExact, chDesc] at hdesc_k
      rw [hdesc_k]
      have hfI : foldI.toFun ((f2CoprodInl (F := fun j => (Fsub j).V 0) k).toFun x) =
          (List.finRange l.length).foldr
            (fun j acc => ((F i).V 0).add
              (if hji : l.get j = i then (f2Cast (congrArg (fun m => (F m).V 0) hji)).toFun
                (((f2CoprodInl (F := fun m => (Fsub m).V 0) k).toFun x).1 j)
               else ((F i).V 0).zero) acc)
            ((F i).V 0).zero := hfoldI ((f2CoprodInl (F := fun j => (Fsub j).V 0) k).toFun x)
      rw [hfI]
      have hsum_single : ∀ (ks : List (Fin l.length)),
          ks.Nodup →
          ks.foldr (fun j acc => ((F i).V 0).add
            (if hji : l.get j = i then (f2Cast (congrArg (fun m => (F m).V 0) hji)).toFun
              (((f2CoprodInl (F := fun m => (Fsub m).V 0) k).toFun x).1 j)
             else ((F i).V 0).zero) acc) ((F i).V 0).zero =
          if k ∈ ks then
            if hki : l.get k = i then (f2Cast (congrArg (fun m => (F m).V 0) hki)).toFun x else ((F i).V 0).zero
          else ((F i).V 0).zero := by
        intro ks hnd; induction ks with
        | nil => rfl
        | cons a as ih =>
          have hnd_a : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd
          dsimp only [List.foldr]; rw [ih hnd_a.2]
          by_cases hak : a = k
          · subst hak
            rw [if_pos (List.mem_cons_self), if_neg hnd_a.1, ((F i).V 0).add_zero]
            by_cases hai : l.get a = i
            · rw [dif_pos hai, dif_pos hai]
              dsimp only [f2CoprodInl]; rw [dif_pos rfl]
            · rw [dif_neg hai, dif_neg hai]
          · have hmem : (k ∈ a :: as) ↔ (k ∈ as) := by
              constructor
              · intro hm; cases hm with | head => exact absurd rfl hak | tail _ h => exact h
              · intro hm; exact List.mem_cons_of_mem a hm
            have hterm0 : (if hji : l.get a = i then (f2Cast (congrArg (fun m => (F m).V 0) hji)).toFun
              (((f2CoprodInl (F := fun m => (Fsub m).V 0) k).toFun x).1 a)
             else ((F i).V 0).zero) = ((F i).V 0).zero := by
              by_cases hai : l.get a = i
              · rw [dif_pos hai]
                dsimp only [f2CoprodInl]; rw [dif_neg hak]
                exact (f2Cast _).map_zero
              · rw [dif_neg hai]
            rw [hterm0, ((F i).V 0).zero_add]
            by_cases hkm : k ∈ as
            · rw [if_pos (hmem.mpr hkm), if_pos hkm]
            · rw [if_neg (fun hm => hkm (hmem.mp hm)), if_neg hkm]
      rw [hsum_single (List.finRange l.length) (List.nodup_finRange l.length),
          if_pos (List.mem_finRange k)]
      dsimp only [evalI, chInl, f2CoprodInl]
      by_cases hki : i = l.get k
      · subst hki; rw [dif_pos rfl, dif_pos rfl, f2Cast_rfl]
      · have hki' : l.get k ≠ i := fun h => hki h.symm
        rw [dif_neg hki, dif_neg hki']
    change evalI.toFun ((descExact.f 0).toFun w0) = z0.1 i
    rw [heval_eq, hfoldI]
    by_cases him : i ∈ l
    · have hex_min : ∃ k0 : Fin l.length, l.get k0 = i ∧
          ∀ j : Fin l.length, j.val < k0.val → l.get j ≠ i := by
        have hnat : ∀ (n : Nat), (∃ k : Fin l.length, k.val ≤ n ∧ l.get k = i) →
            ∃ k0 : Fin l.length, l.get k0 = i ∧ ∀ j : Fin l.length, j.val < k0.val → l.get j ≠ i := by
          intro n; induction n with
          | zero =>
            rintro ⟨k, hk0, hki⟩
            exact ⟨k, hki, fun j hj => by omega⟩
          | succ m ih =>
            rintro ⟨k, hkm, hki⟩
            by_cases hex : ∃ j : Fin l.length, j.val ≤ m ∧ l.get j = i
            · exact ih hex
            · refine ⟨k, hki, fun j hj hji => hex ⟨j, by omega, hji⟩⟩
        rcases List.mem_iff_get.mp him with ⟨k, hk⟩
        exact hnat k.val ⟨k, Nat.le_refl _, hk⟩
      rcases hex_min with ⟨k0, hk0, hmin⟩
      have hfold_val : ∀ (ks : List (Fin l.length)),
          ks.Nodup →
          ks.foldr (fun k acc => ((F i).V 0).add
            (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (w0.1 k)
             else ((F i).V 0).zero) acc) ((F i).V 0).zero =
          if k0 ∈ ks then z0.1 i else ((F i).V 0).zero := by
        intro ks hnd; induction ks with
        | nil => rfl
        | cons a as ih =>
          have hnd_a : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd
          dsimp only [List.foldr]; rw [ih hnd_a.2]
          by_cases hak : a = k0
          · subst hak
            rw [if_pos (List.mem_cons_self), if_neg hnd_a.1, ((F i).V 0).add_zero, dif_pos hk0]
            have hfirst : ∀ j : Fin l.length, j.val < a.val → l.get j ≠ l.get a := by
              intro j hj; rw [hk0]; exact hmin j hj
            dsimp only [w0]
            rw [if_pos hfirst]
            have hgen : ∀ (j : I) (hji : j = i),
                (f2Cast (congrArg (fun m => (F m).V 0) hji)).toFun (z0.1 j) = z0.1 i := by
              intro j hji; subst hji; rfl
            exact hgen (l.get a) hk0
          · have hmem : (k0 ∈ a :: as) ↔ (k0 ∈ as) := by
              constructor
              · intro hm; cases hm with | head => exact absurd rfl hak | tail _ h => exact h
              · intro hm; exact List.mem_cons_of_mem a hm
            have hterm0 : (if hki : l.get a = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (w0.1 a)
              else ((F i).V 0).zero) = ((F i).V 0).zero := by
              by_cases hai : l.get a = i
              · rw [dif_pos hai]
                have hnotfirst : ¬ (∀ j : Fin l.length, j.val < a.val → l.get j ≠ l.get a) := by
                  intro hfirst
                  have hlt : k0.val < a.val := by
                    by_cases hle : a.val < k0.val
                    · exact absurd hai (hmin a hle)
                    · have hne : a.val ≠ k0.val := fun h => hak (Fin.ext h)
                      omega
                  exact hfirst k0 hlt (hk0.trans hai.symm)
                dsimp only [w0]
                rw [if_neg hnotfirst, (f2Cast _).map_zero]
              · rw [dif_neg hai]
            rw [hterm0, ((F i).V 0).zero_add]
            by_cases hkm : k0 ∈ as
            · rw [if_pos (hmem.mpr hkm), if_pos hkm]
            · rw [if_neg (fun hm => hkm (hmem.mp hm)), if_neg hkm]
      rw [hfold_val (List.finRange l.length) (List.nodup_finRange l.length),
          if_pos (List.mem_finRange k0)]
    · have hz0i : z0.1 i = ((F i).V 0).zero := Classical.byContradiction (fun hne => him (hl i hne))
      rw [hz0i]
      have hfold_zero : ∀ ks : List (Fin l.length),
          ks.foldr (fun k acc => ((F i).V 0).add
            (if hki : l.get k = i then (f2Cast (congrArg (fun j => (F j).V 0) hki)).toFun (w0.1 k)
             else ((F i).V 0).zero) acc) ((F i).V 0).zero = ((F i).V 0).zero := by
        intro ks; induction ks with
        | nil => rfl
        | cons a as ih =>
          dsimp only [List.foldr]; rw [ih, ((F i).V 0).add_zero]
          have hne : l.get a ≠ i := fun h => him (h ▸ List.get_mem l a)
          rw [dif_neg hne]
      exact hfold_zero (List.finRange l.length)
  have hdiff_zero : Quotient.mk (chSetoid fieldModel (chCoprod I F))
      (ChMap.add (ChMap.comp descExact gRep) fRep) =
      Quotient.mk (chSetoid fieldModel (chCoprod I F)) (ChMap.zero fieldModel (chCoprod I F)) := by
    refine Quotient.sound ⟨fun k => F2Lin.zero (fieldModel.V (k + 1)) ((chCoprod I F).V k), fun k x => ?_⟩
    dsimp only [ChMap.add, ChMap.zero, F2Lin.add, F2Lin.zero]
    rw [((chCoprod I F).V (k + 1)).add_zero, ((chCoprod I F).d k).map_zero,
        ((chCoprod I F).V (k + 1)).add_zero]
    let x' : (fieldV (k + 1)).Carrier := x
    by_cases hk : k + 1 = 0
    · have hx : x' = (fieldOfBool hk).toFun ((fieldToBool hk).toFun x') := by
        dsimp only [fieldOfBool, fieldToBool]
        rw [f2Cast_comp, f2Cast_rfl]
      cases hb : (fieldToBool hk).toFun x'
      · rw [hb] at hx
        have hx0 : x = (fieldModel.V (k + 1)).zero := by
          change x' = (fieldV (k + 1)).zero; rw [hx]; exact (fieldOfBool hk).map_zero
        have hdg0 : ((ChMap.comp descExact gRep).f (k + 1)).toFun (fieldModel.V (k + 1)).zero =
            ((chCoprod I F).V (k + 1)).zero := ((ChMap.comp descExact gRep).f (k + 1)).map_zero
        have hfr0 : (fRep.f (k + 1)).toFun (fieldModel.V (k + 1)).zero =
            ((chCoprod I F).V (k + 1)).zero := (fRep.f (k + 1)).map_zero
        rw [hx0, hdg0, hfr0, ((chCoprod I F).V (k + 1)).add_zero]
      · rw [hb] at hx
        have hx1 : x = (f2Cast (congrArg fieldModel.V hk.symm)).toFun fieldUnit := by
          change x' = (f2Cast (congrArg fieldV hk.symm)).toFun fieldUnit; rw [hx]; rfl
        rw [hx1, f2Cast_nat (ChMap.comp descExact gRep).f hk.symm fieldUnit,
            f2Cast_nat fRep.f hk.symm fieldUnit, hval_eq]
        exact ((chCoprod I F).V (k + 1)).add_self _
    · have hx0 : x = (fieldModel.V (k + 1)).zero := by
        have h1 : (f2Cast (show F2Vec.punit = fieldModel.V (k + 1) by dsimp only [fieldModel, fieldV]; rw [if_neg hk])).toFun
          ((f2Cast (show fieldModel.V (k + 1) = F2Vec.punit by dsimp only [fieldModel, fieldV]; rw [if_neg hk])).toFun x) = x := by
          rw [f2Cast_comp, f2Cast_rfl]
        rw [← h1]
        have hp : (f2Cast (show fieldModel.V (k + 1) = F2Vec.punit by dsimp only [fieldModel, fieldV]; rw [if_neg hk])).toFun x = PUnit.unit := rfl
        rw [hp]; exact (f2Cast _).map_zero
      have hdg0 : ((ChMap.comp descExact gRep).f (k + 1)).toFun (fieldModel.V (k + 1)).zero =
          ((chCoprod I F).V (k + 1)).zero := ((ChMap.comp descExact gRep).f (k + 1)).map_zero
      have hfr0 : (fRep.f (k + 1)).toFun (fieldModel.V (k + 1)).zero =
          ((chCoprod I F).V (k + 1)).zero := (fRep.f (k + 1)).map_zero
      rw [hx0, hdg0, hfr0, ((chCoprod I F).V (k + 1)).add_zero]
  rcases Quotient.exact hdiff_zero with ⟨h0, hh0⟩
  refine Quotient.sound ⟨h0, fun k x => ?_⟩
  have h := hh0 k x
  dsimp only [ChMap.add, ChMap.zero, F2Lin.add, F2Lin.zero] at h
  rw [((chCoprod I F).V (k + 1)).add_zero] at h
  exact h

private theorem fieldModel_isSilting : IsSilting dgFieldTriang fieldModel := by
  have hperp_char : ∀ (M : ChF2) (i : Int),
      (∀ f : ChHom fieldModel (chShift i M), f = Quotient.mk _ (ChMap.zero fieldModel (chShift i M))) ↔
      (∀ z : (M.V i).Carrier, (M.d i).toFun z = (M.V (i + 1)).zero →
        ∃ y : (M.V (i - 1)).Carrier, (M.d (i - 1)).toFun y =
          (f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun z) := by
    intro M i
    rw [fieldModel_hom_zero_iff (chShift i M)]
    constructor
    · intro h z hz
      let z' : ((chShift i M).V 0).Carrier := (f2Cast (congrArg M.V (by omega : i = 0 + i))).toFun z
      have hz' : ((chShift i M).d 0).toFun z' = ((chShift i M).V 1).zero := by
        dsimp only [chShift, z', F2Lin.comp]
        have hd := f2Cast_nat_d M.d (by omega : i = 0 + i) (by omega : i + 1 = 0 + i + 1) z
        rw [hd, hz, (f2Cast _).map_zero, (f2Cast _).map_zero]; rfl
      rcases h z' hz' with ⟨y, hy⟩
      refine ⟨(f2Cast (congrArg M.V (by omega : -1 + i = i - 1))).toFun y, ?_⟩
      dsimp only [chShift, z', F2Lin.comp] at y hy ⊢
      change (f2Cast (congrArg M.V (by omega : -1 + i + 1 = -1 + 1 + i))).toFun ((M.d (-1 + i)).toFun y) =
        (f2Cast (congrArg M.V (by omega : 0 + i = -1 + 1 + i))).toFun
          ((f2Cast (congrArg M.V (by omega : i = 0 + i))).toFun z) at hy
      have hd := f2Cast_nat_d M.d (by omega : -1 + i = i - 1) (by omega : -1 + i + 1 = i - 1 + 1) y
      rw [hd]
      have hhy := congrArg (f2Cast (congrArg M.V (by omega : -1 + 1 + i = i - 1 + 1))).toFun hy
      rw [f2Cast_comp, f2Cast_comp, f2Cast_comp] at hhy
      exact hhy
    · intro h z hz
      dsimp only [chShift, F2Lin.comp] at z hz
      let z' : (M.V i).Carrier := (f2Cast (congrArg M.V (by omega : 0 + i = i))).toFun z
      have hz' : (M.d i).toFun z' = (M.V (i + 1)).zero := by
        dsimp only [z']
        have hd := f2Cast_nat_d M.d (by omega : 0 + i = i) (by omega : 0 + i + 1 = i + 1) z
        rw [hd]
        have hhz := congrArg (f2Cast (congrArg M.V (by omega : 1 + i = i + 1))).toFun hz
        rw [f2Cast_comp, (f2Cast _).map_zero] at hhz
        exact hhz
      rcases h z' hz' with ⟨y, hy⟩
      refine ⟨(f2Cast (congrArg M.V (by omega : i - 1 = -1 + i))).toFun y, ?_⟩
      dsimp only [chShift, F2Lin.comp]
      have hd := f2Cast_nat_d M.d (by omega : i - 1 = -1 + i) (by omega : i - 1 + 1 = -1 + i + 1) y
      rw [hd, hy]
      dsimp only [z']
      rw [f2Cast_comp, f2Cast_comp, f2Cast_comp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM i hi f
    have hgt : i + 1 > 0 := by omega
    let g := dgFieldTriang.comp (dgFieldTriang.shiftAddFwd i 1 M) f
    have hg0 := hM (i + 1) hgt g
    calc f = dgFieldTriang.comp (dgFieldTriang.id _) f := (dgFieldTriang.id_comp f).symm
      _ = dgFieldTriang.comp (dgFieldTriang.comp (dgFieldTriang.shiftAddInv i 1 M) (dgFieldTriang.shiftAddFwd i 1 M)) f := by
            rw [dgFieldTriang.shiftAdd_left]
      _ = dgFieldTriang.comp (dgFieldTriang.shiftAddInv i 1 M) g := dgFieldTriang.comp_assoc _ _ _
      _ = dgFieldTriang.zero _ _ := by rw [hg0]; exact dgFieldTriang.comp_zero _
  · intro M hM i hi f
    have hle : i + (-1) ≤ 0 := by omega
    let g := dgFieldTriang.comp (dgFieldTriang.shiftAddFwd i (-1) M) f
    have hg0 := hM (i + (-1)) hle g
    calc f = dgFieldTriang.comp (dgFieldTriang.id _) f := (dgFieldTriang.id_comp f).symm
      _ = dgFieldTriang.comp (dgFieldTriang.comp (dgFieldTriang.shiftAddInv i (-1) M) (dgFieldTriang.shiftAddFwd i (-1) M)) f := by
            rw [dgFieldTriang.shiftAdd_left]
      _ = dgFieldTriang.comp (dgFieldTriang.shiftAddInv i (-1) M) g := dgFieldTriang.comp_assoc _ _ _
      _ = dgFieldTriang.zero _ _ := by rw [hg0]; exact dgFieldTriang.comp_zero _
  · intro (M : ChF2) (N : ChF2) hM hN f
    refine Quotient.inductionOn f (fun fRep => Quotient.sound ?_)
    have hHM : ∀ k : Int, k > 0 → ∀ z : (M.V k).Carrier, (M.d k).toFun z = (M.V (k + 1)).zero →
        ∃ y : (M.V (k - 1)).Carrier, (M.d (k - 1)).toFun y =
          (f2Cast (congrArg M.V (by omega : k = k - 1 + 1))).toFun z :=
      fun k hk => (hperp_char M k).mp (hM k hk)
    have hHN : ∀ k : Int, k ≤ 0 → ∀ z : (N.V k).Carrier, (N.d k).toFun z = (N.V (k + 1)).zero →
        ∃ y : (N.V (k - 1)).Carrier, (N.d (k - 1)).toFun y =
          (f2Cast (congrArg N.V (by omega : k = k - 1 + 1))).toFun z :=
      fun k hk => (hperp_char N k).mp (hN k hk)
    have hH0_f : ∀ k x, (M.d (k + 1)).toFun x = (M.V (k + 1 + 1)).zero →
        ∃ y : (N.V k).Carrier, (N.d k).toFun y = (fRep.f (k + 1)).toFun x := by
      intro k x hx
      by_cases hk : k + 1 ≤ 0
      · have hdz : (N.d (k + 1)).toFun ((fRep.f (k + 1)).toFun x) = (N.V (k + 1 + 1)).zero := by
          rw [fRep.df, hx, (fRep.f (k + 1 + 1)).map_zero]
        rcases hHN (k + 1) hk ((fRep.f (k + 1)).toFun x) hdz with ⟨y, hy⟩
        refine ⟨(f2Cast (congrArg N.V (by omega : k + 1 - 1 = k))).toFun y, ?_⟩
        have hd := f2Cast_nat_d N.d (by omega : k + 1 - 1 = k) (by omega : k + 1 - 1 + 1 = k + 1) y
        rw [hd, hy, f2Cast_comp, f2Cast_rfl]
      · have hgt : k + 1 > 0 := by omega
        rcases hHM (k + 1) hgt x hx with ⟨y, hy⟩
        refine ⟨(fRep.f k).toFun ((f2Cast (congrArg M.V (by omega : k + 1 - 1 = k))).toFun y), ?_⟩
        rw [fRep.df]
        have hd := f2Cast_nat_d M.d (by omega : k + 1 - 1 = k) (by omega : k + 1 - 1 + 1 = k + 1) y
        rw [hd, hy, f2Cast_comp, f2Cast_rfl]
    rcases f2_cochain_null_htpy M.d M.dd N.d fRep.f fRep.df hH0_f with ⟨h0, hh0⟩
    refine ⟨h0, fun k x => ?_⟩
    show (N.V (k + 1)).add ((fRep.f (k + 1)).toFun x) (N.V (k + 1)).zero = _
    rw [(N.V (k + 1)).add_zero, hh0 k x]
  · intro (M : ChF2)
    refine ⟨chTruncLE0 M, chCone (chTruncIncl M), ?_, ?_,
      Quotient.mk _ (chTruncIncl M), Quotient.mk _ (chConeInl (chTruncIncl M)),
      Quotient.mk _ (chConeProj (chTruncIncl M)), chCone_dist (chTruncIncl M)⟩
    · intro i hi
      dsimp only [Perp, dgFieldTriang]
      rw [hperp_char (chTruncLE0 M) i]
      intro z _
      have hi1 : ¬ i < 0 := by omega
      have hi0 : i ≠ 0 := by omega
      refine ⟨((chTruncLE0 M).V (i - 1)).zero, ?_⟩
      rw [((chTruncLE0 M).d (i - 1)).map_zero]
      have hz0 : z = ((chTruncLE0 M).V i).zero := by
        have h1 : (f2Cast (show F2Vec.punit = (chTruncLE0 M).V i by
            dsimp only [chTruncLE0, chTruncV]; rw [if_neg hi1, if_neg hi0])).toFun
          ((f2Cast (show (chTruncLE0 M).V i = F2Vec.punit by
            dsimp only [chTruncLE0, chTruncV]; rw [if_neg hi1, if_neg hi0])).toFun z) = z := by
          rw [f2Cast_comp, f2Cast_rfl]
        rw [← h1]
        have hp : (f2Cast (show (chTruncLE0 M).V i = F2Vec.punit by
            dsimp only [chTruncLE0, chTruncV]; rw [if_neg hi1, if_neg hi0])).toFun z = PUnit.unit := rfl
        rw [hp]
        exact (f2Cast _).map_zero
      rw [hz0, (f2Cast _).map_zero]
    · intro i hi
      dsimp only [Perp, dgFieldTriang]
      rw [hperp_char (chCone (chTruncIncl M)) i]
      intro p hp
      have hp2 : (M.V (i + 1)).add (((chTruncIncl M).f (i + 1)).toFun p.1) ((M.d i).toFun p.2) = (M.V (i + 1)).zero :=
        congrArg Prod.snd hp
      by_cases hi0 : i < 0
      · have hpi0 : i - 1 + 1 < 0 := by omega
        let q1 : ((chTruncLE0 M).V (i - 1 + 1)).Carrier :=
          (chTruncOfNeg M hpi0).toFun ((f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun p.2)
        refine ⟨(q1, (M.V (i - 1)).zero), ?_⟩
        have hcast_prod : ∀ (x : ((chCone (chTruncIncl M)).V i).Carrier),
            (f2Cast (congrArg (chCone (chTruncIncl M)).V (by omega : i = i - 1 + 1))).toFun x =
            ((f2Cast (congrArg (chTruncLE0 M).V (by omega : i + 1 = i - 1 + 1 + 1))).toFun x.1,
             (f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun x.2) := by
          intro x
          have hgen : ∀ (a b : Int) (hab : a = b) (x' : ((chCone (chTruncIncl M)).V a).Carrier),
              (f2Cast (congrArg (chCone (chTruncIncl M)).V hab)).toFun x' =
              ((f2Cast (congrArg (chTruncLE0 M).V (by omega : a + 1 = b + 1))).toFun x'.1,
               (f2Cast (congrArg M.V hab)).toFun x'.2) := by
            intro a b hab x'; subst hab; exact Prod.ext rfl rfl
          exact hgen i (i - 1 + 1) (by omega) x
        rw [hcast_prod p]
        apply Prod.ext
        · have h1 : ((chTruncIncl M).f (i + 1)).toFun p.1 = (M.d i).toFun p.2 :=
            ((M.V (i + 1)).add_eq_zero_iff _ _).mp hp2
          dsimp only [chCone, chTruncLE0, q1]
          by_cases hi1 : i + 1 < 0
          · have hpi1 : i - 1 + 1 + 1 < 0 := by omega
            simp only [dif_pos hpi0, dif_pos hpi1, F2Lin.comp, chTruncToNeg, chTruncOfNeg]
            rw [f2Cast_comp, f2Cast_rfl]
            have hd := f2Cast_nat_d M.d (by omega : i = i - 1 + 1) (by omega : i + 1 = i - 1 + 1 + 1) p.2
            rw [hd, ← h1]
            dsimp only [chTruncIncl, chTruncLE0]
            rw [dif_pos hi1]
            dsimp only [chTruncToNeg]
            rw [f2Cast_comp, f2Cast_comp]
          · have hi10 : i + 1 = 0 := by omega
            have hpi1 : ¬ i - 1 + 1 + 1 < 0 := by omega
            simp only [dif_pos hpi0, dif_neg hpi1, F2Lin.comp, chTruncToNeg, chTruncOfNeg, chTruncOfZero]
            rw [f2Cast_comp, f2Cast_rfl]
            have hker : (chTruncToKer M (by omega : i - 1 + 1 + 1 = 0)).toFun
                ((f2Cast (congrArg M.V (by omega : i = i - 1 + 1))).toFun p.2) =
                (chTruncToZero M hi10).toFun p.1 := Subtype.ext (by
              dsimp only [chTruncToKer]
              have hd := f2Cast_nat_d M.d (by omega : i = i - 1 + 1) (by omega : i + 1 = i - 1 + 1 + 1) p.2
              rw [hd, f2Cast_comp, ← h1]
              dsimp only [chTruncIncl, chTruncLE0]
              rw [dif_neg hi1, dif_pos hi10]
              dsimp only [F2Lin.comp, chTruncKerIncl]
              rw [f2Cast_comp, f2Cast_rfl])
            rw [hker]
            dsimp only [chTruncToZero, chTruncLE0]
            rw [f2Cast_comp]
        · dsimp only [chCone, chTruncIncl, chTruncLE0, q1]
          rw [(M.d (i - 1)).map_zero, (M.V (i - 1 + 1)).add_zero, dif_pos hpi0]
          dsimp only [chTruncToNeg, chTruncOfNeg]
          rw [f2Cast_comp, f2Cast_rfl]
      · have hi_eq : i = 0 := by omega
        subst hi_eq
        have h1 : ¬ ((0 : Int) + 1 < 0) := by omega
        have h2 : (0 : Int) + 1 ≠ 0 := by omega
        have hlt0 : ¬ ((0 : Int) - 1 + 1 < 0) := by omega
        have heq0 : (0 : Int) - 1 + 1 = 0 := by omega
        have hp2_0 : (M.d 0).toFun p.2 = (M.V (0 + 1)).zero := by
          have hf0 : ((chTruncIncl M).f (0 + 1)).toFun p.1 = (M.V (0 + 1)).zero := by
            dsimp only [chTruncIncl, chTruncLE0]
            rw [dif_neg h1, dif_neg h2]; rfl
          rw [hf0, (M.V (0 + 1)).zero_add] at hp2; exact hp2
        let q1 : (chTruncV M ((0 : Int) - 1 + 1)).Carrier :=
          (chTruncOfZero M heq0).toFun ⟨p.2, hp2_0⟩
        refine ⟨(q1, (M.V ((0 : Int) - 1)).zero), ?_⟩
        have hcast_prod : ∀ (x : ((chCone (chTruncIncl M)).V 0).Carrier),
            (f2Cast (congrArg (chCone (chTruncIncl M)).V (by omega : (0 : Int) = 0 - 1 + 1))).toFun x =
            ((f2Cast (congrArg (chTruncLE0 M).V (by omega : (0 : Int) + 1 = 0 - 1 + 1 + 1))).toFun x.1,
             (f2Cast (congrArg M.V (by omega : (0 : Int) = 0 - 1 + 1))).toFun x.2) := by
          intro x
          have hgen : ∀ (a b : Int) (hab : a = b) (x' : ((chCone (chTruncIncl M)).V a).Carrier),
              (f2Cast (congrArg (chCone (chTruncIncl M)).V hab)).toFun x' =
              ((f2Cast (congrArg (chTruncLE0 M).V (by omega : a + 1 = b + 1))).toFun x'.1,
               (f2Cast (congrArg M.V hab)).toFun x'.2) := by
            intro a b hab x'; subst hab; exact Prod.ext rfl rfl
          exact hgen 0 ((0 : Int) - 1 + 1) (by omega) x
        rw [hcast_prod p]
        apply Prod.ext
        · dsimp only [chCone, chTruncLE0]
          rw [dif_neg hlt0]
          have hp10 : p.1 = (chTruncV M (0 + 1)).zero := by
            let p1 : (chTruncV M (0 + 1)).Carrier := p.1
            have h1' : (f2Cast (show F2Vec.punit = chTruncV M (0 + 1) by
                dsimp only [chTruncV]; rw [if_neg h1, if_neg h2])).toFun
              ((f2Cast (show chTruncV M (0 + 1) = F2Vec.punit by
                dsimp only [chTruncV]; rw [if_neg h1, if_neg h2])).toFun p1) = p1 := by
              rw [f2Cast_comp, f2Cast_rfl]
            change p1 = (chTruncV M (0 + 1)).zero
            rw [← h1']
            have hp' : (f2Cast (show chTruncV M (0 + 1) = F2Vec.punit by
                dsimp only [chTruncV]; rw [if_neg h1, if_neg h2])).toFun p1 = PUnit.unit := rfl
            rw [hp']; exact (f2Cast _).map_zero
          change (F2Lin.zero (chTruncV M (0 - 1 + 1)) (chTruncV M (0 - 1 + 1 + 1))).toFun q1 =
            (f2Cast (congrArg (chTruncV M) (by omega : (0 : Int) + 1 = 0 - 1 + 1 + 1))).toFun p.1
          rw [hp10, (f2Cast _).map_zero]; rfl
        · dsimp only [chCone, chTruncIncl, chTruncLE0, q1]
          rw [(M.d ((0 : Int) - 1)).map_zero, (M.V ((0 : Int) - 1 + 1)).add_zero,
              dif_neg hlt0, dif_pos heq0]
          dsimp only [F2Lin.comp, chTruncKerIncl, chTruncToZero, chTruncOfZero]
          have hround : (f2Cast (show chTruncV M ((0 : Int) - 1 + 1) = chTruncKer M by
              dsimp only [chTruncV]; rw [if_neg hlt0, if_pos heq0])).toFun
            ((f2Cast (show chTruncKer M = chTruncV M ((0 : Int) - 1 + 1) by
              dsimp only [chTruncV]; rw [if_neg hlt0, if_pos heq0])).toFun ⟨p.2, hp2_0⟩) = ⟨p.2, hp2_0⟩ :=
            (f2Cast_comp _ _ _).trans (f2Cast_rfl _ _)
          rw [hround]

private theorem fieldModel_isTilting : IsTilting dgFieldTriang fieldModel := by
  rw [compact_silting_tilting_iff dgFieldTriang fieldModel fieldModel_isCompact fieldModel_isSilting]
  intro i hi
  dsimp only [dgFieldTriang]
  rw [fieldModel_hom_zero_iff (chShift i fieldModel)]
  intro z _
  refine ⟨((chShift i fieldModel).V (-1)).zero, ?_⟩
  rw [((chShift i fieldModel).d (-1)).map_zero]
  have hi0 : (0 : Int) + i ≠ 0 := by omega
  have hz0 : z = ((chShift i fieldModel).V 0).zero := by
    have h1 : (f2Cast (show F2Vec.punit = (chShift i fieldModel).V 0 by
        dsimp only [chShift, fieldModel, fieldV]; rw [if_neg hi0])).toFun
      ((f2Cast (show (chShift i fieldModel).V 0 = F2Vec.punit by
        dsimp only [chShift, fieldModel, fieldV]; rw [if_neg hi0])).toFun z) = z := by
      rw [f2Cast_comp, f2Cast_rfl]
    rw [← h1]
    have hp : (f2Cast (show (chShift i fieldModel).V 0 = F2Vec.punit by
        dsimp only [chShift, fieldModel, fieldV]; rw [if_neg hi0])).toFun z = PUnit.unit := rfl
    rw [hp]; exact (f2Cast _).map_zero
  rw [hz0, (f2Cast _).map_zero]

private theorem fieldModel_nonzero :
    ∃ f : dgFieldTriang.Hom fieldModel fieldModel,
      f ≠ dgFieldTriang.zero fieldModel fieldModel := by
  refine ⟨dgFieldTriang.id fieldModel, ?_⟩
  intro h
  rcases Quotient.exact h with ⟨h0, hh0⟩
  have hneg := hh0 (-1) ((f2Cast (congrArg fieldV (by omega : (0 : Int) = -1 + 1))).toFun fieldUnit)
  dsimp only [ChMap.id, ChMap.zero, F2Lin.id, F2Lin.zero, fieldModel] at hneg
  have h0z : (h0 (-1 + 1)).toFun (fieldV (-1 + 1 + 1)).zero = (fieldV (-1 + 1)).zero := (h0 (-1 + 1)).map_zero
  rw [(fieldV (-1 + 1)).add_zero, h0z, (fieldV (-1 + 1)).add_zero] at hneg
  have hfalse : (true : Bool) = false := by
    have hev := congrArg (fieldToBool (by omega : (-1 : Int) + 1 = 0)).toFun hneg
    dsimp only [fieldToBool] at hev
    rw [f2Cast_comp, f2Cast_rfl, (f2Cast _).map_zero] at hev
    exact hev
  exact Bool.noConfusion hfalse
end OMA.P_mo_395011

theorem OMA.solution : type_of% @OMA.S_mo_395011.main :=
  ⟨OMA.P_mo_395011.silting_self_perp_pos,
   OMA.P_mo_395011.compact_silting_tilting_iff,
   OMA.P_mo_395011.heart_eq_perp_ne_zero,
   ⟨OMA.P_mo_395011.dgPolyTriang, OMA.P_mo_395011.sphereModel,
     OMA.P_mo_395011.sphereModel_isCompact, OMA.P_mo_395011.sphereModel_isSilting,
     OMA.P_mo_395011.sphereModel_not_isTilting⟩,
   ⟨OMA.P_mo_395011.dgFieldTriang, OMA.P_mo_395011.fieldModel,
     OMA.P_mo_395011.fieldModel_isCompact, OMA.P_mo_395011.fieldModel_isSilting,
     OMA.P_mo_395011.fieldModel_isTilting, OMA.P_mo_395011.fieldModel_nonzero⟩⟩
