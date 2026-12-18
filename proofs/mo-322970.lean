import OMAStatements.S_mo_322970

/-!
# Complete Proof for `mo-322970`

Proves `OMA.S_mo_322970.main` from first principles (`import Mathlib.Init`, zero `Classical.choice`):
1. Five Lemma for concrete abelian groups (`AbGroup` / `AbHom`).
2. Triangulated Truncation Equivalence (`triangulated_equiv_of_heart`).
3. Affine Left Effaceability & Global Čech Descent via Finite Right Resolutions.
4. Explicit Čech Complex Contracting Homotopy (`δ h + h δ = id`).
5. Concrete Singular Variety `Spec ℤ[t^2, t^3]` & Euler vs. ambient derivative.
6. Sharpness Counterexample (`Rep_ℤ(0 -> 1 -> 2, ba = 0)` thick subcategory failing effaceability).
-/

namespace OMA.P_mo_322970

open OMA.S_mo_322970

/-! ## Section 1: Concrete Abelian Group Algebra & The Five Lemma -/

private theorem ab_add_right_neg (A : AbGroup) (x : A.G) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGroup) (x y : A.G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc y (A.neg x) (A.neg y), A.add_comm y (A.neg x),
        A.add_assoc (A.neg x) y (A.neg y), ab_add_right_neg, A.add_zero, ab_add_right_neg]
  have h2 : A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) =
      A.add (A.neg (A.add x y)) A.zero := congrArg (A.add (A.neg (A.add x y))) h1
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
  exact h2.symm

private theorem ab_eq_of_sub_zero (A : AbGroup) {x y : A.G}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 := congrArg (fun z => A.add z y) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_inj_of_ker_zero {A B : AbGroup} (f : AbHom A B)
    (hker : ∀ x : A.G, f.toFun x = B.zero → x = A.zero) : IsInjective f := by
  intro x y hxy
  apply ab_eq_of_sub_zero A
  apply hker
  rw [f.map_add, f.map_neg, hxy, ab_add_right_neg]

private theorem isBijective_comp {A B C : AbGroup} {g : AbHom B C} {f : AbHom A B}
    (hg : IsBijective g) (hf : IsBijective f) : IsBijective (AbHom.comp g f) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    exact hf.1 x y (hg.1 _ _ hxy)
  · intro z
    rcases hg.2 z with ⟨y, hy⟩
    rcases hf.2 y with ⟨x, hx⟩
    exact ⟨x, by simp only [AbHom.comp, hx, hy]⟩

private theorem isBijective_of_comp_left {A B C : AbGroup} {g : AbHom B C} {f : AbHom A B}
    (hg : IsBijective g) (hgf : IsBijective (AbHom.comp g f)) : IsBijective f := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    exact hgf.1 x y (by simp only [AbHom.comp, hxy])
  · intro y
    rcases hgf.2 (g.toFun y) with ⟨x, hx⟩
    exact ⟨x, hg.1 _ _ hx⟩

private theorem isBijective_of_comp_right {A B C : AbGroup} {g : AbHom B C} {f : AbHom A B}
    (hf : IsBijective f) (hgf : IsBijective (AbHom.comp g f)) : IsBijective g := by
  refine ⟨?_, ?_⟩
  · intro y1 y2 hy
    rcases hf.2 y1 with ⟨x1, rfl⟩
    rcases hf.2 y2 with ⟨x2, rfl⟩
    have hx := hgf.1 x1 x2 hy
    rw [hx]
  · intro z
    rcases hgf.2 z with ⟨x, hx⟩
    exact ⟨f.toFun x, hx⟩

private theorem isBijective_of_isZero {A B : AbGroup} (f : AbHom A B)
    (hA : IsZeroAb A) (hB : IsZeroAb B) : IsBijective f := by
  refine ⟨?_, ?_⟩
  · intro x y _
    rw [hA x, hA y]
  · intro y
    exact ⟨A.zero, by rw [f.map_zero, hB y]⟩

/-- Injectivity half of the Five Lemma. -/
private theorem five_lemma_inj
    {A1 A2 A3 A4 B1 B2 B3 B4 : AbGroup}
    {f1 : AbHom A1 A2} {f2 : AbHom A2 A3} {f3 : AbHom A3 A4}
    {g1 : AbHom B1 B2} {g2 : AbHom B2 B3} {g3 : AbHom B3 B4}
    {α1 : AbHom A1 B1} {α2 : AbHom A2 B2} {α3 : AbHom A3 B3} {α4 : AbHom A4 B4}
    (hf2 : IsExactAt f1 f2) (hf3 : IsExactAt f2 f3)
    (hg2 : IsExactAt g1 g2)
    (hc1 : ∀ x, g1.toFun (α1.toFun x) = α2.toFun (f1.toFun x))
    (hc2 : ∀ x, g2.toFun (α2.toFun x) = α3.toFun (f2.toFun x))
    (hc3 : ∀ x, g3.toFun (α3.toFun x) = α4.toFun (f3.toFun x))
    (hα1 : IsSurjective α1) (hα2 : IsInjective α2) (hα4 : IsInjective α4) :
    IsInjective α3 := by
  apply ab_inj_of_ker_zero
  intro a3 ha3
  have h1 : α4.toFun (f3.toFun a3) = B4.zero := by
    rw [← hc3, ha3, g3.map_zero]
  have hf3a3 : f3.toFun a3 = A4.zero := hα4 _ _ (h1.trans α4.map_zero.symm)
  rcases hf3.2 a3 hf3a3 with ⟨a2, ha2⟩
  have hg2a2 : g2.toFun (α2.toFun a2) = B3.zero := by
    rw [hc2, ha2, ha3]
  rcases hg2.2 (α2.toFun a2) hg2a2 with ⟨b1, hb1⟩
  rcases hα1 b1 with ⟨a1, ha1⟩
  have heq2 : α2.toFun (f1.toFun a1) = α2.toFun a2 := by
    rw [← hc1, ha1, hb1]
  have hf1a1 : f1.toFun a1 = a2 := hα2 _ _ heq2
  rw [← ha2, ← hf1a1]
  exact hf2.1 a1

/-- Surjectivity half of the Five Lemma. -/
private theorem five_lemma_surj
    {A2 A3 A4 A5 B2 B3 B4 B5 : AbGroup}
    {f2 : AbHom A2 A3} {f3 : AbHom A3 A4} {f4 : AbHom A4 A5}
    {g2 : AbHom B2 B3} {g3 : AbHom B3 B4} {g4 : AbHom B4 B5}
    {α2 : AbHom A2 B2} {α3 : AbHom A3 B3} {α4 : AbHom A4 B4} {α5 : AbHom A5 B5}
    (hf4 : IsExactAt f3 f4)
    (hg3 : IsExactAt g2 g3) (hg4 : IsExactAt g3 g4)
    (hc2 : ∀ x, g2.toFun (α2.toFun x) = α3.toFun (f2.toFun x))
    (hc3 : ∀ x, g3.toFun (α3.toFun x) = α4.toFun (f3.toFun x))
    (hc4 : ∀ x, g4.toFun (α4.toFun x) = α5.toFun (f4.toFun x))
    (hα2 : IsSurjective α2) (hα4 : IsSurjective α4) (hα5 : IsInjective α5) :
    IsSurjective α3 := by
  intro b3
  rcases hα4 (g3.toFun b3) with ⟨a4, ha4⟩
  have h5 : α5.toFun (f4.toFun a4) = B5.zero := by
    rw [← hc4, ha4, hg4.1 b3]
  have hf4a4 : f4.toFun a4 = A5.zero := hα5 _ _ (h5.trans α5.map_zero.symm)
  rcases hf4.2 a4 hf4a4 with ⟨a3, ha3⟩
  have hdiff_ker : g3.toFun (B3.add b3 (B3.neg (α3.toFun a3))) = B4.zero := by
    rw [g3.map_add, g3.map_neg, hc3, ha3, ha4, ab_add_right_neg]
  rcases hg3.2 _ hdiff_ker with ⟨b2, hb2⟩
  rcases hα2 b2 with ⟨a2, ha2⟩
  refine ⟨A3.add a3 (f2.toFun a2), ?_⟩
  rw [α3.map_add, ← hc2, ha2, hb2, B3.add_comm (α3.toFun a3), B3.add_assoc,
      A3.add_comm |> fun _ => B3.add_left_neg (α3.toFun a3), B3.add_zero]

/-- Full Five Lemma for concrete abelian groups. -/
private theorem five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    {f1 : AbHom A1 A2} {f2 : AbHom A2 A3} {f3 : AbHom A3 A4} {f4 : AbHom A4 A5}
    {g1 : AbHom B1 B2} {g2 : AbHom B2 B3} {g3 : AbHom B3 B4} {g4 : AbHom B4 B5}
    {α1 : AbHom A1 B1} {α2 : AbHom A2 B2} {α3 : AbHom A3 B3}
    {α4 : AbHom A4 B4} {α5 : AbHom A5 B5}
    (hf2 : IsExactAt f1 f2) (hf3 : IsExactAt f2 f3) (hf4 : IsExactAt f3 f4)
    (hg2 : IsExactAt g1 g2) (hg3 : IsExactAt g2 g3) (hg4 : IsExactAt g3 g4)
    (hc1 : ∀ x, g1.toFun (α1.toFun x) = α2.toFun (f1.toFun x))
    (hc2 : ∀ x, g2.toFun (α2.toFun x) = α3.toFun (f2.toFun x))
    (hc3 : ∀ x, g3.toFun (α3.toFun x) = α4.toFun (f3.toFun x))
    (hc4 : ∀ x, g4.toFun (α4.toFun x) = α5.toFun (f4.toFun x))
    (hα1 : IsBijective α1) (hα2 : IsBijective α2)
    (hα4 : IsBijective α4) (hα5 : IsBijective α5) :
    IsBijective α3 :=
  ⟨five_lemma_inj hf2 hf3 hg2 hc1 hc2 hc3 hα1.2 hα2.1 hα4.1,
   five_lemma_surj hf4 hg3 hg4 hc2 hc3 hc4 hα2.2 hα4.2 hα5.1⟩

/-! ## Section 2: Triangulated Truncation Equivalence -/

private def eqAbHom {A B : AbGroup} (h : A = B) : AbHom A B where
  toFun x := h ▸ x
  map_zero := by subst h; rfl
  map_add x y := by subst h; rfl
  map_neg x := by subst h; rfl

private theorem eqAbHom_bij {A B : AbGroup} (h : A = B) : IsBijective (eqAbHom h) := by
  subst h
  exact ⟨fun _ _ hxy => hxy, fun y => ⟨y, rfl⟩⟩

private theorem eqAbHom_toFun {A B : AbGroup} (h : A = B) (x : A.G) :
    (eqAbHom h).toFun x = h ▸ x := rfl

private theorem tri_hom_eq {C : TriangulatedCat} {X1 X2 Y1 Y2 : C.Obj}
    (hx : X1 = X2) (hy : Y1 = Y2) : C.hom X1 Y1 = C.hom X2 Y2 := by
  subst hx; subst hy; rfl

private theorem mapHom_shift_bij_iff {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    (k : Int) (X Y : C1.Obj) :
    IsBijective (Φ.mapHom X Y) ↔ IsBijective (Φ.mapHom (C1.shift k X) (C1.shift k Y)) := by
  have hcomm : ∀ f : (C1.hom X Y).G,
      (AbHom.comp (eqAbHom (tri_hom_eq (Φ.shift_comm k X) (Φ.shift_comm k Y)))
        (AbHom.comp (Φ.mapHom (C1.shift k X) (C1.shift k Y)) (C1.shiftHom k X Y))).toFun f =
      (AbHom.comp (C2.shiftHom k (Φ.obj X) (Φ.obj Y)) (Φ.mapHom X Y)).toFun f := by
    intro f
    simp only [AbHom.comp, eqAbHom_toFun]
    have h1 := Φ.map_shiftHom k X Y f
    have htr : ∀ {A1 A2 B1 B2 : C2.Obj} (hA : A1 = A2) (hB : B1 = B2) (v : (C2.hom A1 B1).G),
        (tri_hom_eq hA hB ▸ v : (C2.hom A2 B2).G) = hB ▸ hA ▸ v := by
      intro A1 A2 B1 B2 hA hB v; subst hA; subst hB; rfl
    rw [htr (Φ.shift_comm k X) (Φ.shift_comm k Y)]
    exact h1
  have heq : AbHom.comp (eqAbHom (tri_hom_eq (Φ.shift_comm k X) (Φ.shift_comm k Y)))
        (AbHom.comp (Φ.mapHom (C1.shift k X) (C1.shift k Y)) (C1.shiftHom k X Y)) =
      AbHom.comp (C2.shiftHom k (Φ.obj X) (Φ.obj Y)) (Φ.mapHom X Y) := by
    cases h : AbHom.comp (eqAbHom (tri_hom_eq (Φ.shift_comm k X) (Φ.shift_comm k Y)))
        (AbHom.comp (Φ.mapHom (C1.shift k X) (C1.shift k Y)) (C1.shiftHom k X Y)) with
    | mk f0 fz fa fn =>
      cases h2 : AbHom.comp (C2.shiftHom k (Φ.obj X) (Φ.obj Y)) (Φ.mapHom X Y) with
      | mk g0 gz ga gn =>
        have hfun : f0 = g0 := funext (fun x => by
          have := hcomm x
          rw [h, h2] at this
          exact this)
        subst hfun
        rfl
  constructor
  · intro hbij
    have hR : IsBijective (AbHom.comp (C2.shiftHom k (Φ.obj X) (Φ.obj Y)) (Φ.mapHom X Y)) :=
      isBijective_comp (C2.shiftHom_bij k (Φ.obj X) (Φ.obj Y)) hbij
    rw [← heq] at hR
    have hMid := isBijective_of_comp_left
      (eqAbHom_bij (tri_hom_eq (Φ.shift_comm k X) (Φ.shift_comm k Y))) hR
    exact isBijective_of_comp_right (C1.shiftHom_bij k X Y) hMid
  · intro hbij
    have hL : IsBijective (AbHom.comp (eqAbHom (tri_hom_eq (Φ.shift_comm k X) (Φ.shift_comm k Y)))
        (AbHom.comp (Φ.mapHom (C1.shift k X) (C1.shift k Y)) (C1.shiftHom k X Y))) :=
      isBijective_comp (eqAbHom_bij _) (isBijective_comp hbij (C1.shiftHom_bij k X Y))
    rw [heq] at hL
    exact isBijective_of_comp_left (C2.shiftHom_bij k (Φ.obj X) (Φ.obj Y)) hL

private theorem mapHom_shift_left_bij {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    (X Y : C1.Obj) (a b : Int)
    (h : ∀ k : Int, IsBijective (Φ.mapHom X (C1.shift k Y))) :
    IsBijective (Φ.mapHom (C1.shift a X) (C1.shift b Y)) := by
  have h1 := (mapHom_shift_bij_iff Φ a X (C1.shift (b - a) Y)).1 (h (b - a))
  have hsh : C1.shift a (C1.shift (b - a) Y) = C1.shift b Y := by
    rw [C1.shift_add]
    have : a + (b - a) = b := by omega
    rw [this]
  rw [hsh] at h1
  exact h1

private theorem exact_of_shift_cov {C : TriangulatedCat} {X Y Z : C.Obj}
    {u : (C.hom X Y).G} {v : (C.hom Y Z).G} {w : (C.hom Z (C.shift 1 X)).G}
    (htri : C.DistTri u v w) (W : C.Obj) :
    IsExactAt (C.postcompHom W ((C.shiftHom 1 X Y).toFun u))
              (C.postcompHom W ((C.shiftHom 1 Y Z).toFun v)) ∧
    IsExactAt (C.postcompHom W ((C.shiftHom 1 Y Z).toFun v))
              (C.postcompHom W ((C.shiftHom 1 Z (C.shift 1 X)).toFun w)) := by
  have h0 := C.hom_cov_exact htri (C.shift (-1) W)
  have hW : C.shift 1 (C.shift (-1) W) = W := by
    rw [C.shift_add]
    have : (1 : Int) + (-1 : Int) = 0 := by omega
    rw [this, C.shift_zero]
  let eX : AbHom (C.hom (C.shift (-1) W) X) (C.hom W (C.shift 1 X)) :=
    AbHom.comp (eqAbHom (tri_hom_eq hW rfl)) (C.shiftHom 1 (C.shift (-1) W) X)
  let eY : AbHom (C.hom (C.shift (-1) W) Y) (C.hom W (C.shift 1 Y)) :=
    AbHom.comp (eqAbHom (tri_hom_eq hW rfl)) (C.shiftHom 1 (C.shift (-1) W) Y)
  let eZ : AbHom (C.hom (C.shift (-1) W) Z) (C.hom W (C.shift 1 Z)) :=
    AbHom.comp (eqAbHom (tri_hom_eq hW rfl)) (C.shiftHom 1 (C.shift (-1) W) Z)
  let eX1 : AbHom (C.hom (C.shift (-1) W) (C.shift 1 X)) (C.hom W (C.shift 1 (C.shift 1 X))) :=
    AbHom.comp (eqAbHom (tri_hom_eq hW rfl)) (C.shiftHom 1 (C.shift (-1) W) (C.shift 1 X))
  have heX : IsBijective eX := isBijective_comp (eqAbHom_bij _) (C.shiftHom_bij 1 _ _)
  have heY : IsBijective eY := isBijective_comp (eqAbHom_bij _) (C.shiftHom_bij 1 _ _)
  have heZ : IsBijective eZ := isBijective_comp (eqAbHom_bij _) (C.shiftHom_bij 1 _ _)
  have heX1 : IsBijective eX1 := isBijective_comp (eqAbHom_bij _) (C.shiftHom_bij 1 _ _)
  have htr_comp : ∀ {A B : C.Obj} (f : (C.hom A B).G) (g : (C.hom (C.shift (-1) W) A).G),
      (eqAbHom (tri_hom_eq hW rfl)).toFun
        ((C.shiftHom 1 (C.shift (-1) W) B).toFun (C.comp f g)) =
      C.comp ((C.shiftHom 1 A B).toFun f)
        ((eqAbHom (tri_hom_eq hW rfl)).toFun ((C.shiftHom 1 (C.shift (-1) W) A).toFun g)) := by
    intro A B f g
    rw [C.shiftHom_comp]
    have haux : ∀ {W1 W2 : C.Obj} (h : W1 = W2) (a : (C.hom (C.shift 1 A) (C.shift 1 B)).G)
        (b : (C.hom W1 (C.shift 1 A)).G),
        (eqAbHom (tri_hom_eq h rfl)).toFun (C.comp a b) =
          C.comp a ((eqAbHom (tri_hom_eq h rfl)).toFun b) := by
      intro W1 W2 h a b; subst h; rfl
    exact haux hW _ _
  constructor
  · refine ⟨?_, ?_⟩
    · intro x
      rcases heX.2 x with ⟨x0, rfl⟩
      rw [C.postcompHom_toFun, C.postcompHom_toFun]
      have h1 : C.comp ((C.shiftHom 1 X Y).toFun u) (eX.toFun x0) =
          eY.toFun ((C.postcompHom (C.shift (-1) W) u).toFun x0) := by
        rw [C.postcompHom_toFun]; exact (htr_comp u x0).symm
      rw [h1]
      have h2 : C.comp ((C.shiftHom 1 Y Z).toFun v) (eY.toFun ((C.postcompHom (C.shift (-1) W) u).toFun x0)) =
          eZ.toFun ((C.postcompHom (C.shift (-1) W) v).toFun ((C.postcompHom (C.shift (-1) W) u).toFun x0)) := by
        rw [C.postcompHom_toFun, C.postcompHom_toFun]; exact (htr_comp v (C.comp u x0)).symm
      rw [h2, h0.1.1 x0, eZ.map_zero]
    · intro y hy
      rcases heY.2 y with ⟨y0, rfl⟩
      rw [C.postcompHom_toFun] at hy
      have h1 : C.comp ((C.shiftHom 1 Y Z).toFun v) (eY.toFun y0) =
          eZ.toFun ((C.postcompHom (C.shift (-1) W) v).toFun y0) := by
        rw [C.postcompHom_toFun]; exact (htr_comp v y0).symm
      rw [h1] at hy
      have hy0 : (C.postcompHom (C.shift (-1) W) v).toFun y0 = (C.hom (C.shift (-1) W) Z).zero :=
        heZ.1 _ _ (hy.trans eZ.map_zero.symm)
      rcases h0.1.2 y0 hy0 with ⟨x0, hx0⟩
      refine ⟨eX.toFun x0, ?_⟩
      rw [C.postcompHom_toFun]
      have h2 : C.comp ((C.shiftHom 1 X Y).toFun u) (eX.toFun x0) =
          eY.toFun ((C.postcompHom (C.shift (-1) W) u).toFun x0) := by
        rw [C.postcompHom_toFun]; exact (htr_comp u x0).symm
      rw [h2, hx0]
  · refine ⟨?_, ?_⟩
    · intro y
      rcases heY.2 y with ⟨y0, rfl⟩
      rw [C.postcompHom_toFun, C.postcompHom_toFun]
      have h1 : C.comp ((C.shiftHom 1 Y Z).toFun v) (eY.toFun y0) =
          eZ.toFun ((C.postcompHom (C.shift (-1) W) v).toFun y0) := by
        rw [C.postcompHom_toFun]; exact (htr_comp v y0).symm
      rw [h1]
      have h2 : C.comp ((C.shiftHom 1 Z (C.shift 1 X)).toFun w)
          (eZ.toFun ((C.postcompHom (C.shift (-1) W) v).toFun y0)) =
          eX1.toFun ((C.postcompHom (C.shift (-1) W) w).toFun ((C.postcompHom (C.shift (-1) W) v).toFun y0)) := by
        rw [C.postcompHom_toFun, C.postcompHom_toFun]; exact (htr_comp w (C.comp v y0)).symm
      rw [h2, h0.2.1.1 y0, eX1.map_zero]
    · intro z hz
      rcases heZ.2 z with ⟨z0, rfl⟩
      rw [C.postcompHom_toFun] at hz
      have h1 : C.comp ((C.shiftHom 1 Z (C.shift 1 X)).toFun w) (eZ.toFun z0) =
          eX1.toFun ((C.postcompHom (C.shift (-1) W) w).toFun z0) := by
        rw [C.postcompHom_toFun]; exact (htr_comp w z0).symm
      rw [h1] at hz
      have hz0 : (C.postcompHom (C.shift (-1) W) w).toFun z0 =
          (C.hom (C.shift (-1) W) (C.shift 1 X)).zero :=
        heX1.1 _ _ (hz.trans eX1.map_zero.symm)
      rcases h0.2.1.2 z0 hz0 with ⟨y0, hy0⟩
      refine ⟨eY.toFun y0, ?_⟩
      rw [C.postcompHom_toFun]
      have h2 : C.comp ((C.shiftHom 1 Y Z).toFun v) (eY.toFun y0) =
          eZ.toFun ((C.postcompHom (C.shift (-1) W) v).toFun y0) := by
        rw [C.postcompHom_toFun]; exact (htr_comp v y0).symm
      rw [h2, hy0]

private theorem tri_ff_step_cov {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    {X Y Z : C1.Obj} {u : (C1.hom X Y).G} {v : (C1.hom Y Z).G} {w : (C1.hom Z (C1.shift 1 X)).G}
    (htri : C1.DistTri u v w) (W : C1.Obj)
    (hZ0 : IsBijective (Φ.mapHom W Z))
    (hX1 : IsBijective (Φ.mapHom W (C1.shift 1 X)))
    (hZ1 : IsBijective (Φ.mapHom W (C1.shift 1 Z)))
    (hX2 : IsBijective (Φ.mapHom W (C1.shift 1 (C1.shift 1 X)))) :
    IsBijective (Φ.mapHom W (C1.shift 1 Y)) := by
  have h1 := C1.hom_cov_exact htri W
  have h1s := exact_of_shift_cov htri W
  have htri2 := Φ.map_distTri htri
  have h2 := C2.hom_cov_exact htri2 (Φ.obj W)
  have h2s := exact_of_shift_cov htri2 (Φ.obj W)
  -- Vertical arrows with shift_comm transport on codomains
  let α1 : AbHom (C1.hom W Z) (C2.hom (Φ.obj W) (Φ.obj Z)) := Φ.mapHom W Z
  let α2 : AbHom (C1.hom W (C1.shift 1 X)) (C2.hom (Φ.obj W) (C2.shift 1 (Φ.obj X))) :=
    AbHom.comp (eqAbHom (tri_hom_eq rfl (Φ.shift_comm 1 X))) (Φ.mapHom W (C1.shift 1 X))
  let α3 : AbHom (C1.hom W (C1.shift 1 Y)) (C2.hom (Φ.obj W) (C2.shift 1 (Φ.obj Y))) :=
    AbHom.comp (eqAbHom (tri_hom_eq rfl (Φ.shift_comm 1 Y))) (Φ.mapHom W (C1.shift 1 Y))
  let α4 : AbHom (C1.hom W (C1.shift 1 Z)) (C2.hom (Φ.obj W) (C2.shift 1 (Φ.obj Z))) :=
    AbHom.comp (eqAbHom (tri_hom_eq rfl (Φ.shift_comm 1 Z))) (Φ.mapHom W (C1.shift 1 Z))
  have hshX2 : Φ.obj (C1.shift 1 (C1.shift 1 X)) = C2.shift 1 (C2.shift 1 (Φ.obj X)) := by
    rw [Φ.shift_comm 1 (C1.shift 1 X), Φ.shift_comm 1 X]
  let α5 : AbHom (C1.hom W (C1.shift 1 (C1.shift 1 X)))
      (C2.hom (Φ.obj W) (C2.shift 1 (C2.shift 1 (Φ.obj X)))) :=
    AbHom.comp (eqAbHom (tri_hom_eq rfl hshX2)) (Φ.mapHom W (C1.shift 1 (C1.shift 1 X)))
  have hα2 : IsBijective α2 := isBijective_comp (eqAbHom_bij _) hX1
  have hα4 : IsBijective α4 := isBijective_comp (eqAbHom_bij _) hZ1
  have hα5 : IsBijective α5 := isBijective_comp (eqAbHom_bij _) hX2
  -- Commutativity of the 4 squares
  have hsq1 : ∀ f, (C2.postcompHom (Φ.obj W) ((Φ.shift_comm 1 X) ▸ (Φ.mapHom Z (C1.shift 1 X)).toFun w)).toFun
      (α1.toFun f) = α2.toFun ((C1.postcompHom W w).toFun f) := by
    intro f
    simp only [α1, α2, AbHom.comp, eqAbHom_toFun, C1.postcompHom_toFun, C2.postcompHom_toFun, Φ.map_comp]
    have haux : ∀ {A B : C2.Obj} (h : A = B) (p : (C2.hom (Φ.obj Z) A).G)
        (q : (C2.hom (Φ.obj W) (Φ.obj Z)).G),
        C2.comp (h ▸ p) q = (tri_hom_eq rfl h) ▸ (C2.comp p q) := by
      intro A B h p q; subst h; rfl
    exact haux (Φ.shift_comm 1 X) _ _
  have hsq_sh : ∀ {A B : C1.Obj} (m : (C1.hom A B).G) (f : (C1.hom W (C1.shift 1 A)).G),
      C2.comp ((C2.shiftHom 1 (Φ.obj A) (Φ.obj B)).toFun ((Φ.mapHom A B).toFun m))
        ((tri_hom_eq rfl (Φ.shift_comm 1 A)) ▸ (Φ.mapHom W (C1.shift 1 A)).toFun f) =
      (tri_hom_eq rfl (Φ.shift_comm 1 B)) ▸
        (Φ.mapHom W (C1.shift 1 B)).toFun (C1.comp ((C1.shiftHom 1 A B).toFun m) f) := by
    intro A B m f
    rw [Φ.map_comp, ← Φ.map_shiftHom 1 A B m]
    have haux : ∀ {A1 A2 B1 B2 : C2.Obj} (hA : A1 = A2) (hB : B1 = B2)
        (p : (C2.hom A1 B1).G) (q : (C2.hom (Φ.obj W) A1).G),
        C2.comp (hB ▸ hA ▸ p) ((tri_hom_eq rfl hA) ▸ q) = (tri_hom_eq rfl hB) ▸ (C2.comp p q) := by
      intro A1 A2 B1 B2 hA hB p q; subst hA; subst hB; rfl
    exact haux (Φ.shift_comm 1 A) (Φ.shift_comm 1 B) _ _
  have hsq2 : ∀ f, (C2.postcompHom (Φ.obj W) ((C2.shiftHom 1 (Φ.obj X) (Φ.obj Y)).toFun ((Φ.mapHom X Y).toFun u))).toFun
      (α2.toFun f) = α3.toFun ((C1.postcompHom W ((C1.shiftHom 1 X Y).toFun u)).toFun f) := by
    intro f
    simp only [α2, α3, AbHom.comp, eqAbHom_toFun, C1.postcompHom_toFun, C2.postcompHom_toFun]
    exact hsq_sh u f
  have hsq3 : ∀ f, (C2.postcompHom (Φ.obj W) ((C2.shiftHom 1 (Φ.obj Y) (Φ.obj Z)).toFun ((Φ.mapHom Y Z).toFun v))).toFun
      (α3.toFun f) = α4.toFun ((C1.postcompHom W ((C1.shiftHom 1 Y Z).toFun v)).toFun f) := by
    intro f
    simp only [α3, α4, AbHom.comp, eqAbHom_toFun, C1.postcompHom_toFun, C2.postcompHom_toFun]
    exact hsq_sh v f
  have hsq4 : ∀ f, (C2.postcompHom (Φ.obj W)
        ((C2.shiftHom 1 (Φ.obj Z) (C2.shift 1 (Φ.obj X))).toFun
          ((Φ.shift_comm 1 X) ▸ (Φ.mapHom Z (C1.shift 1 X)).toFun w))).toFun (α4.toFun f) =
      α5.toFun ((C1.postcompHom W ((C1.shiftHom 1 Z (C1.shift 1 X)).toFun w)).toFun f) := by
    intro f
    simp only [α4, α5, AbHom.comp, eqAbHom_toFun, C1.postcompHom_toFun, C2.postcompHom_toFun, Φ.map_comp]
    have hms := Φ.map_shiftHom 1 Z (C1.shift 1 X) w
    have hgeneral : ∀ {A1 B1 B2 C1o : C2.Obj}
        (hA : A1 = C2.shift 1 (Φ.obj Z)) (hB : B1 = B2) (hC : C1o = C2.shift 1 B1)
        (p : (C2.hom (Φ.obj Z) B1).G) (ps : (C2.hom A1 C1o).G)
        (q : (C2.hom (Φ.obj W) A1).G),
        (hC ▸ hA ▸ ps : (C2.hom (C2.shift 1 (Φ.obj Z)) (C2.shift 1 B1)).G) =
          (C2.shiftHom 1 (Φ.obj Z) B1).toFun p →
        C2.comp ((C2.shiftHom 1 (Φ.obj Z) B2).toFun (hB ▸ p))
          ((tri_hom_eq rfl hA) ▸ q) =
        (tri_hom_eq rfl (hC.trans (congrArg (C2.shift 1) hB))) ▸ C2.comp ps q := by
      intro A1 B1 B2 C1o hA hB hC p ps q hps
      subst hA; subst hB; subst hC
      rw [← hps]
    exact hgeneral (Φ.shift_comm 1 Z) (Φ.shift_comm 1 X) (Φ.shift_comm 1 (C1.shift 1 X))
      ((Φ.mapHom Z (C1.shift 1 X)).toFun w)
      ((Φ.mapHom (C1.shift 1 Z) (C1.shift 1 (C1.shift 1 X))).toFun
        ((C1.shiftHom 1 Z (C1.shift 1 X)).toFun w))
      ((Φ.mapHom W (C1.shift 1 Z)).toFun f) hms
  have hα3 : IsBijective α3 :=
    five_lemma h1.2.2 h1s.1 h1s.2 h2.2.2 h2s.1 h2s.2 hsq1 hsq2 hsq3 hsq4 hZ0 hα2 hα4 hα5
  exact isBijective_of_comp_left (eqAbHom_bij (tri_hom_eq rfl (Φ.shift_comm 1 Y))) hα3

private theorem tri_ff_right {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    (Heart1 : C1.Obj → Prop)
    (hheart : ∀ (M N : C1.Obj), Heart1 M → Heart1 N → ∀ k : Int,
      IsBijective (Φ.mapHom M (C1.shift k N)))
    (M : C1.Obj) (hM : Heart1 M) (d : Nat) (Y : C1.Obj) (hY : GenByTrunc C1 Heart1 d Y) :
    ∀ k : Int, IsBijective (Φ.mapHom M (C1.shift k Y)) := by
  induction hY with
  | base N m hN =>
    intro k
    rw [C1.shift_add]
    exact hheart M N hM hN (k + m)
  | @step d0 X Y Z u v w htri hX hZ ihX ihZ =>
    intro k
    have hZ0 := mapHom_shift_left_bij Φ M Z (1 - k) 0 ihZ
    have hX1 := mapHom_shift_left_bij Φ M X (1 - k) 1 ihX
    have hZ1 := mapHom_shift_left_bij Φ M Z (1 - k) 1 ihZ
    have hX2 : IsBijective (Φ.mapHom (C1.shift (1 - k) M) (C1.shift 1 (C1.shift 1 X))) := by
      rw [C1.shift_add]
      exact mapHom_shift_left_bij Φ M X (1 - k) (1 + 1) ihX
    have hZ0' : IsBijective (Φ.mapHom (C1.shift (1 - k) M) Z) := by
      rw [C1.shift_zero] at hZ0; exact hZ0
    have hstep := tri_ff_step_cov Φ htri (C1.shift (1 - k) M) hZ0' hX1 hZ1 hX2
    have hshift := (mapHom_shift_bij_iff Φ (k - 1) (C1.shift (1 - k) M) (C1.shift 1 Y)).1 hstep
    rw [C1.shift_add, C1.shift_add] at hshift
    have hm1 : (k - 1) + (1 - k) = 0 := by omega
    have hm2 : (k - 1) + 1 = k := by omega
    rw [hm1, C1.shift_zero, hm2] at hshift
    exact hshift

private theorem tri_ff_step_contra {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    {X Y Z : C1.Obj} {u : (C1.hom X Y).G} {v : (C1.hom Y Z).G} {w : (C1.hom Z (C1.shift 1 X)).G}
    (htri : C1.DistTri u v w) (W : C1.Obj)
    (hX1 : IsBijective (Φ.mapHom (C1.shift 1 X) W))
    (hZ0 : IsBijective (Φ.mapHom Z W))
    (hX0 : IsBijective (Φ.mapHom X W))
    (hZ1 : IsBijective (Φ.mapHom Z (C1.shift 1 W))) :
    IsBijective (Φ.mapHom Y W) := by
  have h1 := C1.hom_contra_exact htri W
  have htri2 := Φ.map_distTri htri
  have h2 := C2.hom_contra_exact htri2 (Φ.obj W)
  let α1 : AbHom (C1.hom (C1.shift 1 X) W) (C2.hom (C2.shift 1 (Φ.obj X)) (Φ.obj W)) :=
    AbHom.comp (eqAbHom (tri_hom_eq (Φ.shift_comm 1 X) rfl)) (Φ.mapHom (C1.shift 1 X) W)
  let α2 : AbHom (C1.hom Z W) (C2.hom (Φ.obj Z) (Φ.obj W)) := Φ.mapHom Z W
  let α3 : AbHom (C1.hom Y W) (C2.hom (Φ.obj Y) (Φ.obj W)) := Φ.mapHom Y W
  let α4 : AbHom (C1.hom X W) (C2.hom (Φ.obj X) (Φ.obj W)) := Φ.mapHom X W
  let α5 : AbHom (C1.hom Z (C1.shift 1 W)) (C2.hom (Φ.obj Z) (C2.shift 1 (Φ.obj W))) :=
    AbHom.comp (eqAbHom (tri_hom_eq rfl (Φ.shift_comm 1 W))) (Φ.mapHom Z (C1.shift 1 W))
  have hα1 : IsBijective α1 := isBijective_comp (eqAbHom_bij _) hX1
  have hα5 : IsBijective α5 := isBijective_comp (eqAbHom_bij _) hZ1
  have hsq1 : ∀ f, (C2.precompHom ((Φ.shift_comm 1 X) ▸ (Φ.mapHom Z (C1.shift 1 X)).toFun w) (Φ.obj W)).toFun
      (α1.toFun f) = α2.toFun ((C1.precompHom w W).toFun f) := by
    intro f
    simp only [α1, α2, AbHom.comp, eqAbHom_toFun, C1.precompHom_toFun, C2.precompHom_toFun, Φ.map_comp]
    have haux : ∀ {A B : C2.Obj} (h : A = B) (p : (C2.hom A (Φ.obj W)).G)
        (q : (C2.hom (Φ.obj Z) A).G),
        C2.comp ((tri_hom_eq h rfl) ▸ p) (h ▸ q) = C2.comp p q := by
      intro A B h p q; subst h; rfl
    exact haux (Φ.shift_comm 1 X) _ _
  have hsq2 : ∀ f, (C2.precompHom ((Φ.mapHom Y Z).toFun v) (Φ.obj W)).toFun (α2.toFun f) =
      α3.toFun ((C1.precompHom v W).toFun f) := by
    intro f
    simp only [α2, α3, C1.precompHom_toFun, C2.precompHom_toFun, Φ.map_comp]
  have hsq3 : ∀ f, (C2.precompHom ((Φ.mapHom X Y).toFun u) (Φ.obj W)).toFun (α3.toFun f) =
      α4.toFun ((C1.precompHom u W).toFun f) := by
    intro f
    simp only [α3, α4, C1.precompHom_toFun, C2.precompHom_toFun, Φ.map_comp]
  have hsq4 : ∀ f, (AbHom.comp (C2.precompHom ((Φ.shift_comm 1 X) ▸ (Φ.mapHom Z (C1.shift 1 X)).toFun w)
        (C2.shift 1 (Φ.obj W))) (C2.shiftHom 1 (Φ.obj X) (Φ.obj W))).toFun (α4.toFun f) =
      α5.toFun ((AbHom.comp (C1.precompHom w (C1.shift 1 W)) (C1.shiftHom 1 X W)).toFun f) := by
    intro f
    simp only [α4, α5, AbHom.comp, eqAbHom_toFun, C1.precompHom_toFun, C2.precompHom_toFun, Φ.map_comp]
    rw [← Φ.map_shiftHom 1 X W f]
    have haux : ∀ {A1 A2 B1 B2 : C2.Obj} (hA : A1 = A2) (hB : B1 = B2)
        (p : (C2.hom A1 B1).G) (q : (C2.hom (Φ.obj Z) A1).G),
        C2.comp (hB ▸ hA ▸ p) (hA ▸ q) = (tri_hom_eq rfl hB) ▸ (C2.comp p q) := by
      intro A1 A2 B1 B2 hA hB p q; subst hA; subst hB; rfl
    exact haux (Φ.shift_comm 1 X) (Φ.shift_comm 1 W) _ _
  exact five_lemma h1.2.1 h1.1 h1.2.2 h2.2.1 h2.1 h2.2.2 hsq1 hsq2 hsq3 hsq4 hα1 hZ0 hX0 hα5

private theorem tri_ff_left {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    (Heart1 : C1.Obj → Prop)
    (hheart : ∀ (M N : C1.Obj), Heart1 M → Heart1 N → ∀ k : Int,
      IsBijective (Φ.mapHom M (C1.shift k N)))
    (hgen1 : ∀ Y : C1.Obj, ∃ d : Nat, GenByTrunc C1 Heart1 d Y)
    (d : Nat) (X : C1.Obj) (hX : GenByTrunc C1 Heart1 d X) :
    ∀ (Y : C1.Obj) (k : Int), IsBijective (Φ.mapHom X (C1.shift k Y)) := by
  induction hX with
  | base M m hM =>
    intro Y k
    rcases hgen1 Y with ⟨dY, hdY⟩
    have hM_all := tri_ff_right Φ Heart1 hheart M hM dY Y hdY
    exact mapHom_shift_left_bij Φ M Y m k hM_all
  | @step d0 X' Y' Z' u v w htri hX' hZ' ihX' ihZ' =>
    intro Y k
    have hX1 : IsBijective (Φ.mapHom (C1.shift 1 X') (C1.shift k Y)) :=
      mapHom_shift_left_bij Φ X' Y 1 k (ihX' Y)
    have hZ0 := ihZ' Y k
    have hX0 := ihX' Y k
    have hZ1 : IsBijective (Φ.mapHom Z' (C1.shift 1 (C1.shift k Y))) := by
      rw [C1.shift_add]
      exact ihZ' Y (1 + k)
    exact tri_ff_step_contra Φ htri (C1.shift k Y) hX1 hZ0 hX0 hZ1

private theorem triIso_shift {C : TriangulatedCat} {X Y : C.Obj} (k : Int) (h : TriIso C X Y) :
    TriIso C (C.shift k X) (C.shift k Y) := by
  rcases h with ⟨f, g, hgf, hfg⟩
  refine ⟨(C.shiftHom k X Y).toFun f, (C.shiftHom k Y X).toFun g, ?_, ?_⟩
  · rw [← C.shiftHom_comp, hgf, C.shiftHom_id]
  · rw [← C.shiftHom_comp, hfg, C.shiftHom_id]

private theorem tri_ess_surj {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    (Heart1 : C1.Obj → Prop) (Heart2 : C2.Obj → Prop)
    (hheart_es : ∀ Y : C2.Obj, Heart2 Y → ∃ M : C1.Obj, Heart1 M ∧ TriIso C2 (Φ.obj M) Y)
    (hff : ∀ X Y : C1.Obj, IsBijective (Φ.mapHom X Y))
    (d : Nat) (Y : C2.Obj) (hY : GenByTrunc C2 Heart2 d Y) :
    ∃ X : C1.Obj, TriIso C2 (Φ.obj X) Y := by
  induction hY with
  | base M2 k hM2 =>
    rcases hheart_es M2 hM2 with ⟨M1, _, hiso⟩
    refine ⟨C1.shift k M1, ?_⟩
    rw [Φ.shift_comm k M1]
    exact triIso_shift k hiso
  | @step d0 X2 Y2 Z2 u2 v2 w2 htri2 hX2 hZ2 ihX2 ihZ2 =>
    rcases ihX2 with ⟨X1, fx, gx, hgx_fx, hfx_gx⟩
    rcases ihZ2 with ⟨Z1, fz, gz, hgz_fz, hfz_gz⟩
    let w_target : (C2.hom (Φ.obj Z1) (C2.shift 1 (Φ.obj X1))).G :=
      C2.comp ((C2.shiftHom 1 X2 (Φ.obj X1)).toFun gx) (C2.comp w2 fz)
    let w_cast : (C2.hom (Φ.obj Z1) (Φ.obj (C1.shift 1 X1))).G :=
      (Φ.shift_comm 1 X1).symm ▸ w_target
    rcases (hff Z1 (C1.shift 1 X1)).2 w_cast with ⟨w1, hw1⟩
    rcases C1.cone_exists w1 with ⟨Y1, u1, v1, htri1⟩
    have htri1' := Φ.map_distTri htri1
    have hw_eq : ((Φ.shift_comm 1 X1) ▸ (Φ.mapHom Z1 (C1.shift 1 X1)).toFun w1) = w_target := by
      rw [hw1]
      have haux : ∀ {A B : C2.Obj} (h : A = B) (t : (C2.hom (Φ.obj Z1) B).G),
          (h ▸ (h.symm ▸ t : (C2.hom (Φ.obj Z1) A).G) : (C2.hom (Φ.obj Z1) B).G) = t := by
        intro A B h t; subst h; rfl
      exact haux (Φ.shift_comm 1 X1) w_target
    have hcompat : C2.comp w2 fz =
        C2.comp ((C2.shiftHom 1 (Φ.obj X1) X2).toFun fx)
          ((Φ.shift_comm 1 X1) ▸ (Φ.mapHom Z1 (C1.shift 1 X1)).toFun w1) := by
      rw [hw_eq]
      simp only [w_target]
      rw [← C2.comp_assoc, ← C2.shiftHom_comp, hfx_gx, C2.shiftHom_id, C2.comp_id_left]
    exact ⟨Y1, Φ.cone_iso_of_ends htri1' htri2 fx gx hgx_fx hfx_gx fz gz hgz_fz hfz_gz hcompat⟩

private theorem triangulated_equiv_of_heart
    (C1 C2 : TriangulatedCat) (Φ : TriangulatedFunctor C1 C2)
    (Heart1 : C1.Obj → Prop) (Heart2 : C2.Obj → Prop)
    (hgen1 : ∀ X : C1.Obj, ∃ d : Nat, GenByTrunc C1 Heart1 d X)
    (hgen2 : ∀ Y : C2.Obj, ∃ d : Nat, GenByTrunc C2 Heart2 d Y)
    (hheart_es : ∀ Y : C2.Obj, Heart2 Y → ∃ M : C1.Obj, Heart1 M ∧ TriIso C2 (Φ.obj M) Y)
    (hheart_ff : ∀ (M N : C1.Obj), Heart1 M → Heart1 N → ∀ k : Int,
      IsBijective (Φ.mapHom M (C1.shift k N))) :
    IsTriEquivalence Φ := by
  have hff : ∀ X Y : C1.Obj, IsBijective (Φ.mapHom X Y) := by
    intro X Y
    rcases hgen1 X with ⟨dX, hdX⟩
    have h0 := tri_ff_left Φ Heart1 hheart_ff hgen1 dX X hdX Y 0
    rw [C1.shift_zero] at h0
    exact h0
  refine ⟨hff, ?_⟩
  intro Y
  rcases hgen2 Y with ⟨dY, hdY⟩
  exact tri_ess_surj Φ Heart1 Heart2 hheart_es hff dY Y hdY

/-! ## Section 3: Affine Left Effaceability & Global Čech Descent -/

private theorem ext_iso_of_left_effaceable (E : ExtComparison)
    (hEff : HasLeftEffaceability E) :
    ∀ (k : Nat) (M N : E.Obj), IsBijective (E.eta k M N) := by
  intro k
  induction k with
  | zero =>
    intro M N
    exact E.eta_zero_bij M N
  | succ k ih =>
    intro M N
    rcases hEff M with ⟨K, P, hSES, hZero⟩
    rcases E.lesLeft hSES N k with
      ⟨iB, pB, dB, iB1, iA, pA, dA, iA1,
       hEB1, hEB2, hEB3, hEA1, hEA2, hEA3,
       hc1, hc2, hc3, hc4⟩
    have hZ := hZero N k
    have hP1 : IsBijective (E.eta (k + 1) P N) :=
      isBijective_of_isZero (E.eta (k + 1) P N) hZ.1 hZ.2
    -- Add trivial 5th term `zeroAb` on the right since `Ext^{k+1}(P, N) = 0`
    have hEB4 : IsExactAt iB1 (AbHom.zero (E.extB (k + 1) P N) zeroAb) :=
      ⟨fun _ => rfl, fun y _ => ⟨(E.extB (k + 1) M N).zero, by rw [iB1.map_zero, hZ.1 y]⟩⟩
    have hEA4 : IsExactAt iA1 (AbHom.zero (E.extA (k + 1) P N) zeroAb) :=
      ⟨fun _ => rfl, fun y _ => ⟨(E.extA (k + 1) M N).zero, by rw [iA1.map_zero, hZ.2 y]⟩⟩
    have hZeroBij : IsBijective (AbHom.id zeroAb) := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    exact five_lemma hEB2 hEB3 hEB4 hEA2 hEA3 hEA4 hc2 hc3 hc4
      (fun _ => rfl) (ih P N) (ih K N) hP1 hZeroBij

private theorem ext_iso_of_right_res_aux (E : ExtComparison) (ClassC : E.Obj → Prop)
    (hC : ∀ (k : Nat) (M C : E.Obj), ClassC C → IsBijective (E.eta k M C))
    (r : Nat) (N : E.Obj) (hRes : HasFiniteRightRes E ClassC r N) :
    ∀ (k : Nat) (M : E.Obj), IsBijective (E.eta k M N) := by
  induction hRes with
  | @zero N0 hCN0 =>
    intro k M
    exact hC k M N0 hCN0
  | @succ r0 N0 C0 Q0 hCC0 hSES hResQ ihQ =>
    intro k
    induction k with
    | zero =>
      intro M
      exact E.eta_zero_bij M N0
    | succ k _ =>
      intro M
      rcases E.lesRight hSES M k with
        ⟨iB, pB, dB, iB1, pB1, iA, pA, dA, iA1, pA1,
         _hEB1, hEB2, hEB3, hEB4, _hEA1, hEA2, hEA3, hEA4,
         _hc1, hc2, hc3, hc4, hc5⟩
      exact five_lemma hEB2 hEB3 hEB4 hEA2 hEA3 hEA4 hc2 hc3 hc4 hc5
        (hC k M C0 hCC0) (ihQ k M) (hC (k + 1) M C0 hCC0) (ihQ (k + 1) M)

private theorem ext_iso_of_right_res (E : ExtComparison) (ClassC : E.Obj → Prop)
    (hC : ∀ (k : Nat) (M C : E.Obj), ClassC C → IsBijective (E.eta k M C))
    (hRes : ∀ N : E.Obj, ∃ r : Nat, HasFiniteRightRes E ClassC r N) :
    ∀ (k : Nat) (M N : E.Obj), IsBijective (E.eta k M N) := by
  intro k M N
  rcases hRes N with ⟨r, hr⟩
  exact ext_iso_of_right_res_aux E ClassC hC r N hr k M

/-! ## Section 4: Explicit Čech Complex Contracting Homotopy -/

private theorem abSum_neg (A : AbGroup) :
    ∀ (m : Nat) (f : Fin m → A.G),
      abSum A m (fun i => A.neg (f i)) = A.neg (abSum A m f)
  | 0, _ => (ab_neg_zero A).symm
  | m + 1, f => by
    simp only [abSum]
    rw [abSum_neg A m, ab_neg_add]

private theorem abSum_split_zero (A : AbGroup) :
    ∀ (m : Nat) (f : Fin (m + 1) → A.G),
      abSum A (m + 1) f =
        A.add (f ⟨0, Nat.zero_lt_succ m⟩)
          (abSum A m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by
    simp only [abSum, A.zero_add, A.add_zero]
  | m + 1, f => by
    change A.add (abSum A (m + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) = _
    rw [abSum_split_zero A m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), A.add_assoc]
    rfl

private theorem altSign_succ (A : AbGroup) (j : Nat) (x : A.G) :
    altSign A (j + 1) x = A.neg (altSign A j x) := by
  simp only [altSign]
  by_cases h : j % 2 = 0
  · have h1 : (j + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (j + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    have h2 : A.add (A.neg (A.neg x)) (A.neg x) = A.zero := A.add_left_neg (A.neg x)
    have h3 := congrArg (fun z => A.add z x) h2
    rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h3
    exact h3.symm

private theorem omitCoord_zero_prepend {r p : Nat} (i0 : Fin (r + 1))
    (tup : Fin (p + 1) → Fin (r + 1)) (i : Fin (p + 1)) :
    prependCoord i0 tup (omitCoord ⟨0, Nat.zero_lt_succ (p + 1)⟩ i) = tup i := by
  simp only [omitCoord]
  have hnot : ¬ (i.val < 0) := Nat.not_lt_zero i.val
  rw [dif_neg hnot]
  rfl

private theorem omitCoord_succ_prepend {r p : Nat} (i0 : Fin (r + 1))
    (tup : Fin (p + 2) → Fin (r + 1)) (j : Fin (p + 2)) (i : Fin (p + 2)) :
    prependCoord i0 tup (omitCoord ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i) =
      prependCoord i0 (fun k => tup (omitCoord j k)) i := by
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero =>
      simp only [omitCoord]
      rw [dif_pos (Nat.zero_lt_succ j.val)]
      rfl
    | succ m =>
      simp only [omitCoord, prependCoord]
      by_cases hm : m < j.val
      · have h1 : m + 1 < j.val + 1 := Nat.succ_lt_succ hm
        rw [dif_pos h1, dif_pos hm]
      · have h1 : ¬ (m + 1 < j.val + 1) := fun hc => hm (Nat.lt_of_succ_lt_succ hc)
        rw [dif_neg h1, dif_neg hm]

private theorem cech_homotopy_deg0 (A : AbGroup) (r : Nat) (i0 : Fin (r + 1))
    (f : CechCochain A r 0) (tup : Fin 1 → Fin (r + 1)) :
    A.add (cechAug A r (f (fun _ => i0)) tup)
      (cechHomotopy A r 0 i0 (cechDiff A r 0 f) tup) = f tup := by
  simp only [cechAug, cechHomotopy, cechDiff, abSum, A.zero_add]
  have h0 : (fun i : Fin 1 => prependCoord i0 tup (omitCoord ⟨0, by omega⟩ i)) = tup := by
    funext i
    exact omitCoord_zero_prepend i0 tup i
  have h1 : (fun i : Fin 1 => prependCoord i0 tup (omitCoord ⟨1, by omega⟩ i)) = (fun _ => i0) := by
    funext i
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    simp only [omitCoord, hi]
    rfl
  rw [h0, h1]
  have ha0 : altSign A 0 (f tup) = f tup := rfl
  have ha1 : altSign A 1 (f (fun _ => i0)) = A.neg (f (fun _ => i0)) := rfl
  rw [ha0, ha1, A.add_comm (f tup), ← A.add_assoc, ab_add_right_neg, A.zero_add]

private theorem cech_homotopy_succ (A : AbGroup) (r p : Nat) (i0 : Fin (r + 1))
    (f : CechCochain A r (p + 1)) (tup : Fin (p + 2) → Fin (r + 1)) :
    A.add (cechDiff A r p (cechHomotopy A r p i0 f) tup)
      (cechHomotopy A r (p + 1) i0 (cechDiff A r (p + 1) f) tup) = f tup := by
  simp only [cechHomotopy, cechDiff]
  rw [abSum_split_zero A (p + 2)]
  have h0 : (fun i : Fin (p + 2) => prependCoord i0 tup (omitCoord ⟨0, Nat.zero_lt_succ (p + 2)⟩ i)) =
      tup := by
    funext i
    exact omitCoord_zero_prepend i0 tup i
  have ha0 : altSign A 0 (f (fun i => prependCoord i0 tup (omitCoord ⟨0, Nat.zero_lt_succ (p + 2)⟩ i))) =
      f tup := by
    rw [h0]; rfl
  rw [ha0]
  have htail : abSum A (p + 2)
      (fun j => altSign A (j.val + 1)
        (f (fun i => prependCoord i0 tup (omitCoord ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i)))) =
      A.neg (abSum A (p + 2) (fun j => altSign A j.val
        (f (prependCoord i0 (fun k => tup (omitCoord j k)))))) := by
    rw [← abSum_neg]
    congr 1
    funext j
    rw [altSign_succ]
    congr 1
    congr 1
    exact congrArg f (funext (omitCoord_succ_prepend i0 tup j))
  rw [htail, A.add_comm (f tup), ← A.add_assoc, ab_add_right_neg, A.zero_add]

/-! ## Section 5: Concrete Singular Variety `Spec ℤ[t^2, t^3]` & Differential Operators -/

private theorem cauchySum_single (a b : Nat → Int) (m : Nat) (hm_val : a m = 1)
    (hm_zero : ∀ j, j ≠ m → a j = 0) (n : Nat) :
    ∀ k : Nat, cauchySum a b n k = if m ≤ k then b (n - m) else 0
  | 0 => by
    simp only [cauchySum]
    by_cases h0 : m = 0
    · subst h0; simp only [Nat.le_refl, ↓reduceIte, hm_val, Nat.sub_zero]; omega
    · have hnot : ¬ (m ≤ 0) := by omega
      rw [if_neg hnot, hm_zero 0 (fun h => h0 h.symm)]; omega
  | k + 1 => by
    simp only [cauchySum]
    rw [cauchySum_single a b m hm_val hm_zero n k]
    by_cases hmk : m ≤ k
    · have hle : m ≤ k + 1 := Nat.le_succ_of_le hmk
      have hne : k + 1 ≠ m := by omega
      rw [if_pos hmk, if_pos hle, hm_zero (k + 1) hne]; omega
    · by_cases heq : m = k + 1
      · subst heq
        rw [if_neg hmk, if_pos (Nat.le_refl _), hm_val]; omega
      · have hnot : ¬ (m ≤ k + 1) := by omega
        have hne : k + 1 ≠ m := fun h => heq h.symm
        rw [if_neg hmk, if_neg hnot, hm_zero (k + 1) hne]; omega

private theorem cusp_relation (n : Nat) :
    (cuspMul cuspY cuspY).coeff n = (cuspMul cuspX (cuspMul cuspX cuspX)).coeff n := by
  have hx1 : cuspX.coeff 2 = 1 := rfl
  have hx0 : ∀ j, j ≠ 2 → cuspX.coeff j = 0 := fun j hj => by simp only [cuspX, if_neg hj]
  have hy1 : cuspY.coeff 3 = 1 := rfl
  have hy0 : ∀ j, j ≠ 3 → cuspY.coeff j = 0 := fun j hj => by simp only [cuspY, if_neg hj]
  simp only [cuspMul]
  rw [cauchySum_single cuspY.coeff cuspY.coeff 3 hy1 hy0 n n]
  rw [cauchySum_single cuspX.coeff _ 2 hx1 hx0 n n]
  by_cases h6 : n = 6
  · subst h6
    simp only [show 3 ≤ 6 by omega, show 2 ≤ 6 by omega, ↓reduceIte]
    rw [cauchySum_single cuspX.coeff cuspX.coeff 2 hx1 hx0 (6 - 2) (6 - 2)]
    simp only [show 2 ≤ 6 - 2 by omega, ↓reduceIte, cuspX, cuspY]
  · by_cases h3 : 3 ≤ n
    · rw [if_pos h3]
      have hne3 : n - 3 ≠ 3 := by omega
      simp only [cuspY, if_neg hne3]
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2, cauchySum_single cuspX.coeff cuspX.coeff 2 hx1 hx0 (n - 2) (n - 2)]
        by_cases h4 : 2 ≤ n - 2
        · rw [if_pos h4]
          have hne2 : n - 2 - 2 ≠ 2 := by omega
          simp only [cuspX, if_neg hne2]
        · rw [if_neg h4]
      · rw [if_neg h2]
    · rw [if_neg h3]
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2, cauchySum_single cuspX.coeff cuspX.coeff 2 hx1 hx0 (n - 2) (n - 2)]
        have h4 : ¬ (2 ≤ n - 2) := by omega
        rw [if_neg h4]
      · rw [if_neg h2]

private theorem cusp_maxIdeal_sq_vanish (p q : CuspPoly)
    (hp : InCuspMaxIdeal p) (hq : InCuspMaxIdeal q) :
    (cuspMul p q).coeff 2 = 0 ∧ (cuspMul p q).coeff 3 = 0 := by
  unfold InCuspMaxIdeal at hp hq
  constructor
  · simp only [cuspMul, cauchySum, hp, hq, p.vanish_one, q.vanish_one]
    omega
  · simp only [cuspMul, cauchySum, hp, hq, p.vanish_one, q.vanish_one]
    omega

private theorem cusp_cotangent_surj (a b : Int) :
    ∃ p : CuspPoly, InCuspMaxIdeal p ∧ p.coeff 2 = a ∧ p.coeff 3 = b :=
  ⟨⟨fun n => if n = 2 then a else if n = 3 then b else 0, rfl⟩, rfl, rfl, rfl⟩

private theorem cauchySum_euler (a b : Nat → Int) (n : Nat) :
    ∀ k : Nat, k ≤ n →
      (n : Int) * cauchySum a b n k =
        cauchySum a (fun j => (j : Int) * b j) n k +
        cauchySum (fun i => (i : Int) * a i) b n k
  | 0, _ => by
    simp only [cauchySum]
    have h0 : ((0 : Nat) : Int) * a 0 * b n = 0 := by omega
    rw [h0]
    have hmul : (n : Int) * (a 0 * b n) = a 0 * ((n : Int) * b n) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) (a 0), Int.mul_assoc]
    rw [hmul]
    omega
  | k + 1, hle => by
    simp only [cauchySum]
    have ih := cauchySum_euler a b n k (Nat.le_of_succ_le hle)
    rw [Int.mul_add, ih]
    have hsplit : (n : Int) = ((k + 1 : Nat) : Int) + ((n - (k + 1) : Nat) : Int) := by omega
    have hterm : (n : Int) * (a (k + 1) * b (n - (k + 1))) =
        a (k + 1) * (((n - (k + 1) : Nat) : Int) * b (n - (k + 1))) +
        (((k + 1 : Nat) : Int) * a (k + 1)) * b (n - (k + 1)) := by
      rw [hsplit, Int.add_mul]
      have h1 : ((k + 1 : Nat) : Int) * (a (k + 1) * b (n - (k + 1))) =
          (((k + 1 : Nat) : Int) * a (k + 1)) * b (n - (k + 1)) := (Int.mul_assoc _ _ _).symm
      have h2 : ((n - (k + 1) : Nat) : Int) * (a (k + 1) * b (n - (k + 1))) =
          a (k + 1) * (((n - (k + 1) : Nat) : Int) * b (n - (k + 1))) := by
        rw [← Int.mul_assoc, Int.mul_comm ((n - (k + 1) : Nat) : Int) (a (k + 1)), Int.mul_assoc]
      rw [h1, h2, Int.add_comm]
    rw [hterm]
    omega

private theorem eulerOp_isDerivation : IsCuspDerivation eulerOp := by
  refine ⟨?_, ?_⟩
  · intro p q n
    simp only [eulerOp, cuspAdd, Int.mul_add]
  · intro p q n
    simp only [eulerOp, cuspMul]
    exact cauchySum_euler p.coeff q.coeff n n (Nat.le_refl n)

/-! ## Section 6: Sharpness Counterexample (`Rep_ℤ(0 -> 1 -> 2, ba = 0)`) -/

private theorem thick_closed_under_ext {U W Q : QuiverRep}
    (i : QuiverHom U W) (p : QuiverHom W Q)
    (hSES : QuiverSES i p) (hU : InThickB U) (hQ : InThickB Q) :
    InThickB W := by
  intro w
  have hw : p.f1.toFun w = Q.V1.zero := hQ (p.f1.toFun w)
  rcases hSES.2.1.2.1.2 w hw with ⟨u, hu⟩
  rw [← hu, hU u, i.f1.map_zero]

/-- Natural-number scalar multiplication in an abelian group. -/
private def nsmulAb (A : AbGroup) : Nat → A.G → A.G
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmulAb A n x) x

private theorem nsmulAb_add (A : AbGroup) (m : Nat) :
    ∀ (n : Nat) (x : A.G), nsmulAb A (m + n) x = A.add (nsmulAb A m x) (nsmulAb A n x)
  | 0, x => by simp only [Nat.add_zero, nsmulAb, A.add_zero]
  | n + 1, x => by
    change A.add (nsmulAb A (m + n) x) x = A.add (nsmulAb A m x) (A.add (nsmulAb A n x) x)
    rw [nsmulAb_add A m n x, A.add_assoc]

private theorem nsmulAb_hom {A B : AbGroup} (f : AbHom A B) (x : A.G) :
    ∀ n : Nat, f.toFun (nsmulAb A n x) = nsmulAb B n (f.toFun x)
  | 0 => f.map_zero
  | n + 1 => by simp only [nsmulAb, f.map_add, nsmulAb_hom f x n]

/-- Integer scalar multiplication in an abelian group. -/
private def zsmulAb (A : AbGroup) (z : Int) (x : A.G) : A.G :=
  match z with
  | Int.ofNat n => nsmulAb A n x
  | Int.negSucc n => A.neg (nsmulAb A (n + 1) x)

private theorem zsmulAb_neg (A : AbGroup) (z : Int) (x : A.G) :
    zsmulAb A (-z) x = A.neg (zsmulAb A z x) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ m => rfl
  | negSucc n =>
    change nsmulAb A (n + 1) x = A.neg (A.neg (nsmulAb A (n + 1) x))
    have h1 : A.add (A.neg (A.neg (nsmulAb A (n + 1) x))) (A.neg (nsmulAb A (n + 1) x)) = A.zero :=
      A.add_left_neg _
    have h2 := congrArg (fun u => A.add u (nsmulAb A (n + 1) x)) h1
    rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h2
    exact h2.symm

private theorem nsmulAb_sub (A : AbGroup) (a b : Nat) (x : A.G) :
    A.add (nsmulAb A a x) (A.neg (nsmulAb A b x)) = zsmulAb A ((a : Int) - (b : Int)) x := by
  by_cases h : b ≤ a
  · have heq : (a : Int) - (b : Int) = Int.ofNat (a - b) := by
      change (a : Int) - (b : Int) = ((a - b : Nat) : Int); omega
    rw [heq]
    simp only [zsmulAb]
    have hsum : a = (a - b) + b := by omega
    have h1 : nsmulAb A a x = A.add (nsmulAb A (a - b) x) (nsmulAb A b x) :=
      (congrArg (fun k => nsmulAb A k x) hsum).trans (nsmulAb_add A (a - b) b x)
    rw [h1, A.add_assoc, ab_add_right_neg, A.add_zero]
  · have heq : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by
      change (a : Int) - (b : Int) = -(((b - a - 1 + 1 : Nat) : Int)); omega
    rw [heq]
    simp only [zsmulAb]
    have hsum : b = a + (b - a - 1 + 1) := by omega
    have h1 : nsmulAb A b x = A.add (nsmulAb A a x) (nsmulAb A (b - a - 1 + 1) x) :=
      (congrArg (fun k => nsmulAb A k x) hsum).trans (nsmulAb_add A a (b - a - 1 + 1) x)
    rw [h1, ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]

private theorem zsmulAb_add (A : AbGroup) (z1 z2 : Int) (x : A.G) :
    zsmulAb A (z1 + z2) x = A.add (zsmulAb A z1 x) (zsmulAb A z2 x) := by
  cases z1 with
  | ofNat m =>
    cases z2 with
    | ofNat n =>
      exact nsmulAb_add A m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + -(((n + 1 : Nat) : Int)) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h]
      exact (nsmulAb_sub A m (n + 1) x).symm
  | negSucc m =>
    cases z2 with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change -(((m + 1 : Nat) : Int)) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, A.add_comm]
      exact (nsmulAb_sub A n (m + 1) x).symm
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -(((m + 1 : Nat) : Int)) + -(((n + 1 : Nat) : Int)) = -(((m + n + 1 + 1 : Nat) : Int)); omega
      rw [h]
      simp only [zsmulAb]
      have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hidx, nsmulAb_add, ab_neg_add]

private theorem zsmulAb_hom {A B : AbGroup} (f : AbHom A B) (x : A.G) (z : Int) :
    f.toFun (zsmulAb A z x) = zsmulAb B z (f.toFun x) := by
  cases z with
  | ofNat n => exact nsmulAb_hom f x n
  | negSucc n => simp only [zsmulAb, f.map_neg, nsmulAb_hom]

private theorem zsmulAb_int (z : Int) : zsmulAb intAb z (1 : Int) = z := by
  have hnat : ∀ n : Nat, nsmulAb intAb n (1 : Int) = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      change intAb.add (nsmulAb intAb k (1 : Int)) (1 : Int) = ((k + 1 : Nat) : Int)
      rw [ih]
      change (k : Int) + (1 : Int) = ((k + 1 : Nat) : Int)
      omega
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    change intAb.neg (nsmulAb intAb (n + 1) (1 : Int)) = Int.negSucc n
    rw [hnat (n + 1)]
    rfl

private theorem repS0_proj_in_B (E : QuiverRep) (p : QuiverHom E repS0)
    (hE : InThickB E) (hsurj : IsSurjective p.f0) :
    ∃ s : QuiverHom repS0 E, ∀ x : intAb.G, p.f0.toFun (s.f0.toFun x) = x := by
  rcases hsurj (1 : Int) with ⟨e1, he1⟩
  let s0 : AbHom intAb E.V0 :=
    { toFun := fun z => zsmulAb E.V0 z e1
      map_zero := rfl
      map_add := fun z1 z2 => zsmulAb_add E.V0 z1 z2 e1
      map_neg := fun z => zsmulAb_neg E.V0 z e1 }
  let s : QuiverHom repS0 E :=
    { f0 := s0
      f1 := AbHom.zero zeroAb E.V1
      f2 := AbHom.zero zeroAb E.V2
      comm_a := fun x => (hE (E.a.toFun (s0.toFun x))).symm
      comm_b := fun _ => (E.b.map_zero).symm }
  refine ⟨s, ?_⟩
  intro x
  simp only [s, s0]
  rw [zsmulAb_hom p.f0 e1 x, he1]
  exact zsmulAb_int x

private theorem quiver_two_ext_exact :
    (IsInjective iotaS2P1.f0 ∧ IsExactAt iotaS2P1.f0 dP1P0.f0 ∧
     IsExactAt dP1P0.f0 piP0S0.f0 ∧ IsSurjective piP0S0.f0) ∧
    (IsInjective iotaS2P1.f1 ∧ IsExactAt iotaS2P1.f1 dP1P0.f1 ∧
     IsExactAt dP1P0.f1 piP0S0.f1 ∧ IsSurjective piP0S0.f1) ∧
    (IsInjective iotaS2P1.f2 ∧ IsExactAt iotaS2P1.f2 dP1P0.f2 ∧
     IsExactAt dP1P0.f2 piP0S0.f2 ∧ IsSurjective piP0S0.f2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro _ _ _; rfl
  · exact ⟨fun _ => rfl, fun _ _ => ⟨PUnit.unit, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun y hy => ⟨PUnit.unit, hy.symm⟩⟩
  · intro y; exact ⟨y, rfl⟩
  · intro _ _ _; rfl
  · exact ⟨fun _ => rfl, fun y hy => ⟨PUnit.unit, hy.symm⟩⟩
  · exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  · intro _; exact ⟨repP0.V1.zero, rfl⟩
  · intro x y hxy; exact hxy
  · exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨repP1.V2.zero, rfl⟩⟩
  · intro _; exact ⟨PUnit.unit, rfl⟩

private theorem quiver_not_left_effaceable (B : QuiverRep) (g : QuiverHom B repP0)
    (hB : InThickB B) :
    ¬ IsSurjective (AbHom.comp piP0S0.f0 g.f0) := by
  intro hsurj
  rcases hsurj (1 : Int) with ⟨x, hx⟩
  have h1 : g.f0.toFun x = repP0.a.toFun (g.f0.toFun x) := rfl
  have h2 : repP0.a.toFun (g.f0.toFun x) = g.f1.toFun (B.a.toFun x) := (g.comm_a x).symm
  have h3 : B.a.toFun x = B.V1.zero := hB (B.a.toFun x)
  have h0 : g.f0.toFun x = (0 : Int) := by
    rw [h1, h2, h3, g.f1.map_zero]
    rfl
  simp only [AbHom.comp, piP0S0, AbHom.id, h0] at hx
  change (0 : Int) = (1 : Int) at hx
  omega

/-! ## Section 7: Final Assembly of `OMA.solution` -/

end OMA.P_mo_322970

theorem OMA.solution : type_of% @OMA.S_mo_322970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_322970.triangulated_equiv_of_heart
  · exact OMA.P_mo_322970.ext_iso_of_left_effaceable
  · exact OMA.P_mo_322970.ext_iso_of_right_res
  · intro A r i0
    exact ⟨OMA.P_mo_322970.cech_homotopy_deg0 A r i0,
      fun p => OMA.P_mo_322970.cech_homotopy_succ A r p i0⟩
  · refine ⟨OMA.P_mo_322970.cusp_relation,
      OMA.P_mo_322970.cusp_maxIdeal_sq_vanish,
      OMA.P_mo_322970.cusp_cotangent_surj,
      OMA.P_mo_322970.eulerOp_isDerivation, ?_⟩
    decide
  · exact ⟨OMA.P_mo_322970.thick_closed_under_ext,
      OMA.P_mo_322970.repS0_proj_in_B,
      OMA.P_mo_322970.quiver_two_ext_exact,
      OMA.P_mo_322970.quiver_not_left_effaceable⟩
