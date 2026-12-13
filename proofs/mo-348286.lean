import OMAStatements.S_mo_348286

namespace OMA.S_mo_348286

/-! ## General Helper Lemmas for `SmallCat` and `eqToHom` -/

private theorem eqToHom_refl (C : SmallCat) {X : C.Obj} (h : X = X) :
    C.eqToHom h = C.id X := rfl

private theorem eqToHom_trans (C : SmallCat) {X Y Z : C.Obj} (h1 : X = Y) (h2 : Y = Z) :
    C.comp (C.eqToHom h2) (C.eqToHom h1) = C.eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact C.comp_id (C.id X)

private theorem eqToHom_symm_comp (C : SmallCat) {X Y : C.Obj} (h : X = Y) :
    C.comp (C.eqToHom h.symm) (C.eqToHom h) = C.id X := by
  subst h; exact C.comp_id (C.id X)

private theorem eqToHom_comp_symm (C : SmallCat) {X Y : C.Obj} (h : X = Y) :
    C.comp (C.eqToHom h) (C.eqToHom h.symm) = C.id Y := by
  subst h; exact C.comp_id (C.id X)

private theorem eqToHom_naturality_left (C : SmallCat) {X Y Z : C.Obj}
    (h : X = Y) (f : C.Hom Y Z) (g : C.Hom X Z)
    (heq : ∀ (h' : X = Y), h' ▸ g = f) :
    C.comp f (C.eqToHom h) = g := by
  subst h; rw [eqToHom_refl, C.comp_id]; exact (heq rfl).symm

private theorem iso_comp_inv_right {C : SmallCat} {X Y Z : C.Obj}
    (e : C.Iso Y Z) (f g : C.Hom X Y)
    (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp e.inv e.hom) f := by rw [e.hom_inv]
    _ = C.comp e.inv (C.comp e.hom f) := C.comp_assoc _ _ _
    _ = C.comp e.inv (C.comp e.hom g) := by rw [h]
    _ = C.comp (C.comp e.inv e.hom) g := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id Y) g := by rw [e.hom_inv]
    _ = g := C.id_comp g

private theorem iso_comp_hom_left {C : SmallCat} {X Y Z : C.Obj}
    (e : C.Iso X Y) (f g : C.Hom Y Z)
    (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  calc f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.hom e.inv) := by rw [e.inv_hom]
    _ = C.comp (C.comp f e.hom) e.inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp g e.hom) e.inv := by rw [h]
    _ = C.comp g (C.comp e.hom e.inv) := C.comp_assoc _ _ _
    _ = C.comp g (C.id Y) := by rw [e.inv_hom]
    _ = g := C.comp_id g

private theorem iso_hom_eq_of_inv_eq {C : SmallCat} {X Y Z : C.Obj}
    (e : C.Iso Y Z) (f : C.Hom X Z) (g : C.Hom X Y)
    (h : C.comp e.hom g = f) : g = C.comp e.inv f := by
  apply iso_comp_inv_right e
  rw [h, ← C.comp_assoc, e.inv_hom, C.id_comp]


private theorem eqToHom_mpr {C : SmallCat} {X₁ Y₁ X₂ Y₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (f : C.Hom X₂ Y₂)
    (heq : C.Hom X₁ Y₁ = C.Hom X₂ Y₂) :
    C.comp (C.eqToHom hy) (heq.mpr f) = C.comp f (C.eqToHom hx) := by
  subst hx; subst hy
  exact (C.id_comp f).trans (C.comp_id f).symm

private theorem eqToHom_mpr2 {C : SmallCat} {X₁ Y₁ X₂ Y₂ : C.Obj} {α : Type}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (f : C.Hom X₂ Y₂)
    (h1 : C.Hom X₁ Y₁ = α) (h2 : α = C.Hom X₂ Y₂) :
    C.comp (C.eqToHom hy) (h1.mpr (h2.mpr f)) = C.comp f (C.eqToHom hx) := by
  subst hx; subst hy; subst h1
  exact (C.id_comp f).trans (C.comp_id f).symm

private theorem dep_hom_eqToHom {C : SmallCat} {ι : Type} {x y : ι → C.Obj}
    (f : ∀ i, C.Hom (x i) (y i)) {a b : ι} (h : a = b) :
    C.comp (C.eqToHom (congrArg y h)) (f a) = C.comp (f b) (C.eqToHom (congrArg x h)) := by
  subst h; rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id]

private theorem eq_comp_of_eqToHom_cancel {C : SmallCat} {X₁ Y₁ X₂ Y₂ A B : C.Obj}
    {f : C.Hom X₁ Y₁} {g : C.Hom X₂ Y₂} {h : C.Hom A B}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    (hx1 : X₁ = A) (hy1 : Y₁ = B) (hx2 : X₂ = A) (hy2 : Y₂ = B)
    (hL : C.comp (C.eqToHom hy1) f = C.comp h (C.eqToHom hx1))
    (hR : C.comp (C.eqToHom hy2) g = C.comp h (C.eqToHom hx2)) :
    C.comp (C.eqToHom hy) f = C.comp g (C.eqToHom hx) := by
  subst hx1; subst hy1; subst hx2; subst hy2
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id] at hL hR ⊢
  exact hL.trans hR.symm

private theorem eq_comp_of_eqToHom_cancel2 {C : SmallCat} {X₁ Y₁ X₂ Y₂ A₁ B₁ A₂ B₂ : C.Obj}
    {f : C.Hom X₁ Y₁} {g : C.Hom X₂ Y₂} {h₁ : C.Hom A₁ B₁} {h₂ : C.Hom A₂ B₂}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    (hx1 : X₁ = A₁) (hy1 : Y₁ = B₁) (hx2 : X₂ = A₂) (hy2 : Y₂ = B₂)
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hL : C.comp (C.eqToHom hy1) f = C.comp h₁ (C.eqToHom hx1))
    (hR : C.comp (C.eqToHom hy2) g = C.comp h₂ (C.eqToHom hx2))
    (hM : C.comp (C.eqToHom hB) h₁ = C.comp h₂ (C.eqToHom hA)) :
    C.comp (C.eqToHom hy) f = C.comp g (C.eqToHom hx) := by
  subst hx1; subst hy1; subst hx2; subst hy2; subst hA; subst hB
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id] at hL hR hM ⊢
  exact hL.trans (hM.trans hR.symm)

private theorem eq_comp_of_eqToHom_comp {C : SmallCat} {X M Y A B D : C.Obj}
    {f : C.Hom X M} {g : C.Hom M Y} {k : C.Hom X Y}
    {fa : C.Hom A B} {gb : C.Hom B D} {kd : C.Hom A D}
    (hx : X = A) (hm : M = B) (hy : Y = D)
    (ha : C.comp (C.eqToHom hm) f = C.comp fa (C.eqToHom hx))
    (hb : C.comp (C.eqToHom hy) g = C.comp gb (C.eqToHom hm))
    (hc : C.comp (C.eqToHom hy) k = C.comp kd (C.eqToHom hx))
    (hcomp : C.comp gb fa = kd) :
    C.comp g f = k := by
  subst hx; subst hm; subst hy
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id] at ha hb hc
  rw [ha, hb, hc, hcomp]

private theorem comp_eqToHom_bridge {C : SmallCat} {A B C₁ D E F G : C.Obj}
    (h1 : A = B) (h2 : C₁ = D) (h3 : D = E) (h4 : B = F) (h5 : C₁ = E) (h6 : A = F)
    {p : C.Hom B C₁} {q : C.Hom F E} {r : C.Hom E G} {s : C.Hom F G}
    (hStep : C.comp (C.eqToHom h5) p = C.comp q (C.eqToHom h4))
    (hComp : C.comp r q = s) :
    C.comp r (C.comp (C.eqToHom h3) (C.comp (C.eqToHom h2) (C.comp p (C.eqToHom h1)))) =
    C.comp s (C.eqToHom h6) := by
  subst h1; subst h2; subst h3; subst h4
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id] at hStep
  simp only [eqToHom_refl, C.id_comp, C.comp_id, hStep, hComp]

private theorem insertBlockMap_lt {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin n) (hj : j.val < i.val)
    (hx : insertBlock n hn i x v j = x ⟨j.val, by omega⟩)
    (hy : insertBlock n hn i y w j = y ⟨j.val, by omega⟩) :
    C.comp (C.eqToHom hy) (insertBlockMap n hn i f g j) =
    C.comp (f ⟨j.val, by omega⟩) (C.eqToHom hx) := by
  have hlt : ((j.val).decLt i.val) = Decidable.isTrue hj := Subsingleton.elim _ _
  simp only [insertBlockMap, dite, hlt]
  exact eqToHom_mpr hx hy _ _

private theorem insertBlockMap_eq {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin n) (hj : j.val = i.val)
    (hx : insertBlock n hn i x v j = v)
    (hy : insertBlock n hn i y w j = w) :
    C.comp (C.eqToHom hy) (insertBlockMap n hn i f g j) =
    C.comp g (C.eqToHom hx) := by
  have hlt : ((j.val).decLt i.val) = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  have heq : instDecidableEqNat j.val i.val = Decidable.isTrue hj := Subsingleton.elim _ _
  simp only [insertBlockMap, dite, hlt, heq]
  exact eqToHom_mpr2 hx hy _ _ _

private theorem insertBlockMap_gt {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin n) (hj : i.val < j.val)
    (hx : insertBlock n hn i x v j = x ⟨j.val + (n - 1), by omega⟩)
    (hy : insertBlock n hn i y w j = y ⟨j.val + (n - 1), by omega⟩) :
    C.comp (C.eqToHom hy) (insertBlockMap n hn i f g j) =
    C.comp (f ⟨j.val + (n - 1), by omega⟩) (C.eqToHom hx) := by
  have hlt : ((j.val).decLt i.val) = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  have heq : instDecidableEqNat j.val i.val = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  simp only [insertBlockMap, dite, hlt, heq]
  exact eqToHom_mpr2 hx hy _ _ _

private theorem spliceAtMap_lt {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin (arity n k₁)) (hj : j.val < i.val)
    (hx : spliceAt n k₁ k₂ i x v j = x ⟨j.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩)
    (hy : spliceAt n k₁ k₂ i y w j = y ⟨j.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩) :
    C.comp (C.eqToHom hy) (spliceAtMap n k₁ k₂ i f g j) =
    C.comp (f ⟨j.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩) (C.eqToHom hx) := by
  have hlt : ((j.val).decLt i.val) = Decidable.isTrue hj := Subsingleton.elim _ _
  simp only [spliceAtMap, dite, hlt]
  exact eqToHom_mpr hx hy _ _

private theorem spliceAtMap_eq {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin (arity n k₁)) (hj : j.val = i.val)
    (hx : spliceAt n k₁ k₂ i x v j = v)
    (hy : spliceAt n k₁ k₂ i y w j = w) :
    C.comp (C.eqToHom hy) (spliceAtMap n k₁ k₂ i f g j) =
    C.comp g (C.eqToHom hx) := by
  have hlt : ((j.val).decLt i.val) = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  have heq : instDecidableEqNat j.val i.val = Decidable.isTrue hj := Subsingleton.elim _ _
  simp only [spliceAtMap, dite, hlt, heq]
  exact eqToHom_mpr2 hx hy _ _ _

private theorem spliceAtMap_gt {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin (arity n k₁)) (hj : i.val < j.val)
    (hx : spliceAt n k₁ k₂ i x v j = x ⟨j.val + k₂ * (n - 1), by have hjlt := j.isLt; unfold arity at hjlt ⊢; rw [Nat.add_mul]; omega⟩)
    (hy : spliceAt n k₁ k₂ i y w j = y ⟨j.val + k₂ * (n - 1), by have hjlt := j.isLt; unfold arity at hjlt ⊢; rw [Nat.add_mul]; omega⟩) :
    C.comp (C.eqToHom hy) (spliceAtMap n k₁ k₂ i f g j) =
    C.comp (f ⟨j.val + k₂ * (n - 1), by have hjlt := j.isLt; unfold arity at hjlt ⊢; rw [Nat.add_mul]; omega⟩) (C.eqToHom hx) := by
  have hlt : ((j.val).decLt i.val) = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  have heq : instDecidableEqNat j.val i.val = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  simp only [spliceAtMap, dite, hlt, heq]
  exact eqToHom_mpr2 hx hy _ _ _

private theorem swapAdjMap_eq0 {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j))
    (j : Fin n) (hj : j.val = i.val)
    (hx : swapAdj i x j = x ⟨i.val + 1, by omega⟩)
    (hy : swapAdj i y j = y ⟨i.val + 1, by omega⟩) :
    C.comp (C.eqToHom hy) (swapAdjMap i f j) =
    C.comp (f ⟨i.val + 1, by omega⟩) (C.eqToHom hx) := by
  have heq : instDecidableEqNat j.val i.val = Decidable.isTrue hj := Subsingleton.elim _ _
  simp only [swapAdjMap, dite, heq]
  exact eqToHom_mpr hx hy _ _

private theorem swapAdjMap_eq1 {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j))
    (j : Fin n) (hj : j.val = i.val + 1)
    (hx : swapAdj i x j = x ⟨i.val, by omega⟩)
    (hy : swapAdj i y j = y ⟨i.val, by omega⟩) :
    C.comp (C.eqToHom hy) (swapAdjMap i f j) =
    C.comp (f ⟨i.val, by omega⟩) (C.eqToHom hx) := by
  have heq1 : instDecidableEqNat j.val i.val = Decidable.isFalse (by omega) := Subsingleton.elim _ _
  have heq2 : instDecidableEqNat j.val (i.val + 1) = Decidable.isTrue hj := Subsingleton.elim _ _
  simp only [swapAdjMap, dite, heq1, heq2]
  exact eqToHom_mpr2 hx hy _ _ _

private theorem swapAdjMap_other {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j))
    (j : Fin n) (h1 : j.val ≠ i.val) (h2 : j.val ≠ i.val + 1)
    (hx : swapAdj i x j = x j)
    (hy : swapAdj i y j = y j) :
    C.comp (C.eqToHom hy) (swapAdjMap i f j) =
    C.comp (f j) (C.eqToHom hx) := by
  have heq1 : instDecidableEqNat j.val i.val = Decidable.isFalse h1 := Subsingleton.elim _ _
  have heq2 : instDecidableEqNat j.val (i.val + 1) = Decidable.isFalse h2 := Subsingleton.elim _ _
  simp only [swapAdjMap, dite, heq1, heq2]
  exact eqToHom_mpr2 hx hy _ _ _

/-! ## Part 1: Exact `n = 2` Recovery (`SemigroupalCat ↔ Coherent NArySemigroupalCat 2`) -/

private def fin2Pair {α : Type} (X Y : α) : Fin 2 → α :=
  fun i => if i.val = 0 then X else Y

private def fin3Triple {α : Type} (X Y Z : α) : Fin 3 → α :=
  fun i => if i.val = 0 then X else if i.val = 1 then Y else Z

private def fin4Quad {α : Type} (W X Y Z : α) : Fin 4 → α :=
  fun i => if i.val = 0 then W else if i.val = 1 then X else if i.val = 2 then Y else Z

private def semigroupalToNAry2 {C : SmallCat} (M : SemigroupalCat C) :
    NArySemigroupalCat C 2 (Nat.le_refl 2) where
  tensor x := M.tensor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
  tensorMap f := M.tensorMap (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
  tensor_id x := M.tensor_id (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
  tensor_comp g f := M.tensor_comp (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
  assoc i x := by
    rcases i with ⟨iv, hi⟩
    have hiv : iv = 0 := by omega
    subst hiv
    exact M.assoc (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
  assoc_nat i {_ _} f := by
    rcases i with ⟨iv, hi⟩
    have hiv : iv = 0 := by omega
    subst hiv
    exact M.assoc_nat (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩)

private theorem semigroupalToNAry2_coherent {C : SmallCat} (M : SemigroupalCat C) :
    (semigroupalToNAry2 M).Coherent := by
  intro x
  change C.comp (M.assoc (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (M.tensor (x ⟨2, by omega⟩) (x ⟨3, by omega⟩))).hom
      (C.comp (C.id _) (M.assoc (M.tensor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)).hom) =
    C.comp (C.id _)
      (C.comp (M.tensorMap (C.id (x ⟨0, by omega⟩)) (C.comp (M.assoc (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)).hom (C.id _)))
        (C.comp (C.id _)
          (C.comp (M.assoc (x ⟨0, by omega⟩) (M.tensor (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)) (x ⟨3, by omega⟩)).hom
            (C.comp (C.id _)
              (C.comp (M.tensorMap (M.assoc (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)).hom (C.id (x ⟨3, by omega⟩)))
                (C.id _))))))
  simp only [C.id_comp, C.comp_id]
  exact M.pentagon (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)

private theorem insertBlock_2_0 {α : Type} (t : (Fin 2 → α) → α) (X Y Z : α) :
    insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)
      (t (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z))) =
    fin2Pair (t (fin2Pair X Y)) Z := by
  funext j; rcases j with ⟨jv, hj⟩
  by_cases h0 : jv = 0
  · subst h0; dsimp only [insertBlock, fin2Pair]; rw [dif_neg (by omega), dif_pos rfl]
    congr 1; funext m; rcases m with ⟨mv, hm⟩
    by_cases hm0 : mv = 0
    · subst hm0; rfl
    · have hm1 : mv = 1 := by omega
      subst hm1; rfl
  · have h1 : jv = 1 := by omega
    subst h1; rfl

private theorem insertBlock_2_1 {α : Type} (t : (Fin 2 → α) → α) (X Y Z : α) :
    insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fin3Triple X Y Z)
      (t (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fin3Triple X Y Z))) =
    fin2Pair X (t (fin2Pair Y Z)) := by
  funext j; rcases j with ⟨jv, hj⟩
  by_cases h0 : jv = 0
  · subst h0; rfl
  · have h1 : jv = 1 := by omega
    subst h1; dsimp only [insertBlock, fin2Pair]; rw [dif_neg (by omega), dif_pos rfl]
    congr 1; funext m; rcases m with ⟨mv, hm⟩
    by_cases hm0 : mv = 0
    · subst hm0; rfl
    · have hm1 : mv = 1 := by omega
      subst hm1; rfl

private def nAry2TensorMap {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2))
    {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.Hom (N.tensor (fin2Pair X₁ X₂)) (N.tensor (fin2Pair Y₁ Y₂)) :=
  N.tensorMap (fun i => match i with | ⟨0, _⟩ => f | ⟨1, _⟩ => g)

private theorem nAry2_tensorMap_eqToHom {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2))
    {x₁ y₁ x₂ y₂ : Fin 2 → C.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : ∀ i : Fin 2, C.Hom (x₁ i) (y₁ i))
    (g : ∀ i : Fin 2, C.Hom (x₂ i) (y₂ i))
    (hfg : ∀ i : Fin 2, C.comp (C.eqToHom (congrFun hy i)) (f i) =
      C.comp (g i) (C.eqToHom (congrFun hx i))) :
    C.comp (C.eqToHom (congrArg N.tensor hy)) (N.tensorMap f) =
    C.comp (N.tensorMap g) (C.eqToHom (congrArg N.tensor hx)) := by
  subst hx; subst hy
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id]
  congr 1; funext i
  have hi := hfg i
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id] at hi
  exact hi

private def nAry2ToSemigroupal {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2))
    (hCoh : N.Coherent) : SemigroupalCat C where
  tensor X Y := N.tensor (fin2Pair X Y)
  tensorMap f g := nAry2TensorMap N f g
  tensor_id X Y := by
    dsimp only [nAry2TensorMap]
    have h : (fun i : Fin 2 => match i with | ⟨0, _⟩ => C.id X | ⟨1, _⟩ => C.id Y) =
      fun i : Fin 2 => C.id (fin2Pair X Y i) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [h, N.tensor_id]
  tensor_comp g₁ g₂ f₁ f₂ := by
    dsimp only [nAry2TensorMap]
    rw [← N.tensor_comp]
    congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  assoc X Y Z :=
    C.isoTrans
      (C.isoTrans (C.eqToIso (congrArg N.tensor (insertBlock_2_0 N.tensor X Y Z).symm))
        (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)))
      (C.eqToIso (congrArg N.tensor (insertBlock_2_1 N.tensor X Y Z)))
  assoc_nat {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f g h := by
    dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
    let f3 : ∀ j : Fin 3, C.Hom (fin3Triple X₁ Y₁ Z₁ j) (fin3Triple X₂ Y₂ Z₂ j) :=
      fun j => match j with | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨2, _⟩ => h
    have hnat := N.assoc_nat ⟨0, by omega⟩ f3
    have hL : C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₂ Y₂ Z₂).symm))
        (nAry2TensorMap N (nAry2TensorMap N f g) h) =
      C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
        (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩))))
        (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm)) := by
      apply nAry2_tensorMap_eqToHom N (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm (insertBlock_2_0 N.tensor X₂ Y₂ Z₂).symm
      intro i
      match i with
      | ⟨0, _⟩ =>
          have h0 := insertBlockMap_eq 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
            (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩)) ⟨0, by omega⟩ rfl rfl rfl
          have h0' : insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
              (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩)) ⟨0, by omega⟩ =
            N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩) :=
            (C.id_comp _).symm.trans (h0.trans (C.comp_id _))
          rw [h0']
          apply nAry2_tensorMap_eqToHom N
            (by funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
            (by funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          intro m; match m with
          | ⟨0, _⟩ => exact (C.id_comp f).trans (C.comp_id f).symm
          | ⟨1, _⟩ => exact (C.id_comp g).trans (C.comp_id g).symm
      | ⟨1, _⟩ =>
          have h1 := insertBlockMap_gt 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
            (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩)) ⟨1, by omega⟩ Nat.zero_lt_one rfl rfl
          have h1' : insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
              (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩)) ⟨1, by omega⟩ = h :=
            (C.id_comp _).symm.trans (h1.trans (C.comp_id _))
          rw [h1']
          exact (C.id_comp h).trans (C.comp_id h).symm
    have hR : C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
        (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ f3
          (N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩)))) =
      C.comp (nAry2TensorMap N f (nAry2TensorMap N g h))
        (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₁ Y₁ Z₁))) := by
      apply nAry2_tensorMap_eqToHom N (insertBlock_2_1 N.tensor X₁ Y₁ Z₁) (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)
      intro i
      match i with
      | ⟨0, _⟩ =>
          exact insertBlockMap_lt 2 (Nat.le_refl 2) ⟨1, by omega⟩ f3
            (N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩)) ⟨0, by omega⟩ Nat.zero_lt_one rfl rfl
      | ⟨1, hlt⟩ =>
          have h1 := insertBlockMap_eq 2 (Nat.le_refl 2) ⟨1, by omega⟩ f3
            (N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩)) ⟨1, hlt⟩ rfl rfl rfl
          have h1' : insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ f3
              (N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩)) ⟨1, hlt⟩ =
            N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩) :=
            (C.id_comp _).symm.trans (h1.trans (C.comp_id _))
          refine (congrArg (C.comp _) h1').trans ?_
          apply nAry2_tensorMap_eqToHom N
            (by funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
            (by funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          intro m; match m with
          | ⟨0, _⟩ => exact (C.id_comp g).trans (C.comp_id g).symm
          | ⟨1, _⟩ => exact (C.id_comp h).trans (C.comp_id h).symm
    dsimp only at hnat
    calc C.comp (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₂ Y₂ Z₂)).hom
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₂ Y₂ Z₂).symm))))
            (nAry2TensorMap N (nAry2TensorMap N f g) h)
        = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₂ Y₂ Z₂)).hom
              (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₂ Y₂ Z₂).symm))
                (nAry2TensorMap N (nAry2TensorMap N f g) h))) := by simp only [C.comp_assoc]
      _ = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₂ Y₂ Z₂)).hom
              (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
                  (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩))))
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm)))) := by rw [hL]; rfl
      _ = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
            (C.comp (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₂ Y₂ Z₂)).hom
              (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ f3
                  (N.tensorMap (fun m : Fin 2 => f3 ⟨0 + m.val, by omega⟩)))))
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm))) :=
            congrArg (C.comp _) (C.comp_assoc _ _ _).symm
      _ = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
            (C.comp (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ f3
                  (N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩))))
              (N.assoc ⟨0, by omega⟩ (fin3Triple X₁ Y₁ Z₁)).hom)
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm))) := by rw [hnat]; rfl
      _ = C.comp (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₂ Y₂ Z₂)))
              (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ f3
                  (N.tensorMap (fun m : Fin 2 => f3 ⟨1 + m.val, by omega⟩)))))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₁ Y₁ Z₁)).hom
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm))) :=
            (congrArg (C.comp _) (C.comp_assoc _ _ _)).trans (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (nAry2TensorMap N f (nAry2TensorMap N g h))
              (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₁ Y₁ Z₁))))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₁ Y₁ Z₁)).hom
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm))) := by rw [hR]; rfl
      _ = C.comp (nAry2TensorMap N f (nAry2TensorMap N g h))
            (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X₁ Y₁ Z₁)))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X₁ Y₁ Z₁)).hom
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X₁ Y₁ Z₁).symm)))) := by simp only [C.comp_assoc]
  pentagon W X Y Z := by
    have hC := hCoh (fin4Quad W X Y Z)
    have eq_outerTop : (fun j : Fin 3 =>
        if _hj : j.val = 0 then N.tensor (fun j : Fin 2 => fin4Quad W X Y Z ⟨j.val, by omega⟩)
        else fin4Quad W X Y Z ⟨j.val + 1, by omega⟩) =
      fin3Triple (N.tensor (fin2Pair W X)) Y Z := by
      funext j; match j with
      | ⟨0, _⟩ =>
          dsimp only [fin3Triple]; rw [dif_pos rfl, if_pos rfl]
          congr 1; funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    have eq_innerTop : (fun j : Fin 3 =>
        if _hj1 : j.val < 2 then fin4Quad W X Y Z ⟨j.val, by omega⟩
        else if _hj2 : j.val = 2 then N.tensor (fun j : Fin 2 => fin4Quad W X Y Z ⟨2 + j.val, by omega⟩)
        else fin4Quad W X Y Z ⟨j.val + 1, by omega⟩) =
      fin3Triple W X (N.tensor (fin2Pair Y Z)) := by
      funext j; match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
          dsimp only [fin3Triple]; rw [dif_neg (by omega), dif_pos rfl, if_neg (by omega), if_neg (by omega)]
          congr 1; funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have eq_left2 : (fun j : Fin 3 => fin4Quad W X Y Z ⟨j.val, by omega⟩) = fin3Triple W X Y := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have eq_right2 : (fun j : Fin 3 => fin4Quad W X Y Z ⟨1 + j.val, by omega⟩) = fin3Triple X Y Z := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have eq_midOuter : (fun j : Fin 3 =>
        if _hj0 : j.val = 0 then fin4Quad W X Y Z ⟨0, by omega⟩
        else if _hj1 : j.val = 1 then N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩
          (fun j : Fin 3 => fin4Quad W X Y Z ⟨j.val, by omega⟩))
        else fin4Quad W X Y Z ⟨j.val + 1, by omega⟩) =
      fin3Triple W (N.tensor (fin2Pair X Y)) Z := by
      funext j; match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
          dsimp only [fin3Triple]; rw [dif_neg (by omega), dif_pos rfl, if_neg (by omega), if_pos rfl]
          congr 1; funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    have hAux :
        ∀ (ot it l2 r2 mo : Fin 3 → C.Obj)
          (hot : ot = fin3Triple (N.tensor (fin2Pair W X)) Y Z)
          (hit : it = fin3Triple W X (N.tensor (fin2Pair Y Z)))
          (hl2 : l2 = fin3Triple W X Y)
          (hr2 : r2 = fin3Triple X Y Z)
          (hmo : mo = fin3Triple W (N.tensor (fin2Pair X Y)) Z)
          (hTopMid : insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ ot (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ ot)) =
            insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ it (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ it)))
          (hStart : insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ ot (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ ot)) =
            insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ ot (N.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ l2 (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ l2)))))
          (hBot1 : insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ ot (N.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ l2 (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ l2)))) =
            insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ mo (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ mo)))
          (hBot2 : insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ mo (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ mo)) =
            insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ mo (N.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ r2 (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ r2)))))
          (hEnd : insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ mo (N.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ r2 (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ r2)))) =
            insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ it (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ it))),
        C.comp (N.assoc ⟨0, by omega⟩ it).hom
          (C.comp (C.eqToHom (congrArg N.tensor hTopMid)) (N.assoc ⟨0, by omega⟩ ot).hom) =
        C.comp (C.eqToHom (congrArg N.tensor hEnd))
          (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun _ => C.id _)
              (N.assocChain r2 (2 - 1) (Nat.le_refl _)).hom))
            (C.comp (C.eqToHom (congrArg N.tensor hBot2))
              (C.comp (N.assoc ⟨0, by omega⟩ mo).hom
                (C.comp (C.eqToHom (congrArg N.tensor hBot1))
                  (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun _ => C.id _)
                      (N.assoc ⟨0, by omega⟩ l2).hom))
                    (C.eqToHom (congrArg N.tensor hStart))))))) →
        C.comp
          (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X (N.tensor (fin2Pair Y Z)))).hom
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X (N.tensor (fin2Pair Y Z))).symm))))
          (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor (N.tensor (fin2Pair W X)) Y Z)))
            (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple (N.tensor (fin2Pair W X)) Y Z)).hom
              (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm)))) =
        C.comp
          (nAry2TensorMap N (C.id W)
            (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X Y Z)))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X Y Z).symm)))))
          (C.comp
            (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W (N.tensor (fin2Pair X Y)) Z)))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W (N.tensor (fin2Pair X Y)) Z)).hom
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W (N.tensor (fin2Pair X Y)) Z).symm))))
            (nAry2TensorMap N
              (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X Y)))
                (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom
                  (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X Y).symm))))
              (C.id Z))) := by
      intro ot it l2 r2 mo hot hit hl2 hr2 hmo hTopMid hStart hBot1 hBot2 hEnd hEq
      subst hot; subst hit; subst hl2; subst hr2; subst hmo
      have hCh : (N.assocChain (fin3Triple X Y Z) (2 - 1) (Nat.le_refl _)).hom =
        (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom := C.comp_id _
      rw [hCh] at hEq
      have hStep1 :
          C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W (N.tensor (fin2Pair X Y)) Z).symm))
            (nAry2TensorMap N
              (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X Y)))
                (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom
                  (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X Y).symm))))
              (C.id Z)) =
          C.comp (C.eqToHom (congrArg N.tensor hBot1))
            (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun _ => C.id _)
                (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom))
              (C.comp (C.eqToHom (congrArg N.tensor hStart))
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm)))) := by
        rw [eqToHom_trans, ← C.comp_assoc]
        apply iso_comp_inv_right (C.eqToIso (congrArg N.tensor hBot1).symm)
        dsimp only [SmallCat.eqToIso]
        rw [← C.comp_assoc, eqToHom_trans, ← C.comp_assoc, eqToHom_symm_comp, C.id_comp]
        apply nAry2_tensorMap_eqToHom N
          ((insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm.trans hStart)
          ((insertBlock_2_0 N.tensor W (N.tensor (fin2Pair X Y)) Z).symm.trans hBot1.symm)
        intro i; match i with
        | ⟨0, _⟩ =>
            have hi0 := insertBlockMap_eq 2 (Nat.le_refl 2) ⟨0, by omega⟩
              (fun x => C.id (fin3Triple (N.tensor (fin2Pair W X)) Y Z x))
              (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom ⟨0, by omega⟩ rfl rfl rfl
            have hi0' : insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩
                (fun x => C.id (fin3Triple (N.tensor (fin2Pair W X)) Y Z x))
                (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom ⟨0, by omega⟩ =
              (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom :=
              (C.id_comp _).symm.trans (hi0.trans (C.comp_id _))
            rw [hi0']
            dsimp only
            refine (C.comp_assoc _ _ _).symm.trans ?_
            refine (congrArg (fun k => C.comp k _) (C.comp_assoc _ _ _).symm).trans ?_
            refine (congrArg (fun k => C.comp (C.comp k _) _) ((eqToHom_trans C _ _).trans (eqToHom_refl C _))).trans ?_
            exact congrArg (fun k => C.comp k _) (C.id_comp _)
        | ⟨1, _⟩ =>
            have hi1 := insertBlockMap_gt 2 (Nat.le_refl 2) ⟨0, by omega⟩
              (fun x => C.id (fin3Triple (N.tensor (fin2Pair W X)) Y Z x))
              (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom ⟨1, by omega⟩ Nat.zero_lt_one rfl rfl
            have hi1' : insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩
                (fun x => C.id (fin3Triple (N.tensor (fin2Pair W X)) Y Z x))
                (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom ⟨1, by omega⟩ = C.id Z :=
              (C.id_comp _).symm.trans (hi1.trans (C.comp_id _))
            rw [hi1']
            exact (C.id_comp _).trans (C.comp_id _).symm
      have hStep3 :
          C.comp (nAry2TensorMap N (C.id W)
              (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X Y Z)))
                (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom
                  (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X Y Z).symm)))))
            (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W (N.tensor (fin2Pair X Y)) Z))) =
          C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
            (C.comp (C.eqToHom (congrArg N.tensor hEnd))
              (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun _ => C.id _)
                  (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom))
                (C.eqToHom (congrArg N.tensor hBot2)))) := by
        have hSym : C.comp (C.eqToHom (congrArg N.tensor (hEnd.trans (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z))))))
            (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun _ => C.id _)
              (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom)) =
          C.comp (nAry2TensorMap N (C.id W)
              (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X Y Z)))
                (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom
                  (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X Y Z).symm)))))
            (C.eqToHom (congrArg N.tensor (hBot2.symm.trans (insertBlock_2_1 N.tensor W (N.tensor (fin2Pair X Y)) Z)))) := by
          apply nAry2_tensorMap_eqToHom N
            (hBot2.symm.trans (insertBlock_2_1 N.tensor W (N.tensor (fin2Pair X Y)) Z))
            (hEnd.trans (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z))))
          intro i; match i with
          | ⟨0, _⟩ =>
              exact insertBlockMap_lt 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun _ => C.id _)
                (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom ⟨0, by omega⟩ Nat.zero_lt_one rfl rfl
          | ⟨1, _⟩ =>
              have hi1 := insertBlockMap_eq 2 (Nat.le_refl 2) ⟨1, by omega⟩
                (fun x => C.id (fin3Triple W (N.tensor (fin2Pair X Y)) Z x))
                (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom ⟨1, by omega⟩ rfl rfl rfl
              have hi1' : insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩
                  (fun x => C.id (fin3Triple W (N.tensor (fin2Pair X Y)) Z x))
                  (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom ⟨1, by omega⟩ =
                (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom :=
                (C.id_comp _).symm.trans (hi1.trans (C.comp_id _))
              rw [hi1']
              dsimp only
              refine Eq.symm ?_
              refine (C.comp_assoc _ _ _).trans ?_
              refine (congrArg (C.comp _) (C.comp_assoc _ _ _)).trans ?_
              refine (congrArg (fun k => C.comp _ (C.comp _ k)) ((eqToHom_trans C _ _).trans (eqToHom_refl C _))).trans ?_
              exact congrArg (C.comp _) (C.comp_id _)
        refine Eq.symm ?_
        rw [← C.comp_assoc, eqToHom_trans, ← C.comp_assoc, hSym, C.comp_assoc, eqToHom_trans]
      have hMidEq : C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X (N.tensor (fin2Pair Y Z))).symm))
          (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor (N.tensor (fin2Pair W X)) Y Z))) =
        C.eqToHom (congrArg N.tensor hTopMid) := by
        rw [eqToHom_trans]
      calc C.comp
            (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X (N.tensor (fin2Pair Y Z)))).hom
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X (N.tensor (fin2Pair Y Z))).symm))))
            (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor (N.tensor (fin2Pair W X)) Y Z)))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple (N.tensor (fin2Pair W X)) Y Z)).hom
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm))))
          = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
              (C.comp (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X (N.tensor (fin2Pair Y Z)))).hom
                (C.comp (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X (N.tensor (fin2Pair Y Z))).symm))
                  (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor (N.tensor (fin2Pair W X)) Y Z))))
                  (N.assoc ⟨0, by omega⟩ (fin3Triple (N.tensor (fin2Pair W X)) Y Z)).hom))
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm))) := by
              simp only [C.comp_assoc]
        _ = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
              (C.comp (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X (N.tensor (fin2Pair Y Z)))).hom
                (C.comp (C.eqToHom (congrArg N.tensor hTopMid))
                  (N.assoc ⟨0, by omega⟩ (fin3Triple (N.tensor (fin2Pair W X)) Y Z)).hom))
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm))) := by
              rw [hMidEq]
        _ = C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
              (C.comp (C.comp (C.eqToHom (congrArg N.tensor hEnd))
                (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun _ => C.id _)
                    (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom))
                  (C.comp (C.eqToHom (congrArg N.tensor hBot2))
                    (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W (N.tensor (fin2Pair X Y)) Z)).hom
                      (C.comp (C.eqToHom (congrArg N.tensor hBot1))
                        (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun _ => C.id _)
                            (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom))
                          (C.eqToHom (congrArg N.tensor hStart))))))))
                (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm))) := by
              rw [hEq]
        _ = C.comp (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X (N.tensor (fin2Pair Y Z)))))
              (C.comp (C.eqToHom (congrArg N.tensor hEnd))
                (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun _ => C.id _)
                    (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom))
                  (C.eqToHom (congrArg N.tensor hBot2)))))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W (N.tensor (fin2Pair X Y)) Z)).hom
                (C.comp (C.eqToHom (congrArg N.tensor hBot1))
                  (C.comp (N.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun _ => C.id _)
                      (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom))
                    (C.comp (C.eqToHom (congrArg N.tensor hStart))
                      (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor (N.tensor (fin2Pair W X)) Y Z).symm)))))) := by
              simp only [C.comp_assoc]
        _ = C.comp (C.comp (nAry2TensorMap N (C.id W)
                (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor X Y Z)))
                  (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple X Y Z)).hom
                    (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor X Y Z).symm)))))
              (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W (N.tensor (fin2Pair X Y)) Z))))
              (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W (N.tensor (fin2Pair X Y)) Z)).hom
                (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W (N.tensor (fin2Pair X Y)) Z).symm))
                  (nAry2TensorMap N
                    (C.comp (C.eqToHom (congrArg N.tensor (insertBlock_2_1 N.tensor W X Y)))
                      (C.comp (N.assoc ⟨0, by omega⟩ (fin3Triple W X Y)).hom
                        (C.eqToHom (congrArg N.tensor (insertBlock_2_0 N.tensor W X Y).symm))))
                    (C.id Z)))) := by
              rw [← hStep3, ← hStep1]
        _ = _ := by simp only [C.comp_assoc]
    dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
    dsimp only at hC
    exact hAux _ _ _ _ _ eq_outerTop eq_innerTop eq_left2 eq_right2 eq_midOuter
      (by rw [eq_outerTop, eq_innerTop, insertBlock_2_1, insertBlock_2_0])
      (by rw [eq_outerTop, eq_left2, insertBlock_2_0, insertBlock_2_0]; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      (by rw [eq_outerTop, eq_left2, eq_midOuter, insertBlock_2_1, insertBlock_2_0]; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      (by rw [eq_midOuter, eq_right2, insertBlock_2_0, insertBlock_2_1]; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      (by rw [eq_midOuter, eq_right2, eq_innerTop, insertBlock_2_1, insertBlock_2_1]; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      hC

/-! ## Part 2: Unbiased Operadic `n`-ary Category → Coherent Biased `n`-ary Semigroupal Category -/

private def isoSymm {C : SmallCat} {X Y : C.Obj} (e : C.Iso X Y) : C.Iso Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def castArity1 {α : Type} (n : Nat) (hn : 2 ≤ n) (x : Fin n → α) : Fin (arity n 1) → α :=
  fun i => x ⟨i.val, by have hi := i.isLt; unfold arity at hi; omega⟩

private def castArity2 {α : Type} (n : Nat) (hn : 2 ≤ n) (x : Fin (2 * n - 1) → α) : Fin (arity n 2) → α :=
  fun i => x ⟨i.val, by have hi := i.isLt; unfold arity at hi; omega⟩

private def castArity3 {α : Type} (n : Nat) (hn : 2 ≤ n) (x : Fin (3 * n - 2) → α) : Fin (arity n 3) → α :=
  fun i => x ⟨i.val, by have hi := i.isLt; unfold arity at hi; omega⟩

private theorem unbiased_prodMap_eqToHom {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat)
    {x₁ y₁ x₂ y₂ : Fin (arity n k) → C.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : ∀ i : Fin (arity n k), C.Hom (x₁ i) (y₁ i))
    (g : ∀ i : Fin (arity n k), C.Hom (x₂ i) (y₂ i))
    (hfg : ∀ i : Fin (arity n k), C.comp (C.eqToHom (congrFun hy i)) (f i) =
      C.comp (g i) (C.eqToHom (congrFun hx i))) :
    C.comp (C.eqToHom (congrArg (U.prod k) hy)) (U.prodMap k f) =
    C.comp (U.prodMap k g) (C.eqToHom (congrArg (U.prod k) hx)) := by
  subst hx; subst hy
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id]
  congr 1; funext i
  have hi := hfg i
  rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id] at hi
  exact hi

private theorem castArity1_insertBlock {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (j : Fin n) (x : Fin (2 * n - 1) → C.Obj) :
    castArity1 n hn (insertBlock n hn j x (U.prod 1 (castArity1 n hn (sliceBlock n hn j x)))) =
    spliceAt n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (castArity2 n hn x)
      (U.prod 1 (subBlock n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (castArity2 n hn x))) := by
  funext m
  dsimp only [castArity1, insertBlock, spliceAt, castArity2]
  by_cases h1 : m.val < j.val
  · rw [dif_pos h1, dif_pos h1]
  · by_cases h2 : m.val = j.val
    · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]; rfl
    · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
      congr 1; exact Fin.ext (by dsimp only; omega)

private def toProd2 {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (j : Fin n) (x : Fin (2 * n - 1) → C.Obj) :
    C.Iso
      (U.prod 1 (castArity1 n hn (insertBlock n hn j x (U.prod 1 (castArity1 n hn (sliceBlock n hn j x))))))
      (U.prod 2 (castArity2 n hn x)) :=
  C.isoTrans
    (C.eqToIso (congrArg (U.prod 1) (castArity1_insertBlock U j x)))
    (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (castArity2 n hn x))

private theorem toProd2_nat {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (j : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} (f : ∀ m : Fin (2 * n - 1), C.Hom (x m) (y m)) :
    C.comp (toProd2 U j y).hom
      (U.prodMap 1 (fun m =>
        insertBlockMap n hn j f
          (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩))
          ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩)) =
    C.comp (U.prodMap 2 (fun m => f ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩))
      (toProd2 U j x).hom := by
  dsimp only [toProd2, SmallCat.isoTrans, SmallCat.eqToIso]
  have hcast :
      C.comp (C.eqToHom (congrArg (U.prod 1) (castArity1_insertBlock U j y)))
        (U.prodMap 1 (fun m =>
          insertBlockMap n hn j f
            (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩))
            ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩)) =
      C.comp (U.prodMap 1 (spliceAtMap n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
          (fun m => f ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩)
          (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩))))
        (C.eqToHom (congrArg (U.prod 1) (castArity1_insertBlock U j x))) := by
    apply unbiased_prodMap_eqToHom U 1 (castArity1_insertBlock U j x) (castArity1_insertBlock U j y)
    intro m
    have hm := m.isLt; have hj := j.isLt
    by_cases h1 : m.val < j.val
    · have hx1 : insertBlock n hn j x (U.prod 1 (castArity1 n hn (sliceBlock n hn j x))) ⟨m.val, by unfold arity at hm; omega⟩ = x ⟨m.val, by unfold arity at hm; omega⟩ := by
        dsimp only [insertBlock]; rw [dif_pos h1]
      have hy1 : insertBlock n hn j y (U.prod 1 (castArity1 n hn (sliceBlock n hn j y))) ⟨m.val, by unfold arity at hm; omega⟩ = y ⟨m.val, by unfold arity at hm; omega⟩ := by
        dsimp only [insertBlock]; rw [dif_pos h1]
      have hx2 : spliceAt n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x) (U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x))) m = x ⟨m.val, by unfold arity at hm; omega⟩ := by
        dsimp only [spliceAt, castArity2]; rw [dif_pos h1]
      have hy2 : spliceAt n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y) (U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y))) m = y ⟨m.val, by unfold arity at hm; omega⟩ := by
        dsimp only [spliceAt, castArity2]; rw [dif_pos h1]
      have hL := insertBlockMap_lt n hn j f (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩)) ⟨m.val, by unfold arity at hm; omega⟩ h1 hx1 hy1
      have hR := spliceAtMap_lt n 1 1 ⟨j.val, by unfold arity; omega⟩ (fun m => f ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩) (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩)) m h1 hx2 hy2
      exact eq_comp_of_eqToHom_cancel _ _ hx1 hy1 hx2 hy2 hL hR
    · by_cases h2 : m.val = j.val
      · have hx1 : insertBlock n hn j x (U.prod 1 (castArity1 n hn (sliceBlock n hn j x))) ⟨m.val, by unfold arity at hm; omega⟩ = U.prod 1 (castArity1 n hn (sliceBlock n hn j x)) := by
          dsimp only [insertBlock]; rw [dif_neg h1, dif_pos h2]
        have hy1 : insertBlock n hn j y (U.prod 1 (castArity1 n hn (sliceBlock n hn j y))) ⟨m.val, by unfold arity at hm; omega⟩ = U.prod 1 (castArity1 n hn (sliceBlock n hn j y)) := by
          dsimp only [insertBlock]; rw [dif_neg h1, dif_pos h2]
        have hx2 : spliceAt n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x) (U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x))) m = U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x)) := by
          dsimp only [spliceAt]; rw [dif_neg h1, dif_pos h2]
        have hy2 : spliceAt n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y) (U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y))) m = U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y)) := by
          dsimp only [spliceAt]; rw [dif_neg h1, dif_pos h2]
        have hL := insertBlockMap_eq n hn j f (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩)) ⟨m.val, by unfold arity at hm; omega⟩ h2 hx1 hy1
        have hR := spliceAtMap_eq n 1 1 ⟨j.val, by unfold arity; omega⟩ (fun m => f ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩) (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩)) m h2 hx2 hy2
        exact eq_comp_of_eqToHom_cancel _ _ hx1 hy1 hx2 hy2 hL hR
      · have hgt : j.val < m.val := by omega
        have hx1 : insertBlock n hn j x (U.prod 1 (castArity1 n hn (sliceBlock n hn j x))) ⟨m.val, by unfold arity at hm; omega⟩ = x ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ := by
          dsimp only [insertBlock]; rw [dif_neg h1, dif_neg h2]
        have hy1 : insertBlock n hn j y (U.prod 1 (castArity1 n hn (sliceBlock n hn j y))) ⟨m.val, by unfold arity at hm; omega⟩ = y ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ := by
          dsimp only [insertBlock]; rw [dif_neg h1, dif_neg h2]
        have hx2 : spliceAt n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x) (U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn x))) m = x ⟨m.val + 1 * (n - 1), by unfold arity at hm; omega⟩ := by
          dsimp only [spliceAt, castArity2]; rw [dif_neg h1, dif_neg h2]
        have hy2 : spliceAt n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y) (U.prod 1 (subBlock n 1 1 ⟨j.val, by unfold arity; omega⟩ (castArity2 n hn y))) m = y ⟨m.val + 1 * (n - 1), by unfold arity at hm; omega⟩ := by
          dsimp only [spliceAt, castArity2]; rw [dif_neg h1, dif_neg h2]
        have hL := insertBlockMap_gt n hn j f (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩)) ⟨m.val, by unfold arity at hm; omega⟩ hgt hx1 hy1
        have hR := spliceAtMap_gt n 1 1 ⟨j.val, by unfold arity; omega⟩ (fun m => f ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩) (U.prodMap 1 (fun t => f ⟨j.val + t.val, by have ht := t.isLt; unfold arity at ht; omega⟩)) m hgt hx2 hy2
        have hidx : (⟨m.val + (n - 1), by unfold arity at hm; omega⟩ : Fin (2 * n - 1)) =
            ⟨m.val + 1 * (n - 1), by unfold arity at hm; omega⟩ := Fin.ext (by dsimp only; omega)
        have hfx : x ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ = x ⟨m.val + 1 * (n - 1), by unfold arity at hm; omega⟩ := congrArg x hidx
        have hfy : y ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ = y ⟨m.val + 1 * (n - 1), by unfold arity at hm; omega⟩ := congrArg y hidx
        have hfEq : C.comp (C.eqToHom hfy) (f ⟨m.val + (n - 1), by unfold arity at hm; omega⟩) =
            C.comp (f ⟨m.val + 1 * (n - 1), by unfold arity at hm; omega⟩) (C.eqToHom hfx) :=
          dep_hom_eqToHom f hidx
        exact eq_comp_of_eqToHom_cancel2 _ _ hx1 hy1 hx2 hy2 hfx hfy hL hR hfEq
  have hcn := U.comp_nat 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
    (fun m => f ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩)
  exact (C.comp_assoc _ _ _).trans
    ((congrArg (C.comp _) hcast).trans
      ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (fun k => C.comp k _) hcn).trans (C.comp_assoc _ _ _))))

private def unbiasedToNAry {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) : NArySemigroupalCat C n hn where
  tensor x := U.prod 1 (castArity1 n hn x)
  tensorMap f := U.prodMap 1 (fun i => f ⟨i.val, by have hi := i.isLt; unfold arity at hi; omega⟩)
  tensor_id x := U.prod_id 1 (castArity1 n hn x)
  tensor_comp g f := U.prod_comp 1 _ _
  assoc i x := C.isoTrans (toProd2 U ⟨i.val, by omega⟩ x) (isoSymm (toProd2 U ⟨i.val + 1, by omega⟩ x))
  assoc_nat i {x y} f := by
    dsimp only [SmallCat.isoTrans, isoSymm]
    apply iso_comp_inv_right (toProd2 U ⟨i.val + 1, by omega⟩ y)
    rw [← C.comp_assoc, ← C.comp_assoc, (toProd2 U ⟨i.val + 1, by omega⟩ y).inv_hom, C.id_comp]
    have h1 := toProd2_nat U ⟨i.val, by omega⟩ f
    have h2 := toProd2_nat U ⟨i.val + 1, by omega⟩ f
    refine h1.trans ?_
    refine (Eq.trans ?_ (C.comp_assoc _ _ _))
    refine Eq.trans ?_ (congrArg (C.comp · _) h2.symm)
    exact ((C.comp_assoc _ _ _).trans
      ((congrArg (C.comp _) ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (fun k => C.comp k _) (toProd2 U ⟨i.val + 1, by omega⟩ x).inv_hom).trans
          (C.id_comp _)))))).symm

private theorem unbiasedToNAry_assocChain {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (x : Fin (2 * n - 1) → C.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      ((unbiasedToNAry U).assocChain x r hr).hom =
        C.comp (toProd2 U ⟨r, by omega⟩ x).inv (toProd2 U ⟨0, by omega⟩ x).hom
  | 0, _ => by
      dsimp only [NArySemigroupalCat.assocChain, SmallCat.isoRefl]
      exact (toProd2 U ⟨0, by omega⟩ x).hom_inv.symm
  | r + 1, hr => by
      dsimp only [NArySemigroupalCat.assocChain, SmallCat.isoTrans]
      rw [unbiasedToNAry_assocChain U x r (by omega)]
      dsimp only [unbiasedToNAry, SmallCat.isoTrans, isoSymm]
      rw [C.comp_assoc, ← C.comp_assoc (toProd2 U ⟨r, by omega⟩ x).hom,
          (toProd2 U ⟨r, by omega⟩ x).inv_hom, C.id_comp]

/-- Key nested-associativity identity relating `toProd2` on a `2n-1` slice inside `3n-2`
    to `U.compIso 1 2 i` and `U.compIso 2 1 (i + j)`. -/
private theorem unbiased_nested_bridge {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (x : Fin (3 * n - 2) → C.Obj)
    (i j : Fin n)
    (outer : Fin (2 * n - 1) → C.Obj)
    (houter : outer = fun m =>
      if hm1 : m.val < i.val + j.val then x ⟨m.val, by omega⟩
      else if hm2 : m.val = i.val + j.val then U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))
      else x ⟨m.val + (n - 1), by omega⟩)
    (hEq : U.prod 1 (castArity1 n hn (insertBlock n hn i outer
        (U.prod 1 (castArity1 n hn (sliceBlock n hn i outer))))) =
      U.prod 1 (spliceAt n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x)
        (U.prod 1 (castArity1 n hn (insertBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)
          (U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩))))))))) :
    C.comp (U.compIso 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x)).hom
      (C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
          (fun m => C.id (castArity3 n hn x m)) (toProd2 U j (fun m => x ⟨i.val + m.val, by omega⟩)).hom))
        (C.eqToHom hEq)) =
    C.comp (U.compIso 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x)).hom
      (C.comp (C.eqToHom (congrArg (U.prod 2) (by
          funext m; dsimp only [castArity2, spliceAt, castArity3]
          rw [houter]; dsimp only
          by_cases h1 : m.val < i.val + j.val
          · rw [dif_pos h1, dif_pos h1]
          · by_cases h2 : m.val = i.val + j.val
            · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
              congr 1; funext t; dsimp only [castArity1, sliceBlock, subBlock, castArity3]
              congr 1; exact Fin.ext (by dsimp only; omega)
            · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
              congr 1; exact Fin.ext (by dsimp only; omega))))
        (toProd2 U i outer).hom) := by
  subst houter
  have hna := U.comp_assoc_nested 1 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
    ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x)
  -- Notice `1 + (1 + 1) = 3` and `(1 + 1) + 1 = 3` definitionally!
  -- Relate the LHS `prodMap 1 (spliceAtMap ... (toProd2 j sub).hom)` to `hna`'s LHS
  have hOuterEq :
      castArity2 n hn (fun m =>
        if hm1 : m.val < i.val + j.val then x ⟨m.val, by omega⟩
        else if hm2 : m.val = i.val + j.val then U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))
        else x ⟨m.val + (n - 1), by omega⟩) =
      spliceAt n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩
        (castArity3 n hn x)
        (U.prod 1 (subBlock n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x))) := by
    funext m; dsimp only [castArity2, spliceAt, castArity3]
    by_cases h1 : m.val < i.val + j.val
    · rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : m.val = i.val + j.val
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        congr 1; funext t; dsimp only [castArity1, sliceBlock, subBlock, castArity3]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hRHS_dom :
      U.prod 1 (castArity1 n hn (insertBlock n hn i
        (fun m => if hm1 : m.val < i.val + j.val then x ⟨m.val, by omega⟩
          else if hm2 : m.val = i.val + j.val then U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))
          else x ⟨m.val + (n - 1), by omega⟩)
        (U.prod 1 (castArity1 n hn (sliceBlock n hn i
          (fun m => if hm1 : m.val < i.val + j.val then x ⟨m.val, by omega⟩
            else if hm2 : m.val = i.val + j.val then U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))
            else x ⟨m.val + (n - 1), by omega⟩)))))) =
      U.prod 1 (spliceAt n 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
        (spliceAt n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩
          (castArity3 n hn x)
          (U.prod 1 (subBlock n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x))))
        (U.prod 1 (subBlock n 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
          (spliceAt n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩
            (castArity3 n hn x)
            (U.prod 1 (subBlock n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x))))))) := by
    exact (congrArg (U.prod 1) (castArity1_insertBlock U i _)).trans
      (congrArg (fun t => U.prod 1 (spliceAt n 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ t
        (U.prod 1 (subBlock n 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ t)))) hOuterEq)
  have hMidEq :
      U.prod 1 (spliceAt n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x)
        (U.prod 1 (castArity1 n hn (insertBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)
          (U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))))))) =
      U.prod 1 (spliceAt n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x)
        (U.prod 1 (spliceAt n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
          (subBlock n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x))
          (U.prod 1 (subBlock n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
            (subBlock n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x))))))) := by
    congr 1; funext m; dsimp only [spliceAt, subBlock, castArity3]
    by_cases h1 : m.val < i.val
    · rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : m.val = i.val
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        exact congrArg (U.prod 1) (castArity1_insertBlock U j (fun m => x ⟨i.val + m.val, by omega⟩))
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
  have hLHS :
      C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
          (fun m => C.id (castArity3 n hn x m)) (toProd2 U j (fun m => x ⟨i.val + m.val, by omega⟩)).hom))
        (C.eqToHom hEq) =
      C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
          (fun m => C.id (castArity3 n hn x m))
          (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
            (subBlock n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x))).hom))
        (C.eqToHom (hEq.trans hMidEq)) := by
    have h1 := unbiased_prodMap_eqToHom U 1
      (by funext m; dsimp only [spliceAt, subBlock, castArity3]
          by_cases h1 : m.val < i.val
          · rw [dif_pos h1, dif_pos h1]
          · by_cases h2 : m.val = i.val
            · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
              exact congrArg (U.prod 1) (castArity1_insertBlock U j (fun m => x ⟨i.val + m.val, by omega⟩))
            · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2])
      rfl
      (spliceAtMap n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
        (fun m => C.id (castArity3 n hn x m)) (toProd2 U j (fun m => x ⟨i.val + m.val, by omega⟩)).hom)
      (spliceAtMap n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
        (fun m => C.id (castArity3 n hn x m))
        (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
          (subBlock n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x))).hom)
      (fun m => by
        have hm := m.isLt; have hi := i.isLt
        by_cases h1 : m.val < i.val
        · have hx1 : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 1 (castArity1 n hn (insertBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩) (U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩))))))) m = castArity3 n hn x ⟨m.val, by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_pos h1]
          have hx2 : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 1 (spliceAt n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)) (U.prod 1 (subBlock n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)))))) m = castArity3 n hn x ⟨m.val, by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_pos h1]
          have hy : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 2 (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))) m = castArity3 n hn x ⟨m.val, by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_pos h1]
          have hL := spliceAtMap_lt n 1 2 ⟨i.val, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (toProd2 U j (fun m => x ⟨i.val + m.val, by omega⟩)).hom m h1 hx1 hy
          have hR := spliceAtMap_lt n 1 2 ⟨i.val, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))).hom m h1 hx2 hy
          exact eq_comp_of_eqToHom_cancel _ _ hx1 hy hx2 hy hL hR
        · by_cases h2 : m.val = i.val
          · have hx1 : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 1 (castArity1 n hn (insertBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩) (U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩))))))) m = U.prod 1 (castArity1 n hn (insertBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩) (U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))))) := by
              dsimp only [spliceAt]; rw [dif_neg h1, dif_pos h2]
            have hx2 : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 1 (spliceAt n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)) (U.prod 1 (subBlock n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)))))) m = U.prod 1 (spliceAt n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)) (U.prod 1 (subBlock n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))))) := by
              dsimp only [spliceAt]; rw [dif_neg h1, dif_pos h2]
            have hy : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 2 (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))) m = U.prod 2 (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)) := by
              dsimp only [spliceAt]; rw [dif_neg h1, dif_pos h2]
            have hL := spliceAtMap_eq n 1 2 ⟨i.val, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (toProd2 U j (fun m => x ⟨i.val + m.val, by omega⟩)).hom m h2 hx1 hy
            have hR := spliceAtMap_eq n 1 2 ⟨i.val, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))).hom m h2 hx2 hy
            exact eq_comp_of_eqToHom_cancel2 _ _ hx1 hy hx2 hy (congrArg (U.prod 1) (castArity1_insertBlock U j (fun m => x ⟨i.val + m.val, by omega⟩))) rfl hL hR (by
              dsimp only [toProd2, SmallCat.isoTrans, SmallCat.eqToIso]
              exact C.id_comp _)
          · have hgt : i.val < m.val := by omega
            have hx1 : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 1 (castArity1 n hn (insertBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩) (U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩))))))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
              dsimp only [spliceAt]; rw [dif_neg h1, dif_neg h2]
            have hx2 : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 1 (spliceAt n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)) (U.prod 1 (subBlock n 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x)))))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
              dsimp only [spliceAt]; rw [dif_neg h1, dif_neg h2]
            have hy : spliceAt n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x) (U.prod 2 (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
              dsimp only [spliceAt]; rw [dif_neg h1, dif_neg h2]
            have hL := spliceAtMap_gt n 1 2 ⟨i.val, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (toProd2 U j (fun m => x ⟨i.val + m.val, by omega⟩)).hom m hgt hx1 hy
            have hR := spliceAtMap_gt n 1 2 ⟨i.val, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩ (subBlock n 1 2 ⟨i.val, by unfold arity; omega⟩ (castArity3 n hn x))).hom m hgt hx2 hy
            exact eq_comp_of_eqToHom_cancel _ _ hx1 hy hx2 hy hL hR)
    rw [eqToHom_refl, C.id_comp] at h1
    exact (congrArg (C.comp · (C.eqToHom hEq)) h1).trans
      ((C.comp_assoc _ _ _).trans (congrArg (C.comp _) (eqToHom_trans C hEq hMidEq)))
  have hRHS :
      C.comp (C.eqToHom (congrArg (U.prod 2) hOuterEq))
        (toProd2 U i (fun m =>
          if hm1 : m.val < i.val + j.val then x ⟨m.val, by omega⟩
          else if hm2 : m.val = i.val + j.val then U.prod 1 (castArity1 n hn (sliceBlock n hn j (fun m => x ⟨i.val + m.val, by omega⟩)))
          else x ⟨m.val + (n - 1), by omega⟩)).hom =
      C.comp (U.compIso 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
          (spliceAt n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩
            (castArity3 n hn x)
            (U.prod 1 (subBlock n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x))))).hom
        (C.eqToHom hRHS_dom) := by
    dsimp only [toProd2, SmallCat.isoTrans, SmallCat.eqToIso]
    rw [← C.comp_assoc]
    have hcompEq : ∀ (a b : Fin (arity n 2) → C.Obj) (hab : a = b),
        C.comp (C.eqToHom (congrArg (U.prod 2) hab)) (U.compIso 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ a).hom =
        C.comp (U.compIso 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ b).hom
          (C.eqToHom (congrArg (fun t => U.prod 1 (spliceAt n 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ t
            (U.prod 1 (subBlock n 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ t)))) hab)) := by
      intro a b hab; subst hab; rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id]
    rw [hcompEq _ _ hOuterEq, C.comp_assoc, eqToHom_trans]
  have hna' :
      C.comp (U.compIso 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x)).hom
        (C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
            (fun m => C.id (castArity3 n hn x m))
            (U.compIso 1 1 ⟨j.val, by have hj := j.isLt; unfold arity; omega⟩
              (subBlock n 1 2 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩ (castArity3 n hn x))).hom))
          (C.eqToHom (hRHS_dom.symm.trans (hEq.trans hMidEq)))) =
      C.comp (U.compIso 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x)).hom
        (U.compIso 1 1 ⟨i.val, by have hi := i.isLt; unfold arity; omega⟩
          (spliceAt n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩
            (castArity3 n hn x)
            (U.prod 1 (subBlock n 2 1 ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity; omega⟩ (castArity3 n hn x))))).hom := by
    dsimp only at hna
    exact hna.trans (C.id_comp _)
  refine (congrArg (C.comp _) hLHS).trans ?_
  refine Eq.trans ?_ (congrArg (C.comp _) hRHS).symm
  have hfac : C.eqToHom (hEq.trans hMidEq) =
      C.comp (C.eqToHom (hRHS_dom.symm.trans (hEq.trans hMidEq))) (C.eqToHom hRHS_dom) :=
    (eqToHom_trans C hRHS_dom (hRHS_dom.symm.trans (hEq.trans hMidEq))).symm
  exact (congrArg (fun k => C.comp _ (C.comp _ k)) hfac).trans
    ((congrArg (C.comp _) (C.comp_assoc _ _ _).symm).trans
      ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (C.comp · _) hna').trans (C.comp_assoc _ _ _))))

private theorem unbiased_prodMap1_spliceAtMap_comp {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (i : Fin (arity n 1)) (x : Fin (arity n 3) → C.Obj)
    {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom a c) (hfg : C.comp g f = h) :
    C.comp (U.prodMap 1 (spliceAtMap n 1 2 i (fun m => C.id (x m)) g))
      (U.prodMap 1 (spliceAtMap n 1 2 i (fun m => C.id (x m)) f)) =
    U.prodMap 1 (spliceAtMap n 1 2 i (fun m => C.id (x m)) h) := by
  rw [← U.prod_comp]
  apply congrArg (U.prodMap 1)
  funext m
  have hm := m.isLt
  have hi := i.isLt
  by_cases hlt : m.val < i.val
  · have hx1 : spliceAt n 1 2 i x a m = x ⟨m.val, by unfold arity at hi ⊢; omega⟩ := by
      dsimp only [spliceAt]; rw [dif_pos hlt]
    have hm1 : spliceAt n 1 2 i x b m = x ⟨m.val, by unfold arity at hi ⊢; omega⟩ := by
      dsimp only [spliceAt]; rw [dif_pos hlt]
    have hy1 : spliceAt n 1 2 i x c m = x ⟨m.val, by unfold arity at hi ⊢; omega⟩ := by
      dsimp only [spliceAt]; rw [dif_pos hlt]
    exact eq_comp_of_eqToHom_comp hx1 hm1 hy1
      (spliceAtMap_lt n 1 2 i (fun m => C.id (x m)) f m hlt hx1 hm1)
      (spliceAtMap_lt n 1 2 i (fun m => C.id (x m)) g m hlt hm1 hy1)
      (spliceAtMap_lt n 1 2 i (fun m => C.id (x m)) h m hlt hx1 hy1)
      (C.id_comp _)
  · by_cases heq : m.val = i.val
    · have hx1 : spliceAt n 1 2 i x a m = a := by dsimp only [spliceAt]; rw [dif_neg hlt, dif_pos heq]
      have hm1 : spliceAt n 1 2 i x b m = b := by dsimp only [spliceAt]; rw [dif_neg hlt, dif_pos heq]
      have hy1 : spliceAt n 1 2 i x c m = c := by dsimp only [spliceAt]; rw [dif_neg hlt, dif_pos heq]
      exact eq_comp_of_eqToHom_comp hx1 hm1 hy1
        (spliceAtMap_eq n 1 2 i (fun m => C.id (x m)) f m heq hx1 hm1)
        (spliceAtMap_eq n 1 2 i (fun m => C.id (x m)) g m heq hm1 hy1)
        (spliceAtMap_eq n 1 2 i (fun m => C.id (x m)) h m heq hx1 hy1)
        hfg
    · have hgt : i.val < m.val := by omega
      have hx1 : spliceAt n 1 2 i x a m = x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
        dsimp only [spliceAt]; rw [dif_neg hlt, dif_neg heq]
      have hm1 : spliceAt n 1 2 i x b m = x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
        dsimp only [spliceAt]; rw [dif_neg hlt, dif_neg heq]
      have hy1 : spliceAt n 1 2 i x c m = x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
        dsimp only [spliceAt]; rw [dif_neg hlt, dif_neg heq]
      exact eq_comp_of_eqToHom_comp hx1 hm1 hy1
        (spliceAtMap_gt n 1 2 i (fun m => C.id (x m)) f m hgt hx1 hm1)
        (spliceAtMap_gt n 1 2 i (fun m => C.id (x m)) g m hgt hm1 hy1)
        (spliceAtMap_gt n 1 2 i (fun m => C.id (x m)) h m hgt hx1 hy1)
        (C.id_comp _)

private theorem unbiasedToNAry_coherent {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) : (unbiasedToNAry U).Coherent := by
  intro x
  let M := unbiasedToNAry U
  let t0 : C.Obj := M.tensor (fun j => x ⟨j.val, by omega⟩)
  let tMid : C.Obj := M.tensor (fun j => x ⟨n + j.val, by omega⟩)
  let outerTop : Fin (2 * n - 1) → C.Obj := fun j =>
    if hj : j.val = 0 then t0 else x ⟨j.val + (n - 1), by omega⟩
  let innerTop : Fin (2 * n - 1) → C.Obj := fun j =>
    if hj1 : j.val < n then x ⟨j.val, by omega⟩
    else if hj2 : j.val = n then tMid
    else x ⟨j.val + (n - 1), by omega⟩
  let left2 : Fin (2 * n - 1) → C.Obj := fun j => x ⟨j.val, by omega⟩
  let right2 : Fin (2 * n - 1) → C.Obj := fun j => x ⟨1 + j.val, by omega⟩
  let midOuter : Fin (2 * n - 1) → C.Obj := fun j =>
    if hj0 : j.val = 0 then x ⟨0, by omega⟩
    else if hj1 : j.val = 1 then M.tensor (sliceBlock n hn ⟨1, by omega⟩ left2)
    else x ⟨j.val + (n - 1), by omega⟩
  -- Canonical isos from `U.prod 2 (castArity2 outerTop / midOuter / innerTop)` to `U.prod 3 (castArity3 x)`
  have hOuterEq : castArity2 n hn outerTop =
      spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
        (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))) := by
    funext m; dsimp only [castArity2, outerTop, t0, M, unbiasedToNAry, spliceAt, castArity3]
    by_cases h0 : m.val = 0
    · rw [dif_pos h0, dif_neg (by omega), dif_pos h0]
      congr 1; funext t; dsimp only [castArity1, subBlock, castArity3]; congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg h0, dif_neg (by omega), dif_neg h0]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hMidEq : castArity2 n hn midOuter =
      spliceAt n 2 1 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)
        (U.prod 1 (subBlock n 2 1 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x))) := by
    funext m; dsimp only [castArity2, midOuter, left2, M, unbiasedToNAry, spliceAt, castArity3]
    by_cases h0 : m.val = 0
    · rw [dif_pos h0, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · by_cases h1 : m.val = 1
      · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_pos h1]
        congr 1
      · rw [dif_neg h0, dif_neg h1, dif_neg (by omega), dif_neg h1]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hInnerEq : castArity2 n hn innerTop =
      spliceAt n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)
        (U.prod 1 (subBlock n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))) := by
    funext m; dsimp only [castArity2, innerTop, tMid, M, unbiasedToNAry, spliceAt, castArity3]
    by_cases hlt : m.val < n
    · rw [dif_pos hlt, dif_pos hlt]
    · by_cases heq : m.val = n
      · rw [dif_neg hlt, dif_pos heq, dif_neg hlt, dif_pos heq]; rfl
      · rw [dif_neg hlt, dif_neg heq, dif_neg hlt, dif_neg heq]; congr 1; exact Fin.ext (by dsimp only; omega)
  let evalOuter : C.Iso (U.prod 2 (castArity2 n hn outerTop)) (U.prod 3 (castArity3 n hn x)) :=
    C.isoTrans (C.eqToIso (congrArg (U.prod 2) hOuterEq)) (U.compIso 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))
  let evalMid : C.Iso (U.prod 2 (castArity2 n hn midOuter)) (U.prod 3 (castArity3 n hn x)) :=
    C.isoTrans (C.eqToIso (congrArg (U.prod 2) hMidEq)) (U.compIso 2 1 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x))
  let evalInner : C.Iso (U.prod 2 (castArity2 n hn innerTop)) (U.prod 3 (castArity3 n hn x)) :=
    C.isoTrans (C.eqToIso (congrArg (U.prod 2) hInnerEq)) (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))
  -- Apply `iso_comp_inv_right` with `C.isoTrans (toProd2 U ⟨1, by omega⟩ innerTop) evalInner`!
  apply iso_comp_inv_right (C.isoTrans (toProd2 U ⟨1, by omega⟩ innerTop) evalInner)
  dsimp only [SmallCat.isoTrans]
  -- 1. Parallel associativity gives: `evalOuter ∘ toProd2 1 outerTop = evalInner ∘ toProd2 0 innerTop ∘ eqToHom hTopMid`
  have hTopMid :
      M.tensor (insertBlock n hn ⟨1, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨1, by omega⟩ outerTop))) =
      M.tensor (insertBlock n hn ⟨0, by omega⟩ innerTop (M.tensor (sliceBlock n hn ⟨0, by omega⟩ innerTop))) := by
    congr 1; funext j; dsimp only [insertBlock, sliceBlock, outerTop, innerTop, t0, tMid, M, unbiasedToNAry, castArity1]
    by_cases hj0 : j.val = 0
    · rw [dif_pos (by omega), dif_pos hj0, dif_neg (by omega), dif_pos hj0]
      congr 1; funext m; have hm := m.isLt; unfold arity at hm; dsimp only [castArity1, sliceBlock, innerTop]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · by_cases hj1 : j.val = 1
      · rw [dif_neg (by omega), dif_pos hj1, dif_neg (by omega), dif_neg hj0, dif_neg (by omega), dif_pos (by omega)]
        congr 1; funext m; dsimp only [castArity1, sliceBlock, outerTop]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega), dif_neg hj1, dif_neg (by omega),
            dif_neg (by omega), dif_neg hj0, dif_neg (by omega), dif_neg (by omega)]
  have hPar :
      C.comp evalInner.hom (C.comp (toProd2 U ⟨0, by omega⟩ innerTop).hom (C.eqToHom hTopMid)) =
      C.comp evalOuter.hom (toProd2 U ⟨1, by omega⟩ outerTop).hom := by
    have hp := U.comp_assoc_parallel 1 1 1 ⟨0, by unfold arity; omega⟩ ⟨1, by unfold arity; omega⟩
      (by dsimp only; omega) (castArity3 n hn x)
    dsimp only [evalInner, evalOuter, toProd2, SmallCat.isoTrans, SmallCat.eqToIso]
    have hcompEq : ∀ (k : Fin (arity n 1)) (a b : Fin (arity n 2) → C.Obj) (hab : a = b),
        C.comp (C.eqToHom (congrArg (U.prod 2) hab)) (U.compIso 1 1 k a).hom =
        C.comp (U.compIso 1 1 k b).hom
          (C.eqToHom (congrArg (fun t => U.prod 1 (spliceAt n 1 1 k t (U.prod 1 (subBlock n 1 1 k t)))) hab)) := by
      intro k a b hab; subst hab; rw [eqToHom_refl, eqToHom_refl, C.id_comp, C.comp_id]
    have hL1 : C.comp (C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom (C.eqToHom (congrArg (U.prod 2) hInnerEq)))
        (C.comp (C.comp (U.compIso 1 1 ⟨0, by unfold arity; omega⟩ (castArity2 n hn innerTop)).hom
          (C.eqToHom (congrArg (U.prod 1) (castArity1_insertBlock U ⟨0, by omega⟩ innerTop))))
          (C.eqToHom hTopMid)) =
      C.comp (C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (U.compIso 1 1 ⟨0, by unfold arity; omega⟩
            (spliceAt n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)
              (U.prod 1 (subBlock n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))))).hom)
        (C.eqToHom (hTopMid.trans ((congrArg (U.prod 1) (castArity1_insertBlock U ⟨0, by omega⟩ innerTop)).trans
          (congrArg (fun t => U.prod 1 (spliceAt n 1 1 ⟨0, by unfold arity; omega⟩ t
            (U.prod 1 (subBlock n 1 1 ⟨0, by unfold arity; omega⟩ t)))) hInnerEq)))) := by
      simp only [C.comp_assoc]
      rw [← C.comp_assoc (C.eqToHom (congrArg (U.prod 2) hInnerEq)),
          hcompEq ⟨0, by unfold arity; omega⟩ _ _ hInnerEq, C.comp_assoc]
      exact congrArg (C.comp _) (congrArg (C.comp _)
        ((congrArg (C.comp _) (eqToHom_trans C _ _)).trans (eqToHom_trans C _ _)))
    have hR1 : C.comp (C.comp (U.compIso 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)).hom (C.eqToHom (congrArg (U.prod 2) hOuterEq)))
        (C.comp (U.compIso 1 1 ⟨1, by unfold arity; omega⟩ (castArity2 n hn outerTop)).hom
          (C.eqToHom (congrArg (U.prod 1) (castArity1_insertBlock U ⟨1, by omega⟩ outerTop)))) =
      C.comp (C.comp (U.compIso 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (U.compIso 1 1 ⟨1, by unfold arity; omega⟩
            (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
              (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))).hom)
        (C.eqToHom ((congrArg (U.prod 1) (castArity1_insertBlock U ⟨1, by omega⟩ outerTop)).trans
          (congrArg (fun t => U.prod 1 (spliceAt n 1 1 ⟨1, by unfold arity; omega⟩ t
            (U.prod 1 (subBlock n 1 1 ⟨1, by unfold arity; omega⟩ t)))) hOuterEq))) := by
      simp only [C.comp_assoc]
      rw [← C.comp_assoc (C.eqToHom (congrArg (U.prod 2) hOuterEq)),
          hcompEq ⟨1, by unfold arity; omega⟩ _ _ hOuterEq, C.comp_assoc, eqToHom_trans]
    have hnEq : (⟨1 + 1 * (n - 1), by unfold arity; omega⟩ : Fin (arity n 2)) = ⟨n, by unfold arity; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hdomR : U.prod 1 (castArity1 n hn (insertBlock n hn ⟨1, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨1, by omega⟩ outerTop)))) =
        U.prod 1 (spliceAt n 1 1 ⟨1, by unfold arity; omega⟩
          (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
            (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))
          (U.prod 1 (subBlock n 1 1 ⟨1, by unfold arity; omega⟩
            (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
              (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))))) :=
      (congrArg (U.prod 1) (castArity1_insertBlock U ⟨1, by omega⟩ outerTop)).trans
        (congrArg (fun t => U.prod 1 (spliceAt n 1 1 ⟨1, by unfold arity; omega⟩ t
          (U.prod 1 (subBlock n 1 1 ⟨1, by unfold arity; omega⟩ t)))) hOuterEq)
    have hdomL : U.prod 1 (castArity1 n hn (insertBlock n hn ⟨1, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨1, by omega⟩ outerTop)))) =
        U.prod 1 (spliceAt n 1 1 ⟨0, by unfold arity; omega⟩
          (spliceAt n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)
            (U.prod 1 (subBlock n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))))
          (U.prod 1 (subBlock n 1 1 ⟨0, by unfold arity; omega⟩
            (spliceAt n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)
              (U.prod 1 (subBlock n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))))))) :=
      hTopMid.trans ((congrArg (U.prod 1) (castArity1_insertBlock U ⟨0, by omega⟩ innerTop)).trans
        (congrArg (fun t => U.prod 1 (spliceAt n 1 1 ⟨0, by unfold arity; omega⟩ t
          (U.prod 1 (subBlock n 1 1 ⟨0, by unfold arity; omega⟩ t)))) hInnerEq))
    have hp' : C.comp (C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (U.compIso 1 1 ⟨0, by unfold arity; omega⟩
            (spliceAt n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)
              (U.prod 1 (subBlock n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))))).hom)
        (C.eqToHom (hdomR.symm.trans hdomL)) =
      C.comp (U.compIso 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)).hom
        (U.compIso 1 1 ⟨1, by unfold arity; omega⟩
          (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
            (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))).hom := by
      have haux : ∀ (j' : Fin (arity n 2)) (hj' : j' = ⟨n, by unfold arity; omega⟩)
          (hEq' : U.prod 1 (spliceAt n 1 1 ⟨1, by unfold arity; omega⟩
              (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
                (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))
              (U.prod 1 (subBlock n 1 1 ⟨1, by unfold arity; omega⟩
                (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
                  (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))))) =
            U.prod 1 (spliceAt n 1 1 ⟨0, by unfold arity; omega⟩
              (spliceAt n 2 1 j' (castArity3 n hn x)
                (U.prod 1 (subBlock n 2 1 j' (castArity3 n hn x))))
              (U.prod 1 (subBlock n 1 1 ⟨0, by unfold arity; omega⟩
                (spliceAt n 2 1 j' (castArity3 n hn x)
                  (U.prod 1 (subBlock n 2 1 j' (castArity3 n hn x)))))))),
          C.comp (U.compIso 2 1 j' (castArity3 n hn x)).hom
            (C.comp (U.compIso 1 1 ⟨0, by unfold arity; omega⟩
              (spliceAt n 2 1 j' (castArity3 n hn x)
                (U.prod 1 (subBlock n 2 1 j' (castArity3 n hn x))))).hom
              (C.eqToHom hEq')) =
          C.comp (U.compIso 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)).hom
            (U.compIso 1 1 ⟨1, by unfold arity; omega⟩
              (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
                (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))).hom →
          C.comp (C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
            (U.compIso 1 1 ⟨0, by unfold arity; omega⟩
              (spliceAt n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)
                (U.prod 1 (subBlock n 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x))))).hom)
            (C.eqToHom (hdomR.symm.trans hdomL)) =
          C.comp (U.compIso 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)).hom
            (U.compIso 1 1 ⟨1, by unfold arity; omega⟩
              (spliceAt n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
                (U.prod 1 (subBlock n 2 1 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x))))).hom := by
        intro j' hj' hEq' h; subst hj'; exact (C.comp_assoc _ _ _).trans h
      dsimp only at hp
      exact haux ⟨1 + 1 * (n - 1), by unfold arity; omega⟩ hnEq _ (hp.trans (C.id_comp _))
    refine hL1.trans (Eq.trans ?_ hR1.symm)
    have hfac : C.eqToHom hdomL = C.comp (C.eqToHom (hdomR.symm.trans hdomL)) (C.eqToHom hdomR) :=
      (eqToHom_trans C hdomR (hdomR.symm.trans hdomL)).symm
    exact (congrArg (C.comp _) hfac).trans
      ((C.comp_assoc _ _ _).symm.trans (congrArg (C.comp · _) hp'))
  -- 2. Simplify LHS using `assoc = toProd2⁻¹ ∘ toProd2` and `hPar`!
  have hLHS_eval :
      C.comp (C.comp evalInner.hom (toProd2 U ⟨1, by omega⟩ innerTop).hom)
        (C.comp (M.assoc ⟨0, by omega⟩ innerTop).hom
          (C.comp (C.eqToHom hTopMid) (M.assoc ⟨0, by omega⟩ outerTop).hom)) =
      C.comp evalOuter.hom (toProd2 U ⟨0, by omega⟩ outerTop).hom := by
    dsimp only [M, unbiasedToNAry, SmallCat.isoTrans, isoSymm]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (toProd2 U ⟨1, by omega⟩ innerTop).hom,
        (toProd2 U ⟨1, by omega⟩ innerTop).inv_hom, C.id_comp,
        ← C.comp_assoc (toProd2 U ⟨0, by omega⟩ innerTop).hom,
        ← C.comp_assoc evalInner.hom]
    refine (congrArg (C.comp · _) hPar).trans ?_
    exact (C.comp_assoc _ _ _).trans (congrArg (C.comp _)
      ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (C.comp · _) (toProd2 U ⟨1, by omega⟩ outerTop).inv_hom).trans (C.id_comp _))))
  -- 3. Four nested bridges for the bottom path: (0,0), (0,1), (1,0), (1,n-1)!
  have hN00 := unbiased_nested_bridge U x ⟨0, by omega⟩ ⟨0, by omega⟩ outerTop (by
    funext m; dsimp only [outerTop, t0, M, unbiasedToNAry, left2]
    by_cases h0 : m.val = 0
    · rw [dif_pos h0, dif_neg (by omega), dif_pos (by omega)]
      congr 1; funext t; dsimp only [castArity1, sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega)]) (by
    congr 1; funext m; dsimp only [castArity1, insertBlock, spliceAt, outerTop, t0, left2, M, unbiasedToNAry, castArity3]
    by_cases h0 : m.val = 0
    · rw [dif_neg (by omega), dif_pos h0, dif_neg (by omega), dif_pos h0]
      congr 1; funext t; dsimp only [castArity1, insertBlock, sliceBlock, outerTop, t0, left2, M, unbiasedToNAry]
      by_cases ht0 : t.val = 0
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos ht0]
        congr 1; funext s; dsimp only [castArity1, sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega), dif_neg (by omega), dif_neg ht0]; congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg h0]
      congr 1; exact Fin.ext (by dsimp only; omega))
  have hN01 := unbiased_nested_bridge U x ⟨0, by omega⟩ ⟨1, by omega⟩ midOuter (by
    funext m; dsimp only [midOuter, left2, M, unbiasedToNAry]
    by_cases h0 : m.val = 0
    · rw [dif_pos h0, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · by_cases h1 : m.val = 1
      · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_pos (by omega)]
        congr 1; funext t; dsimp only [castArity1, sliceBlock, left2]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h0, dif_neg h1, dif_neg (by omega), dif_neg (by omega)]) (by
    congr 1; funext m; dsimp only [castArity1, insertBlock, spliceAt, midOuter, left2, M, unbiasedToNAry, castArity3]
    by_cases h0 : m.val = 0
    · rw [dif_neg (by omega), dif_pos h0, dif_neg (by omega), dif_pos h0]
      congr 1; funext t; dsimp only [castArity1, insertBlock, sliceBlock, midOuter, left2, M, unbiasedToNAry]
      by_cases ht0 : t.val = 0
      · rw [dif_pos (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases ht1 : t.val = 1
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos ht1]
          congr 1; funext s; dsimp only [castArity1, sliceBlock, left2]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg ht1]; congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg h0]
      congr 1; exact Fin.ext (by dsimp only; omega))
  have hN10 := unbiased_nested_bridge U x ⟨1, by omega⟩ ⟨0, by omega⟩ midOuter (by
    funext m; dsimp only [midOuter, right2, left2, M, unbiasedToNAry]
    by_cases h0 : m.val = 0
    · rw [dif_pos h0, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · by_cases h1 : m.val = 1
      · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_pos (by omega)]
        congr 1; funext t; dsimp only [castArity1, sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h0, dif_neg h1, dif_neg (by omega), dif_neg (by omega)]) (by
    congr 1; funext m; dsimp only [castArity1, insertBlock, spliceAt, midOuter, right2, left2, M, unbiasedToNAry, castArity3]
    by_cases h0 : m.val = 0
    · rw [dif_pos (by omega), dif_pos h0, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · by_cases h1 : m.val = 1
      · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
        congr 1; funext t; dsimp only [castArity1, insertBlock, sliceBlock, midOuter, right2, left2, M, unbiasedToNAry]
        by_cases ht0 : t.val = 0
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos ht0]
          congr 1; funext s; dsimp only [castArity1, sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg ht0]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg h1]
        congr 1; exact Fin.ext (by dsimp only; omega))
  have hN1last := unbiased_nested_bridge U x ⟨1, by omega⟩ ⟨n - 1, by omega⟩ innerTop (by
    funext m; dsimp only [innerTop, tMid, right2, M, unbiasedToNAry]
    by_cases hlt : m.val < n
    · rw [dif_pos hlt, dif_pos (by omega)]
    · by_cases heq : m.val = n
      · rw [dif_neg hlt, dif_pos heq, dif_neg (by omega), dif_pos (by omega)]
        congr 1; funext t; dsimp only [castArity1, sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg hlt, dif_neg heq, dif_neg (by omega), dif_neg (by omega)]) (by
    congr 1; funext m; dsimp only [castArity1, insertBlock, spliceAt, innerTop, tMid, right2, M, unbiasedToNAry, castArity3]
    by_cases h0 : m.val = 0
    · rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
    · by_cases h1 : m.val = 1
      · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
        congr 1; funext t; dsimp only [castArity1, insertBlock, sliceBlock, innerTop, tMid, right2, M, unbiasedToNAry]
        have htlt := t.isLt; unfold arity at htlt
        by_cases ht : t.val < n - 1
        · rw [dif_pos (by omega), dif_pos ht]
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg ht, dif_pos (by omega)]
          congr 1; funext s; dsimp only [castArity1, sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg h1]
        congr 1; exact Fin.ext (by dsimp only; omega))
  -- Explicit domain/codomain equalities for the two `tensorMap (insertBlockMap ...)` steps:
  have hB1_in :
      M.tensor (insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨0, by omega⟩ outerTop))) =
      M.tensor (insertBlock n hn ⟨0, by omega⟩ outerTop
        (M.tensor (insertBlock n hn ⟨0, by omega⟩ left2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ left2))))) := by
    congr 1; funext j; dsimp only [insertBlock]
    by_cases h1 : j.val < 0
    · rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : j.val = 0
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        congr 1; funext t; dsimp only [sliceBlock, outerTop, t0, insertBlock, left2]
        by_cases ht0 : t.val = 0
        · rw [dif_pos (by omega), dif_neg (by omega), dif_pos ht0]
          congr 1; funext s; dsimp only [sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg ht0]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
  have hB1_out :
      M.tensor (insertBlock n hn ⟨0, by omega⟩ outerTop
        (M.tensor (insertBlock n hn ⟨1, by omega⟩ left2 (M.tensor (sliceBlock n hn ⟨1, by omega⟩ left2))))) =
      M.tensor (insertBlock n hn ⟨0, by omega⟩ midOuter (M.tensor (sliceBlock n hn ⟨0, by omega⟩ midOuter))) := by
    congr 1; funext j; dsimp only [insertBlock]
    by_cases h1 : j.val < 0
    · omega
    · by_cases h2 : j.val = 0
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        congr 1; funext t; dsimp only [sliceBlock, midOuter, insertBlock, left2]
        by_cases ht0 : t.val = 0
        · rw [dif_pos (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        · by_cases ht1 : t.val = 1
          · rw [dif_neg (by omega), dif_pos ht1, dif_neg (by omega), dif_pos (by omega)]
          · rw [dif_neg (by omega), dif_neg ht1, dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
        dsimp only [outerTop, midOuter]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hB3_in :
      M.tensor (insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (sliceBlock n hn ⟨1, by omega⟩ midOuter))) =
      M.tensor (insertBlock n hn ⟨1, by omega⟩ midOuter
        (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2))))) := by
    congr 1; funext j; dsimp only [insertBlock]
    by_cases h1 : j.val < 1
    · rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : j.val = 1
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        congr 1; funext t; dsimp only [sliceBlock, midOuter, insertBlock, left2, right2]
        by_cases ht0 : t.val = 0
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos ht0]
          congr 1; funext s; dsimp only [sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg ht0]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
  have hB3_out :
      M.tensor (insertBlock n hn ⟨1, by omega⟩ midOuter
        (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2))))) =
      M.tensor (insertBlock n hn ⟨1, by omega⟩ innerTop (M.tensor (sliceBlock n hn ⟨1, by omega⟩ innerTop))) := by
    congr 1; funext j; dsimp only [insertBlock]
    by_cases h1 : j.val < 1
    · rw [dif_pos h1, dif_pos h1]
      dsimp only [midOuter, innerTop]; rw [dif_pos (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : j.val = 1
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        congr 1; funext t; dsimp only [sliceBlock, innerTop, tMid, insertBlock, right2]
        by_cases ht : t.val < n - 1
        · rw [dif_pos ht, dif_pos (by omega)]
        · rw [dif_neg ht, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          congr 1; funext s; dsimp only [sliceBlock]; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
        dsimp only [midOuter, innerTop]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  -- From hN00 and hN01, get B1 bridge:
  have hB1 :
      C.comp evalMid.hom (C.comp (toProd2 U ⟨0, by omega⟩ midOuter).hom
        (C.comp (C.eqToHom hB1_out)
          (C.comp (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ left2).hom))
            (C.eqToHom hB1_in)))) =
      C.comp evalOuter.hom (toProd2 U ⟨0, by omega⟩ outerTop).hom := by
    have hL2 : left2 = fun m => x ⟨0 + m.val, by omega⟩ :=
      funext fun m => congrArg x (Fin.ext (Nat.zero_add m.val).symm)
    suffices hB1' : ∀ (l : Fin (2 * n - 1) → C.Obj)
        (h_in : M.tensor (insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨0, by omega⟩ outerTop))) =
          M.tensor (insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (insertBlock n hn ⟨0, by omega⟩ l (M.tensor (sliceBlock n hn ⟨0, by omega⟩ l))))))
        (h_out : M.tensor (insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (insertBlock n hn ⟨1, by omega⟩ l (M.tensor (sliceBlock n hn ⟨1, by omega⟩ l))))) =
          M.tensor (insertBlock n hn ⟨0, by omega⟩ midOuter (M.tensor (sliceBlock n hn ⟨0, by omega⟩ midOuter)))),
        l = (fun m => x ⟨0 + m.val, by omega⟩) →
        C.comp evalMid.hom (C.comp (toProd2 U ⟨0, by omega⟩ midOuter).hom
          (C.comp (C.eqToHom h_out)
            (C.comp (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ l).hom))
              (C.eqToHom h_in)))) =
        C.comp evalOuter.hom (toProd2 U ⟨0, by omega⟩ outerTop).hom from
      hB1' left2 hB1_in hB1_out hL2
    rintro l h_in h_out rfl
    dsimp only [evalMid, evalOuter, SmallCat.isoTrans, SmallCat.eqToIso]
    refine (C.comp_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (C.comp_assoc _ _ _).symm
    have hL0 : C.comp (U.compIso 2 1 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)).hom
        (C.comp (C.eqToHom (congrArg (U.prod 2) hMidEq))
          (C.comp (toProd2 U ⟨0, by omega⟩ midOuter).hom
            (C.comp (C.eqToHom h_out)
              (C.comp (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom))
                (C.eqToHom h_in))))) =
      C.comp (C.comp (U.compIso 2 1 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (C.comp (C.eqToHom (congrArg (U.prod 2) hMidEq)) (toProd2 U ⟨0, by omega⟩ midOuter).hom))
        (C.comp (C.eqToHom h_out)
          (C.comp (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom))
            (C.eqToHom h_in))) := by simp only [C.comp_assoc]
    refine hL0.trans ?_
    refine (congrArg (C.comp · _) hN01.symm).trans (Eq.trans ?_ hN00)
    simp only [C.comp_assoc]
    apply congrArg (C.comp (U.compIso 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)).hom)
    have hEq0 :
        castArity1 n hn (insertBlock n hn ⟨0, by omega⟩ outerTop
          (M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)))))) =
        spliceAt n 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
          (M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) := by
      funext m; dsimp only [castArity1, insertBlock, spliceAt, outerTop, castArity3]
      by_cases h0 : m.val = 0
      · rw [dif_neg (by omega), dif_pos h0, dif_neg (by omega), dif_pos h0]
      · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg h0]
        congr 1; exact Fin.ext (by dsimp only; omega)
    have hEq1 :
        castArity1 n hn (insertBlock n hn ⟨0, by omega⟩ outerTop
          (M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)))))) =
        spliceAt n 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
          (M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) := by
      funext m; dsimp only [castArity1, insertBlock, spliceAt, outerTop, castArity3]
      by_cases h0 : m.val = 0
      · rw [dif_neg (by omega), dif_pos h0, dif_neg (by omega), dif_pos h0]
      · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg h0]
        congr 1; exact Fin.ext (by dsimp only; omega)
    have hStep := unbiased_prodMap_eqToHom U 1 hEq0 hEq1
      (fun m => insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom
        ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩)
      (spliceAtMap n 1 2 ⟨0, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom)
      (fun m => by
        have hm := m.isLt
        by_cases h0 : m.val = 0
        · have hx1 : insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) ⟨m.val, by unfold arity at hm; omega⟩ = M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)))) := by
            dsimp only [insertBlock]; rw [dif_neg (by omega), dif_pos h0]
          have hy1 : insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) ⟨m.val, by unfold arity at hm; omega⟩ = M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)))) := by
            dsimp only [insertBlock]; rw [dif_neg (by omega), dif_pos h0]
          have hx2 : spliceAt n 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) m = M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)))) := by
            dsimp only [spliceAt]; rw [dif_neg (by omega), dif_pos h0]
          have hy2 : spliceAt n 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) m = M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)))) := by
            dsimp only [spliceAt]; rw [dif_neg (by omega), dif_pos h0]
          exact eq_comp_of_eqToHom_cancel _ _ hx1 hy1 hx2 hy2
            (insertBlockMap_eq n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom ⟨m.val, by unfold arity at hm; omega⟩ h0 hx1 hy1)
            (spliceAtMap_eq n 1 2 ⟨0, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom m h0 hx2 hy2)
        · have hgt : 0 < m.val := by omega
          have hx1 : insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) ⟨m.val, by unfold arity at hm; omega⟩ = outerTop ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ := by
            dsimp only [insertBlock]; rw [dif_neg (by omega), dif_neg h0]
          have hy1 : insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) ⟨m.val, by unfold arity at hm; omega⟩ = outerTop ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ := by
            dsimp only [insertBlock]; rw [dif_neg (by omega), dif_neg h0]
          have hx2 : spliceAt n 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_neg (by omega), dif_neg h0]
          have hy2 : spliceAt n 1 2 ⟨0, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩) (M.tensor (sliceBlock n hn ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩))))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_neg (by omega), dif_neg h0]
          have hA : outerTop ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [outerTop, castArity3]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          exact eq_comp_of_eqToHom_cancel2 _ _ hx1 hy1 hx2 hy2 hA hA
            (insertBlockMap_gt n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom ⟨m.val, by unfold arity at hm; omega⟩ hgt hx1 hy1)
            (spliceAtMap_gt n 1 2 ⟨0, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom m hgt hx2 hy2)
            (by rw [C.comp_id, C.id_comp]))
    have hComp := unbiased_prodMap1_spliceAtMap_comp U ⟨0, by unfold arity; omega⟩ (castArity3 n hn x)
      (M.assoc ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom
      (toProd2 U ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom
      (toProd2 U ⟨0, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).hom
      (by
        dsimp only [M, unbiasedToNAry, SmallCat.isoTrans, isoSymm]
        rw [← C.comp_assoc, (toProd2 U ⟨1, by omega⟩ (fun m => x ⟨0 + m.val, by omega⟩)).inv_hom, C.id_comp])
    exact comp_eqToHom_bridge _ _ _ _ _ _ (by exact hStep) hComp
  -- From hN10 and hN1last, get B3 bridge:
  have hB3 :
      C.comp evalInner.hom (C.comp (toProd2 U ⟨1, by omega⟩ innerTop).hom
        (C.comp (C.eqToHom hB3_out)
          (C.comp (M.tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j))
              (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom))
            (C.eqToHom hB3_in)))) =
      C.comp evalMid.hom (toProd2 U ⟨1, by omega⟩ midOuter).hom := by
    dsimp only [evalInner, evalMid, SmallCat.isoTrans, SmallCat.eqToIso]
    have hnEq : (⟨1 + (n - 1), by unfold arity; omega⟩ : Fin (arity n 2)) = ⟨n, by unfold arity; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hP_inner :
        U.prod 1 (castArity1 n hn (insertBlock n hn ⟨1, by omega⟩ innerTop (U.prod 1 (castArity1 n hn (sliceBlock n hn ⟨1, by omega⟩ innerTop))))) =
        U.prod 1 (spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)
          (U.prod 1 (castArity1 n hn (insertBlock n hn ⟨n - 1, by omega⟩ right2 (U.prod 1 (castArity1 n hn (sliceBlock n hn ⟨n - 1, by omega⟩ right2))))))) := by
      congr 1; funext m; dsimp only [castArity1, insertBlock, spliceAt, innerTop, tMid, right2, M, unbiasedToNAry, castArity3]
      by_cases h0 : m.val = 0
      · rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
      · by_cases h1 : m.val = 1
        · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
          congr 1; funext t; dsimp only [castArity1, insertBlock, sliceBlock, innerTop, tMid, right2, M, unbiasedToNAry]
          by_cases ht : t.val < n - 1
          · rw [dif_pos (by omega), dif_pos ht]
          · have hteq : t.val = n - 1 := by have htlt := t.isLt; unfold arity at htlt; omega
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg ht, dif_pos hteq]
            congr 1; funext s; dsimp only [castArity1, sliceBlock, right2]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg h1]
          congr 1; exact Fin.ext (by dsimp only; omega)
    have hN1last' :
        C.comp (U.compIso 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨1, by unfold arity; omega⟩
              (fun m => C.id (castArity3 n hn x m)) (toProd2 U ⟨n - 1, by omega⟩ right2).hom))
            (C.eqToHom hP_inner)) =
        C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (C.comp (C.eqToHom (congrArg (U.prod 2) hInnerEq)) (toProd2 U ⟨1, by omega⟩ innerTop).hom) := by
      have haux : ∀ (k : Fin (arity n 2)) (hk : k = ⟨n, by unfold arity; omega⟩)
          (hE : castArity2 n hn innerTop = spliceAt n 2 1 k (castArity3 n hn x) (U.prod 1 (subBlock n 2 1 k (castArity3 n hn x)))),
          C.comp (U.compIso 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)).hom
            (C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨1, by unfold arity; omega⟩
                (fun m => C.id (castArity3 n hn x m)) (toProd2 U ⟨n - 1, by omega⟩ right2).hom))
              (C.eqToHom hP_inner)) =
          C.comp (U.compIso 2 1 k (castArity3 n hn x)).hom
            (C.comp (C.eqToHom (congrArg (U.prod 2) hE)) (toProd2 U ⟨1, by omega⟩ innerTop).hom) →
          C.comp (U.compIso 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)).hom
            (C.comp (U.prodMap 1 (spliceAtMap n 1 2 ⟨1, by unfold arity; omega⟩
                (fun m => C.id (castArity3 n hn x m)) (toProd2 U ⟨n - 1, by omega⟩ right2).hom))
              (C.eqToHom hP_inner)) =
          C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
            (C.comp (C.eqToHom (congrArg (U.prod 2) hInnerEq)) (toProd2 U ⟨1, by omega⟩ innerTop).hom) := by
        intro k hk hE h; subst hk; exact h
      exact haux ⟨1 + (n - 1), by unfold arity; omega⟩ hnEq (by rw [hnEq]; exact hInnerEq) hN1last
    refine (C.comp_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (C.comp_assoc _ _ _).symm
    have hL0 : C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
        (C.comp (C.eqToHom (congrArg (U.prod 2) hInnerEq))
          (C.comp (toProd2 U ⟨1, by omega⟩ innerTop).hom
            (C.comp (C.eqToHom hB3_out)
              (C.comp (M.tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j))
                  (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom))
                (C.eqToHom hB3_in))))) =
      C.comp (C.comp (U.compIso 2 1 ⟨n, by unfold arity; omega⟩ (castArity3 n hn x)).hom
          (C.comp (C.eqToHom (congrArg (U.prod 2) hInnerEq)) (toProd2 U ⟨1, by omega⟩ innerTop).hom))
        (C.comp (C.eqToHom hB3_out)
          (C.comp (M.tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j))
              (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom))
            (C.eqToHom hB3_in))) := by simp only [C.comp_assoc]
    refine hL0.trans ?_
    refine (congrArg (C.comp · _) hN1last'.symm).trans (Eq.trans ?_ hN10)
    simp only [C.comp_assoc]
    apply congrArg (C.comp (U.compIso 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)).hom)
    have hEq0 :
        castArity1 n hn (insertBlock n hn ⟨1, by omega⟩ midOuter
          (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2))))) =
        spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)
          (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) := by
      funext m; dsimp only [castArity1, insertBlock, spliceAt, midOuter, castArity3]
      by_cases h0 : m.val = 0
      · rw [dif_pos (by omega), dif_pos h0, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases h1 : m.val = 1
        · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
        · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg h1]
          congr 1; exact Fin.ext (by dsimp only; omega)
    have hEq1 :
        castArity1 n hn (insertBlock n hn ⟨1, by omega⟩ midOuter
          (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2))))) =
        spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)
          (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) := by
      funext m; dsimp only [castArity1, insertBlock, spliceAt, midOuter, castArity3]
      by_cases h0 : m.val = 0
      · rw [dif_pos (by omega), dif_pos h0, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases h1 : m.val = 1
        · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
        · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg h1]
          congr 1; exact Fin.ext (by dsimp only; omega)
    have hStep := unbiased_prodMap_eqToHom U 1 hEq0 hEq1
      (fun m => insertBlockMap n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j))
          (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom
        ⟨m.val, by have hm := m.isLt; unfold arity at hm; omega⟩)
      (spliceAtMap n 1 2 ⟨1, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m))
        (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom)
      (fun m => by
        have hm := m.isLt
        by_cases h0 : m.val = 0
        · have hlt : m.val < 1 := by omega
          have hx1 : insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) ⟨m.val, by unfold arity at hm; omega⟩ = midOuter ⟨m.val, by unfold arity at hm; omega⟩ := by
            dsimp only [insertBlock]; rw [dif_pos hlt]
          have hy1 : insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) ⟨m.val, by unfold arity at hm; omega⟩ = midOuter ⟨m.val, by unfold arity at hm; omega⟩ := by
            dsimp only [insertBlock]; rw [dif_pos hlt]
          have hx2 : spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) m = castArity3 n hn x ⟨m.val, by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_pos hlt]
          have hy2 : spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) m = castArity3 n hn x ⟨m.val, by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [spliceAt]; rw [dif_pos hlt]
          have hA : midOuter ⟨m.val, by unfold arity at hm; omega⟩ = castArity3 n hn x ⟨m.val, by unfold arity at hm ⊢; omega⟩ := by
            dsimp only [midOuter, castArity3]; rw [dif_pos h0]; congr 1; exact Fin.ext (by dsimp only; omega)
          exact eq_comp_of_eqToHom_cancel2 _ _ hx1 hy1 hx2 hy2 hA hA
            (insertBlockMap_lt n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom ⟨m.val, by unfold arity at hm; omega⟩ hlt hx1 hy1)
            (spliceAtMap_lt n 1 2 ⟨1, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom m hlt hx2 hy2)
            (by rw [C.comp_id, C.id_comp])
        · by_cases h1 : m.val = 1
          · have hx1 : insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) ⟨m.val, by unfold arity at hm; omega⟩ = M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2))) := by
              dsimp only [insertBlock]; rw [dif_neg (by omega), dif_pos h1]
            have hy1 : insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) ⟨m.val, by unfold arity at hm; omega⟩ = M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2))) := by
              dsimp only [insertBlock]; rw [dif_neg (by omega), dif_pos h1]
            have hx2 : spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) m = M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2))) := by
              dsimp only [spliceAt]; rw [dif_neg (by omega), dif_pos h1]
            have hy2 : spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) m = M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2))) := by
              dsimp only [spliceAt]; rw [dif_neg (by omega), dif_pos h1]
            exact eq_comp_of_eqToHom_cancel _ _ hx1 hy1 hx2 hy2
              (insertBlockMap_eq n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom ⟨m.val, by unfold arity at hm; omega⟩ h1 hx1 hy1)
              (spliceAtMap_eq n 1 2 ⟨1, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom m h1 hx2 hy2)
          · have hgt : 1 < m.val := by omega
            have hx1 : insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) ⟨m.val, by unfold arity at hm; omega⟩ = midOuter ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ := by
              dsimp only [insertBlock]; rw [dif_neg (by omega), dif_neg h1]
            have hy1 : insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) ⟨m.val, by unfold arity at hm; omega⟩ = midOuter ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ := by
              dsimp only [insertBlock]; rw [dif_neg (by omega), dif_neg h1]
            have hx2 : spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
              dsimp only [spliceAt]; rw [dif_neg (by omega), dif_neg h1]
            have hy2 : spliceAt n 1 2 ⟨1, by unfold arity; omega⟩ (castArity3 n hn x) (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) m = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
              dsimp only [spliceAt]; rw [dif_neg (by omega), dif_neg h1]
            have hA : midOuter ⟨m.val + (n - 1), by unfold arity at hm; omega⟩ = castArity3 n hn x ⟨m.val + 2 * (n - 1), by unfold arity at hm ⊢; omega⟩ := by
              dsimp only [midOuter, castArity3]; rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
            exact eq_comp_of_eqToHom_cancel2 _ _ hx1 hy1 hx2 hy2 hA hA
              (insertBlockMap_gt n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom ⟨m.val, by unfold arity at hm; omega⟩ hgt hx1 hy1)
              (spliceAtMap_gt n 1 2 ⟨1, by unfold arity; omega⟩ (fun m => C.id (castArity3 n hn x m)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom m hgt hx2 hy2)
              (by rw [C.comp_id, C.id_comp]))
    have hComp := unbiased_prodMap1_spliceAtMap_comp U ⟨1, by unfold arity; omega⟩ (castArity3 n hn x)
      (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom
      (toProd2 U ⟨n - 1, by omega⟩ right2).hom
      (toProd2 U ⟨0, by omega⟩ right2).hom
      (by
        dsimp only [M]
        rw [unbiasedToNAry_assocChain U right2 (n - 1) (Nat.le_refl _)]
        exact (C.comp_assoc _ _ _).symm.trans ((congrArg (C.comp · _) (toProd2 U ⟨n - 1, by omega⟩ right2).inv_hom).trans (C.id_comp _)))
    exact comp_eqToHom_bridge _ _ _ _ _ _ (by exact hStep) hComp
  -- 4. Combine hLHS_eval, hB3, assoc 0 midOuter, and hB1!
  refine hLHS_eval.trans (hB1.symm.trans ?_)
  have hMidStep :
      C.comp evalMid.hom (toProd2 U ⟨0, by omega⟩ midOuter).hom =
      C.comp (C.comp evalMid.hom (toProd2 U ⟨1, by omega⟩ midOuter).hom) (M.assoc ⟨0, by omega⟩ midOuter).hom := by
    dsimp only [M, unbiasedToNAry, SmallCat.isoTrans, isoSymm]
    exact ((C.comp_assoc _ _ _).trans (congrArg (C.comp _)
      ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (C.comp · _) (toProd2 U ⟨1, by omega⟩ midOuter).inv_hom).trans (C.id_comp _))))).symm
  refine (C.comp_assoc _ _ _).symm.trans ((congrArg (C.comp · _) hMidStep).trans ?_)
  refine (congrArg (C.comp · _) (congrArg (C.comp · _) hB3.symm)).trans ?_
  change C.comp
      (C.comp
        (C.comp evalInner.hom
          (C.comp (toProd2 U ⟨1, by omega⟩ innerTop).hom
            (C.comp (C.eqToHom hB3_out)
              (C.comp
                (M.tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom))
                (C.eqToHom hB3_in)))))
        (M.assoc ⟨0, by omega⟩ midOuter).hom)
      (C.comp (C.eqToHom hB1_out)
        (C.comp (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ left2).hom))
          (C.eqToHom hB1_in))) =
    C.comp (C.comp evalInner.hom (toProd2 U ⟨1, by omega⟩ innerTop).hom)
      (C.comp (C.eqToHom hB3_out)
        (C.comp
          (M.tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun j => C.id (midOuter j)) (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom))
          (C.comp (C.eqToHom hB3_in)
            (C.comp (M.assoc ⟨0, by omega⟩ midOuter).hom
              (C.comp (C.eqToHom hB1_out)
                (C.comp (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun j => C.id (outerTop j)) (M.assoc ⟨0, by omega⟩ left2).hom))
                  (C.eqToHom hB1_in)))))))
  simp only [C.comp_assoc]

/-! ## Part 4: Exact `n = 2` Recovery for Braidings (`BraidedSemigroupalCat ↔ BraidedNAryCat 2`) -/

private theorem eqToHom_comp_comp {C : SmallCat} {W X Y Z : C.Obj}
    (h₂ : Y = Z) (h₁ : X = Y) (f : C.Hom W X) :
    C.comp (C.eqToHom h₂) (C.comp (C.eqToHom h₁) f) = C.comp (C.eqToHom (h₁.trans h₂)) f := by
  subst h₁; subst h₂; simp only [eqToHom_refl, C.id_comp]


private theorem eqToHom_wrap_eq {C : SmallCat} {P₁ P₂ P₃ P₄ Q₂ Q₃ : C.Obj}
    {h12 : P₁ = P₂} {h34 : P₃ = P₄} {h1q : P₁ = Q₂} {h4q : Q₃ = P₄}
    {h2q : P₂ = Q₂} {h3q : Q₃ = P₃}
    {f : C.Hom P₂ P₃} {g : C.Hom Q₂ Q₃}
    (hf : f = C.comp (C.eqToHom h3q) (C.comp g (C.eqToHom h2q))) :
    C.comp (C.eqToHom h34) (C.comp f (C.eqToHom h12)) =
      C.comp (C.eqToHom h4q) (C.comp g (C.eqToHom h1q)) := by
  subst h12; subst h34; subst h2q; subst h3q
  simp only [eqToHom_refl, C.id_comp, C.comp_id] at hf ⊢; exact hf

private def braidedSemigroupalBraid {C : SmallCat} (B : BraidedSemigroupalCat C)
    (i : Fin (2 - 1)) (x : Fin 2 → C.Obj) :
    C.Iso ((semigroupalToNAry2 B.toSemigroupalCat).tensor x)
      ((semigroupalToNAry2 B.toSemigroupalCat).tensor (swapAdj i x)) := by
  rcases i with ⟨iv, hi⟩
  have hiv : iv = 0 := by omega
  subst hiv
  exact B.braid (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)

private def braidedSemigroupalToNAry2 {C : SmallCat} (B : BraidedSemigroupalCat C) :
    BraidedNAryCat C 2 (Nat.le_refl 2) where
  toNArySemigroupalCat := semigroupalToNAry2 B.toSemigroupalCat
  coherent := semigroupalToNAry2_coherent B.toSemigroupalCat
  braid := braidedSemigroupalBraid B
  braid_nat i {x y} f := by
    have h0i : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst h0i
    change C.comp (B.braid (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)).hom
        (B.tensorMap (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) =
      C.comp (B.tensorMap (swapAdjMap ⟨0, by omega⟩ f ⟨0, by omega⟩) (swapAdjMap ⟨0, by omega⟩ f ⟨1, by omega⟩))
        (B.braid (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)).hom
    have hs0 : swapAdjMap ⟨0, by omega⟩ f ⟨0, by omega⟩ = f ⟨1, by omega⟩ := by
      have h := swapAdjMap_eq0 ⟨0, by omega⟩ f ⟨0, by omega⟩ rfl rfl rfl
      change C.comp (C.id _) (swapAdjMap ⟨0, by omega⟩ f ⟨0, by omega⟩) = C.comp (f ⟨1, by omega⟩) (C.id _) at h
      simpa only [C.id_comp, C.comp_id] using h
    have hs1 : swapAdjMap ⟨0, by omega⟩ f ⟨1, by omega⟩ = f ⟨0, by omega⟩ := by
      have h := swapAdjMap_eq1 ⟨0, by omega⟩ f ⟨1, by omega⟩ rfl rfl rfl
      change C.comp (C.id _) (swapAdjMap ⟨0, by omega⟩ f ⟨1, by omega⟩) = C.comp (f ⟨0, by omega⟩) (C.id _) at h
      simpa only [C.id_comp, C.comp_id] using h
    rw [hs0, hs1]
    exact B.braid_nat (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
  braid_far_comm i j hij _ := absurd hij (by omega)
  braid_yang_baxter i hi _ := absurd hi (by omega)
  hexagon_right x := by
    change (B.braid (x ⟨0, by omega⟩) (B.tensor (x ⟨1, by omega⟩) (x ⟨2, by omega⟩))).hom =
      C.comp (C.id _)
        (C.comp (B.assoc (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨0, by omega⟩)).inv
          (C.comp (C.id _)
            (C.comp
              (B.tensorMap (C.id (x ⟨1, by omega⟩))
                (C.comp (C.id _) (B.braid (x ⟨0, by omega⟩) (x ⟨2, by omega⟩)).hom))
              (C.comp (B.assoc (x ⟨1, by omega⟩) (x ⟨0, by omega⟩) (x ⟨2, by omega⟩)).hom
                (C.comp (C.id _)
                  (C.comp
                    (B.tensorMap
                      (C.comp (C.id _)
                        (C.comp (C.id _)
                          (C.comp (B.braid (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)).hom (C.id _))))
                      (C.id (x ⟨2, by omega⟩)))
                    (B.assoc (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)).inv))))))
    simp only [C.id_comp, C.comp_id]
    exact B.hexagon_right (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
  hexagon_left x := by
    change (B.braid (B.tensor (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)) (x ⟨0, by omega⟩)).hom =
      C.comp (C.id _)
        (C.comp (B.assoc (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)).hom
          (C.comp (C.id _)
            (C.comp
              (B.tensorMap
                (C.comp
                  (C.comp (C.id _)
                    (C.comp (C.id _) (B.braid (x ⟨1, by omega⟩) (x ⟨0, by omega⟩)).hom))
                  (C.id _))
                (C.id (x ⟨2, by omega⟩)))
              (C.comp (B.assoc (x ⟨1, by omega⟩) (x ⟨0, by omega⟩) (x ⟨2, by omega⟩)).inv
                (C.comp (C.id _)
                  (C.comp
                    (B.tensorMap (C.id (x ⟨1, by omega⟩))
                      (C.comp (C.id _) (B.braid (x ⟨2, by omega⟩) (x ⟨0, by omega⟩)).hom))
                    (B.assoc (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨0, by omega⟩)).hom))))))
    simp only [C.id_comp, C.comp_id]
    exact B.hexagon_left (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)

private def fin2HomPair {C : SmallCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    ∀ j : Fin 2, C.Hom (fin2Pair X₁ X₂ j) (fin2Pair Y₁ Y₂ j) :=
  fun j =>
    match j with
    | ⟨0, _⟩ => f₁
    | ⟨1, _⟩ => f₂

private theorem nAry2TensorMap_eq {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2))
    {X₁ X₂ Y₁ Y₂ : C.Obj} (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    nAry2TensorMap N f₁ f₂ = N.tensorMap (fin2HomPair f₁ f₂) := rfl

private theorem swapAdj_fin2Pair {α : Type} (X Y : α) :
    swapAdj ⟨0, by omega⟩ (fin2Pair X Y) = fin2Pair Y X := by
  funext j; match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem braidedNAry2_braid_transport {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2))
    {i j : Fin (2 - 1)} (hij : i = j) {u v : Fin 2 → C.Obj} (huv : u = v) :
    (B.braid i u).hom =
      C.comp (C.eqToHom (by subst hij; subst huv; rfl))
        (C.comp (B.braid j v).hom (C.eqToHom (by subst huv; rfl))) := by
  subst hij; subst huv; simp only [eqToHom_refl, C.id_comp, C.comp_id]

private theorem braidedNAry2_insertBlock1_eq {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2))
    (x : Fin 3 → C.Obj) {v w : C.Obj} (g : C.Hom v w)
    (hcod : B.tensor (fin2Pair (x ⟨0, by omega⟩) w) = B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ x w))
    (hdom : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ x v) = B.tensor (fin2Pair (x ⟨0, by omega⟩) v)) :
    B.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun k => C.id (x k)) g) =
      C.comp (C.eqToHom hcod)
        (C.comp (B.tensorMap (fin2HomPair (C.id (x ⟨0, by omega⟩)) g)) (C.eqToHom hdom)) := by
  have h := nAry2_tensorMap_eqToHom B.toNArySemigroupalCat
    (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun k => C.id (x k)) g)
    (fin2HomPair (C.id (x ⟨0, by omega⟩)) g)
    (fun j => by
      match j with
      | ⟨0, _⟩ =>
        exact insertBlockMap_lt 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun k => C.id (x k)) g ⟨0, by omega⟩ (Nat.zero_lt_one) rfl rfl
      | ⟨1, _⟩ =>
        exact insertBlockMap_eq 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fun k => C.id (x k)) g ⟨1, by omega⟩ rfl rfl rfl)
  have h' := congrArg (C.comp (C.eqToHom hcod)) h
  rw [← C.comp_assoc, eqToHom_symm_comp, C.id_comp] at h'
  exact h'

private theorem braidedNAry2_insertBlock0_eq {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2))
    (x : Fin 3 → C.Obj) {v w : C.Obj} (g : C.Hom v w)
    (hcod : B.tensor (fin2Pair w (x ⟨2, by omega⟩)) = B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ x w))
    (hdom : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ x v) = B.tensor (fin2Pair v (x ⟨2, by omega⟩))) :
    B.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun k => C.id (x k)) g) =
      C.comp (C.eqToHom hcod)
        (C.comp (B.tensorMap (fin2HomPair g (C.id (x ⟨2, by omega⟩)))) (C.eqToHom hdom)) := by
  have h := nAry2_tensorMap_eqToHom B.toNArySemigroupalCat
    (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun k => C.id (x k)) g)
    (fin2HomPair g (C.id (x ⟨2, by omega⟩)))
    (fun j => by
      match j with
      | ⟨0, _⟩ =>
        exact insertBlockMap_eq 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun k => C.id (x k)) g ⟨0, by omega⟩ rfl rfl rfl
      | ⟨1, _⟩ =>
        exact insertBlockMap_gt 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fun k => C.id (x k)) g ⟨1, by omega⟩ (Nat.zero_lt_one) rfl rfl)
  have h' := congrArg (C.comp (C.eqToHom hcod)) h
  rw [← C.comp_assoc, eqToHom_symm_comp, C.id_comp] at h'
  exact h'

private theorem braidedNAry2_tensorMap_fin2_eqToHom {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2))
    {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : C.Obj}
    (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂') (hB₁ : B₁ = B₁') (hB₂ : B₂ = B₂')
    (f₁ : C.Hom A₁ B₁) (f₂ : C.Hom A₂ B₂)
    (g₁ : C.Hom A₁' B₁') (g₂ : C.Hom A₂' B₂')
    (hg₁ : g₁ = C.comp (C.eqToHom hB₁) (C.comp f₁ (C.eqToHom hA₁.symm)))
    (hg₂ : g₂ = C.comp (C.eqToHom hB₂) (C.comp f₂ (C.eqToHom hA₂.symm))) :
    N.tensorMap (fin2HomPair g₁ g₂) =
      C.comp (C.eqToHom (by subst hB₁; subst hB₂; rfl))
        (C.comp (N.tensorMap (fin2HomPair f₁ f₂)) (C.eqToHom (by subst hA₁; subst hA₂; rfl))) := by
  subst hA₁; subst hA₂; subst hB₁; subst hB₂
  simp only [eqToHom_refl, C.id_comp, C.comp_id] at hg₁ hg₂ ⊢
  rw [hg₁, hg₂]

private theorem braidedNAry2_slideRight1 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2))
    (u v : Fin 2 → C.Obj) (huv : u = v) :
    (slideRightChain B.toNArySemigroupalCat B.braid u (2 - 1) (Nat.le_refl _)).hom =
      C.comp (C.eqToHom (by subst huv; congr 1; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
        (C.comp (B.braid ⟨0, by omega⟩ v).hom (C.eqToHom (congrArg B.tensor huv))) := by
  subst huv
  change C.comp (C.eqToHom _) (C.comp (B.braid ⟨0, by omega⟩ _).hom (C.eqToHom _)) = _
  have hmid : (fun j : Fin 2 =>
      if hj1 : j.val < 0 then u ⟨j.val + 1, by omega⟩
      else if _hj2 : j.val = 0 then u ⟨0, by omega⟩
      else u j) = u := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [braidedNAry2_braid_transport B rfl hmid]
  simp only [C.comp_assoc, eqToHom_comp_comp, eqToHom_trans]

private theorem slideLeft1_cod {α : Type} (u : Fin 2 → α) :
    swapAdj ⟨0, by omega⟩ (swapAdj ⟨0, by omega⟩ u) = u := by
  funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem slideLeft1_dom {α : Type} (u : Fin 2 → α) :
    (fun j : Fin 2 =>
      if hj1 : j.val < 2 - 1 then u ⟨j.val + 1, by omega⟩
      else if _hj2 : j.val = 2 - 1 then u ⟨0, by omega⟩
      else u j) = swapAdj ⟨0, by omega⟩ u := by
  funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem braidedNAry2_slideLeft1 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2))
    (u v : Fin 2 → C.Obj) (huv : swapAdj ⟨0, by omega⟩ u = v) :
    (slideLeftChain B.toNArySemigroupalCat B.braid u (2 - 1) (Nat.le_refl _)).hom =
      C.comp (C.eqToHom (by subst huv; exact congrArg B.tensor (slideLeft1_cod u)))
        (C.comp (B.braid ⟨0, by omega⟩ v).hom
          (C.eqToHom (by subst huv; exact congrArg B.tensor (slideLeft1_dom u)))) := by
  subst huv
  change C.comp (C.eqToHom _)
      (C.comp (C.eqToHom _) (B.braid ⟨0, by omega⟩ _).hom) = _
  rw [braidedNAry2_braid_transport B rfl (slideLeft1_dom u)]
  simp only [eqToHom_comp_comp]

private theorem hex_fin2_eq1 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (fin2Pair (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨0, by omega⟩)
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) =
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq2 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) =
    B.tensor (fin2Pair (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨0, by omega⟩)
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq3 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (fin2Pair (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))
      (fin3Triple X Y Z ⟨2, by omega⟩)) =
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq4 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)))) =
    B.tensor (fin2Pair (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)))
      (fin3Triple X Y Z ⟨2, by omega⟩)) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq5 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (fin2Pair (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)))
      (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨2, by omega⟩)) =
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)))) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq6 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) =
    B.tensor (fin2Pair (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))
      (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨2, by omega⟩)) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq7 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (fin2Pair (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨0, by omega⟩)
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) =
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_fin2_eq8 {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) =
    B.tensor (fin2Pair (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨0, by omega⟩)
      (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))))) :=
  congrArg B.tensor (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hex_five_compose {C : SmallCat}
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 P0 P1 P2 P3 P4 P5 : C.Obj}
    {h78 : A7 = A8} {h56 : A5 = A6} {h23 : A2 = A3}
    {lhs : C.Hom A0 A8}
    {f1 : C.Hom A6 A7} {f2 : C.Hom A4 A5} {f3 : C.Hom A3 A4} {f4 : C.Hom A1 A2} {f5 : C.Hom A0 A1}
    {g1 : C.Hom P4 P5} {g2 : C.Hom P3 P4} {g3 : C.Hom P2 P3} {g4 : C.Hom P1 P2} {g5 : C.Hom P0 P1}
    {h0 : A0 = P0} {h1 : A1 = P1} {h1' : P1 = A1} {h2' : P2 = A2} {h3 : A3 = P2}
    {h4 : A4 = P3} {h4' : P3 = A4} {h5' : P4 = A5} {h6 : A6 = P4} {h7' : P5 = A7}
    (hHex : lhs = C.comp (C.eqToHom h78)
      (C.comp f1
        (C.comp (C.eqToHom h56)
          (C.comp f2
            (C.comp f3
              (C.comp (C.eqToHom h23)
                (C.comp f4 f5)))))))
    (hf1 : f1 = C.comp (C.eqToHom h7') (C.comp g1 (C.eqToHom h6)))
    (hf2 : f2 = C.comp (C.eqToHom h5') (C.comp g2 (C.eqToHom h4)))
    (hf3 : f3 = C.comp (C.eqToHom h4') (C.comp g3 (C.eqToHom h3)))
    (hf4 : f4 = C.comp (C.eqToHom h2') (C.comp g4 (C.eqToHom h1)))
    (hf5 : f5 = C.comp (C.eqToHom h1') (C.comp g5 (C.eqToHom h0))) :
    lhs = C.comp (C.eqToHom (h7'.trans h78))
      (C.comp (C.comp g1 (C.comp g2 (C.comp g3 (C.comp g4 g5)))) (C.eqToHom h0)) := by
  subst h78; subst h56; subst h23
  subst h0; subst h1; subst h2'; subst h4; subst h5'; subst h7'
  simp only [eqToHom_refl, C.id_comp, C.comp_id] at hHex hf1 hf2 hf3 hf4 hf5 ⊢
  rw [hHex, hf1, hf2, hf3, hf4, hf5]

private def braidedNAry2ToSemigroupal {C : SmallCat} (B : BraidedNAryCat C 2 (Nat.le_refl 2)) :
    BraidedSemigroupalCat C where
  toSemigroupalCat := nAry2ToSemigroupal B.toNArySemigroupalCat B.coherent
  braid X Y :=
    SmallCat.isoTrans (B.braid ⟨0, by omega⟩ (fin2Pair X Y))
      (C.eqToIso (congrArg B.tensor (swapAdj_fin2Pair X Y)))
  braid_nat {X₁ X₂ Y₁ Y₂} f₁ f₂ := by
    dsimp only [nAry2ToSemigroupal, SmallCat.isoTrans, SmallCat.eqToIso]
    rw [nAry2TensorMap_eq, nAry2TensorMap_eq, C.comp_assoc, B.braid_nat ⟨0, by omega⟩ (fin2HomPair f₁ f₂)]
    rw [← C.comp_assoc]
    have htm := nAry2_tensorMap_eqToHom B.toNArySemigroupalCat
      (swapAdj_fin2Pair X₁ X₂) (swapAdj_fin2Pair Y₁ Y₂)
      (swapAdjMap ⟨0, by omega⟩ (fin2HomPair f₁ f₂))
      (fin2HomPair f₂ f₁)
      (fun j => by
        match j with
        | ⟨0, _⟩ =>
          exact swapAdjMap_eq0 ⟨0, by omega⟩ (fin2HomPair f₁ f₂) ⟨0, by omega⟩ rfl rfl rfl
        | ⟨1, _⟩ =>
          exact swapAdjMap_eq1 ⟨0, by omega⟩ (fin2HomPair f₁ f₂) ⟨1, by omega⟩ rfl rfl rfl)
    exact (congrArg (C.comp · _) htm).trans (C.comp_assoc _ _ _)
  hexagon_right X Y Z := by
    have hL : fin2Pair X (B.tensor (fin2Pair Y Z)) =
        insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fin3Triple X Y Z)
          (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fin3Triple X Y Z))) := by
      funext j; match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        change B.tensor (fin2Pair Y Z) = B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (fin3Triple X Y Z))
        congr 1; funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hHexRhs : hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) = fin3Triple Y Z X := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have hHexMid : hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) = fin3Triple Y X Z := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have hAssocInv : ∀ (u v : Fin 3 → C.Obj) (huv : u = v)
        {P Q : C.Obj}
        (hP : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u))) = P)
        (hQ : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u))) = Q)
        (hP' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v))) = P)
        (hQ' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v))) = Q),
        (B.assoc ⟨0, by omega⟩ u).inv =
          C.comp (C.eqToHom hQ.symm)
            (C.comp (C.comp (C.comp (C.eqToHom hQ') (B.assoc ⟨0, by omega⟩ v).inv) (C.eqToHom hP'.symm))
              (C.eqToHom hP)) := by
      intro u v huv P Q hP hQ hP' hQ'; subst huv; subst hP; subst hQ
      simp only [eqToHom_refl, C.id_comp, C.comp_id]
    have hAssocHom : ∀ (u v : Fin 3 → C.Obj) (huv : u = v)
        {P Q : C.Obj}
        (hP : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u))) = P)
        (hQ : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u))) = Q)
        (hP' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v))) = P)
        (hQ' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v))) = Q),
        (B.assoc ⟨0, by omega⟩ u).hom =
          C.comp (C.eqToHom hQ.symm)
            (C.comp (C.comp (C.eqToHom hQ') (C.comp (B.assoc ⟨0, by omega⟩ v).hom (C.eqToHom hP'.symm)))
              (C.eqToHom hP)) := by
      intro u v huv P Q hP hQ hP' hQ'; subst huv; subst hP; subst hQ
      simp only [eqToHom_refl, C.id_comp, C.comp_id]
    have hsb1 : sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) = fin2Pair X Z := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hsb1' : sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) = fin2Pair Z X := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hsb2a : fin2Pair X Y = sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hsb2b : fin2Pair Y X = sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hf1 := hAssocInv (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) (fin3Triple Y Z X) hHexRhs
      (by rw [hHexRhs]; exact congrArg B.tensor (insertBlock_2_1 B.tensor Y Z X))
      (by rw [hHexRhs]; exact congrArg B.tensor (insertBlock_2_0 B.tensor Y Z X))
      (congrArg B.tensor (insertBlock_2_1 B.tensor Y Z X))
      (congrArg B.tensor (insertBlock_2_0 B.tensor Y Z X))
    have hq1 : B.tensor (swapAdj ⟨2 - 2, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))) =
        B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))) := by
      rw [hsb1, hsb1']; exact congrArg B.tensor (swapAdj_fin2Pair X Z)
    have hf2 : B.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩
        (fun k => C.id (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) k))
        (C.comp (C.eqToHom hq1)
          (B.braid ⟨2 - 2, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))).hom)) =
      C.comp (C.eqToHom ((hex_fin2_eq1 B X Y Z).symm.trans
        (congrArg (fun t => B.tensor (fin2Pair Y (B.tensor t))) hsb1')).symm)
        (C.comp (B.tensorMap (fin2HomPair (C.id Y)
          (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair X Z)))
            (B.braid ⟨0, by omega⟩ (fin2Pair X Z)).hom)))
          (C.eqToHom ((hex_fin2_eq2 B X Y Z).trans
            (congrArg (fun t => B.tensor (fin2Pair Y (B.tensor t))) hsb1)))) := by
      have htm1 := braidedNAry2_tensorMap_fin2_eqToHom B.toNArySemigroupalCat
        rfl (congrArg B.tensor hsb1.symm) rfl (congrArg B.tensor hsb1'.symm)
        (C.id Y)
        (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair X Z)))
          (B.braid ⟨0, by omega⟩ (fin2Pair X Z)).hom)
        (C.id (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨0, by omega⟩))
        (C.comp (C.eqToHom hq1)
          (B.braid ⟨2 - 2, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))).hom)
        (by change C.id Y = _; simp only [eqToHom_refl, C.id_comp])
        (by
          rw [braidedNAry2_braid_transport B (Fin.ext rfl) hsb1]
          simp only [C.comp_assoc, eqToHom_comp_comp])
      exact (braidedNAry2_insertBlock1_eq B (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) _
        (hex_fin2_eq1 B X Y Z) (hex_fin2_eq2 B X Y Z)).trans (eqToHom_wrap_eq htm1)
    have hf3 := hAssocHom (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) (fin3Triple Y X Z) hHexMid
      (by rw [hHexMid]; exact congrArg B.tensor (insertBlock_2_0 B.tensor Y X Z))
      (by rw [hHexMid]; exact congrArg B.tensor (insertBlock_2_1 B.tensor Y X Z))
      (congrArg B.tensor (insertBlock_2_0 B.tensor Y X Z))
      (congrArg B.tensor (insertBlock_2_1 B.tensor Y X Z))
    have hq2 : B.tensor (fun j : Fin 2 =>
        if hj1 : j.val < 2 - 1 then sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) ⟨j.val + 1, by omega⟩
        else if _hj2 : j.val = 2 - 1 then sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) ⟨0, by omega⟩
        else sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) j) =
        B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))) :=
      congrArg B.tensor (by funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    have hf4 : B.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩
        (fun k => C.id (fin3Triple X Y Z k))
        (C.comp (C.eqToHom hq2)
          (slideRightChain B.toNArySemigroupalCat B.braid (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)) (2 - 1) (Nat.le_refl _)).hom)) =
      C.comp (C.eqToHom ((hex_fin2_eq3 B X Y Z).symm.trans
        (congrArg (fun t => B.tensor (fin2Pair (B.tensor t) Z)) hsb2b.symm)).symm)
        (C.comp (B.tensorMap (fin2HomPair
          (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair X Y)))
            (B.braid ⟨0, by omega⟩ (fin2Pair X Y)).hom)
          (C.id Z)))
          (C.eqToHom ((hex_fin2_eq4 B X Y Z).trans
            (congrArg (fun t => B.tensor (fin2Pair (B.tensor t) Z)) hsb2a.symm)))) := by
      have htm2 := braidedNAry2_tensorMap_fin2_eqToHom B.toNArySemigroupalCat
        (congrArg B.tensor hsb2a) rfl (congrArg B.tensor hsb2b) rfl
        (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair X Y)))
          (B.braid ⟨0, by omega⟩ (fin2Pair X Y)).hom)
        (C.id Z)
        (C.comp (C.eqToHom hq2)
          (slideRightChain B.toNArySemigroupalCat B.braid (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)) (2 - 1) (Nat.le_refl _)).hom)
        (C.id (fin3Triple X Y Z ⟨2, by omega⟩))
        (by
          rw [braidedNAry2_slideRight1 B _ (fin2Pair X Y) hsb2a.symm]
          simp only [C.comp_assoc, eqToHom_comp_comp])
        (by change C.id Z = _; simp only [eqToHom_refl, C.id_comp])
      exact (braidedNAry2_insertBlock0_eq B (fin3Triple X Y Z) _
        (hex_fin2_eq3 B X Y Z) (hex_fin2_eq4 B X Y Z)).trans (eqToHom_wrap_eq htm2)
    have hf5 := hAssocInv (fin3Triple X Y Z) (fin3Triple X Y Z) rfl
      (congrArg B.tensor (insertBlock_2_1 B.tensor X Y Z))
      (congrArg B.tensor (insertBlock_2_0 B.tensor X Y Z))
      (congrArg B.tensor (insertBlock_2_1 B.tensor X Y Z))
      (congrArg B.tensor (insertBlock_2_0 B.tensor X Y Z))
    have hAll := hex_five_compose (B.hexagon_right (fin3Triple X Y Z)) hf1 hf2 hf3 hf4 hf5
    have hLhs := braidedNAry2_braid_transport B (rfl : (⟨0, by omega⟩ : Fin (2 - 1)) = ⟨0, by omega⟩) hL
    have hFinal := congrArg (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair X (B.tensor (fin2Pair Y Z)))))) hLhs
    rw [hAll] at hFinal
    dsimp only [nAry2ToSemigroupal, SmallCat.isoTrans, SmallCat.eqToIso]
    simp only [nAry2TensorMap_eq, C.comp_assoc, eqToHom_comp_comp, eqToHom_trans] at hFinal ⊢
    exact hFinal
  hexagon_left X Y Z := by
    have hL : fin2Pair (B.tensor (fin2Pair Y Z)) X =
        insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))
          (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))) := by
      funext j; match j with
      | ⟨0, _⟩ =>
        change B.tensor (fin2Pair Y Z) = B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))
        congr 1; funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have hHexRhs : hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) = fin3Triple Y Z X := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have hHexMid : hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) = fin3Triple Y X Z := by
      funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have hAssocInv : ∀ (u v : Fin 3 → C.Obj) (huv : u = v)
        {P Q : C.Obj}
        (hP : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u))) = P)
        (hQ : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u))) = Q)
        (hP' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v))) = P)
        (hQ' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v))) = Q),
        (B.assoc ⟨0, by omega⟩ u).inv =
          C.comp (C.eqToHom hQ.symm)
            (C.comp (C.comp (C.comp (C.eqToHom hQ') (B.assoc ⟨0, by omega⟩ v).inv) (C.eqToHom hP'.symm))
              (C.eqToHom hP)) := by
      intro u v huv P Q hP hQ hP' hQ'; subst huv; subst hP; subst hQ
      simp only [eqToHom_refl, C.id_comp, C.comp_id]
    have hAssocHom : ∀ (u v : Fin 3 → C.Obj) (huv : u = v)
        {P Q : C.Obj}
        (hP : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ u))) = P)
        (hQ : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ u))) = Q)
        (hP' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ v))) = P)
        (hQ' : B.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v (B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ v))) = Q),
        (B.assoc ⟨0, by omega⟩ u).hom =
          C.comp (C.eqToHom hQ.symm)
            (C.comp (C.comp (C.eqToHom hQ') (C.comp (B.assoc ⟨0, by omega⟩ v).hom (C.eqToHom hP'.symm)))
              (C.eqToHom hP)) := by
      intro u v huv P Q hP hQ hP' hQ'; subst huv; subst hP; subst hQ
      simp only [eqToHom_refl, C.id_comp, C.comp_id]
    have hsb1a : fin2Pair Y X = sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hsb1b : fin2Pair X Y = sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hsb1s : swapAdj ⟨0, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)) = fin2Pair Y X := by
      rw [← hsb1b]; exact swapAdj_fin2Pair X Y
    have hsb2 : sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) = fin2Pair Z X := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hsb2' : sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) = fin2Pair X Z := by
      funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hf1 := hAssocHom (fin3Triple X Y Z) (fin3Triple X Y Z) rfl
      (congrArg B.tensor (insertBlock_2_0 B.tensor X Y Z))
      (congrArg B.tensor (insertBlock_2_1 B.tensor X Y Z))
      (congrArg B.tensor (insertBlock_2_0 B.tensor X Y Z))
      (congrArg B.tensor (insertBlock_2_1 B.tensor X Y Z))
    have hq3 : B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))) =
        B.tensor (fun j : Fin 2 =>
          if hj1 : j.val < 2 - 1 then sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) ⟨j.val + 1, by omega⟩
          else if _hj2 : j.val = 2 - 1 then sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) ⟨0, by omega⟩
          else sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z) j) :=
      congrArg B.tensor (by funext m; match m with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    have hf2 : B.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨0, by omega⟩
        (fun k => C.id (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) k))
        (C.comp (slideLeftChain B.toNArySemigroupalCat B.braid (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)) (2 - 1) (Nat.le_refl _)).hom
          (C.eqToHom hq3))) =
      C.comp (C.eqToHom ((hex_fin2_eq5 B X Y Z).symm.trans
        (congrArg (fun t => B.tensor (fin2Pair (B.tensor t) Z)) hsb1b.symm)).symm)
        (C.comp (B.tensorMap (fin2HomPair
          (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair Y X)))
            (B.braid ⟨0, by omega⟩ (fin2Pair Y X)).hom)
          (C.id Z)))
          (C.eqToHom ((hex_fin2_eq6 B X Y Z).trans
            (congrArg (fun t => B.tensor (fin2Pair (B.tensor t) Z)) hsb1a.symm)))) := by
      have htm1 := braidedNAry2_tensorMap_fin2_eqToHom B.toNArySemigroupalCat
        (congrArg B.tensor hsb1a) rfl (congrArg B.tensor hsb1b) rfl
        (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair Y X)))
          (B.braid ⟨0, by omega⟩ (fin2Pair Y X)).hom)
        (C.id Z)
        (C.comp (slideLeftChain B.toNArySemigroupalCat B.braid (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (fin3Triple X Y Z)) (2 - 1) (Nat.le_refl _)).hom
          (C.eqToHom hq3))
        (C.id (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨2, by omega⟩))
        (by
          rw [braidedNAry2_slideLeft1 B _ (fin2Pair Y X) hsb1s]
          simp only [C.comp_assoc, eqToHom_comp_comp, eqToHom_trans])
        (by change C.id Z = _; simp only [eqToHom_refl, C.id_comp])
      exact (braidedNAry2_insertBlock0_eq B (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) _
        (hex_fin2_eq5 B X Y Z) (hex_fin2_eq6 B X Y Z)).trans (eqToHom_wrap_eq htm1)
    have hf3 := hAssocInv (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) (fin3Triple Y X Z) hHexMid
      (by rw [hHexMid]; exact congrArg B.tensor (insertBlock_2_1 B.tensor Y X Z))
      (by rw [hHexMid]; exact congrArg B.tensor (insertBlock_2_0 B.tensor Y X Z))
      (congrArg B.tensor (insertBlock_2_1 B.tensor Y X Z))
      (congrArg B.tensor (insertBlock_2_0 B.tensor Y X Z))
    have hq4 : B.tensor (swapAdj ⟨2 - 2, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))) =
        B.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexMidTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z))) := by
      rw [hsb2, hsb2']; exact congrArg B.tensor (swapAdj_fin2Pair Z X)
    have hf4 : B.tensorMap (insertBlockMap 2 (Nat.le_refl 2) ⟨1, by omega⟩
        (fun k => C.id (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) k))
        (C.comp (C.eqToHom hq4)
          (B.braid ⟨2 - 2, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))).hom)) =
      C.comp (C.eqToHom ((hex_fin2_eq7 B X Y Z).symm.trans
        (congrArg (fun t => B.tensor (fin2Pair Y (B.tensor t))) hsb2')).symm)
        (C.comp (B.tensorMap (fin2HomPair (C.id Y)
          (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair Z X)))
            (B.braid ⟨0, by omega⟩ (fin2Pair Z X)).hom)))
          (C.eqToHom ((hex_fin2_eq8 B X Y Z).trans
            (congrArg (fun t => B.tensor (fin2Pair Y (B.tensor t))) hsb2)))) := by
      have htm2 := braidedNAry2_tensorMap_fin2_eqToHom B.toNArySemigroupalCat
        rfl (congrArg B.tensor hsb2.symm) rfl (congrArg B.tensor hsb2'.symm)
        (C.id Y)
        (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair Z X)))
          (B.braid ⟨0, by omega⟩ (fin2Pair Z X)).hom)
        (C.id (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z) ⟨0, by omega⟩))
        (C.comp (C.eqToHom hq4)
          (B.braid ⟨2 - 2, by omega⟩ (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)))).hom)
        (by change C.id Y = _; simp only [eqToHom_refl, C.id_comp])
        (by
          rw [braidedNAry2_braid_transport B (Fin.ext rfl) hsb2]
          simp only [C.comp_assoc, eqToHom_comp_comp])
      exact (braidedNAry2_insertBlock1_eq B (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) _
        (hex_fin2_eq7 B X Y Z) (hex_fin2_eq8 B X Y Z)).trans (eqToHom_wrap_eq htm2)
    have hf5 := hAssocHom (hexRhsTuple 2 (Nat.le_refl 2) (fin3Triple X Y Z)) (fin3Triple Y Z X) hHexRhs
      (by rw [hHexRhs]; exact congrArg B.tensor (insertBlock_2_0 B.tensor Y Z X))
      (by rw [hHexRhs]; exact congrArg B.tensor (insertBlock_2_1 B.tensor Y Z X))
      (congrArg B.tensor (insertBlock_2_0 B.tensor Y Z X))
      (congrArg B.tensor (insertBlock_2_1 B.tensor Y Z X))
    have hAll := hex_five_compose (B.hexagon_left (fin3Triple X Y Z)) hf1 hf2 hf3 hf4 hf5
    have hLhs := braidedNAry2_braid_transport B (rfl : (⟨0, by omega⟩ : Fin (2 - 1)) = ⟨0, by omega⟩) hL
    have hFinal := congrArg (C.comp (C.eqToHom (congrArg B.tensor (swapAdj_fin2Pair (B.tensor (fin2Pair Y Z)) X)))) hLhs
    rw [hAll] at hFinal
    dsimp only [nAry2ToSemigroupal, SmallCat.isoTrans, SmallCat.eqToIso]
    simp only [nAry2TensorMap_eq, C.comp_assoc, eqToHom_comp_comp, eqToHom_trans] at hFinal ⊢
    exact hFinal

/-! ## Part 5: Explicit Genuinely Braided (Non-Symmetric) `n`-ary Semigroupal Category -/

private abbrev intPhaseCat : SmallCat where
  Obj := Int
  Hom a b := PProd (PLift (a = b)) Int
  id _ := ⟨⟨rfl⟩, 0⟩
  comp g f := ⟨⟨f.1.down.trans g.1.down⟩, g.2 + f.2⟩
  id_comp f := by cases f; dsimp only; congr 1; exact Int.zero_add _
  comp_id f := by cases f; dsimp only; congr 1; exact Int.add_zero _
  comp_assoc h g f := by cases f; cases g; cases h; dsimp only; congr 1; exact Int.add_assoc _ _ _

private theorem intPhaseCat_id_snd (a : intPhaseCat.Obj) : (intPhaseCat.id a).2 = 0 := rfl

private theorem intPhaseCat_comp_snd {a b c : intPhaseCat.Obj}
    (g : intPhaseCat.Hom b c) (f : intPhaseCat.Hom a b) :
    (intPhaseCat.comp g f).2 = g.2 + f.2 := rfl

private theorem intPhaseCat_eqToHom_snd {a b : intPhaseCat.Obj} (h : a = b) :
    (intPhaseCat.eqToHom h).2 = 0 := by cases h; rfl

private theorem intPhaseCat_hom_ext {a b : intPhaseCat.Obj}
    {f g : intPhaseCat.Hom a b} (h : f.2 = g.2) : f = g := by
  cases f with | mk hf1 hf2 =>
  cases g with | mk hg1 hg2 =>
  cases hf1; cases hg1; cases h; rfl

private def finSum : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

private theorem finSum_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero {m : Nat} : finSum (fun _ : Fin m => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => dsimp only [finSum]; rw [ih]; exact Int.add_zero 0

private theorem finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => exact (Int.add_zero 0).symm
  | succ k ih =>
    dsimp only [finSum]
    rw [ih]
    omega

private theorem finSum_single {m : Nat} (k : Fin m) (v : Int) :
    finSum (fun i : Fin m => if i.val = k.val then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    dsimp only [finSum]
    by_cases hk : k.val = r
    · have hpre : finSum (fun i : Fin r => if i.castSucc.val = k.val then v else 0) = 0 := by
        have := finSum_congr (f := fun i : Fin r => if i.castSucc.val = k.val then v else 0) (g := fun _ => 0)
          (fun i => by rw [if_neg (by have := i.isLt; change i.val ≠ k.val; omega)])
        exact this.trans finSum_zero
      rw [hpre, if_pos hk.symm, Int.zero_add]
    · rw [if_neg (by omega), Int.add_zero]
      exact ih ⟨k.val, by omega⟩

private theorem finSum_split {m : Nat} (f : Fin m → Int) (k : Nat) (hk : k ≤ m) :
    finSum f = finSum (fun i : Fin k => f ⟨i.val, by omega⟩) +
      finSum (fun j : Fin (m - k) => f ⟨k + j.val, by omega⟩) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact (Int.add_zero 0).symm
  | succ r ih =>
    by_cases hkr : k = r + 1
    · subst hkr
      have htail : finSum (fun j : Fin (r + 1 - (r + 1)) => f ⟨r + 1 + j.val, by omega⟩) = 0 := by
        have h0 : r + 1 - (r + 1) = 0 := Nat.sub_self _
        have haux : ∀ (d : Nat) (hd : d = 0) (g : Fin d → Int), finSum g = 0 := by
          intro d hd g; subst hd; rfl
        exact haux _ h0 _
      rw [htail, Int.add_zero]
    · have hk' : k ≤ r := by omega
      have hsub : r + 1 - k = (r - k) + 1 := by omega
      dsimp only [finSum]
      rw [ih (fun i => f i.castSucc) hk']
      have hrhs : finSum (fun j : Fin (r + 1 - k) => f ⟨k + j.val, by omega⟩) =
          finSum (fun j : Fin (r - k) => f ⟨k + j.val, by omega⟩) + f ⟨r, Nat.lt_succ_self r⟩ := by
        have haux : ∀ (d : Nat) (hd : d = (r - k) + 1) (g : Fin d → Int),
            finSum g = finSum (fun j : Fin (r - k) => g ⟨j.val, by omega⟩) + g ⟨r - k, by omega⟩ := by
          intro d hd g; subst hd; rfl
        rw [haux (r + 1 - k) hsub _]
        congr 1
        exact congrArg f (Fin.ext (by dsimp only; omega))
      rw [hrhs, Int.add_assoc]
      exact congr (congrArg (· + ·) (finSum_congr (fun _ => rfl)))
        (congrArg (· + _) (finSum_congr (fun _ => rfl)))

private theorem finSum_one_cast {m : Nat} (hm : m = 1) (f : Fin m → Int) :
    finSum f = f ⟨0, by omega⟩ := by
  subst hm; dsimp only [finSum]; exact Int.zero_add _

private theorem finSum_insertBlock (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    (x : Fin (2 * n - 1) → Int) :
    finSum (insertBlock n hn i x (finSum (sliceBlock n hn i x))) = finSum x := by
  have h1 := finSum_split (insertBlock n hn i x (finSum (sliceBlock n hn i x))) i.val (by omega)
  have h2 := finSum_split (fun j : Fin (n - i.val) =>
    insertBlock n hn i x (finSum (sliceBlock n hn i x)) ⟨i.val + j.val, by omega⟩) 1 (by omega)
  have hpre : finSum (fun j : Fin i.val => insertBlock n hn i x (finSum (sliceBlock n hn i x)) ⟨j.val, by omega⟩) =
      finSum (fun j : Fin i.val => x ⟨j.val, by omega⟩) := by
    apply finSum_congr; intro j; dsimp only [insertBlock]; rw [dif_pos j.isLt]
  have hmid : finSum (fun j : Fin 1 => insertBlock n hn i x (finSum (sliceBlock n hn i x)) ⟨i.val + j.val, by omega⟩) =
      finSum (sliceBlock n hn i x) := by
    rw [finSum_one_cast rfl]; dsimp only [insertBlock]
    rw [dif_neg (by omega), dif_pos (by omega)]
  have hpost : finSum (fun j : Fin (n - i.val - 1) =>
        insertBlock n hn i x (finSum (sliceBlock n hn i x)) ⟨i.val + (1 + j.val), by omega⟩) =
      finSum (fun j : Fin (n - i.val - 1) => x ⟨i.val + n + j.val, by omega⟩) := by
    apply finSum_congr; intro j; dsimp only [insertBlock]
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  rw [h2, hmid, hpost] at h1
  rw [h1, hpre]
  have hx1 := finSum_split x i.val (by omega)
  have hx2 := finSum_split (fun j : Fin (2 * n - 1 - i.val) => x ⟨i.val + j.val, by omega⟩) n (by omega)
  have hxs : finSum (fun j : Fin n => x ⟨i.val + j.val, by omega⟩) = finSum (sliceBlock n hn i x) := rfl
  have hxp : finSum (fun j : Fin (2 * n - 1 - i.val - n) => x ⟨i.val + (n + j.val), by omega⟩) =
      finSum (fun j : Fin (n - i.val - 1) => x ⟨i.val + n + j.val, by omega⟩) := by
    have hlen : 2 * n - 1 - i.val - n = n - i.val - 1 := by omega
    have haux : ∀ (a b : Nat) (hab : a = b) (f : Fin a → Int) (g : Fin b → Int)
        (hfg : ∀ (k : Nat) (hka : k < a) (hkb : k < b), f ⟨k, hka⟩ = g ⟨k, hkb⟩),
        finSum f = finSum g := by
      intro a b hab f g hfg; subst hab; exact finSum_congr (fun j => hfg j.val j.isLt j.isLt)
    exact haux _ _ hlen _ _ (fun k _ _ => congrArg x (Fin.ext (by dsimp only; omega)))
  rw [hx2, hxs, hxp] at hx1
  exact hx1.symm

private theorem finSum_swapAdj {n : Nat} (i : Fin (n - 1)) (x : Fin n → Int) :
    finSum (swapAdj i x) = finSum x := by
  have hi2 : i.val + 2 ≤ n := by cases n with | zero => exact Fin.elim0 i | succ m => have h := i.isLt; simp only [Nat.add_sub_cancel] at h; omega
  have h1 := finSum_split (swapAdj i x) i.val (by omega)
  have h2 := finSum_split (fun j : Fin (n - i.val) => swapAdj i x ⟨i.val + j.val, by omega⟩) 2 (by omega)
  have hx1 := finSum_split x i.val (by omega)
  have hx2 := finSum_split (fun j : Fin (n - i.val) => x ⟨i.val + j.val, by omega⟩) 2 (by omega)
  have hpre : finSum (fun j : Fin i.val => swapAdj i x ⟨j.val, by omega⟩) =
      finSum (fun j : Fin i.val => x ⟨j.val, by omega⟩) := by
    apply finSum_congr; intro j; dsimp only [swapAdj]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hmid : finSum (fun j : Fin 2 => swapAdj i x ⟨i.val + j.val, by omega⟩) =
      finSum (fun j : Fin 2 => x ⟨i.val + j.val, by omega⟩) := by
    dsimp only [finSum, swapAdj, Fin.castSucc, Fin.castAdd, Fin.castLE]
    rw [Int.zero_add, Int.zero_add]
    rw [dif_pos (Nat.add_zero _), dif_neg (by omega), dif_pos rfl]
    exact Int.add_comm _ _
  have hpost : finSum (fun j : Fin (n - i.val - 2) => swapAdj i x ⟨i.val + (2 + j.val), by omega⟩) =
      finSum (fun j : Fin (n - i.val - 2) => x ⟨i.val + (2 + j.val), by omega⟩) := by
    apply finSum_congr; intro j; dsimp only [swapAdj]; rw [dif_neg (by omega), dif_neg (by omega)]
  rw [h1, h2, hpre, hmid, hpost, ← hx2, ← hx1]

private def intPhaseNAry (n : Nat) (hn : 2 ≤ n) : NArySemigroupalCat intPhaseCat n hn where
  tensor x := finSum x
  tensorMap f :=
    ⟨⟨finSum_congr (fun j => (f j).1.down)⟩, finSum (fun j => (f j).2)⟩
  tensor_id _ := intPhaseCat_hom_ext finSum_zero
  tensor_comp g f := intPhaseCat_hom_ext (finSum_add (fun j => (g j).2) (fun j => (f j).2))
  assoc i x :=
    intPhaseCat.eqToIso ((finSum_insertBlock n hn ⟨i.val, by omega⟩ x).trans
      (finSum_insertBlock n hn ⟨i.val + 1, by omega⟩ x).symm)
  assoc_nat i {_ _} f := by
    apply intPhaseCat_hom_ext
    dsimp only [SmallCat.eqToIso]
    simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero]
    let gL : intPhaseCat.Hom (finSum (sliceBlock n hn ⟨i.val, by omega⟩ _))
        (finSum (sliceBlock n hn ⟨i.val, by omega⟩ _)) :=
      ⟨⟨finSum_congr (fun m : Fin n => (f ⟨i.val + m.val, by omega⟩).1.down)⟩,
        finSum (fun m : Fin n => (f ⟨i.val + m.val, by omega⟩).2)⟩
    let gR : intPhaseCat.Hom (finSum (sliceBlock n hn ⟨i.val + 1, by omega⟩ _))
        (finSum (sliceBlock n hn ⟨i.val + 1, by omega⟩ _)) :=
      ⟨⟨finSum_congr (fun m : Fin n => (f ⟨i.val + 1 + m.val, by omega⟩).1.down)⟩,
        finSum (fun m : Fin n => (f ⟨i.val + 1 + m.val, by omega⟩).2)⟩
    have hL : ∀ j : Fin n,
        (insertBlockMap n hn ⟨i.val, by omega⟩ f gL j).2 =
        insertBlock n hn ⟨i.val, by omega⟩ (fun k => (f k).2) (finSum (sliceBlock n hn ⟨i.val, by omega⟩ (fun k => (f k).2))) j := by
      intro j
      by_cases hlt : j.val < i.val
      · have h := insertBlockMap_lt n hn ⟨i.val, by omega⟩ f gL j hlt
          (by dsimp only [insertBlock]; rw [dif_pos hlt]) (by dsimp only [insertBlock]; rw [dif_pos hlt])
        have h2 := congrArg PProd.snd h
        simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
        rw [h2]; dsimp only [insertBlock]; rw [dif_pos hlt]
      · by_cases heq : j.val = i.val
        · have h := insertBlockMap_eq n hn ⟨i.val, by omega⟩ f gL j heq
            (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq]) (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq])
          have h2 := congrArg PProd.snd h
          simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
          rw [h2]; dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq]; rfl
        · have hgt : i.val < j.val := by omega
          have h := insertBlockMap_gt n hn ⟨i.val, by omega⟩ f gL j hgt
            (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq]) (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq])
          have h2 := congrArg PProd.snd h
          simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
          rw [h2]; dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq]
    have hR : ∀ j : Fin n,
        (insertBlockMap n hn ⟨i.val + 1, by omega⟩ f gR j).2 =
        insertBlock n hn ⟨i.val + 1, by omega⟩ (fun k => (f k).2) (finSum (sliceBlock n hn ⟨i.val + 1, by omega⟩ (fun k => (f k).2))) j := by
      intro j
      by_cases hlt : j.val < i.val + 1
      · have h := insertBlockMap_lt n hn ⟨i.val + 1, by omega⟩ f gR j hlt
          (by dsimp only [insertBlock]; rw [dif_pos hlt]) (by dsimp only [insertBlock]; rw [dif_pos hlt])
        have h2 := congrArg PProd.snd h
        simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
        rw [h2]; dsimp only [insertBlock]; rw [dif_pos hlt]
      · by_cases heq : j.val = i.val + 1
        · have h := insertBlockMap_eq n hn ⟨i.val + 1, by omega⟩ f gR j heq
            (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq]) (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq])
          have h2 := congrArg PProd.snd h
          simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
          rw [h2]; dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq]; rfl
        · have hgt : i.val + 1 < j.val := by omega
          have h := insertBlockMap_gt n hn ⟨i.val + 1, by omega⟩ f gR j hgt
            (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq]) (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq])
          have h2 := congrArg PProd.snd h
          simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
          rw [h2]; dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq]
    exact (finSum_congr hL).trans ((finSum_insertBlock n hn ⟨i.val, by omega⟩ _).trans
      ((finSum_insertBlock n hn ⟨i.val + 1, by omega⟩ _).symm.trans (finSum_congr hR).symm))

private theorem intPhaseNAry_assoc_snd (n : Nat) (hn : 2 ≤ n) (i : Fin (n - 1))
    (x : Fin (2 * n - 1) → intPhaseCat.Obj) :
    ((intPhaseNAry n hn).assoc i x).hom.2 = 0 ∧ ((intPhaseNAry n hn).assoc i x).inv.2 = 0 :=
  ⟨intPhaseCat_eqToHom_snd _, intPhaseCat_eqToHom_snd _⟩

private theorem intPhase_tensorMap_insertBlock_id (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    (x : Fin (2 * n - 1) → intPhaseCat.Obj) {v w : intPhaseCat.Obj}
    (g : intPhaseCat.Hom v w) :
    ((intPhaseNAry n hn).tensorMap (insertBlockMap n hn i (fun k => intPhaseCat.id (x k)) g)).2 = g.2 := by
  have h : ∀ j : Fin n,
      (insertBlockMap n hn i (fun k => intPhaseCat.id (x k)) g j).2 =
      if j.val = i.val then g.2 else 0 := by
    intro j
    by_cases hlt : j.val < i.val
    · have h0 := insertBlockMap_lt n hn i (fun k => intPhaseCat.id (x k)) g j hlt
        (by dsimp only [insertBlock]; rw [dif_pos hlt]) (by dsimp only [insertBlock]; rw [dif_pos hlt])
      have h2 := congrArg PProd.snd h0
      simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
      rw [h2, if_neg (by omega)]
    · by_cases heq : j.val = i.val
      · have h0 := insertBlockMap_eq n hn i (fun k => intPhaseCat.id (x k)) g j heq
          (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq]) (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_pos heq])
        have h2 := congrArg PProd.snd h0
        simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
        rw [h2, if_pos heq]
      · have hgt : i.val < j.val := by omega
        have h0 := insertBlockMap_gt n hn i (fun k => intPhaseCat.id (x k)) g j hgt
          (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq]) (by dsimp only [insertBlock]; rw [dif_neg hlt, dif_neg heq])
        have h2 := congrArg PProd.snd h0
        simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
        rw [h2, if_neg heq]
  exact (finSum_congr h).trans (finSum_single i g.2)

private theorem intPhaseNAry_assocChain_phase (n : Nat) (hn : 2 ≤ n)
    (x : Fin (2 * n - 1) → intPhaseCat.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      ((intPhaseNAry n hn).assocChain x r hr).hom.2 = 0
  | 0, _ => rfl
  | r + 1, hr => by
    dsimp only [NArySemigroupalCat.assocChain, SmallCat.isoTrans]
    rw [(intPhaseNAry_assoc_snd n hn ⟨r, by omega⟩ x).1,
      intPhaseNAry_assocChain_phase n hn x r (by omega)]
    rfl

private theorem intPhaseNAry_coherent (n : Nat) (hn : 2 ≤ n) :
    (intPhaseNAry n hn).Coherent := fun x => by
  apply intPhaseCat_hom_ext
  simp only [intPhaseCat_eqToHom_snd,
    (intPhaseNAry_assoc_snd n hn _ _).1, intPhase_tensorMap_insertBlock_id,
    intPhaseNAry_assocChain_phase, Int.add_zero]

private def intPhaseBraid (n : Nat) (hn : 2 ≤ n) (i : Fin (n - 1))
    (x : Fin n → intPhaseCat.Obj) :
    intPhaseCat.Iso ((intPhaseNAry n hn).tensor x) ((intPhaseNAry n hn).tensor (swapAdj i x)) where
  hom := ⟨⟨(finSum_swapAdj i x).symm⟩, Int.mul (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)⟩
  inv := ⟨⟨finSum_swapAdj i x⟩, -(Int.mul (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩))⟩
  hom_inv := intPhaseCat_hom_ext (Int.add_left_neg _)
  inv_hom := intPhaseCat_hom_ext (Int.add_right_neg _)

private theorem intPhase_slideRight_phase (n : Nat) (hn : 2 ≤ n)
    (x : Fin n → intPhaseCat.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      (slideRightChain (intPhaseNAry n hn) (intPhaseBraid n hn) x r hr).hom.2 =
        Int.mul (x ⟨0, by omega⟩) (finSum (fun j : Fin r => x ⟨j.val + 1, by omega⟩))
  | 0, _ => by
    dsimp only [slideRightChain, SmallCat.eqToIso, finSum]
    rw [intPhaseCat_eqToHom_snd]
    exact (Int.mul_zero _).symm
  | r + 1, hr => by
    dsimp only [slideRightChain, SmallCat.isoTrans, SmallCat.eqToIso]
    rw [intPhaseCat_eqToHom_snd, Int.zero_add,
      intPhase_slideRight_phase n hn x r (by omega)]
    dsimp only [intPhaseBraid, finSum]
    rw [dif_neg (by omega), dif_pos rfl, dif_neg (by omega), dif_neg (by omega)]
    exact (Int.add_comm _ _).trans (Int.mul_add _ _ _).symm

private theorem intPhase_slideLeft_phase (n : Nat) (hn : 2 ≤ n)
    (x : Fin n → intPhaseCat.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      (slideLeftChain (intPhaseNAry n hn) (intPhaseBraid n hn) x r hr).hom.2 =
        Int.mul (finSum (fun j : Fin r => x ⟨j.val + 1, by omega⟩)) (x ⟨0, by omega⟩)
  | 0, _ => by
    dsimp only [slideLeftChain, SmallCat.eqToIso, finSum]
    rw [intPhaseCat_eqToHom_snd]
    exact (Int.zero_mul _).symm
  | r + 1, hr => by
    dsimp only [slideLeftChain, SmallCat.isoTrans, SmallCat.eqToIso]
    rw [intPhaseCat_eqToHom_snd, Int.zero_add,
      intPhase_slideLeft_phase n hn x r (by omega)]
    dsimp only [intPhaseBraid, finSum]
    rw [dif_pos (Nat.lt_succ_self r), dif_neg (by omega), dif_pos rfl]
    exact (Int.add_mul _ _ _).symm

private def intPhaseBraidedCat (n : Nat) (hn : 2 ≤ n) : BraidedNAryCat intPhaseCat n hn where
  toNArySemigroupalCat := intPhaseNAry n hn
  coherent := intPhaseNAry_coherent n hn
  braid := intPhaseBraid n hn
  braid_nat i {x y} f := by
    apply intPhaseCat_hom_ext
    have hsw : ∀ j : Fin n, (swapAdjMap i f j).2 = swapAdj i (fun k => (f k).2) j := by
      intro j
      by_cases h0 : j.val = i.val
      · have h := swapAdjMap_eq0 i f j h0
          (by dsimp only [swapAdj]; rw [dif_pos h0]) (by dsimp only [swapAdj]; rw [dif_pos h0])
        have h2 := congrArg PProd.snd h
        simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
        rw [h2]; dsimp only [swapAdj]; rw [dif_pos h0]
      · by_cases h1 : j.val = i.val + 1
        · have h := swapAdjMap_eq1 i f j h1
            (by dsimp only [swapAdj]; rw [dif_neg h0, dif_pos h1]) (by dsimp only [swapAdj]; rw [dif_neg h0, dif_pos h1])
          have h2 := congrArg PProd.snd h
          simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
          rw [h2]; dsimp only [swapAdj]; rw [dif_neg h0, dif_pos h1]
        · have h := swapAdjMap_other i f j h0 h1
            (by dsimp only [swapAdj]; rw [dif_neg h0, dif_neg h1]) (by dsimp only [swapAdj]; rw [dif_neg h0, dif_neg h1])
          have h2 := congrArg PProd.snd h
          simp only [intPhaseCat_eqToHom_snd, Int.zero_add, Int.add_zero] at h2
          rw [h2]; dsimp only [swapAdj]; rw [dif_neg h0, dif_neg h1]
    have hsum : finSum (fun j => (swapAdjMap i f j).2) = finSum (fun j => (f j).2) :=
      (finSum_congr hsw).trans (finSum_swapAdj i _)
    have hxy0 : x ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩ := (f ⟨i.val, by omega⟩).1.down
    have hxy1 : x ⟨i.val + 1, by omega⟩ = y ⟨i.val + 1, by omega⟩ := (f ⟨i.val + 1, by omega⟩).1.down
    dsimp only [intPhaseNAry, intPhaseBraid]
    rw [hsum, hxy0, hxy1, Int.add_comm]
  braid_far_comm i j hij x := by
    apply intPhaseCat_hom_ext
    simp only [intPhaseCat_eqToHom_snd, Int.zero_add]
    dsimp only [intPhaseBraid, swapAdj]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    exact Int.add_comm _ _
  braid_yang_baxter i hi x := by
    apply intPhaseCat_hom_ext
    simp only [intPhaseCat_eqToHom_snd, Int.zero_add]
    dsimp only [intPhaseBraid, swapAdj]
    repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
    omega
  hexagon_right x := by
    apply intPhaseCat_hom_ext
    simp only [intPhaseCat_eqToHom_snd,
      (intPhaseNAry_assoc_snd n hn _ _).1, (intPhaseNAry_assoc_snd n hn _ _).2,
      intPhase_tensorMap_insertBlock_id, intPhase_slideRight_phase, Int.add_zero, Int.zero_add]
    dsimp only [intPhaseBraid, insertBlock, sliceBlock, hexMidTuple]
    rw [dif_pos (by omega), dif_neg (by omega), dif_pos rfl,
        dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
    have hsp := finSum_split (fun j : Fin n => x ⟨1 + j.val, by omega⟩) (n - 1) (by omega)
    have hpre : finSum (fun j : Fin (n - 1) => x ⟨1 + j.val, by omega⟩) =
        finSum (fun j : Fin (n - 1) => x ⟨0 + (j.val + 1), by omega⟩) := by
      apply finSum_congr; intro j; congr 1; exact Fin.ext (by dsimp only; omega)
    have htail : finSum (fun i : Fin (n - (n - 1)) => x ⟨1 + (n - 1 + i.val), by omega⟩) =
        x ⟨1 + (n - 2 + 1), by omega⟩ := by
      rw [finSum_one_cast (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hfin : (intPhaseNAry n hn).tensor (fun j : Fin n => x ⟨1 + j.val, by omega⟩) =
        finSum (fun j : Fin (n - 1) => x ⟨0 + (j.val + 1), by omega⟩) + x ⟨1 + (n - 2 + 1), by omega⟩ :=
      hsp.trans (congr (congrArg (· + ·) hpre) htail)
    exact (congrArg (Int.mul (x ⟨0, by omega⟩)) hfin).trans ((Int.mul_add _ _ _).trans (Int.add_comm _ _))
  hexagon_left x := by
    apply intPhaseCat_hom_ext
    simp only [intPhaseCat_eqToHom_snd,
      (intPhaseNAry_assoc_snd n hn _ _).1, (intPhaseNAry_assoc_snd n hn _ _).2,
      intPhase_tensorMap_insertBlock_id, intPhase_slideLeft_phase, Int.add_zero, Int.zero_add]
    dsimp only [intPhaseBraid, insertBlock, sliceBlock, hexRhsTuple]
    rw [dif_neg (by omega), dif_pos rfl, dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_pos (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hsp := finSum_split (fun j : Fin n => hexRhsTuple n hn x ⟨0 + j.val, by omega⟩) (n - 1) (by omega)
    dsimp only [hexRhsTuple] at hsp
    have hpre : finSum (fun j : Fin (n - 1) =>
        if hj1 : 0 + j.val < n then x ⟨0 + j.val + 1, by omega⟩
        else if hj2 : 0 + j.val = n then x ⟨0, by omega⟩ else x ⟨0 + j.val, by omega⟩) =
      finSum (fun j : Fin (n - 1) => x ⟨0 + (j.val + 1), by omega⟩) := by
      apply finSum_congr; intro j; rw [dif_pos (by omega)]; congr 1
    have htail : finSum (fun i : Fin (n - (n - 1)) =>
        if hj1 : 0 + (n - 1 + i.val) < n then x ⟨0 + (n - 1 + i.val) + 1, by omega⟩
        else if hj2 : 0 + (n - 1 + i.val) = n then x ⟨0, by omega⟩ else x ⟨0 + (n - 1 + i.val), by omega⟩) =
      x ⟨1 + (n - 2) + 1, by omega⟩ := by
      rw [finSum_one_cast (by omega), dif_pos (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hfin : (intPhaseNAry n hn).tensor (fun j : Fin n =>
          if hj1 : 0 + j.val < n then x ⟨0 + j.val + 1, by omega⟩
          else if hj2 : 0 + j.val = n then x ⟨0, by omega⟩ else x ⟨0 + j.val, by omega⟩) =
        finSum (fun j : Fin (n - 1) => x ⟨0 + (j.val + 1), by omega⟩) + x ⟨1 + (n - 2) + 1, by omega⟩ :=
      hsp.trans (congr (congrArg (· + ·) hpre) htail)
    exact (congrArg (fun a => Int.mul a (x ⟨0, by omega⟩)) hfin).trans (Int.add_mul _ _ _)

private theorem part5_explicit_braided (n : Nat) (hn : 2 ≤ n) :
    ∃ (C : SmallCat) (B : BraidedNAryCat C n hn) (x : Fin n → C.Obj),
      C.comp (B.braid ⟨0, by omega⟩ (swapAdj ⟨0, by omega⟩ x)).hom
        (B.braid ⟨0, by omega⟩ x).hom ≠
      C.eqToHom (congrArg B.tensor (Eq.symm (by
        funext j; dsimp only [swapAdj]
        by_cases h1 : j.val = 0
        · rw [dif_pos h1, dif_neg (by omega), dif_pos rfl]; congr 1; exact Fin.ext h1.symm
        · by_cases h2 : j.val = 1
          · rw [dif_neg h1, dif_pos h2, dif_pos rfl]; congr 1; exact Fin.ext h2.symm
          · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]))) := by
  refine ⟨intPhaseCat, intPhaseBraidedCat n hn, fun i => if i.val ≤ 1 then (1 : Int) else (0 : Int), ?_⟩
  intro hEq
  have h2 := congrArg PProd.snd hEq
  rw [intPhaseCat_comp_snd, intPhaseCat_eqToHom_snd] at h2
  dsimp only [intPhaseBraidedCat, intPhaseBraid, swapAdj] at h2
  rw [dif_pos rfl, dif_neg (by omega), dif_pos rfl] at h2
  simp only [Nat.zero_le, Nat.le_refl, ↓reduceIte] at h2
  exact absurd h2 (by decide)


private theorem spliceAt_lt3 {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α)
    (j : Fin (arity n k₁)) (hj : j.val < i.val) :
    spliceAt n k₁ k₂ i x v j =
      x ⟨j.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩ := by
  unfold spliceAt; rw [dif_pos hj]

private theorem spliceAt_eq3 {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α)
    (j : Fin (arity n k₁)) (hj : j.val = i.val) :
    spliceAt n k₁ k₂ i x v j = v := by
  unfold spliceAt; rw [dif_neg (by omega), dif_pos hj]

private theorem spliceAt_gt3 {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α)
    (j : Fin (arity n k₁)) (hj : i.val < j.val) :
    spliceAt n k₁ k₂ i x v j =
      x ⟨j.val + k₂ * (n - 1), by have hjlt := j.isLt; unfold arity at hjlt ⊢; rw [Nat.add_mul]; omega⟩ := by
  unfold spliceAt; rw [dif_neg (by omega), dif_neg (by omega)]

private theorem spliceAtMap_lt3 {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin (arity n k₁)) (hj : j.val < i.val) :
    spliceAtMap n k₁ k₂ i f g j =
    C.comp (C.eqToHom (spliceAt_lt3 n k₁ k₂ i y w j hj).symm)
      (C.comp (f ⟨j.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩)
        (C.eqToHom (spliceAt_lt3 n k₁ k₂ i x v j hj))) := by
  have hx := spliceAt_lt3 n k₁ k₂ i x v j hj
  have hy := spliceAt_lt3 n k₁ k₂ i y w j hj
  have h := spliceAtMap_lt n k₁ k₂ i f g j hj hx hy
  calc spliceAtMap n k₁ k₂ i f g j
      = C.comp (C.id _) (spliceAtMap n k₁ k₂ i f g j) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.eqToHom hy.symm) (C.eqToHom hy)) (spliceAtMap n k₁ k₂ i f g j) := by
        rw [eqToHom_symm_comp]
    _ = C.comp (C.eqToHom hy.symm) (C.comp (C.eqToHom hy) (spliceAtMap n k₁ k₂ i f g j)) := C.comp_assoc _ _ _
    _ = C.comp (C.eqToHom hy.symm) (C.comp (f ⟨j.val, _⟩) (C.eqToHom hx)) := by rw [h]

private theorem spliceAtMap_eq3 {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin (arity n k₁)) (hj : j.val = i.val) :
    spliceAtMap n k₁ k₂ i f g j =
    C.comp (C.eqToHom (spliceAt_eq3 n k₁ k₂ i y w j hj).symm)
      (C.comp g (C.eqToHom (spliceAt_eq3 n k₁ k₂ i x v j hj))) := by
  have hx := spliceAt_eq3 n k₁ k₂ i x v j hj
  have hy := spliceAt_eq3 n k₁ k₂ i y w j hj
  have h := spliceAtMap_eq n k₁ k₂ i f g j hj hx hy
  calc spliceAtMap n k₁ k₂ i f g j
      = C.comp (C.id _) (spliceAtMap n k₁ k₂ i f g j) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.eqToHom hy.symm) (C.eqToHom hy)) (spliceAtMap n k₁ k₂ i f g j) := by
        rw [eqToHom_symm_comp]
    _ = C.comp (C.eqToHom hy.symm) (C.comp (C.eqToHom hy) (spliceAtMap n k₁ k₂ i f g j)) := C.comp_assoc _ _ _
    _ = C.comp (C.eqToHom hy.symm) (C.comp g (C.eqToHom hx)) := by rw [h]

private theorem spliceAtMap_gt3 {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w)
    (j : Fin (arity n k₁)) (hj : i.val < j.val) :
    spliceAtMap n k₁ k₂ i f g j =
    C.comp (C.eqToHom (spliceAt_gt3 n k₁ k₂ i y w j hj).symm)
      (C.comp (f ⟨j.val + k₂ * (n - 1), by have hjlt := j.isLt; unfold arity at hjlt ⊢; rw [Nat.add_mul]; omega⟩)
        (C.eqToHom (spliceAt_gt3 n k₁ k₂ i x v j hj))) := by
  have hx := spliceAt_gt3 n k₁ k₂ i x v j hj
  have hy := spliceAt_gt3 n k₁ k₂ i y w j hj
  have h := spliceAtMap_gt n k₁ k₂ i f g j hj hx hy
  calc spliceAtMap n k₁ k₂ i f g j
      = C.comp (C.id _) (spliceAtMap n k₁ k₂ i f g j) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.eqToHom hy.symm) (C.eqToHom hy)) (spliceAtMap n k₁ k₂ i f g j) := by
        rw [eqToHom_symm_comp]
    _ = C.comp (C.eqToHom hy.symm) (C.comp (C.eqToHom hy) (spliceAtMap n k₁ k₂ i f g j)) := C.comp_assoc _ _ _
    _ = C.comp (C.eqToHom hy.symm) (C.comp (f ⟨j.val + k₂ * (n - 1), _⟩) (C.eqToHom hx)) := by rw [h]

/-! ## Part 3: Strictification of Unbiased `n`-ary Categories -/

private theorem eqToHom_self {C : SmallCat} {A : C.Obj} (h : A = A) : C.eqToHom h = C.id A := rfl

private theorem eqToHom_refl' {C : SmallCat} (X : C.Obj) :
    C.eqToHom (rfl : X = X) = C.id X := rfl

private theorem eqToHom_trans' {C : SmallCat} {X Y Z : C.Obj} (h1 : X = Y) (h2 : Y = Z) :
    C.comp (C.eqToHom h2) (C.eqToHom h1) = C.eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact C.id_comp (C.id X)

private theorem eqToHom_comp_comp' {C : SmallCat} {W X Y Z : C.Obj}
    (h1 : Y = Z) (h2 : X = Y) (f : C.Hom W X) :
    C.comp (C.eqToHom h1) (C.comp (C.eqToHom h2) f) = C.comp (C.eqToHom (h2.trans h1)) f := by
  subst h1; subst h2; simp only [eqToHom_refl', C.id_comp]

private theorem arity_mono {n k₁ k₂ : Nat} (h : k₁ ≤ k₂) : arity n k₁ ≤ arity n k₂ := by
  unfold arity
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) h) 1

private theorem prod_eq_of_rank_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {k₁ k₂ : Nat} (hk : k₁ = k₂)
    {x₁ : Fin (arity n k₁) → C.Obj} {x₂ : Fin (arity n k₂) → C.Obj}
    (hx : ∀ (j : Nat) (hj₁ : j < arity n k₁) (hj₂ : j < arity n k₂),
      x₁ ⟨j, hj₁⟩ = x₂ ⟨j, hj₂⟩) :
    U.prod k₁ x₁ = U.prod k₂ x₂ := by
  subst hk
  congr 1
  funext j
  exact hx j.val j.isLt j.isLt

/-- Objects of the strictification: non-empty lists of length `arity n k` for some `k`. -/
private abbrev StrictObj (C : SmallCat) (n : Nat) : Type :=
  { l : List C.Obj // ∃ k : Nat, l.length = arity n k }

private def strictRank {C : SmallCat} {n : Nat} (A : StrictObj C n) : Nat :=
  (A.1.length - 1) / (n - 1)

private theorem strictRank_spec {C : SmallCat} {n : Nat} (hn : 2 ≤ n) (A : StrictObj C n) :
    A.1.length = arity n (strictRank A) := by
  rcases A.2 with ⟨k, hk⟩
  have hpos : 0 < n - 1 := by omega
  have hr : strictRank A = k := by
    unfold strictRank
    rw [hk, arity, Nat.add_sub_cancel, Nat.mul_div_cancel k hpos]
  rw [hr, hk]

private def strictTuple {C : SmallCat} {n : Nat} (hn : 2 ≤ n) (A : StrictObj C n) :
    Fin (arity n (strictRank A)) → C.Obj :=
  fun j => A.1[j.val]'(by rw [strictRank_spec hn A]; exact j.isLt)

private abbrev evalObj {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (A : StrictObj C n) : C.Obj :=
  U.prod (strictRank A) (strictTuple hn A)

private def strictCat {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) : SmallCat where
  Obj := StrictObj C n
  Hom A B := C.Hom (evalObj U A) (evalObj U B)
  id A := C.id (evalObj U A)
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  comp_assoc f g h := C.comp_assoc f g h

private theorem strictCat_eqToHom {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {A B : (strictCat U).Obj} (h : A = B) :
    (strictCat U).eqToHom h = C.eqToHom (congrArg (evalObj U) h) := by
  subst h; rfl

private theorem comp_congr {C : SmallCat} {X Y Z : C.Obj}
    {g₁ g₂ : C.Hom Y Z} {f₁ f₂ : C.Hom X Y} (hg : g₁ = g₂) (hf : f₁ = f₂) :
    C.comp g₁ f₁ = C.comp g₂ f₂ := by
  rw [hg, hf]

/-! ### List & Nat Slice Combinators -/

private def finListSlice {α : Type} {m : Nat} (f : Fin m → List α) (a : Nat) :
    (len : Nat) → (a + len ≤ m) → List α
  | 0, _ => []
  | len + 1, h => f ⟨a, by omega⟩ ++ finListSlice f (a + 1) len (by omega)

private def finNatSlice {m : Nat} (f : Fin m → Nat) (a : Nat) :
    (len : Nat) → (a + len ≤ m) → Nat
  | 0, _ => 0
  | len + 1, h => f ⟨a, by omega⟩ + finNatSlice f (a + 1) len (by omega)

private theorem finListSlice_congr {α : Type} {m₁ m₂ : Nat}
    {f : Fin m₁ → List α} {g : Fin m₂ → List α}
    (a₁ a₂ len : Nat) (h₁ : a₁ + len ≤ m₁) (h₂ : a₂ + len ≤ m₂)
    (heq : ∀ t (ht : t < len), f ⟨a₁ + t, by omega⟩ = g ⟨a₂ + t, by omega⟩) :
    finListSlice f a₁ len h₁ = finListSlice g a₂ len h₂ := by
  induction len generalizing a₁ a₂ with
  | zero => rfl
  | succ len ih =>
    simp only [finListSlice]
    have h0 := heq 0 (Nat.zero_lt_succ len)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 1
    apply ih (a₁ + 1) (a₂ + 1) (by omega) (by omega)
    intro t ht
    have hst := heq (t + 1) (by omega)
    have ha1 : a₁ + 1 + t = a₁ + (t + 1) := by omega
    have ha2 : a₂ + 1 + t = a₂ + (t + 1) := by omega
    simpa [ha1, ha2] using hst

private theorem finNatSlice_congr {m₁ m₂ : Nat}
    {f : Fin m₁ → Nat} {g : Fin m₂ → Nat}
    (a₁ a₂ len : Nat) (h₁ : a₁ + len ≤ m₁) (h₂ : a₂ + len ≤ m₂)
    (heq : ∀ t (ht : t < len), f ⟨a₁ + t, by omega⟩ = g ⟨a₂ + t, by omega⟩) :
    finNatSlice f a₁ len h₁ = finNatSlice g a₂ len h₂ := by
  induction len generalizing a₁ a₂ with
  | zero => rfl
  | succ len ih =>
    simp only [finNatSlice]
    have h0 := heq 0 (Nat.zero_lt_succ len)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 1
    apply ih (a₁ + 1) (a₂ + 1) (by omega) (by omega)
    intro t ht
    have hst := heq (t + 1) (by omega)
    have ha1 : a₁ + 1 + t = a₁ + (t + 1) := by omega
    have ha2 : a₂ + 1 + t = a₂ + (t + 1) := by omega
    simpa [ha1, ha2] using hst

private theorem finListSlice_append {α : Type} {m : Nat} (f : Fin m → List α)
    (a l₁ l₂ : Nat) (h : a + (l₁ + l₂) ≤ m) :
    finListSlice f a (l₁ + l₂) h =
      finListSlice f a l₁ (by omega) ++ finListSlice f (a + l₁) l₂ (by omega) := by
  induction l₁ generalizing a with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, finListSlice, List.nil_append]
  | succ l₁ ih =>
    have hstep : l₁ + 1 + l₂ = (l₁ + l₂) + 1 := by omega
    have hcast : ∀ (n₁ n₂ : Nat) (hn : n₁ = n₂) (hn1 : a + n₁ ≤ m) (hn2 : a + n₂ ≤ m),
        finListSlice f a n₁ hn1 = finListSlice f a n₂ hn2 := by
      intro n₁ n₂ hn _ _; subst hn; rfl
    rw [hcast (l₁ + 1 + l₂) ((l₁ + l₂) + 1) hstep h (by omega)]
    simp only [finListSlice, List.append_assoc]
    congr 1
    rw [ih (a + 1) (by omega)]
    congr 1
    apply finListSlice_congr
    intro t ht
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem finNatSlice_add {m : Nat} (f : Fin m → Nat)
    (a l₁ l₂ : Nat) (h : a + (l₁ + l₂) ≤ m) :
    finNatSlice f a (l₁ + l₂) h =
      finNatSlice f a l₁ (by omega) + finNatSlice f (a + l₁) l₂ (by omega) := by
  induction l₁ generalizing a with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, finNatSlice]
  | succ l₁ ih =>
    have hstep : l₁ + 1 + l₂ = (l₁ + l₂) + 1 := by omega
    have hcast : ∀ (n₁ n₂ : Nat) (hn : n₁ = n₂) (hn1 : a + n₁ ≤ m) (hn2 : a + n₂ ≤ m),
        finNatSlice f a n₁ hn1 = finNatSlice f a n₂ hn2 := by
      intro n₁ n₂ hn _ _; subst hn; rfl
    rw [hcast (l₁ + 1 + l₂) ((l₁ + l₂) + 1) hstep h (by omega)]
    simp only [finNatSlice, Nat.add_assoc]
    congr 1
    rw [ih (a + 1) (by omega)]
    congr 1
    apply finNatSlice_congr
    intro t ht
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem finListSlice_length {C : SmallCat} {n : Nat} (hn : 2 ≤ n) {m : Nat}
    (x : Fin m → StrictObj C n) (a len : Nat) (h : a + len ≤ m) :
    (finListSlice (fun j => (x j).1) a len h).length =
      len + finNatSlice (fun j => strictRank (x j)) a len h * (n - 1) := by
  induction len generalizing a with
  | zero => simp [finListSlice, finNatSlice]
  | succ len ih =>
    simp only [finListSlice, finNatSlice, List.length_append]
    rw [strictRank_spec hn (x ⟨a, by omega⟩), ih (a + 1) (by omega)]
    unfold arity
    rw [Nat.add_mul]
    omega

private def strictProd {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k : Nat) (x : Fin (arity n k) → StrictObj C n) : StrictObj C n :=
  ⟨finListSlice (fun j => (x j).1) 0 (arity n k) (by omega),
   ⟨k + finNatSlice (fun j => strictRank (x j)) 0 (arity n k) (by omega), by
     rw [finListSlice_length hn x 0 (arity n k) (by omega)]
     unfold arity
     rw [Nat.add_mul]
     omega⟩⟩

private theorem strictProd_zero {C : SmallCat} {n : Nat} (hn : 2 ≤ n) (A : StrictObj C n) :
    strictProd hn 0 (fun _ => A) = A := by
  apply Subtype.ext
  have h0 : arity n 0 = 1 := by unfold arity; omega
  have hcast : ∀ (l₁ l₂ : Nat) (heq : l₁ = l₂) (h1 : 0 + l₁ ≤ arity n 0) (h2 : 0 + l₂ ≤ arity n 0),
      finListSlice (fun _ : Fin (arity n 0) => A.1) 0 l₁ h1 =
        finListSlice (fun _ : Fin (arity n 0) => A.1) 0 l₂ h2 := by
    intro l₁ l₂ heq _ _; subst heq; rfl
  change finListSlice (fun _ : Fin (arity n 0) => A.1) 0 (arity n 0) (by omega) = A.1
  rw [hcast (arity n 0) 1 h0 (by omega) (by omega)]
  simp [finListSlice]

private theorem strictProd_spliceAt {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) :
    strictProd hn k₁ (spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x))) =
      strictProd hn (k₁ + k₂) x := by
  apply Subtype.ext
  change finListSlice (fun j => (spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x)) j).1)
      0 (arity n k₁) (by omega) =
    finListSlice (fun j => (x j).1) 0 (arity n (k₁ + k₂)) (by omega)
  have hi := i.isLt
  have hlen1 : arity n k₁ = i.val + (1 + (arity n k₁ - 1 - i.val)) := by omega
  have hlen2 : arity n (k₁ + k₂) = i.val + (arity n k₂ + (arity n k₁ - 1 - i.val)) := by
    unfold arity at hi ⊢; rw [Nat.add_mul]; omega
  have hcast : ∀ {m : Nat} (f : Fin m → List C.Obj) (l₁ l₂ : Nat) (heq : l₁ = l₂)
      (h1 : 0 + l₁ ≤ m) (h2 : 0 + l₂ ≤ m),
      finListSlice f 0 l₁ h1 = finListSlice f 0 l₂ h2 := by
    intro m f l₁ l₂ heq _ _; subst heq; rfl
  rw [hcast _ (arity n k₁) _ hlen1 (by omega) (by omega)]
  rw [hcast _ (arity n (k₁ + k₂)) _ hlen2 (by omega) (by omega)]
  rw [finListSlice_append, finListSlice_append, finListSlice_append, finListSlice_append]
  congr 1
  · apply finListSlice_congr
    intro t ht
    dsimp only [spliceAt]
    rw [dif_pos (by omega)]
  · congr 1
    · simp only [finListSlice, List.append_nil, Nat.zero_add, spliceAt]
      rw [dif_neg (by omega)]
      simp only [dite_true]
      change finListSlice (fun j => (subBlock n k₁ k₂ i x j).1) 0 (arity n k₂) (by omega) =
        finListSlice (fun j => (x j).1) i.val (arity n k₂) (by omega)
      apply finListSlice_congr
      intro t ht
      dsimp only [subBlock]
      congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
    · apply finListSlice_congr
      intro t ht
      dsimp only [spliceAt]
      rw [dif_neg (by omega), dif_neg (by omega)]
      congr 1; congr 1; apply Fin.ext; dsimp only; unfold arity; omega

/-! ### Right-to-Left Partial Flattening Isomorphism -/

private def tailRank {C : SmallCat} {n : Nat} {k : Nat}
    (x : Fin (arity n k) → StrictObj C n) (m : Nat) (hm : m ≤ arity n k) : Nat :=
  finNatSlice (fun j => strictRank (x j)) m (arity n k - m) (by omega)

private theorem tailRank_step {C : SmallCat} {n : Nat} {k : Nat}
    (x : Fin (arity n k) → StrictObj C n) (m : Nat) (hm : m < arity n k) :
    tailRank x m (by omega) = strictRank (x ⟨m, hm⟩) + tailRank x (m + 1) (by omega) := by
  unfold tailRank
  have hlen : arity n k - m = (arity n k - (m + 1)) + 1 := by omega
  have hcast : ∀ (l₁ l₂ : Nat) (heq : l₁ = l₂)
      (h1 : m + l₁ ≤ arity n k) (h2 : m + l₂ ≤ arity n k),
      finNatSlice (fun j => strictRank (x j)) m l₁ h1 =
        finNatSlice (fun j => strictRank (x j)) m l₂ h2 := by
    intro l₁ l₂ heq _ _; subst heq; rfl
  rw [hcast (arity n k - m) ((arity n k - (m + 1)) + 1) hlen (by omega) (by omega)]
  rfl

private def partialList {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m ≤ arity n k) : List C.Obj :=
  List.ofFn (fun j : Fin m => evalObj U (x ⟨j.val, by omega⟩)) ++
    finListSlice (fun j => (x j).1) m (arity n k - m) (by omega)

private theorem partialList_length {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m ≤ arity n k) :
    (partialList U k x m hm).length = arity n (k + tailRank x m hm) := by
  unfold partialList tailRank
  rw [List.length_append, List.length_ofFn, finListSlice_length hn x m (arity n k - m) (by omega)]
  unfold arity at hm ⊢
  rw [Nat.add_mul]
  omega

private def partialTuple {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m ≤ arity n k) :
    Fin (arity n (k + tailRank x m hm)) → C.Obj :=
  fun j => (partialList U k x m hm)[j.val]'(by rw [partialList_length]; exact j.isLt)

private theorem partialList_step {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m < arity n k) :
    partialList U k x m (by omega) =
      List.ofFn (fun j : Fin m => evalObj U (x ⟨j.val, by omega⟩)) ++
        ((x ⟨m, hm⟩).1 ++ finListSlice (fun j => (x j).1) (m + 1) (arity n k - (m + 1)) (by omega)) := by
  unfold partialList
  congr 1
  have hlen : arity n k - m = (arity n k - (m + 1)) + 1 := by omega
  have hcast : ∀ (l₁ l₂ : Nat) (heq : l₁ = l₂)
      (h1 : m + l₁ ≤ arity n k) (h2 : m + l₂ ≤ arity n k),
      finListSlice (fun j => (x j).1) m l₁ h1 =
        finListSlice (fun j => (x j).1) m l₂ h2 := by
    intro l₁ l₂ heq _ _; subst heq; rfl
  rw [hcast (arity n k - m) ((arity n k - (m + 1)) + 1) hlen (by omega) (by omega)]
  rfl

private theorem partialTuple_step_subBlock {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m < arity n k) :
    let k₁ := k + tailRank x (m + 1) (by omega)
    let k₂ := strictRank (x ⟨m, hm⟩)
    let hk : k₁ + k₂ = k + tailRank x m (by omega) := by
      have := tailRank_step x m hm; omega
    let x' : Fin (arity n (k₁ + k₂)) → C.Obj :=
      fun j => partialTuple U k x m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
    have hm' : m < arity n k₁ := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k _))
    subBlock n k₁ k₂ ⟨m, hm'⟩ x' = strictTuple hn (x ⟨m, hm⟩) := by
  intro k₁ k₂ hk x' hm'
  funext t
  dsimp only [subBlock, x', partialTuple, strictTuple]
  have hps := partialList_step U k x m hm
  have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (h1 : idx < L₁.length) (h2 : idx < L₂.length),
      L₁[idx]'h1 = L₂[idx]'h2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
  have hlen_ofFn : (List.ofFn (fun j : Fin m => evalObj U (x ⟨j.val, by omega⟩))).length = m :=
    List.length_ofFn
  have ht_lt : t.val < (x ⟨m, hm⟩).1.length := by rw [strictRank_spec hn]; exact t.isLt
  have hidx_lt : m + t.val < (partialList U k x m (by omega)).length := by
    rw [partialList_length, ← hk]
    have ht := t.isLt; unfold arity at hm' ht ⊢; rw [Nat.add_mul]; omega
  rw [hget _ _ hps (m + t.val) hidx_lt (by rw [← hps]; exact hidx_lt)]
  rw [List.getElem_append_right (by rw [hlen_ofFn]; omega)]
  simp only [hlen_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left ht_lt]

private theorem partialTuple_step_spliceAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m < arity n k) :
    let k₁ := k + tailRank x (m + 1) (by omega)
    let k₂ := strictRank (x ⟨m, hm⟩)
    let hk : k₁ + k₂ = k + tailRank x m (by omega) := by
      have := tailRank_step x m hm; omega
    let x' : Fin (arity n (k₁ + k₂)) → C.Obj :=
      fun j => partialTuple U k x m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
    have hm' : m < arity n k₁ := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k _))
    partialTuple U k x (m + 1) (by omega) =
      spliceAt n k₁ k₂ ⟨m, hm'⟩ x' (U.prod k₂ (subBlock n k₁ k₂ ⟨m, hm'⟩ x')) := by
  intro k₁ k₂ hk x' hm'
  funext j
  dsimp only [spliceAt]
  have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (h1 : idx < L₁.length) (h2 : idx < L₂.length),
      L₁[idx]'h1 = L₂[idx]'h2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
  by_cases hj1 : j.val < m
  · rw [dif_pos hj1]
    dsimp only [x', partialTuple]
    have h1 : j.val < (List.ofFn (fun t : Fin (m + 1) => evalObj U (x ⟨t.val, by omega⟩))).length := by
      rw [List.length_ofFn]; omega
    have h2 : j.val < (List.ofFn (fun t : Fin m => evalObj U (x ⟨t.val, by omega⟩))).length := by
      rw [List.length_ofFn]; omega
    simp only [partialList]
    rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_ofFn, List.getElem_ofFn]
  · by_cases hj2 : j.val = m
    · rw [dif_neg hj1, dif_pos hj2]
      rw [partialTuple_step_subBlock U k x m hm]
      simp only [partialTuple, partialList]
      have h1 : j.val < (List.ofFn (fun t : Fin (m + 1) => evalObj U (x ⟨t.val, by omega⟩))).length := by
        rw [List.length_ofFn]; omega
      rw [List.getElem_append_left h1, List.getElem_ofFn]
      have hjeq : (⟨j.val, by omega⟩ : Fin (arity n k)) = ⟨m, hm⟩ := Fin.ext hj2
      rw [hjeq]
    · rw [dif_neg hj1, dif_neg hj2]
      dsimp only [x', partialTuple]
      have hps := partialList_step U k x m hm
      have hlen1 : (List.ofFn (fun t : Fin (m + 1) => evalObj U (x ⟨t.val, by omega⟩))).length = m + 1 :=
        List.length_ofFn
      have hlen2 : (List.ofFn (fun t : Fin m => evalObj U (x ⟨t.val, by omega⟩))).length = m :=
        List.length_ofFn
      have hlen3 : (x ⟨m, hm⟩).1.length = k₂ * (n - 1) + 1 := strictRank_spec hn (x ⟨m, hm⟩)
      have hjlt : j.val < k₁ * (n - 1) + 1 := j.isLt
      have hidx_lt : j.val + k₂ * (n - 1) < (partialList U k x m (by omega)).length := by
        rw [partialList_length, ← hk]
        have hmul : (k₁ + k₂) * (n - 1) = k₁ * (n - 1) + k₂ * (n - 1) := Nat.add_mul k₁ k₂ (n - 1)
        unfold arity; omega
      rw [hget _ _ hps (j.val + k₂ * (n - 1)) hidx_lt (by rw [← hps]; exact hidx_lt)]
      simp only [partialList]
      rw [List.getElem_append_right (by rw [hlen1]; omega)]
      rw [List.getElem_append_right (by rw [hlen2]; omega)]
      rw [List.getElem_append_right (by rw [hlen2, hlen3]; omega)]
      congr 1; omega

private def evalStep {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m : Nat) (hm : m < arity n k) :
    C.Iso (U.prod (k + tailRank x (m + 1) (by omega)) (partialTuple U k x (m + 1) (by omega)))
          (U.prod (k + tailRank x m (by omega)) (partialTuple U k x m (by omega))) :=
  let k₁ := k + tailRank x (m + 1) (by omega)
  let k₂ := strictRank (x ⟨m, hm⟩)
  let hk : k₁ + k₂ = k + tailRank x m (by omega) := by
    have := tailRank_step x m hm; omega
  let x' : Fin (arity n (k₁ + k₂)) → C.Obj :=
    fun j => partialTuple U k x m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
  let hm' : m < arity n k₁ := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k _))
  C.isoTrans
    (C.eqToIso (congrArg (U.prod k₁) (partialTuple_step_spliceAt U k x m hm)))
    (C.isoTrans
      (U.compIso k₁ k₂ ⟨m, hm'⟩ x')
      (C.eqToIso (prod_eq_of_rank_eq U hk (fun j _ _ => rfl))))

private def evalRangeIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (a : Nat) : ∀ (b : Nat) (hab : a ≤ b) (hb : b ≤ arity n k),
    C.Iso (U.prod (k + tailRank x b hb) (partialTuple U k x b hb))
          (U.prod (k + tailRank x a (Nat.le_trans hab hb)) (partialTuple U k x a (Nat.le_trans hab hb)))
  | 0, hab, _ =>
      C.eqToIso (by
        have ha : a = 0 := by omega
        subst ha; rfl)
  | b + 1, hab, hb =>
      if hEq : a = b + 1 then
        C.eqToIso (by subst hEq; rfl)
      else
        C.isoTrans (evalStep U k x b (by omega)) (evalRangeIso U k x a b (by omega) (by omega))

private def evalFlattenIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n) :
    C.Iso (U.prod k (fun j => evalObj U (x j))) (evalObj U (strictProd hn k x)) :=
  have hTop : U.prod k (fun j => evalObj U (x j)) =
      U.prod (k + tailRank x (arity n k) (Nat.le_refl _)) (partialTuple U k x (arity n k) (Nat.le_refl _)) := by
    have htr : tailRank x (arity n k) (Nat.le_refl _) = 0 := by
      unfold tailRank; simp [Nat.sub_self, finNatSlice]
    apply prod_eq_of_rank_eq U (by omega)
    intro j hj1 hj2
    simp only [partialTuple, partialList]
    have hlen : (List.ofFn (fun t : Fin (arity n k) => evalObj U (x ⟨t.val, t.isLt⟩))).length = arity n k :=
      List.length_ofFn
    rw [List.getElem_append_left (by rw [hlen]; exact hj1), List.getElem_ofFn]
  have hBot : U.prod (k + tailRank x 0 (Nat.zero_le _)) (partialTuple U k x 0 (Nat.zero_le _)) =
      evalObj U (strictProd hn k x) := by
    have hrank : strictRank (strictProd hn k x) = k + tailRank x 0 (Nat.zero_le _) := by
      have h1 := strictRank_spec hn (strictProd hn k x)
      have h2 : (strictProd hn k x).1.length = arity n (k + tailRank x 0 (Nat.zero_le _)) := by
        change (finListSlice (fun j => (x j).1) 0 (arity n k) (by omega)).length = _
        rw [finListSlice_length hn x 0 (arity n k) (by omega)]
        unfold tailRank arity
        simp only [Nat.sub_zero]
        rw [Nat.add_mul]; omega
      rw [h2] at h1
      unfold arity at h1
      have hpos : 0 < n - 1 := by omega
      exact (Nat.mul_right_cancel hpos (Nat.add_right_cancel h1)).symm
    apply prod_eq_of_rank_eq U hrank.symm
    intro j hj1 hj2
    simp only [partialTuple, partialList, strictTuple, strictProd]
    have hnil : List.ofFn (fun t : Fin 0 => evalObj U (x ⟨t.val, by omega⟩)) = [] := List.ofFn_zero
    simp only [hnil, List.nil_append, Nat.sub_zero]
  C.isoTrans (C.eqToIso hTop)
    (C.isoTrans (evalRangeIso U k x 0 (arity n k) (Nat.zero_le _) (Nat.le_refl _))
      (C.eqToIso hBot))

private theorem evalRangeIso_split {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ arity n k) :
    (evalRangeIso U k x a c (Nat.le_trans hab hbc) hc).hom =
      C.comp (evalRangeIso U k x a b hab (Nat.le_trans hbc hc)).hom
        (evalRangeIso U k x b c hbc hc).hom := by
  induction c with
  | zero =>
    have hb : b = 0 := by omega
    have ha : a = 0 := by omega
    subst ha; subst hb
    change C.eqToHom rfl = C.comp (C.eqToHom rfl) (C.eqToHom rfl)
    simp only [eqToHom_refl', C.id_comp]
  | succ c ih =>
    by_cases hbc_eq : b = c + 1
    · subst hbc_eq
      unfold evalRangeIso
      rw [dif_pos rfl]
      change _ = C.comp _ (C.eqToHom rfl)
      rw [eqToHom_refl', C.comp_id]
    · have hbc' : b ≤ c := by omega
      have ha_ne : a ≠ c + 1 := by omega
      have hL : evalRangeIso U k x a (c + 1) (Nat.le_trans hab hbc) hc =
          C.isoTrans (evalStep U k x c (by omega)) (evalRangeIso U k x a c (by omega) (by omega)) := by
        rw [evalRangeIso, dif_neg ha_ne]
      have hR : evalRangeIso U k x b (c + 1) hbc hc =
          C.isoTrans (evalStep U k x c (by omega)) (evalRangeIso U k x b c hbc' (by omega)) := by
        rw [evalRangeIso, dif_neg hbc_eq]
      rw [hL, hR]
      dsimp only [SmallCat.isoTrans]
      rw [ih hbc' (by omega), C.comp_assoc]

private theorem compIso_transport {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {k₁ k₂ k₁' k₂' : Nat} (hk₁ : k₁ = k₁') (hk₂ : k₂ = k₂')
    {i : Fin (arity n k₁)} {i' : Fin (arity n k₁')} (hi : i.val = i'.val)
    {x : Fin (arity n (k₁ + k₂)) → C.Obj} {x' : Fin (arity n (k₁' + k₂')) → C.Obj}
    (hx : ∀ (j : Nat) (hj : j < arity n (k₁ + k₂)) (hj' : j < arity n (k₁' + k₂')),
      x ⟨j, hj⟩ = x' ⟨j, hj'⟩) :
    (U.compIso k₁ k₂ i x).hom =
      C.comp (C.eqToHom (prod_eq_of_rank_eq U (by rw [hk₁, hk₂]) hx).symm)
        (C.comp (U.compIso k₁' k₂' i' x').hom
          (C.eqToHom (prod_eq_of_rank_eq U hk₁ (by
            intro j hj hj'
            subst hk₁; subst hk₂
            have hieq : i = i' := Fin.ext hi
            subst hieq
            have hxeq : x = x' := funext (fun m => hx m.val m.isLt m.isLt)
            subst hxeq; rfl)))) := by
  subst hk₁; subst hk₂
  have hieq : i = i' := Fin.ext hi
  subst hieq
  have hxeq : x = x' := funext (fun m => hx m.val m.isLt m.isLt)
  subst hxeq
  simp only [eqToHom_refl', C.id_comp, C.comp_id]

private theorem evalFlattenIso_zero {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (A : StrictObj C n) :
    (evalFlattenIso U 0 (fun _ => A)).hom =
      C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn A).symm))
        (U.unitIso (evalObj U A)).hom := by
  have h0 : arity n 0 = 1 := by unfold arity; omega
  unfold evalFlattenIso
  dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
  have hstep1 : ∀ (b : Nat) (hb1 : b = 1) (hb : b ≤ arity n 0),
      (evalRangeIso U 0 (fun _ => A) 0 b (Nat.zero_le _) hb).hom =
        C.comp (evalStep U 0 (fun _ => A) 0 (by omega)).hom
          (C.eqToHom (by subst hb1; rfl)) := by
    intro b hb1 hb; subst hb1
    unfold evalRangeIso
    rw [dif_neg (by omega)]
    dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
    change C.comp (C.eqToHom rfl) (evalStep U 0 (fun _ => A) 0 (by omega)).hom = _
    simp only [eqToHom_refl', C.id_comp, C.comp_id]
  rw [hstep1 (arity n 0) h0 (Nat.le_refl _)]
  unfold evalStep
  dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
  have htr1 : tailRank (fun _ : Fin (arity n 0) => A) (0 + 1) (by omega) = 0 := by
    unfold tailRank
    have hc : ∀ (l₁ l₂ : Nat) (heq : l₁ = l₂) (h1 : 0 + 1 + l₁ ≤ arity n 0) (h2 : 0 + 1 + l₂ ≤ arity n 0),
        finNatSlice (fun _ : Fin (arity n 0) => strictRank A) (0 + 1) l₁ h1 =
          finNatSlice (fun _ : Fin (arity n 0) => strictRank A) (0 + 1) l₂ h2 := by
      intro l₁ l₂ heq _ _; subst heq; rfl
    rw [hc (arity n 0 - (0 + 1)) 0 (by omega) (by omega) (by omega)]
    rfl
  have htr0 : tailRank (fun _ : Fin (arity n 0) => A) 0 (by omega) = strictRank A := by
    rw [tailRank_step (fun _ : Fin (arity n 0) => A) 0 (by omega), htr1, Nat.add_zero]
  let xZero : Fin (arity n (0 + strictRank A)) → C.Obj :=
    fun j => strictTuple hn A ⟨j.val, by
      exact Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (Nat.zero_add _))⟩
  have hcomp := compIso_transport U (k₁ := 0 + tailRank (fun _ : Fin (arity n 0) => A) (0 + 1) (by omega))
    (k₂ := strictRank A) (k₁' := 0) (k₂' := strictRank A) (by omega) rfl
    (i := ⟨0, by unfold arity; omega⟩) (i' := ⟨0, by unfold arity; omega⟩) rfl
    (x := fun j => partialTuple U 0 (fun _ => A) 0 (by omega) ⟨j.val, by
      have hk := tailRank_step (fun _ : Fin (arity n 0) => A) 0 (by omega)
      have heq : 0 + tailRank (fun _ : Fin (arity n 0) => A) (0 + 1) (by omega) + strictRank A =
          0 + tailRank (fun _ : Fin (arity n 0) => A) 0 (by omega) := by omega
      rw [← heq]; exact j.isLt⟩)
    (x' := xZero)
    (by
      intro j hj1 hj2
      simp only [partialTuple, partialList, xZero, strictTuple]
      have hnil : List.ofFn (fun t : Fin 0 => evalObj U A) = [] := List.ofFn_zero
      have hcast : finListSlice (fun _ : Fin (arity n 0) => A.1) 0 (arity n 0 - 0) (by omega) = A.1 := by
        have hlen : arity n 0 - 0 = 1 := by omega
        have hc : ∀ (l₁ l₂ : Nat) (heq : l₁ = l₂) (h1 : 0 + l₁ ≤ arity n 0) (h2 : 0 + l₂ ≤ arity n 0),
            finListSlice (fun _ : Fin (arity n 0) => A.1) 0 l₁ h1 =
              finListSlice (fun _ : Fin (arity n 0) => A.1) 0 l₂ h2 := by
          intro l₁ l₂ heq _ _; subst heq; rfl
        rw [hc (arity n 0 - 0) 1 hlen (by omega) (by omega)]
        simp [finListSlice]
      have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (h1 : idx < L₁.length) (h2 : idx < L₂.length),
          L₁[idx]'h1 = L₂[idx]'h2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
      exact hget _ _ (by rw [hnil, List.nil_append, hcast]) j _ _)
  rw [hcomp, U.comp_unit_left]
  have hsb : U.prod (strictRank A) (subBlock n 0 (strictRank A) ⟨0, by unfold arity; omega⟩ xZero) =
      evalObj U A := by
    unfold evalObj
    congr 1; funext j; dsimp only [subBlock, xZero]; congr 1; exact Fin.ext (Nat.zero_add j.val)
  have hunit_tr : ∀ {X Y : C.Obj} (h : X = Y),
      (U.unitIso X).hom = C.comp (C.eqToHom h.symm)
        (C.comp (U.unitIso Y).hom (C.eqToHom (congrArg (fun Z => U.prod 0 (fun _ => Z)) h))) := by
    intro X Y h; subst h; simp only [eqToHom_refl', C.id_comp, C.comp_id]
  rw [hunit_tr hsb]
  simp only [C.comp_assoc]
  simp only [eqToHom_comp_comp', eqToHom_trans', eqToHom_refl', C.comp_id]
  exact (eqToHom_comp_comp' _ _ _).trans (eqToHom_comp_comp' _ _ _)


/-! ### Coherence of `evalFlattenIso` with `U.compIso` -/

private theorem prodMap_eqToHom_all {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {k : Nat}
    {x y : Fin (arity n k) → C.Obj} (h : ∀ j, x j = y j) :
    U.prodMap k (fun j => C.eqToHom (h j)) = C.eqToHom (congrArg (U.prod k) (funext h)) := by
  have hxy : x = y := funext h
  subst hxy
  exact U.prod_id k x

private theorem prodMap_congr_eqToHom {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {k₁ k₂ : Nat} (hk : k₁ = k₂)
    {x₁ y₁ : Fin (arity n k₁) → C.Obj} {x₂ y₂ : Fin (arity n k₂) → C.Obj}
    (hx : ∀ (j : Nat) (h1 : j < arity n k₁) (h2 : j < arity n k₂), x₁ ⟨j, h1⟩ = x₂ ⟨j, h2⟩)
    (hy : ∀ (j : Nat) (h1 : j < arity n k₁) (h2 : j < arity n k₂), y₁ ⟨j, h1⟩ = y₂ ⟨j, h2⟩)
    (f₁ : ∀ j : Fin (arity n k₁), C.Hom (x₁ j) (y₁ j))
    (f₂ : ∀ j : Fin (arity n k₂), C.Hom (x₂ j) (y₂ j))
    (hf : ∀ (j : Nat) (h1 : j < arity n k₁) (h2 : j < arity n k₂),
      f₁ ⟨j, h1⟩ = C.comp (C.eqToHom (hy j h1 h2).symm) (C.comp (f₂ ⟨j, h2⟩) (C.eqToHom (hx j h1 h2)))) :
    U.prodMap k₁ f₁ =
      C.comp (C.eqToHom (prod_eq_of_rank_eq U hk hy).symm)
        (C.comp (U.prodMap k₂ f₂) (C.eqToHom (prod_eq_of_rank_eq U hk hx))) := by
  subst hk
  have hx' : x₁ = x₂ := funext (fun j => hx j.val j.isLt j.isLt)
  have hy' : y₁ = y₂ := funext (fun j => hy j.val j.isLt j.isLt)
  subst hx'; subst hy'
  simp only [eqToHom_refl', C.id_comp, C.comp_id] at hf ⊢
  congr 1; funext j; exact hf j.val j.isLt j.isLt

private def singleMap {C : SmallCat} {m : Nat} {x y : Fin m → C.Obj}
    (idx : Fin m) (g : C.Hom (x idx) (y idx))
    (hrest : ∀ j : Fin m, j ≠ idx → x j = y j) :
    ∀ j : Fin m, C.Hom (x j) (y j) :=
  fun j =>
    if h : j = idx then
      C.comp (C.eqToHom (congrArg y h.symm)) (C.comp g (C.eqToHom (congrArg x h)))
    else
      C.eqToHom (hrest j h)

private theorem singleMap_at {C : SmallCat} {m : Nat} {x y : Fin m → C.Obj}
    (idx : Fin m) (g : C.Hom (x idx) (y idx))
    (hrest : ∀ j : Fin m, j ≠ idx → x j = y j) :
    singleMap idx g hrest idx = g := by
  unfold singleMap
  rw [dif_pos rfl]
  simp only [eqToHom_refl', C.id_comp, C.comp_id]

private theorem singleMap_ne {C : SmallCat} {m : Nat} {x y : Fin m → C.Obj}
    (idx : Fin m) (g : C.Hom (x idx) (y idx))
    (hrest : ∀ j : Fin m, j ≠ idx → x j = y j) (j : Fin m) (hj : j ≠ idx) :
    singleMap idx g hrest j = C.eqToHom (hrest j hj) := by
  unfold singleMap
  rw [dif_neg hj]

private theorem eq_mpr_hom_eq {C : SmallCat} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (h : C.Hom A B = C.Hom A' B') (u : C.Hom A' B') :
    Eq.mpr h u = C.comp (C.eqToHom hB.symm) (C.comp u (C.eqToHom hA)) := by
  subst hA; subst hB; simp only [eqToHom_refl', C.id_comp, C.comp_id]; rfl

private theorem decidable_rec_isTrue {p : Prop} {α : Type} (inst : Decidable p)
    (hp : p) (f : ¬p → α) (t : p → α) :
    Decidable.rec f t inst = t hp := by
  cases inst with
  | isFalse h => exact absurd hp h
  | isTrue _ => rfl

private theorem decidable_rec_isFalse {p : Prop} {α : Type} (inst : Decidable p)
    (hp : ¬p) (f : ¬p → α) (t : p → α) :
    Decidable.rec f t inst = f hp := by
  cases inst with
  | isFalse _ => rfl
  | isTrue h => exact absurd h hp

private theorem compIso_comm_singleMap_lt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i m : Fin (arity n k₁)) (him : i.val < m.val)
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj}
    (i' : Fin (arity n (k₁ + k₂))) (hi' : i'.val = i.val)
    (g : C.Hom (x i') (y i'))
    (hrest : ∀ j : Fin (arity n (k₁ + k₂)), j ≠ i' → x j = y j)
    (hrestS : ∀ j : Fin (arity n k₁), j ≠ i →
      spliceAt n k₁ k₂ m x (U.prod k₂ (subBlock n k₁ k₂ m x)) j =
      spliceAt n k₁ k₂ m y (U.prod k₂ (subBlock n k₁ k₂ m y)) j)
    (hx_i : spliceAt n k₁ k₂ m x (U.prod k₂ (subBlock n k₁ k₂ m x)) i = x i')
    (hy_i : spliceAt n k₁ k₂ m y (U.prod k₂ (subBlock n k₁ k₂ m y)) i = y i') :
    C.comp (U.compIso k₁ k₂ m y).hom
      (U.prodMap k₁ (singleMap i (C.comp (C.eqToHom hy_i.symm) (C.comp g (C.eqToHom hx_i))) hrestS)) =
    C.comp (U.prodMap (k₁ + k₂) (singleMap i' g hrest)) (U.compIso k₁ k₂ m x).hom := by
  have hnat := U.comp_nat k₁ k₂ m (singleMap i' g hrest)
  rw [← hnat]
  congr 1; congr 1; funext j
  by_cases hj1 : j.val < m.val
  · rw [spliceAtMap_lt3 n k₁ k₂ m _ _ j hj1]
    by_cases hji : j = i
    · subst hji
      rw [singleMap_at]
      have hjeq : (⟨j.val, by have := m.isLt; unfold arity at this ⊢; rw [Nat.add_mul]; omega⟩ : Fin (arity n (k₁ + k₂))) = i' :=
        Fin.ext hi'.symm
      unfold singleMap; rw [dif_pos hjeq]
      simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']; rfl
    · rw [singleMap_ne i _ hrestS j hji]
      have hjne : (⟨j.val, by have := m.isLt; unfold arity at this ⊢; rw [Nat.add_mul]; omega⟩ : Fin (arity n (k₁ + k₂))) ≠ i' := by
        intro heq; apply hji; apply Fin.ext; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [singleMap_ne i' g hrest _ hjne]
      exact ((eqToHom_comp_comp' _ _ _).trans (eqToHom_trans' _ _)).symm
  · by_cases hj2 : j.val = m.val
    · rw [spliceAtMap_eq3 n k₁ k₂ m _ _ j hj2]
      have hji : j ≠ i := by intro heq; subst heq; omega
      rw [singleMap_ne i _ hrestS j hji]
      symm
      let hsub : U.prod k₂ (subBlock n k₁ k₂ m x) = U.prod k₂ (subBlock n k₁ k₂ m y) :=
        congrArg (U.prod k₂) (funext fun t =>
          hrest ⟨m.val + t.val, by have hm := m.isLt; have ht := t.isLt; unfold arity at hm ht ⊢; rw [Nat.add_mul]; omega⟩
            (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega))
      refine Eq.trans (congrArg (fun u => C.comp _ (C.comp u _)) (a₂ := C.eqToHom hsub) ?_) ?_
      · have hfeq : (fun t : Fin (arity n k₂) =>
            (singleMap i' g hrest ⟨m.val + t.val, by have hm := m.isLt; have ht := t.isLt; unfold arity at hm ht ⊢; rw [Nat.add_mul]; omega⟩ :
              C.Hom (subBlock n k₁ k₂ m x t) (subBlock n k₁ k₂ m y t))) =
            (fun t : Fin (arity n k₂) => C.eqToHom (hrest ⟨m.val + t.val, by have hm := m.isLt; have ht := t.isLt; unfold arity at hm ht ⊢; rw [Nat.add_mul]; omega⟩
              (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega))) :=
          funext fun t => singleMap_ne i' g hrest _ (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)
        exact (congrArg (U.prodMap k₂) hfeq).trans (prodMap_eqToHom_all U _)
      · exact (eqToHom_comp_comp' _ _ _).trans (eqToHom_trans' _ _)
    · rw [spliceAtMap_gt3 n k₁ k₂ m _ _ j (by omega)]
      have hji : j ≠ i := by intro heq; subst heq; omega
      rw [singleMap_ne i _ hrestS j hji]
      have hjne : (⟨j.val + k₂ * (n - 1), by have hj := j.isLt; unfold arity at hj ⊢; rw [Nat.add_mul]; omega⟩ : Fin (arity n (k₁ + k₂))) ≠ i' := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [singleMap_ne i' g hrest _ hjne]
      exact ((eqToHom_comp_comp' _ _ _).trans (eqToHom_trans' _ _)).symm



/-! ### Stage 1a: `evalRangeIsoAt` and commutation with `singleMap` at `i < a` -/

private def partialTupleAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (b : Nat) (hb : b ≤ arity n k) :
    Fin (arity n (k + tailRank x b hb)) → C.Obj :=
  fun j => if j.val = i.val then V else partialTuple U k x b hb j

private theorem partialTupleAt_step_spliceAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (m : Nat) (him : i.val < m) (hm : m < arity n k) :
    let k₁ := k + tailRank x (m + 1) (by omega)
    let k₂ := strictRank (x ⟨m, hm⟩)
    let hk : k₁ + k₂ = k + tailRank x m (by omega) := by
      have := tailRank_step x m hm; omega
    let x' : Fin (arity n (k₁ + k₂)) → C.Obj :=
      fun j => partialTupleAt U k x i V m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
    let hm' : m < arity n k₁ := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k _))
    partialTupleAt U k x i V (m + 1) (by omega) =
      spliceAt n k₁ k₂ ⟨m, hm'⟩ x' (U.prod k₂ (subBlock n k₁ k₂ ⟨m, hm'⟩ x')) := by
  intro k₁ k₂ hk x' hm'
  funext j
  dsimp only [partialTupleAt, spliceAt]
  by_cases hj1 : j.val < m
  · rw [dif_pos hj1]
    dsimp only [x', partialTupleAt]
    by_cases hji : j.val = i.val
    · rw [if_pos hji, if_pos hji]
    · rw [if_neg hji, if_neg hji]
      have horig := congrFun (partialTuple_step_spliceAt U k x m hm) j
      dsimp only [spliceAt] at horig
      rw [dif_pos hj1] at horig
      exact horig
  · by_cases hj2 : j.val = m
    · rw [dif_neg hj1, dif_pos hj2, if_neg (by omega)]
      have hsb : subBlock n k₁ k₂ ⟨m, hm'⟩ x' =
          subBlock n k₁ k₂ ⟨m, hm'⟩ (fun j => partialTuple U k x m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩) := by
        funext t; dsimp only [subBlock, x', partialTupleAt]
        rw [if_neg (by omega)]
      rw [hsb]
      have horig := congrFun (partialTuple_step_spliceAt U k x m hm) j
      dsimp only [spliceAt] at horig
      rw [dif_neg hj1, dif_pos hj2] at horig
      exact horig
    · rw [dif_neg hj1, dif_neg hj2, if_neg (by omega)]
      dsimp only [x', partialTupleAt]
      rw [if_neg (by omega)]
      have horig := congrFun (partialTuple_step_spliceAt U k x m hm) j
      dsimp only [spliceAt] at horig
      rw [dif_neg hj1, dif_neg hj2] at horig
      exact horig

private def evalStepAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (m : Nat) (him : i.val < m) (hm : m < arity n k) :
    C.Iso (U.prod (k + tailRank x (m + 1) (by omega)) (partialTupleAt U k x i V (m + 1) (by omega)))
          (U.prod (k + tailRank x m (by omega)) (partialTupleAt U k x i V m (by omega))) :=
  let k₁ := k + tailRank x (m + 1) (by omega)
  let k₂ := strictRank (x ⟨m, hm⟩)
  let hk : k₁ + k₂ = k + tailRank x m (by omega) := by
    have := tailRank_step x m hm; omega
  let x' : Fin (arity n (k₁ + k₂)) → C.Obj :=
    fun j => partialTupleAt U k x i V m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
  let hm' : m < arity n k₁ := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k _))
  C.isoTrans
    (C.eqToIso (congrArg (U.prod k₁) (partialTupleAt_step_spliceAt U k x i V m him hm)))
    (C.isoTrans
      (U.compIso k₁ k₂ ⟨m, hm'⟩ x')
      (C.eqToIso (prod_eq_of_rank_eq U hk (fun j _ _ => rfl))))

private def evalRangeIsoAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (a : Nat) (hia : i.val < a) :
    ∀ (b : Nat) (hab : a ≤ b) (hb : b ≤ arity n k),
    C.Iso (U.prod (k + tailRank x b hb) (partialTupleAt U k x i V b hb))
          (U.prod (k + tailRank x a (Nat.le_trans hab hb)) (partialTupleAt U k x i V a (Nat.le_trans hab hb)))
  | 0, hab, _ => by omega
  | b + 1, hab, hb =>
      if hEq : a = b + 1 then
        C.eqToIso (by subst hEq; rfl)
      else
        C.isoTrans (evalStepAt U k x i V b (by omega) (by omega))
          (evalRangeIsoAt U k x i V a hia b (by omega) (by omega))

private theorem partialTuple_at_lt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (b : Nat) (hib : i.val < b) (hb : b ≤ arity n k)
    (hi' : i.val < arity n (k + tailRank x b hb)) :
    partialTuple U k x b hb ⟨i.val, hi'⟩ = evalObj U (x i) := by
  simp only [partialTuple, partialList]
  have hlen : (List.ofFn (fun t : Fin b => evalObj U (x ⟨t.val, by omega⟩))).length = b := List.length_ofFn
  rw [List.getElem_append_left (by rw [hlen]; exact hib), List.getElem_ofFn]

private def singleMapAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (g : C.Hom V (evalObj U (x i)))
    (b : Nat) (hib : i.val < b) (hb : b ≤ arity n k) :
    C.Hom (U.prod (k + tailRank x b hb) (partialTupleAt U k x i V b hb))
          (U.prod (k + tailRank x b hb) (partialTuple U k x b hb)) :=
  let hi' : i.val < arity n (k + tailRank x b hb) :=
    Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k _))
  U.prodMap (k + tailRank x b hb)
    (singleMap ⟨i.val, hi'⟩
      (C.comp (C.eqToHom (partialTuple_at_lt U k x i b hib hb hi').symm)
        (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
          partialTupleAt U k x i V b hb ⟨i.val, hi'⟩ = V))))
      (fun j hj => by
        dsimp only [partialTupleAt]
        have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        rw [if_neg hne]))

private theorem evalStep_comm_singleMapAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (g : C.Hom V (evalObj U (x i)))
    (m : Nat) (him : i.val < m) (hm : m < arity n k) :
    C.comp (evalStep U k x m hm).hom (singleMapAt U k x i V g (m + 1) (by omega) (by omega)) =
    C.comp (singleMapAt U k x i V g m him (by omega)) (evalStepAt U k x i V m him hm).hom := by
  unfold evalStep evalStepAt singleMapAt
  dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
  let k₁ := k + tailRank x (m + 1) (by omega)
  let k₂ := strictRank (x ⟨m, hm⟩)
  let hk : k₁ + k₂ = k + tailRank x m (by omega) := by
    have := tailRank_step x m hm; omega
  let xA : Fin (arity n (k₁ + k₂)) → C.Obj :=
    fun j => partialTupleAt U k x i V m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
  let xB : Fin (arity n (k₁ + k₂)) → C.Obj :=
    fun j => partialTuple U k x m (by omega) ⟨j.val, by rw [← hk]; exact j.isLt⟩
  let hm' : m < arity n k₁ := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k _))
  let hi₁ : i.val < arity n k₁ := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k _))
  let hi₂ : i.val < arity n (k₁ + k₂) := Nat.lt_of_lt_of_le hi₁ (arity_mono (Nat.le_add_right k₁ k₂))
  let hi₃ : i.val < arity n (k + tailRank x m (by omega)) :=
    Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k _))
  have h1 : C.comp (C.eqToHom (congrArg (U.prod k₁) (partialTuple_step_spliceAt U k x m hm)))
      (U.prodMap k₁ (singleMap ⟨i.val, hi₁⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k x i (m + 1) (by omega) (by omega) hi₁).symm)
          (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k x i V (m + 1) hm ⟨i.val, hi₁⟩ = V))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))) =
      C.comp (U.prodMap k₁ (singleMap ⟨i.val, hi₁⟩
        (C.comp (C.eqToHom (by dsimp only [spliceAt]; rw [dif_pos him] :
            spliceAt n k₁ k₂ ⟨m, hm'⟩ xB (U.prod k₂ (subBlock n k₁ k₂ ⟨m, hm'⟩ xB)) ⟨i.val, hi₁⟩ = xB ⟨i.val, hi₂⟩).symm)
          (C.comp (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
            (C.comp g (C.eqToHom (by dsimp only [xA, partialTupleAt]; rw [if_pos rfl] : xA ⟨i.val, hi₂⟩ = V))))
            (C.eqToHom (by dsimp only [spliceAt]; rw [dif_pos him] :
              spliceAt n k₁ k₂ ⟨m, hm'⟩ xA (U.prod k₂ (subBlock n k₁ k₂ ⟨m, hm'⟩ xA)) ⟨i.val, hi₁⟩ = xA ⟨i.val, hi₂⟩))))
        (fun j hj => by
          rw [← partialTupleAt_step_spliceAt U k x i V m him hm, ← partialTuple_step_spliceAt U k x m hm]
          dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))])))
        (C.eqToHom (congrArg (U.prod k₁) (partialTupleAt_step_spliceAt U k x i V m him hm))) := by
    have hpm := prodMap_congr_eqToHom U (rfl : k₁ = k₁)
      (hx := fun j h1 h2 => congrFun (partialTupleAt_step_spliceAt U k x i V m him hm) ⟨j, h1⟩)
      (hy := fun j h1 h2 => congrFun (partialTuple_step_spliceAt U k x m hm) ⟨j, h1⟩)
      (f₁ := singleMap ⟨i.val, hi₁⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k x i (m + 1) (by omega) (by omega) hi₁).symm)
          (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k x i V (m + 1) hm ⟨i.val, hi₁⟩ = V))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))
      (f₂ := singleMap ⟨i.val, hi₁⟩
        (C.comp (C.eqToHom (by dsimp only [spliceAt]; rw [dif_pos him] :
            spliceAt n k₁ k₂ ⟨m, hm'⟩ xB (U.prod k₂ (subBlock n k₁ k₂ ⟨m, hm'⟩ xB)) ⟨i.val, hi₁⟩ = xB ⟨i.val, hi₂⟩).symm)
          (C.comp (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
            (C.comp g (C.eqToHom (by dsimp only [xA, partialTupleAt]; rw [if_pos rfl] : xA ⟨i.val, hi₂⟩ = V))))
            (C.eqToHom (by dsimp only [spliceAt]; rw [dif_pos him] :
              spliceAt n k₁ k₂ ⟨m, hm'⟩ xA (U.prod k₂ (subBlock n k₁ k₂ ⟨m, hm'⟩ xA)) ⟨i.val, hi₁⟩ = xA ⟨i.val, hi₂⟩))))
        (fun j hj => by
          rw [← partialTupleAt_step_spliceAt U k x i V m him hm, ← partialTuple_step_spliceAt U k x m hm]
          dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))
      (by
        intro j h1 h2
        by_cases hji : (⟨j, h1⟩ : Fin (arity n k₁)) = ⟨i.val, hi₁⟩
        · rw [hji, singleMap_at, singleMap_at]
          simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
        · rw [singleMap_ne _ _ _ _ hji, singleMap_ne _ _ _ _ hji]
          exact ((eqToHom_comp_comp' _ _ _).trans (eqToHom_trans' _ _)).symm)
    rw [hpm]
    simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans', eqToHom_refl', C.id_comp]
  have h2 := compIso_comm_singleMap_lt U k₁ k₂ ⟨i.val, hi₁⟩ ⟨m, hm'⟩ him (x := xA) (y := xB)
    ⟨i.val, hi₂⟩ rfl
    (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
      (C.comp g (C.eqToHom (by dsimp only [xA, partialTupleAt]; rw [if_pos rfl] : xA ⟨i.val, hi₂⟩ = V))))
    (fun j hj => by dsimp only [xA, xB, partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))])
    (fun j hj => by
      rw [← partialTupleAt_step_spliceAt U k x i V m him hm, ← partialTuple_step_spliceAt U k x m hm]
      dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))])
    (by dsimp only [spliceAt]; rw [dif_pos him])
    (by dsimp only [spliceAt]; rw [dif_pos him])
  have h3 : C.comp (C.eqToHom (prod_eq_of_rank_eq U hk (x₁ := xB) (x₂ := partialTuple U k x m (by omega)) (fun j _ _ => rfl)))
      (U.prodMap (k₁ + k₂) (singleMap (x := xA) (y := xB) ⟨i.val, hi₂⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
          (C.comp g (C.eqToHom (by dsimp only [xA, partialTupleAt]; rw [if_pos rfl] : xA ⟨i.val, hi₂⟩ = V))))
        (fun j hj => by dsimp only [xA, xB, partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))) =
      C.comp (U.prodMap (k + tailRank x m (by omega))
        (singleMap ⟨i.val, hi₃⟩
          (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
            (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k x i V m (Nat.le_of_lt hm) ⟨i.val, hi₃⟩ = V))))
          (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))])))
        (C.eqToHom (prod_eq_of_rank_eq U hk (fun j _ _ => rfl))) := by
    have hpm := prodMap_congr_eqToHom U hk
      (hx := fun j _ _ => rfl) (hy := fun j _ _ => rfl)
      (f₁ := singleMap (x := xA) (y := xB) ⟨i.val, hi₂⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
          (C.comp g (C.eqToHom (by dsimp only [xA, partialTupleAt]; rw [if_pos rfl] : xA ⟨i.val, hi₂⟩ = V))))
        (fun j hj => by dsimp only [xA, xB, partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))
      (f₂ := singleMap ⟨i.val, hi₃⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k x i m him (by omega) hi₃).symm)
          (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k x i V m (Nat.le_of_lt hm) ⟨i.val, hi₃⟩ = V))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))
      (by
        intro j h1 h2
        by_cases hji : j = i.val
        · subst hji
          rw [singleMap_at, singleMap_at]
          simp only [eqToHom_refl', C.id_comp, C.comp_id]
        · have hne1 : (⟨j, h1⟩ : Fin (arity n (k₁ + k₂))) ≠ ⟨i.val, hi₂⟩ := fun h => hji (congrArg Fin.val h)
          have hne2 : (⟨j, h2⟩ : Fin (arity n (k + tailRank x m (by omega)))) ≠ ⟨i.val, hi₃⟩ := fun h => hji (congrArg Fin.val h)
          rw [singleMap_ne _ _ _ _ hne1, singleMap_ne _ _ _ _ hne2]
          simp only [eqToHom_refl', C.id_comp, C.comp_id])
    rw [hpm]
    simp only [eqToHom_comp_comp', eqToHom_refl', C.id_comp]
  simp only [C.comp_assoc]
  rw [h1]
  rw [← C.comp_assoc (U.compIso k₁ k₂ ⟨m, hm'⟩ xB).hom, h2]
  rw [C.comp_assoc, ← C.comp_assoc (C.eqToHom (prod_eq_of_rank_eq U hk (x₁ := xB) (x₂ := partialTuple U k x m (by omega)) (fun j _ _ => rfl))), h3]
  simp only [C.comp_assoc]; rfl

private theorem evalRangeIso_comm_singleMapAt {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (g : C.Hom V (evalObj U (x i)))
    (a : Nat) (hia : i.val < a) (b : Nat) (hab : a ≤ b) (hb : b ≤ arity n k) :
    C.comp (evalRangeIso U k x a b hab hb).hom (singleMapAt U k x i V g b (by omega) hb) =
    C.comp (singleMapAt U k x i V g a hia (Nat.le_trans hab hb))
      (evalRangeIsoAt U k x i V a hia b hab hb).hom := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq
      have h1 : evalRangeIso U k x (b + 1) (b + 1) hab hb = C.eqToIso rfl := by
        unfold evalRangeIso; rw [dif_pos rfl]
      have h2 : evalRangeIsoAt U k x i V (b + 1) hia (b + 1) hab hb = C.eqToIso rfl := by
        unfold evalRangeIsoAt; rw [dif_pos rfl]
      rw [h1, h2]; dsimp only [SmallCat.eqToIso]; simp only [eqToHom_refl', C.id_comp, C.comp_id]
    · have h1 : evalRangeIso U k x a (b + 1) hab hb =
          C.isoTrans (evalStep U k x b (by omega)) (evalRangeIso U k x a b (by omega) (by omega)) := by
        rw [evalRangeIso, dif_neg hEq]
      have h2 : evalRangeIsoAt U k x i V a hia (b + 1) hab hb =
          C.isoTrans (evalStepAt U k x i V b (by omega) (by omega))
            (evalRangeIsoAt U k x i V a hia b (by omega) (by omega)) := by
        rw [evalRangeIsoAt, dif_neg hEq]
      rw [h1, h2]; dsimp only [SmallCat.isoTrans]
      rw [C.comp_assoc, evalStep_comm_singleMapAt U k x i V g b (by omega) (by omega),
          ← C.comp_assoc, ih (by omega) (by omega), C.comp_assoc]

/-! ### Arithmetic & List Helpers for `spliceAt` -/

private theorem strictRank_strictProd {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k : Nat) (x : Fin (arity n k) → StrictObj C n) :
    strictRank (strictProd hn k x) = k + tailRank x 0 (Nat.zero_le _) := by
  have h1 := strictRank_spec hn (strictProd hn k x)
  have h2 : (strictProd hn k x).1.length = arity n (k + tailRank x 0 (Nat.zero_le _)) := by
    change (finListSlice (fun j => (x j).1) 0 (arity n k) (by omega)).length = _
    rw [finListSlice_length hn x 0 (arity n k) (by omega)]
    unfold tailRank arity
    simp only [Nat.sub_zero]
    rw [Nat.add_mul]; omega
  rw [h2] at h1
  unfold arity at h1
  have hpos : 0 < n - 1 := by omega
  exact (Nat.mul_right_cancel hpos (Nat.add_right_cancel h1)).symm

private theorem tailRank_spliceAt_gt {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k₁ k₂ : Nat) (i : Fin (arity n k₁)) (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (b : Nat) (hib : i.val + 1 ≤ b) (hb : b ≤ arity n k₁)
    (hb' : b + k₂ * (n - 1) ≤ arity n (k₁ + k₂)) :
    tailRank (spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x))) b hb =
      tailRank x (b + k₂ * (n - 1)) hb' := by
  unfold tailRank
  have hlen : arity n k₁ - b = arity n (k₁ + k₂) - (b + k₂ * (n - 1)) := by
    unfold arity; rw [Nat.add_mul]; omega
  have hcast : ∀ (l₁ l₂ : Nat) (hl : l₁ = l₂)
      (h1 : b + k₂ * (n - 1) + l₁ ≤ arity n (k₁ + k₂))
      (h2 : b + k₂ * (n - 1) + l₂ ≤ arity n (k₁ + k₂)),
      finNatSlice (fun j => strictRank (x j)) (b + k₂ * (n - 1)) l₁ h1 =
        finNatSlice (fun j => strictRank (x j)) (b + k₂ * (n - 1)) l₂ h2 := by
    intro l₁ l₂ hl _ _; subst hl; rfl
  rw [← hcast (arity n k₁ - b) (arity n (k₁ + k₂) - (b + k₂ * (n - 1))) hlen (by omega) (by omega)]
  apply finNatSlice_congr
  intro t ht
  dsimp only [spliceAt]
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 1; congr 1; exact Fin.ext (by dsimp only; omega)

private theorem tailRank_spliceAt_mid {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k₁ k₂ : Nat) (i : Fin (arity n k₁)) (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (r : Nat) (hr : r ≤ arity n k₂) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    k₁ + tailRank z (i.val + 1) (by omega) + (k₂ + tailRank y r hr) =
      k₁ + k₂ + tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) := by
  intro y z
  have hgt := tailRank_spliceAt_gt hn k₁ k₂ i x (i.val + 1) (Nat.le_refl _) (by omega)
    (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)
  have hsplit : tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) =
      finNatSlice (fun j => strictRank (x j)) (i.val + r) (arity n k₂ - r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) +
      finNatSlice (fun j => strictRank (x j)) (i.val + 1 + k₂ * (n - 1)) (arity n (k₁ + k₂) - (i.val + 1 + k₂ * (n - 1))) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
    unfold tailRank
    have hsum : arity n (k₁ + k₂) - (i.val + r) = (arity n k₂ - r) + (arity n (k₁ + k₂) - (i.val + 1 + k₂ * (n - 1))) := by
      have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega
    have hcast : ∀ (l₁ l₂ : Nat) (hl : l₁ = l₂)
        (h1 : i.val + r + l₁ ≤ arity n (k₁ + k₂)) (h2 : i.val + r + l₂ ≤ arity n (k₁ + k₂)),
        finNatSlice (fun j => strictRank (x j)) (i.val + r) l₁ h1 =
          finNatSlice (fun j => strictRank (x j)) (i.val + r) l₂ h2 := by
      intro l₁ l₂ hl _ _; subst hl; rfl
    rw [hcast _ _ hsum (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)]
    rw [finNatSlice_add]
    congr 1
    have hst : i.val + r + (arity n k₂ - r) = i.val + 1 + k₂ * (n - 1) := by unfold arity at hr ⊢; omega
    have hcast2 : ∀ (s₁ s₂ : Nat) (hs : s₁ = s₂)
        (h1 : s₁ + (arity n (k₁ + k₂) - (i.val + 1 + k₂ * (n - 1))) ≤ arity n (k₁ + k₂))
        (h2 : s₂ + (arity n (k₁ + k₂) - (i.val + 1 + k₂ * (n - 1))) ≤ arity n (k₁ + k₂)),
        finNatSlice (fun j => strictRank (x j)) s₁ (arity n (k₁ + k₂) - (i.val + 1 + k₂ * (n - 1))) h1 =
          finNatSlice (fun j => strictRank (x j)) s₂ (arity n (k₁ + k₂) - (i.val + 1 + k₂ * (n - 1))) h2 := by
      intro s₁ s₂ hs _ _; subst hs; rfl
    exact hcast2 _ _ hst _ _
  have hy_eq : tailRank y r hr =
      finNatSlice (fun j => strictRank (x j)) (i.val + r) (arity n k₂ - r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) := by
    unfold tailRank
    apply finNatSlice_congr
    intro t ht; dsimp only [y, subBlock]; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hsplit, ← hy_eq]
  change k₁ + tailRank z (i.val + 1) (by have := i.isLt; omega) + (k₂ + tailRank y r hr) =
    k₁ + k₂ + (tailRank y r hr + tailRank x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega))
  rw [hgt]; omega

private theorem tailRank_spliceAt_le {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k₁ k₂ : Nat) (i : Fin (arity n k₁)) (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (b : Nat) (hbi : b ≤ i.val) :
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x))
    k₁ + tailRank z b (by have := i.isLt; omega) =
      k₁ + k₂ + tailRank x b (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
  intro z
  have hdiff : ∀ (d : Nat) (hd : d ≤ i.val),
      k₁ + tailRank z (i.val - d) (by have := i.isLt; omega) =
        k₁ + k₂ + tailRank x (i.val - d) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [tailRank_step z i.val i.isLt]
      have hzi : z i = strictProd hn k₂ (subBlock n k₁ k₂ i x) := by
        dsimp only [z, spliceAt]; rw [dif_neg (by omega), dif_pos rfl]
      have hsr : strictRank (z i) = k₂ + tailRank (subBlock n k₁ k₂ i x) 0 (Nat.zero_le _) := by
        rw [hzi]; exact strictRank_strictProd hn k₂ (subBlock n k₁ k₂ i x)
      have hmid := tailRank_spliceAt_mid hn k₁ k₂ i x 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at hmid
      have : strictRank (z ⟨i.val, i.isLt⟩) = k₂ + tailRank (subBlock n k₁ k₂ i x) 0 (Nat.zero_le _) := hsr
      dsimp only [z] at hmid this ⊢
      omega
    | succ d ih =>
      intro hd
      have hstep : i.val - (d + 1) + 1 = i.val - d := by omega
      have hlt : i.val - (d + 1) < i.val := by omega
      rw [tailRank_step z (i.val - (d + 1)) (by have := i.isLt; omega)]
      rw [tailRank_step x (i.val - (d + 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)]
      have hz_eq : z ⟨i.val - (d + 1), by have := i.isLt; omega⟩ =
          x ⟨i.val - (d + 1), by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩ := by
        dsimp only [z, spliceAt]; rw [dif_pos hlt]
      have htr_z : tailRank z (i.val - (d + 1) + 1) (by have := i.isLt; omega) =
          tailRank z (i.val - d) (by have := i.isLt; omega) := by
        have h : ∀ (a₁ a₂ : Nat) (_ha : a₁ = a₂) (h1 : a₁ ≤ arity n k₁) (h2 : a₂ ≤ arity n k₁),
            tailRank z a₁ h1 = tailRank z a₂ h2 := by intro a₁ a₂ ha _ _; subst ha; rfl
        exact h _ _ hstep _ _
      have htr_x : tailRank x (i.val - (d + 1) + 1) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) =
          tailRank x (i.val - d) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
        have h : ∀ (a₁ a₂ : Nat) (_ha : a₁ = a₂) (h1 : a₁ ≤ arity n (k₁ + k₂)) (h2 : a₂ ≤ arity n (k₁ + k₂)),
            tailRank x a₁ h1 = tailRank x a₂ h2 := by intro a₁ a₂ ha _ _; subst ha; rfl
        exact h _ _ hstep _ _
      rw [hz_eq, htr_z, htr_x]
      have hih := ih (by omega)
      omega
  have hsub : i.val - (i.val - b) = b := by omega
  have h1 := hdiff (i.val - b) (by omega)
  have hcz : ∀ (a₁ a₂ : Nat) (_ha : a₁ = a₂) (h1 : a₁ ≤ arity n k₁) (h2 : a₂ ≤ arity n k₁),
      tailRank z a₁ h1 = tailRank z a₂ h2 := by intro a₁ a₂ ha _ _; subst ha; rfl
  have hcx : ∀ (a₁ a₂ : Nat) (_ha : a₁ = a₂) (h1 : a₁ ≤ arity n (k₁ + k₂)) (h2 : a₂ ≤ arity n (k₁ + k₂)),
      tailRank x a₁ h1 = tailRank x a₂ h2 := by intro a₁ a₂ ha _ _; subst ha; rfl
  rw [hcz _ _ hsub _ _, hcx _ _ hsub _ _] at h1
  exact h1

private theorem partialList_spliceAt_le {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) (b : Nat) (hbi : b ≤ i.val) :
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x))
    partialList U k₁ z b (by have := i.isLt; omega) =
      partialList U (k₁ + k₂) x b (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
  intro z
  unfold partialList
  congr 1
  · apply congrArg List.ofFn
    funext t
    have ht : t.val < i.val := by omega
    dsimp only [z, spliceAt]; rw [dif_pos ht]
  · have hz_split : finListSlice (fun j => (z j).1) b (arity n k₁ - b) (by have := i.isLt; omega) =
        finListSlice (fun j => (z j).1) b (i.val - b) (by have := i.isLt; omega) ++
        ((z i).1 ++ finListSlice (fun j => (z j).1) (i.val + 1) (arity n k₁ - (i.val + 1)) (by have := i.isLt; omega)) := by
      have h1 : arity n k₁ - b = (i.val - b) + (1 + (arity n k₁ - (i.val + 1))) := by have := i.isLt; omega
      have hcast : ∀ (l₁ l₂ : Nat) (hl : l₁ = l₂) (h1 : b + l₁ ≤ arity n k₁) (h2 : b + l₂ ≤ arity n k₁),
          finListSlice (fun j => (z j).1) b l₁ h1 = finListSlice (fun j => (z j).1) b l₂ h2 := by
        intro l₁ l₂ hl _ _; subst hl; rfl
      rw [hcast _ _ h1 (by omega) (by have := i.isLt; omega)]
      rw [finListSlice_append]
      congr 1
      have hst : b + (i.val - b) = i.val := by omega
      have hcast2 : ∀ (s₁ s₂ : Nat) (hs : s₁ = s₂)
          (h1 : s₁ + (1 + (arity n k₁ - (i.val + 1))) ≤ arity n k₁)
          (h2 : s₂ + (1 + (arity n k₁ - (i.val + 1))) ≤ arity n k₁),
          finListSlice (fun j => (z j).1) s₁ (1 + (arity n k₁ - (i.val + 1))) h1 =
            finListSlice (fun j => (z j).1) s₂ (1 + (arity n k₁ - (i.val + 1))) h2 := by
        intro s₁ s₂ hs _ _; subst hs; rfl
      rw [hcast2 _ _ hst _ (by have := i.isLt; omega)]
      rw [finListSlice_append]
      congr 1
      simp only [finListSlice, List.append_nil]
    have hx_split : finListSlice (fun j => (x j).1) b (arity n (k₁ + k₂) - b) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) =
        finListSlice (fun j => (x j).1) b (i.val - b) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) ++
        (finListSlice (fun j => (x j).1) i.val (arity n k₂) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) ++
         finListSlice (fun j => (x j).1) (i.val + 1 + k₂ * (n - 1)) (arity n k₁ - (i.val + 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)) := by
      have h1 : arity n (k₁ + k₂) - b = (i.val - b) + (arity n k₂ + (arity n k₁ - (i.val + 1))) := by
        have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega
      have hcast : ∀ (l₁ l₂ : Nat) (hl : l₁ = l₂) (h1 : b + l₁ ≤ arity n (k₁ + k₂)) (h2 : b + l₂ ≤ arity n (k₁ + k₂)),
          finListSlice (fun j => (x j).1) b l₁ h1 = finListSlice (fun j => (x j).1) b l₂ h2 := by
        intro l₁ l₂ hl _ _; subst hl; rfl
      rw [hcast _ _ h1 (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)]
      rw [finListSlice_append]
      congr 1
      have hst : b + (i.val - b) = i.val := by omega
      have hcast2 : ∀ (s₁ s₂ : Nat) (hs : s₁ = s₂)
          (h1 : s₁ + (arity n k₂ + (arity n k₁ - (i.val + 1))) ≤ arity n (k₁ + k₂))
          (h2 : s₂ + (arity n k₂ + (arity n k₁ - (i.val + 1))) ≤ arity n (k₁ + k₂)),
          finListSlice (fun j => (x j).1) s₁ (arity n k₂ + (arity n k₁ - (i.val + 1))) h1 =
            finListSlice (fun j => (x j).1) s₂ (arity n k₂ + (arity n k₁ - (i.val + 1))) h2 := by
        intro s₁ s₂ hs _ _; subst hs; rfl
      rw [hcast2 _ _ hst _ (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)]
      rw [finListSlice_append]
      congr 1
      have hst2 : i.val + arity n k₂ = i.val + 1 + k₂ * (n - 1) := by unfold arity; omega
      have hcast3 : ∀ (s₁ s₂ : Nat) (hs : s₁ = s₂)
          (h1 : s₁ + (arity n k₁ - (i.val + 1)) ≤ arity n (k₁ + k₂))
          (h2 : s₂ + (arity n k₁ - (i.val + 1)) ≤ arity n (k₁ + k₂)),
          finListSlice (fun j => (x j).1) s₁ (arity n k₁ - (i.val + 1)) h1 =
            finListSlice (fun j => (x j).1) s₂ (arity n k₁ - (i.val + 1)) h2 := by
        intro s₁ s₂ hs _ _; subst hs; rfl
      exact hcast3 _ _ hst2 _ _
    rw [hz_split, hx_split]
    congr 1
    · apply finListSlice_congr
      intro t ht; dsimp only [z, spliceAt]; rw [dif_pos (by omega)]
    · congr 1
      · have hzi : z i = strictProd hn k₂ (subBlock n k₁ k₂ i x) := by
          dsimp only [z, spliceAt]; rw [dif_neg (by omega), dif_pos rfl]
        rw [hzi]; unfold strictProd; dsimp only
        apply finListSlice_congr
        intro t ht; dsimp only [subBlock]; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
      · apply finListSlice_congr
        intro t ht; dsimp only [z, spliceAt]; rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; congr 1; exact Fin.ext (by dsimp only; omega)

/-! ### Stage 3: Prefix `[0, i.val)` agrees on `z` and `x` -/

private theorem evalRangeIso_spliceAt_stage3 {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) (b : Nat) (hbi : b ≤ i.val) :
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x))
    let hEq (c : Nat) (hci : c ≤ i.val) :
        U.prod (k₁ + tailRank z c (by have := i.isLt; omega)) (partialTuple U k₁ z c (by have := i.isLt; omega)) =
        U.prod (k₁ + k₂ + tailRank x c (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega))
          (partialTuple U (k₁ + k₂) x c (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)) :=
      prod_eq_of_rank_eq U (tailRank_spliceAt_le hn k₁ k₂ i x c hci) (fun j h1 h2 => by
        simp only [partialTuple]
        have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (p1 : idx < L₁.length) (p2 : idx < L₂.length),
            L₁[idx]'p1 = L₂[idx]'p2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
        exact hget _ _ (partialList_spliceAt_le U k₁ k₂ i x c hci) j _ _)
    C.comp (C.eqToHom (hEq 0 (Nat.zero_le _)))
      (evalRangeIso U k₁ z 0 b (Nat.zero_le _) (by have := i.isLt; omega)).hom =
    C.comp (evalRangeIso U (k₁ + k₂) x 0 b (Nat.zero_le _) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)).hom
      (C.eqToHom (hEq b hbi)) := by
  intro z hEq
  induction b with
  | zero =>
    change C.comp (C.eqToHom (hEq 0 (Nat.zero_le _))) (C.eqToHom rfl) =
      C.comp (C.eqToHom rfl) (C.eqToHom (hEq 0 (Nat.zero_le _)))
    simp only [eqToHom_refl', C.id_comp, C.comp_id]
  | succ b ih =>
    have hL : evalRangeIso U k₁ z 0 (b + 1) (Nat.zero_le _) (by have := i.isLt; omega) =
        C.isoTrans (evalStep U k₁ z b (by have := i.isLt; omega))
          (evalRangeIso U k₁ z 0 b (Nat.zero_le _) (by have := i.isLt; omega)) := by
      rw [evalRangeIso, dif_neg (by omega)]
    have hR : evalRangeIso U (k₁ + k₂) x 0 (b + 1) (Nat.zero_le _) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) =
        C.isoTrans (evalStep U (k₁ + k₂) x b (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega))
          (evalRangeIso U (k₁ + k₂) x 0 b (Nat.zero_le _) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)) := by
      rw [evalRangeIso, dif_neg (by omega)]
    rw [hL, hR]; dsimp only [SmallCat.isoTrans]
    rw [← C.comp_assoc, ih (by omega), C.comp_assoc, C.comp_assoc]
    apply congrArg (C.comp _)
    unfold evalStep; dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
    have hzb : z ⟨b, by have := i.isLt; omega⟩ = x ⟨b, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩ := by
      dsimp only [z, spliceAt]; rw [dif_pos (by omega)]
    have htr := compIso_transport U
      (hk₁ := tailRank_spliceAt_le hn k₁ k₂ i x (b + 1) hbi)
      (hk₂ := congrArg strictRank hzb)
      (i := ⟨b, Nat.lt_of_lt_of_le (by have := i.isLt; omega) (arity_mono (Nat.le_add_right k₁ _))⟩)
      (i' := ⟨b, Nat.lt_of_lt_of_le (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) (arity_mono (Nat.le_add_right (k₁ + k₂) _))⟩)
      rfl
      (x := fun j => partialTuple U k₁ z b (by have := i.isLt; omega) ⟨j.val, by
        have hk : k₁ + tailRank z (b + 1) (by have := i.isLt; omega) + strictRank (z ⟨b, by have := i.isLt; omega⟩) =
            k₁ + tailRank z b (by have := i.isLt; omega) := by
          have := tailRank_step z b (by have := i.isLt; omega); omega
        rw [← hk]; exact j.isLt⟩)
      (x' := fun j => partialTuple U (k₁ + k₂) x b (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) ⟨j.val, by
        have hk : k₁ + k₂ + tailRank x (b + 1) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) +
            strictRank (x ⟨b, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩) =
            k₁ + k₂ + tailRank x b (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
          have := tailRank_step x b (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega); omega
        rw [← hk]; exact j.isLt⟩)
      (fun j h1 h2 => by
        simp only [partialTuple]
        have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (p1 : idx < L₁.length) (p2 : idx < L₂.length),
            L₁[idx]'p1 = L₂[idx]'p2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
        exact hget _ _ (partialList_spliceAt_le U k₁ k₂ i x b (by omega)) j _ _)
    rw [htr]
    simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']

/-! ### Stage 1b: `evalRangeIsoAt` commutes with `U.compIso` via `U.comp_assoc_parallel` -/

private theorem evalRangeIso_eq_self {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (a b : Nat) (hEq : a = b) (hab : a ≤ b) (hb : b ≤ arity n k) :
    (evalRangeIso U k x a b hab hb).hom = C.eqToHom (by subst hEq; rfl) := by
  subst hEq
  cases a with
  | zero => rfl
  | succ a =>
    unfold evalRangeIso; rw [dif_pos rfl]; rfl

private theorem evalRangeIsoAt_eq_self {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (i : Fin (arity n k)) (V : C.Obj) (a b : Nat) (hia : i.val < a)
    (hEq : a = b) (hab : a ≤ b) (hb : b ≤ arity n k) :
    (evalRangeIsoAt U k x i V a hia b hab hb).hom = C.eqToHom (by subst hEq; rfl) := by
  subst hEq
  cases a with
  | zero => omega
  | succ a =>
    unfold evalRangeIsoAt; rw [dif_pos rfl]; rfl

private theorem evalRangeIso_one_step {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (m b : Nat) (hb_eq : b = m + 1) (hmb : m ≤ b) (hb : b ≤ arity n k) :
    (evalRangeIso U k x m b hmb hb).hom =
      C.comp (evalStep U k x m (by omega)).hom (C.eqToHom (by subst hb_eq; rfl)) := by
  subst hb_eq
  rw [evalRangeIso, dif_neg (by omega)]
  dsimp only [SmallCat.isoTrans]
  rw [evalRangeIso_eq_self U k x m m rfl (Nat.le_refl _) (by omega)]
  simp only [eqToHom_refl', C.id_comp, C.comp_id]

private theorem partialTupleAt_spliceAt_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (b : Nat) (hib : i.val + 1 ≤ b) (hb : b ≤ arity n k₁) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let V := U.prod k₂ (fun t => evalObj U (y t))
    let b' := b + k₂ * (n - 1)
    let hb' : b' ≤ arity n (k₁ + k₂) := by unfold arity at hb ⊢; rw [Nat.add_mul]; omega
    let K := k₁ + tailRank z b hb
    let hk : K + k₂ = k₁ + k₂ + tailRank x b' hb' := by
      have := tailRank_spliceAt_gt hn k₁ k₂ i x b hib hb hb'
      dsimp only [K, z, y, b']; omega
    let hiK : i.val < arity n K := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let xb' : Fin (arity n (K + k₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x b' hb' ⟨j.val, by rw [← hk]; exact j.isLt⟩
    partialTupleAt U k₁ z i V b hb =
      spliceAt n K k₂ ⟨i.val, hiK⟩ xb' (U.prod k₂ (subBlock n K k₂ ⟨i.val, hiK⟩ xb')) := by
  intro y z V b' hb' K hk hiK xb'
  funext j
  dsimp only [partialTupleAt, spliceAt]
  by_cases hj1 : j.val < i.val
  · rw [if_neg (by omega), dif_pos hj1]
    simp only [xb', partialTuple, partialList]
    have hlen1 : (List.ofFn (fun t : Fin b => evalObj U (z ⟨t.val, by omega⟩))).length = b := List.length_ofFn
    have hlen2 : (List.ofFn (fun t : Fin b' => evalObj U (x ⟨t.val, by omega⟩))).length = b' := List.length_ofFn
    rw [List.getElem_append_left (by rw [hlen1]; omega), List.getElem_ofFn,
        List.getElem_append_left (by rw [hlen2]; omega), List.getElem_ofFn]
    dsimp only [z, spliceAt]; rw [dif_pos hj1]
  · by_cases hj2 : j.val = i.val
    · rw [if_pos hj2, dif_neg hj1, dif_pos hj2]
      dsimp only [V]
      congr 1; funext t
      simp only [subBlock, xb', partialTuple, partialList]
      have hlen2 : (List.ofFn (fun s : Fin b' => evalObj U (x ⟨s.val, by omega⟩))).length = b' := List.length_ofFn
      have htlt : i.val + t.val < b' := by have ht := t.isLt; unfold arity at ht; omega
      rw [List.getElem_append_left (by rw [hlen2]; exact htlt), List.getElem_ofFn]
      rfl
    · rw [if_neg hj2, dif_neg hj1, dif_neg hj2]
      simp only [xb', partialTuple, partialList]
      have hlen1 : (List.ofFn (fun t : Fin b => evalObj U (z ⟨t.val, by omega⟩))).length = b := List.length_ofFn
      have hlen2 : (List.ofFn (fun t : Fin b' => evalObj U (x ⟨t.val, by omega⟩))).length = b' := List.length_ofFn
      by_cases hjb : j.val < b
      · rw [List.getElem_append_left (by rw [hlen1]; exact hjb), List.getElem_ofFn,
            List.getElem_append_left (by rw [hlen2]; omega), List.getElem_ofFn]
        dsimp only [z, spliceAt]; rw [dif_neg hj1, dif_neg hj2]
      · rw [List.getElem_append_right (by rw [hlen1]; omega),
            List.getElem_append_right (by rw [hlen2]; omega)]
        have hslice : finListSlice (fun m => (z m).1) b (arity n k₁ - b) (by omega) =
            finListSlice (fun m => (x m).1) b' (arity n (k₁ + k₂) - b') (by omega) := by
          have hlen : arity n k₁ - b = arity n (k₁ + k₂) - b' := by
            unfold arity; rw [Nat.add_mul]; omega
          have hcast : ∀ (l₁ l₂ : Nat) (hl : l₁ = l₂) (h1 : b' + l₁ ≤ arity n (k₁ + k₂)) (h2 : b' + l₂ ≤ arity n (k₁ + k₂)),
              finListSlice (fun m => (x m).1) b' l₁ h1 = finListSlice (fun m => (x m).1) b' l₂ h2 := by
            intro l₁ l₂ hl _ _; subst hl; rfl
          rw [← hcast _ _ hlen (by omega) (by omega)]
          apply finListSlice_congr
          intro t ht
          dsimp only [z, spliceAt]
          rw [dif_neg (by omega), dif_neg (by omega)]
          congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
        have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx₁ idx₂ : Nat) (_hidx : idx₁ = idx₂)
            (p1 : idx₁ < L₁.length) (p2 : idx₂ < L₂.length), L₁[idx₁]'p1 = L₂[idx₂]'p2 := by
          intro L₁ L₂ _ idx₁ idx₂ _ _ _; subst_vars; rfl
        exact hget _ _ hslice _ _ (by rw [hlen1, hlen2]; omega) _ _

private theorem evalStepAt_comm_compIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (m : Nat) (him : i.val + 1 ≤ m) (hm : m < arity n k₁) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let V := U.prod k₂ (fun t => evalObj U (y t))
    let m' := m + k₂ * (n - 1)
    let hm' : m' < arity n (k₁ + k₂) := by unfold arity at hm ⊢; rw [Nat.add_mul]; omega
    let Ka := k₁ + tailRank z m (by omega)
    let Kb := k₁ + tailRank z (m + 1) (by omega)
    let hka : Ka + k₂ = k₁ + k₂ + tailRank x m' (by omega) := by
      have := tailRank_spliceAt_gt hn k₁ k₂ i x m (by omega) (by omega) (by omega)
      dsimp only [Ka, z, y, m']; omega
    let m1' := m + 1 + k₂ * (n - 1)
    let hm1' : m1' ≤ arity n (k₁ + k₂) := by unfold arity at hm ⊢; rw [Nat.add_mul]; omega
    let hkb : Kb + k₂ = k₁ + k₂ + tailRank x m1' hm1' := by
      have := tailRank_spliceAt_gt hn k₁ k₂ i x (m + 1) (by omega) (by omega) hm1'
      dsimp only [Kb, z, y, m1']; omega
    let htr_m1 : k₁ + k₂ + tailRank x m1' hm1' = k₁ + k₂ + tailRank x (m' + 1) (by omega) := by
      have h : ∀ (a₁ a₂ : Nat) (_ha : a₁ = a₂) (h1 : a₁ ≤ arity n (k₁ + k₂)) (h2 : a₂ ≤ arity n (k₁ + k₂)),
          tailRank x a₁ h1 = tailRank x a₂ h2 := by intro a₁ a₂ ha _ _; subst ha; rfl
      rw [h m1' (m' + 1) (by dsimp only [m1', m']; omega) hm1' (by omega)]
    let hia : i.val < arity n Ka := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let hib : i.val < arity n Kb := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let xa : Fin (arity n (Ka + k₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x m' (by omega) ⟨j.val, by rw [← hka]; exact j.isLt⟩
    let xb : Fin (arity n (Kb + k₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x m1' hm1' ⟨j.val, by rw [← hkb]; exact j.isLt⟩
    let hpm1 : U.prod (Kb + k₂) xb = U.prod (k₁ + k₂ + tailRank x (m' + 1) (by omega)) (partialTuple U (k₁ + k₂) x (m' + 1) (by omega)) :=
      prod_eq_of_rank_eq U (hkb.trans htr_m1) (fun j h1 h2 => by
        have hget : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂))
            (q1 : j < arity n (k₁ + k₂ + tailRank x c₁ p1)) (q2 : j < arity n (k₁ + k₂ + tailRank x c₂ p2)),
            partialTuple U (k₁ + k₂) x c₁ p1 ⟨j, q1⟩ = partialTuple U (k₁ + k₂) x c₂ p2 ⟨j, q2⟩ := by
          intro c₁ c₂ hc _ _ _ _; subst hc; rfl
        exact hget m1' (m' + 1) (by dsimp only [m1', m']; omega) _ _ _ _)
    C.comp (C.eqToHom (prod_eq_of_rank_eq U hka (fun j _ _ => rfl)))
      (C.comp (U.compIso Ka k₂ ⟨i.val, hia⟩ xa).hom
        (C.comp (C.eqToHom (congrArg (U.prod Ka) (partialTupleAt_spliceAt_eq U k₁ k₂ i x m (by omega) (by omega))))
          (evalStepAt U k₁ z i V m (by omega) hm).hom)) =
    C.comp (evalStep U (k₁ + k₂) x m' hm').hom
      (C.comp (C.eqToHom hpm1)
        (C.comp (U.compIso Kb k₂ ⟨i.val, hib⟩ xb).hom
          (C.eqToHom (congrArg (U.prod Kb) (partialTupleAt_spliceAt_eq U k₁ k₂ i x (m + 1) (by omega) (by omega)))))) := by
  intro y z V m' hm' Ka Kb hka m1' hm1' hkb htr_m1 hia hib xa xb hpm1
  let k₃ := strictRank (z ⟨m, hm⟩)
  have hk₃ : k₃ = strictRank (x ⟨m', hm'⟩) := by
    dsimp only [k₃, z, spliceAt]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hKa : Kb + k₃ = Ka := by have := tailRank_step z m hm; omega
  have hKb_k₂ : Kb + k₂ + k₃ = k₁ + k₂ + tailRank x m' (by omega) := by omega
  let hmK : m < arity n Kb := Nat.lt_of_lt_of_le hm (arity_mono (Nat.le_add_right k₁ _))
  let xPar : Fin (arity n (Kb + k₂ + k₃)) → C.Obj :=
    fun j => partialTuple U (k₁ + k₂) x m' (by omega) ⟨j.val, by rw [← hKb_k₂]; exact j.isLt⟩
  have hpar := U.comp_assoc_parallel Kb k₂ k₃ ⟨i.val, hib⟩ ⟨m, hmK⟩ (by dsimp only; omega) xPar
  let j' : Fin (arity n (Kb + k₂)) := ⟨m + k₂ * (n - 1), by unfold arity at hmK ⊢; rw [Nat.add_mul]; omega⟩
  let i' : Fin (arity n (Kb + k₃)) := ⟨i.val, Nat.lt_of_lt_of_le hib (arity_mono (Nat.le_add_right Kb k₃))⟩
  let xSwapped : Fin (arity n (Kb + k₃ + k₂)) → C.Obj :=
    fun t => xPar ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (arity n) (by omega))⟩
  unfold evalStepAt evalStep
  dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
  have hT1 := compIso_transport U hKa.symm rfl (i := ⟨i.val, hia⟩) (i' := i') rfl (x := xa) (x' := xSwapped)
    (fun j h1 h2 => rfl)
  have hKa' : Kb + k₃ = k₁ + tailRank z m (by omega) := hKa
  have hT2 := compIso_transport U rfl rfl (i := ⟨m, hmK⟩) (i' := ⟨m, hmK⟩) rfl
    (x := fun j => partialTupleAt U k₁ z i V m (by omega) ⟨j.val, by rw [← hKa']; exact j.isLt⟩)
    (x' := spliceAt n (Kb + k₃) k₂ i' xSwapped (U.prod k₂ (subBlock n (Kb + k₃) k₂ i' xSwapped)))
    (fun j h1 h2 => by
      have hpa := congrFun (partialTupleAt_spliceAt_eq U k₁ k₂ i x m (by omega) (by omega)) ⟨j, by rw [← hKa']; exact h1⟩
      dsimp only [spliceAt] at hpa ⊢
      by_cases hj1 : j < i.val
      · rw [dif_pos hj1] at hpa ⊢; exact hpa
      · by_cases hj2 : j = i.val
        · rw [dif_neg hj1, dif_pos hj2] at hpa ⊢
          rw [hpa]; congr 1
        · rw [dif_neg hj1, dif_neg hj2] at hpa ⊢; exact hpa)
  have hT3 := compIso_transport U (hkb.trans htr_m1).symm hk₃.symm
    (i := ⟨m', Nat.lt_of_lt_of_le hm' (arity_mono (Nat.le_add_right (k₁ + k₂) _))⟩) (i' := j') rfl
    (x := fun j => partialTuple U (k₁ + k₂) x m' (by omega) ⟨j.val, by
      have hk : k₁ + k₂ + tailRank x (m' + 1) (by omega) + strictRank (x ⟨m', hm'⟩) =
          k₁ + k₂ + tailRank x m' (by omega) := by have := tailRank_step x m' hm'; omega
      rw [← hk]; exact j.isLt⟩)
    (x' := xPar)
    (fun j h1 h2 => rfl)
  have hT4 := compIso_transport U rfl rfl (i := ⟨i.val, hib⟩) (i' := ⟨i.val, hib⟩) rfl
    (x := xb)
    (x' := spliceAt n (Kb + k₂) k₃ j' xPar (U.prod k₃ (subBlock n (Kb + k₂) k₃ j' xPar)))
    (fun j h1 h2 => by
      have hps := congrFun (partialTuple_step_spliceAt U (k₁ + k₂) x m' hm') ⟨j, by rw [← htr_m1, ← hkb]; exact h1⟩
      have hxb_eq : xb ⟨j, h1⟩ = partialTuple U (k₁ + k₂) x (m' + 1) (by omega) ⟨j, by rw [← htr_m1, ← hkb]; exact h1⟩ := by
        have hget : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂))
            (q1 : j < arity n (k₁ + k₂ + tailRank x c₁ p1)) (q2 : j < arity n (k₁ + k₂ + tailRank x c₂ p2)),
            partialTuple U (k₁ + k₂) x c₁ p1 ⟨j, q1⟩ = partialTuple U (k₁ + k₂) x c₂ p2 ⟨j, q2⟩ := by
          intro c₁ c₂ hc _ _ _ _; subst hc; rfl
        exact hget m1' (m' + 1) (by dsimp only [m1', m']; omega) _ _ _ _
      rw [hxb_eq]
      dsimp only [spliceAt] at hps ⊢
      by_cases hj1 : j < m'
      · rw [dif_pos hj1] at hps ⊢; exact hps
      · by_cases hj2 : j = m'
        · rw [dif_neg hj1, dif_pos hj2] at hps ⊢
          rw [hps]
          exact prod_eq_of_rank_eq U hk₃.symm (fun t _ _ => rfl)
        · rw [dif_neg hj1, dif_neg hj2] at hps ⊢
          rw [hps]; congr 1; exact Fin.ext (by dsimp only; rw [hk₃]))
  rw [hT1, hT2, hT3, hT4]
  simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
  have hpar' := congrArg (C.comp (C.eqToHom (by
    have h : ∀ (a b : Nat) (hab : a = b) (w : Fin (arity n b) → C.Obj),
        U.prod a (fun t => w ⟨t.val, by subst hab; exact t.isLt⟩) = U.prod b w := by
      intro a b hab w; subst hab; rfl
    exact (h (Kb + k₃ + k₂) (Kb + k₂ + k₃) (by omega) xPar).symm))) hpar.symm
  simp only [eqToHom_comp_comp', eqToHom_self, C.id_comp] at hpar' ⊢
  rw [← C.comp_assoc (U.compIso (Kb + k₃) k₂ i' xSwapped).hom, hpar']
  simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']; rfl

private theorem evalRangeIsoAt_comm_compIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (b : Nat) (hib : i.val + 1 ≤ b) (hb : b ≤ arity n k₁) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let V := U.prod k₂ (fun t => evalObj U (y t))
    let a := i.val + 1
    let a' := a + k₂ * (n - 1)
    let b' := b + k₂ * (n - 1)
    let ha' : a' ≤ arity n (k₁ + k₂) := by have := i.isLt; unfold arity at this ⊢; rw [Nat.add_mul]; omega
    let hb' : b' ≤ arity n (k₁ + k₂) := by unfold arity at hb ⊢; rw [Nat.add_mul]; omega
    let Ka := k₁ + tailRank z a (by omega)
    let Kb := k₁ + tailRank z b hb
    let hka : Ka + k₂ = k₁ + k₂ + tailRank x a' ha' := by
      have := tailRank_spliceAt_gt hn k₁ k₂ i x a (Nat.le_refl _) (by omega) ha'
      dsimp only [Ka, z, y, a']; omega
    let hkb : Kb + k₂ = k₁ + k₂ + tailRank x b' hb' := by
      have := tailRank_spliceAt_gt hn k₁ k₂ i x b hib hb hb'
      dsimp only [Kb, z, y, b']; omega
    let hia : i.val < arity n Ka := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let hib' : i.val < arity n Kb := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let xa : Fin (arity n (Ka + k₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x a' ha' ⟨j.val, by rw [← hka]; exact j.isLt⟩
    let xb : Fin (arity n (Kb + k₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x b' hb' ⟨j.val, by rw [← hkb]; exact j.isLt⟩
    C.comp (C.eqToHom (prod_eq_of_rank_eq U hka (fun j _ _ => rfl)))
      (C.comp (U.compIso Ka k₂ ⟨i.val, hia⟩ xa).hom
        (C.comp (C.eqToHom (congrArg (U.prod Ka) (partialTupleAt_spliceAt_eq U k₁ k₂ i x a (Nat.le_refl _) (by omega))))
          (evalRangeIsoAt U k₁ z i V a (Nat.lt_succ_self _) b hib hb).hom)) =
    C.comp (evalRangeIso U (k₁ + k₂) x a' b' (by omega) hb').hom
      (C.comp (C.eqToHom (prod_eq_of_rank_eq U hkb (fun j _ _ => rfl)))
        (C.comp (U.compIso Kb k₂ ⟨i.val, hib'⟩ xb).hom
          (C.eqToHom (congrArg (U.prod Kb) (partialTupleAt_spliceAt_eq U k₁ k₂ i x b hib hb))))) := by
  intro y z V a a' b' ha' hb' Ka Kb hka hkb hia hib' xa xb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b + 1
    · rw [evalRangeIsoAt_eq_self U k₁ z i V a (b + 1) (Nat.lt_succ_self _) hEq hib hb]
      rw [evalRangeIso_eq_self U (k₁ + k₂) x a' b' (by dsimp only [a', b']; omega) (by omega) hb']
      have hKaKb : Ka = Kb := by
        have h : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n k₁) (p2 : c₂ ≤ arity n k₁),
            k₁ + tailRank z c₁ p1 = k₁ + tailRank z c₂ p2 := by intro c₁ c₂ hc _ _; subst hc; rfl
        exact h a (b + 1) hEq _ _
      have htr := compIso_transport U hKaKb rfl
        (i := ⟨i.val, hia⟩) (i' := ⟨i.val, hib'⟩) rfl (x := xa) (x' := xb)
        (fun j h1 h2 => by
          have hget : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂))
              (q1 : j < arity n (k₁ + k₂ + tailRank x c₁ p1)) (q2 : j < arity n (k₁ + k₂ + tailRank x c₂ p2)),
              partialTuple U (k₁ + k₂) x c₁ p1 ⟨j, q1⟩ = partialTuple U (k₁ + k₂) x c₂ p2 ⟨j, q2⟩ := by
            intro c₁ c₂ hc _ _ _ _; subst hc; rfl
          exact hget a' b' (by dsimp only [a', b']; omega) _ _ _ _)
      rw [htr]
      simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
    · have h1 : evalRangeIsoAt U k₁ z i V a (Nat.lt_succ_self _) (b + 1) hib hb =
          C.isoTrans (evalStepAt U k₁ z i V b (by omega) (by omega))
            (evalRangeIsoAt U k₁ z i V a (Nat.lt_succ_self _) b (by omega) (by omega)) := by
        rw [evalRangeIsoAt, dif_neg hEq]
      have h2 : (evalRangeIso U (k₁ + k₂) x a' b' (by omega) hb').hom =
          C.comp (evalRangeIso U (k₁ + k₂) x a' (b + k₂ * (n - 1)) (by omega) (by unfold arity at hb ⊢; rw [Nat.add_mul]; omega)).hom
            (C.comp (evalStep U (k₁ + k₂) x (b + k₂ * (n - 1)) (by unfold arity at hb ⊢; rw [Nat.add_mul]; omega)).hom
              (C.eqToHom (by
                have h : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂)),
                    U.prod (k₁ + k₂ + tailRank x c₁ p1) (partialTuple U (k₁ + k₂) x c₁ p1) =
                    U.prod (k₁ + k₂ + tailRank x c₂ p2) (partialTuple U (k₁ + k₂) x c₂ p2) := by
                  intro c₁ c₂ hc _ _; subst hc; rfl
                exact h b' (b + k₂ * (n - 1) + 1) (by dsimp only [b']; omega) _ _))) := by
        rw [evalRangeIso_split U (k₁ + k₂) x a' (b + k₂ * (n - 1)) b' (by omega) (by dsimp only [b']; omega) hb']
        rw [evalRangeIso_one_step U (k₁ + k₂) x (b + k₂ * (n - 1)) b' (by dsimp only [b']; omega) (by dsimp only [b']; omega) hb']
      rw [h1, h2]; dsimp only [SmallCat.isoTrans]
      have hih := ih (by omega) (by omega)
      have hst := evalStepAt_comm_compIso U k₁ k₂ i x b (by omega) (by omega)
      simp only [C.comp_assoc] at hih hst ⊢
      rw [← C.comp_assoc _ _ (evalStepAt U k₁ z i V b (by omega) (by omega)).hom,
          ← C.comp_assoc _ _ (evalStepAt U k₁ z i V b (by omega) (by omega)).hom,
          ← C.comp_assoc _ _ (evalStepAt U k₁ z i V b (by omega) (by omega)).hom]
      rw [hih]
      simp only [C.comp_assoc]
      apply congrArg (C.comp _)
      rw [hst]
      simp only [eqToHom_comp_comp']; rfl



/-! ### Stage 2: `evalStep z i` with `evalRangeIso y 0 r` via `U.comp_assoc_nested` -/

private theorem finListSlice_spliceAt_mid {C : SmallCat} {n : Nat} (hn : 2 ≤ n)
    (k₁ k₂ : Nat) (i : Fin (arity n k₁)) (x : Fin (arity n (k₁ + k₂)) → StrictObj C n)
    (r : Nat) (hr : r ≤ arity n k₂) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    finListSlice (fun j => (x j).1) (i.val + r) (arity n (k₁ + k₂) - (i.val + r))
      (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) =
    finListSlice (fun j => (y j).1) r (arity n k₂ - r) (by omega) ++
      finListSlice (fun j => (z j).1) (i.val + 1) (arity n k₁ - (i.val + 1)) (by have := i.isLt; omega) := by
  intro y z
  have hsum : arity n (k₁ + k₂) - (i.val + r) = (arity n k₂ - r) + (arity n k₁ - (i.val + 1)) := by
    have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega
  have hcast : ∀ (l₁ l₂ : Nat) (hl : l₁ = l₂)
      (h1 : i.val + r + l₁ ≤ arity n (k₁ + k₂)) (h2 : i.val + r + l₂ ≤ arity n (k₁ + k₂)),
      finListSlice (fun j => (x j).1) (i.val + r) l₁ h1 =
        finListSlice (fun j => (x j).1) (i.val + r) l₂ h2 := by
    intro l₁ l₂ hl _ _; subst hl; rfl
  rw [hcast _ _ hsum (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
      (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)]
  rw [finListSlice_append]
  congr 1
  · apply finListSlice_congr
    intro t ht; dsimp only [y, subBlock]; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
  · apply finListSlice_congr
    intro t ht; dsimp only [z, spliceAt]; rw [dif_neg (by omega), dif_neg (by omega)]
    congr 1; congr 1; exact Fin.ext (by dsimp only; unfold arity at hr ⊢; omega)

private theorem subBlock_xr_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) (r : Nat) (hr : r ≤ arity n k₂) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let K₁ := k₁ + tailRank z (i.val + 1) (by have := i.isLt; omega)
    let K₂ := k₂ + tailRank y r hr
    let hK : K₁ + K₂ = k₁ + k₂ + tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) :=
      tailRank_spliceAt_mid hn k₁ k₂ i x r hr
    let hiK₁ : i.val < arity n K₁ := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let xr : Fin (arity n (K₁ + K₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hK)⟩
    subBlock n K₁ K₂ ⟨i.val, hiK₁⟩ xr = partialTuple U k₂ y r hr := by
  intro y z K₁ K₂ hK hiK₁ xr
  funext t
  simp only [subBlock, xr, partialTuple, partialList]
  have hlen1 : (List.ofFn (fun s : Fin (i.val + r) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length = i.val + r := List.length_ofFn
  have hlen2 : (List.ofFn (fun s : Fin r => evalObj U (y ⟨s.val, by omega⟩))).length = r := List.length_ofFn
  by_cases htr : t.val < r
  · rw [List.getElem_append_left (by rw [hlen1]; omega), List.getElem_ofFn,
        List.getElem_append_left (by rw [hlen2]; exact htr), List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by rw [hlen1]; omega),
        List.getElem_append_right (by rw [hlen2]; omega)]
    have hfl := finListSlice_spliceAt_mid hn k₁ k₂ i x r hr
    have hlen_y : (finListSlice (fun j => (y j).1) r (arity n k₂ - r) (by omega)).length =
        arity n K₂ - r := by
      rw [finListSlice_length hn y r (arity n k₂ - r) (by omega)]
      dsimp only [K₂, tailRank, arity]
      rw [Nat.add_mul]; unfold arity at hr; omega
    have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx₁ idx₂ : Nat) (_hidx : idx₁ = idx₂)
        (p1 : idx₁ < L₁.length) (p2 : idx₂ < L₂.length), L₁[idx₁]'p1 = L₂[idx₂]'p2 := by
      intro L₁ L₂ _ idx₁ idx₂ _ _ _; subst_vars; rfl
    have hlt_y : t.val - r < (finListSlice (fun j => (y j).1) r (arity n k₂ - r) (by omega)).length := by
      rw [hlen_y]; have := t.isLt; omega
    have h1 := hget _ _ hfl (i.val + t.val - (List.ofFn (fun s : Fin (i.val + r) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length) (t.val - r) (by rw [hlen1]; omega)
      (by
        have hit_lt : i.val + t.val < arity n (K₁ + K₂) := by
          have ht := t.isLt; unfold arity at hiK₁ ht ⊢; have := Nat.add_mul K₁ K₂ (n - 1); omega
        have hp : i.val + t.val < (partialList U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)).length :=
          Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq hit_lt (congrArg (arity n) hK)) (partialList_length U (k₁ + k₂) x (i.val + r) _).symm
        simp only [partialList, List.length_append] at hp; omega)
      (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hlt_y (Nat.le_add_right _ _))
    rw [h1, List.getElem_append_left hlt_y]
    congr 1; rw [hlen2]

private theorem spliceAt_xr_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) (r : Nat) (hr : r ≤ arity n k₂) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let K₁ := k₁ + tailRank z (i.val + 1) (by have := i.isLt; omega)
    let K₂ := k₂ + tailRank y r hr
    let hK : K₁ + K₂ = k₁ + k₂ + tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) :=
      tailRank_spliceAt_mid hn k₁ k₂ i x r hr
    let hiK₁ : i.val < arity n K₁ := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let xr : Fin (arity n (K₁ + K₂)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hK)⟩
    partialTupleAt U k₁ z i (U.prod K₂ (partialTuple U k₂ y r hr)) (i.val + 1) (by have := i.isLt; omega) =
      spliceAt n K₁ K₂ ⟨i.val, hiK₁⟩ xr (U.prod K₂ (subBlock n K₁ K₂ ⟨i.val, hiK₁⟩ xr)) := by
  intro y z K₁ K₂ hK hiK₁ xr
  funext j
  dsimp only [partialTupleAt, spliceAt]
  by_cases hj1 : j.val < i.val
  · rw [if_neg (by omega), dif_pos hj1]
    simp only [xr, partialTuple, partialList]
    have hlen1 : (List.ofFn (fun s : Fin (i.val + 1) => evalObj U (z ⟨s.val, by have := i.isLt; omega⟩))).length = i.val + 1 := List.length_ofFn
    have hlen2 : (List.ofFn (fun s : Fin (i.val + r) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length = i.val + r := List.length_ofFn
    rw [List.getElem_append_left (by rw [hlen1]; omega), List.getElem_ofFn,
        List.getElem_append_left (by rw [hlen2]; omega), List.getElem_ofFn]
    dsimp only [z, spliceAt]; rw [dif_pos hj1]
  · by_cases hj2 : j.val = i.val
    · rw [if_pos hj2, dif_neg hj1, dif_pos hj2]
      exact congrArg (U.prod K₂) (subBlock_xr_eq U k₁ k₂ i x r hr).symm
    · rw [if_neg hj2, dif_neg hj1, dif_neg hj2]
      simp only [xr, partialTuple, partialList]
      have hlen1 : (List.ofFn (fun s : Fin (i.val + 1) => evalObj U (z ⟨s.val, by have := i.isLt; omega⟩))).length = i.val + 1 := List.length_ofFn
      have hlen2 : (List.ofFn (fun s : Fin (i.val + r) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length = i.val + r := List.length_ofFn
      have hlen_y : (finListSlice (fun m => (y m).1) r (arity n k₂ - r) (by omega)).length =
          K₂ * (n - 1) + 1 - r := by
        rw [finListSlice_length hn y r (arity n k₂ - r) (by omega)]
        dsimp only [K₂, tailRank, arity]
        rw [Nat.add_mul]; unfold arity at hr; omega
      have hlt_r : r ≤ K₂ * (n - 1) + 1 := by
        have hle : arity n k₂ ≤ arity n K₂ := arity_mono (Nat.le_add_right k₂ _)
        unfold arity at hle hr; omega
      have hge_x : i.val + r ≤ j.val + K₂ * (n - 1) := by omega
      rw [List.getElem_append_right (by rw [hlen1]; omega),
          List.getElem_append_right (by rw [hlen2]; omega)]
      have hfl := finListSlice_spliceAt_mid hn k₁ k₂ i x r hr
      have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx₁ idx₂ : Nat) (_hidx : idx₁ = idx₂)
          (p1 : idx₁ < L₁.length) (p2 : idx₂ < L₂.length), L₁[idx₁]'p1 = L₂[idx₂]'p2 := by
        intro L₁ L₂ _ idx₁ idx₂ _ _ _; subst_vars; rfl
      have hlt_x : j.val + K₂ * (n - 1) < arity n (K₁ + K₂) := by
        have hj : j.val < arity n K₁ := j.isLt; unfold arity at hj ⊢; have := Nat.add_mul K₁ K₂ (n - 1); omega
      have h1 := hget _ _ hfl.symm
        (j.val + K₂ * (n - 1) - (i.val + r))
        (j.val + K₂ * (n - 1) - (List.ofFn (fun s : Fin (i.val + r) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length)
        (by rw [hlen2])
        (by
          rw [← hfl]
          have hp : j.val + K₂ * (n - 1) < (partialList U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)).length :=
            Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq hlt_x (congrArg (arity n) hK)) (partialList_length U (k₁ + k₂) x (i.val + r) _).symm
          simp only [partialList, List.length_append, hlen2] at hp; omega)
        (by
          have hp : j.val + K₂ * (n - 1) < (partialList U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)).length :=
            Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq hlt_x (congrArg (arity n) hK)) (partialList_length U (k₁ + k₂) x (i.val + r) _).symm
          simp only [partialList, List.length_append] at hp; omega)
      rw [← h1]
      rw [List.getElem_append_right (by rw [hlen_y]; omega)]
      congr 1
      rw [hlen1, hlen_y]; omega

private theorem compIso_comm_evalStep_nested {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) (r : Nat) (hr : r < arity n k₂) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let K₁ := k₁ + tailRank z (i.val + 1) (by have := i.isLt; omega)
    let K₂a := k₂ + tailRank y r (by omega)
    let K₂b := k₂ + tailRank y (r + 1) (by omega)
    let hKa : K₁ + K₂a = k₁ + k₂ + tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) :=
      tailRank_spliceAt_mid hn k₁ k₂ i x r (by omega)
    let hKb : K₁ + K₂b = k₁ + k₂ + tailRank x (i.val + (r + 1)) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) :=
      tailRank_spliceAt_mid hn k₁ k₂ i x (r + 1) (by omega)
    let hiK₁ : i.val < arity n K₁ := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let xa : Fin (arity n (K₁ + K₂a)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hKa)⟩
    let xb : Fin (arity n (K₁ + K₂b)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x (i.val + (r + 1)) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hKb)⟩
    let htr_ir : U.prod (K₁ + K₂b) xb =
        U.prod (k₁ + k₂ + tailRank x (i.val + r + 1) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega))
          (partialTuple U (k₁ + k₂) x (i.val + r + 1) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)) :=
      prod_eq_of_rank_eq U (by
        have h : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂)),
            k₁ + k₂ + tailRank x c₁ p1 = k₁ + k₂ + tailRank x c₂ p2 := by intro c₁ c₂ hc _ _; subst hc; rfl
        exact hKb.trans (h (i.val + (r + 1)) (i.val + r + 1) (by omega) _ _))
        (fun j h1 h2 => by
          have hget : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂))
              (q1 : j < arity n (k₁ + k₂ + tailRank x c₁ p1)) (q2 : j < arity n (k₁ + k₂ + tailRank x c₂ p2)),
              partialTuple U (k₁ + k₂) x c₁ p1 ⟨j, q1⟩ = partialTuple U (k₁ + k₂) x c₂ p2 ⟨j, q2⟩ := by
            intro c₁ c₂ hc _ _ _ _; subst hc; rfl
          exact hget (i.val + (r + 1)) (i.val + r + 1) (by omega) _ _ _ _)
    C.comp (C.eqToHom (prod_eq_of_rank_eq U hKa (fun j _ _ => rfl)))
      (C.comp (U.compIso K₁ K₂a ⟨i.val, hiK₁⟩ xa).hom
        (C.comp (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x r (by omega))))
          (U.prodMap K₁ (singleMap
            (x := partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt)
            (y := partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt)
            ⟨i.val, hiK₁⟩
            (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))).symm)
              (C.comp (evalStep U k₂ y r hr).hom
                (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                  partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                  U.prod K₂b (partialTuple U k₂ y (r + 1) hr)))))
            (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))]))))) =
    C.comp (evalStep U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)).hom
      (C.comp (C.eqToHom htr_ir)
        (C.comp (U.compIso K₁ K₂b ⟨i.val, hiK₁⟩ xb).hom
          (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x (r + 1) (by omega)))))) := by
  intro y z K₁ K₂a K₂b hKa hKb hiK₁ xa xb htr_ir
  let k₃ := strictRank (y ⟨r, hr⟩)
  have hK₂ : K₂b + k₃ = K₂a := by have := tailRank_step y r hr; omega
  have hK_assoc : K₁ + (K₂b + k₃) = k₁ + k₂ + tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) := by omega
  let hrK : r < arity n K₂b := Nat.lt_of_lt_of_le hr (arity_mono (Nat.le_add_right k₂ _))
  let xNest : Fin (arity n (K₁ + (K₂b + k₃))) → C.Obj :=
    fun j => partialTuple U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hK_assoc)⟩
  let inner := subBlock n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest
  let x' : Fin (arity n ((K₁ + K₂b) + k₃)) → C.Obj :=
    fun j => xNest ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (Nat.add_assoc K₁ K₂b k₃))⟩
  let ij : Fin (arity n (K₁ + K₂b)) :=
    ⟨i.val + r, by have := hrK; unfold arity at hiK₁ this ⊢; rw [Nat.add_mul]; omega⟩
  have hsb_eq : inner = fun t => partialTuple U k₂ y r (by omega) ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (arity n) hK₂)⟩ := by
    funext t
    exact congrFun (subBlock_xr_eq U k₁ k₂ i x r (by omega)) ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (arity n) hK₂)⟩
  have hspl_a : spliceAt n K₁ K₂a ⟨i.val, hiK₁⟩ xa (U.prod K₂a (subBlock n K₁ K₂a ⟨i.val, hiK₁⟩ xa)) =
      spliceAt n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest (U.prod (K₂b + k₃) inner) := by
    funext j; dsimp only [spliceAt]
    by_cases hj1 : j.val < i.val
    · rw [dif_pos hj1, dif_pos hj1]
    · by_cases hj2 : j.val = i.val
      · rw [dif_neg hj1, dif_pos hj2, dif_neg hj1, dif_pos hj2]
        exact prod_eq_of_rank_eq U hK₂.symm (fun t _ _ => rfl)
      · rw [dif_neg hj1, dif_neg hj2, dif_neg hj1, dif_neg hj2]
        have hidx : j.val + K₂a * (n - 1) = j.val + (K₂b + k₃) * (n - 1) := by rw [hK₂]
        dsimp only [xa, xNest]
        congr 1; exact Fin.ext hidx
  have hspl_b : partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt =
      spliceAt n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest (U.prod K₂b (spliceAt n K₂b k₃ ⟨r, hrK⟩ inner (U.prod k₃ (subBlock n K₂b k₃ ⟨r, hrK⟩ inner)))) := by
    rw [spliceAt_xr_eq U k₁ k₂ i x (r + 1) (by omega)]
    funext j; dsimp only [spliceAt]
    by_cases hj1 : j.val < i.val
    · rw [dif_pos hj1, dif_pos hj1]
      simp only [xNest, partialTuple, partialList]
      have hlen1 : (List.ofFn (fun s : Fin (i.val + (r + 1)) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length = i.val + (r + 1) := List.length_ofFn
      have hlen2 : (List.ofFn (fun s : Fin (i.val + r) => evalObj U (x ⟨s.val, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩))).length = i.val + r := List.length_ofFn
      rw [List.getElem_append_left (by rw [hlen1]; omega), List.getElem_ofFn,
          List.getElem_append_left (by rw [hlen2]; omega), List.getElem_ofFn]
    · by_cases hj2 : j.val = i.val
      · rw [dif_neg hj1, dif_pos hj2, dif_neg hj1, dif_pos hj2]
        rw [subBlock_xr_eq U k₁ k₂ i x (r + 1) (by omega)]
        congr 1
        rw [partialTuple_step_spliceAt U k₂ y r hr, hsb_eq]
      · rw [dif_neg hj1, dif_neg hj2, dif_neg hj1, dif_neg hj2]
        have h1 := congrFun (spliceAt_xr_eq U k₁ k₂ i x (r + 1) (by omega)) j
        have h2 := congrFun (spliceAt_xr_eq U k₁ k₂ i x r (by omega)) j
        dsimp only [partialTupleAt, spliceAt] at h1 h2
        rw [if_neg hj2, dif_neg hj1, dif_neg hj2] at h1 h2
        rw [← h1, h2]
        have hidx : j.val + K₂a * (n - 1) = j.val + (K₂b + k₃) * (n - 1) := by rw [hK₂]
        dsimp only [xa, xNest]
        congr 1; exact Fin.ext hidx
  have hT1 := compIso_transport U rfl hK₂.symm (i := ⟨i.val, hiK₁⟩) (i' := ⟨i.val, hiK₁⟩) rfl (x := xa) (x' := xNest) (fun j _ _ => rfl)
  have hT2 : C.comp (C.eqToHom (congrArg (U.prod K₁) ((spliceAt_xr_eq U k₁ k₂ i x r (by omega)).trans hspl_a)))
      (U.prodMap K₁ (singleMap
        (x := partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt)
        (y := partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt)
        ⟨i.val, hiK₁⟩
        (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
            U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))).symm)
          (C.comp (evalStep U k₂ y r hr).hom
            (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂b (partialTuple U k₂ y (r + 1) hr)))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))]))) =
      C.comp (U.prodMap K₁ (spliceAtMap n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ (fun _ => C.id _) (U.compIso K₂b k₃ ⟨r, hrK⟩ inner).hom))
        (C.eqToHom (congrArg (U.prod K₁) hspl_b)) := by
    have hpm := prodMap_congr_eqToHom U (k₁ := K₁) (k₂ := K₁) rfl
      (fun j h1 _ => congrFun hspl_b ⟨j, h1⟩)
      (fun j h1 _ => congrFun ((spliceAt_xr_eq U k₁ k₂ i x r (by omega)).trans hspl_a) ⟨j, h1⟩)
      (singleMap
        (x := partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt)
        (y := partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt)
        ⟨i.val, hiK₁⟩
        (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
            U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))).symm)
          (C.comp (evalStep U k₂ y r hr).hom
            (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂b (partialTuple U k₂ y (r + 1) hr)))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))]))
      (spliceAtMap n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ (fun _ => C.id _) (U.compIso K₂b k₃ ⟨r, hrK⟩ inner).hom)
      (by
        intro j h1 _
        by_cases hj1 : j < i.val
        · have hjne : (⟨j, h1⟩ : Fin (arity n K₁)) ≠ ⟨i.val, hiK₁⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          simp only [singleMap, dif_neg hjne]
          rw [spliceAtMap_lt3 _ _ _ _ _ _ ⟨j, h1⟩ hj1, C.id_comp, eqToHom_trans', eqToHom_trans', eqToHom_trans']
        · by_cases hj2 : j = i.val
          · have hjeq : (⟨j, h1⟩ : Fin (arity n K₁)) = ⟨i.val, hiK₁⟩ := Fin.ext hj2
            rw [hjeq]
            dsimp only [singleMap]; rw [dif_pos rfl]
            rw [spliceAtMap_eq3 _ _ _ _ _ _ ⟨i.val, hiK₁⟩ rfl]
            unfold evalStep; dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
            have htr_in := compIso_transport U rfl rfl (i := ⟨r, hrK⟩) (i' := ⟨r, hrK⟩) rfl
              (x := fun t => partialTuple U k₂ y r (by omega) ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (arity n) hK₂)⟩)
              (x' := inner) (fun t ht _ => (congrFun hsb_eq ⟨t, ht⟩).symm)
            rw [htr_in]
            simp only [C.comp_assoc, eqToHom_trans', eqToHom_comp_comp']
          · have hjgt : i.val < j := by omega
            have hjne : (⟨j, h1⟩ : Fin (arity n K₁)) ≠ ⟨i.val, hiK₁⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp only [singleMap, dif_neg hjne]
            rw [spliceAtMap_gt3 _ _ _ _ _ _ ⟨j, h1⟩ hjgt, C.id_comp, eqToHom_trans', eqToHom_trans', eqToHom_trans'])
    rw [hpm, ← C.comp_assoc, eqToHom_trans', eqToHom_self, C.id_comp]
  have hnest := U.comp_assoc_nested K₁ K₂b k₃ ⟨i.val, hiK₁⟩ ⟨r, hrK⟩ xNest
  dsimp only at hnest
  -- Transport U.compIso (K₁ + K₂b) k₃ ij x' to evalStep U (k₁ + k₂) x (i.val + r) _
  have hk₃_eq : k₃ = strictRank (x ⟨i.val + r, by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega⟩) := rfl
  have hK_ir : K₁ + K₂b = k₁ + k₂ + tailRank x (i.val + r + 1) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) := by
    have h : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂)),
        k₁ + k₂ + tailRank x c₁ p1 = k₁ + k₂ + tailRank x c₂ p2 := by intro c₁ c₂ hc _ _; subst hc; rfl
    exact hKb.trans (h (i.val + (r + 1)) (i.val + r + 1) (by omega) _ _)
  have hT3 := compIso_transport U hK_ir hk₃_eq (i := ij) (i' := ⟨i.val + r, by have hi := i.isLt; have hle := arity_mono (n := n) (Nat.le_add_right (k₁ + k₂) (tailRank x (i.val + r + 1) (by unfold arity at hi hr ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega))); unfold arity at hi hr hle ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega⟩) rfl (x := x')
    (x' := fun j => partialTuple U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega) ⟨j.val, by have := tailRank_step x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega); exact Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (by omega))⟩)
    (fun j _ _ => rfl)
  -- Transport U.compIso K₁ K₂b ⟨i.val, hiK₁⟩ (spliceAt ...) to U.compIso K₁ K₂b ⟨i.val, hiK₁⟩ xb
  have hspl_xb : spliceAt n (K₁ + K₂b) k₃ ij x' (U.prod k₃ (subBlock n (K₁ + K₂b) k₃ ij x')) = xb := by
    funext t
    have hstep := congrFun (partialTuple_step_spliceAt U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega))
      ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (arity n) hK_ir)⟩
    have hxb_eq : xb t = partialTuple U (k₁ + k₂) x (i.val + r + 1) (by have hi := i.isLt; unfold arity at hi hr ⊢; rw [Nat.add_mul]; omega)
        ⟨t.val, Nat.lt_of_lt_of_eq t.isLt (congrArg (arity n) hK_ir)⟩ := by
      have hget : ∀ (c₁ c₂ : Nat) (_hc : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂))
          (q1 : t.val < arity n (k₁ + k₂ + tailRank x c₁ p1)) (q2 : t.val < arity n (k₁ + k₂ + tailRank x c₂ p2)),
          partialTuple U (k₁ + k₂) x c₁ p1 ⟨t.val, q1⟩ = partialTuple U (k₁ + k₂) x c₂ p2 ⟨t.val, q2⟩ := by
        intro c₁ c₂ hc _ _ _ _; subst hc; rfl
      exact hget (i.val + (r + 1)) (i.val + r + 1) (by omega) _ _ _ _
    rw [hxb_eq, hstep]
    dsimp only [spliceAt]
    by_cases ht1 : t.val < i.val + r
    · rw [dif_pos ht1, dif_pos ht1]
    · by_cases ht2 : t.val = i.val + r
      · rw [dif_neg ht1, dif_pos ht2, dif_neg ht1, dif_pos ht2]
        exact prod_eq_of_rank_eq U hk₃_eq (fun s _ _ => rfl)
      · rw [dif_neg ht1, dif_neg ht2, dif_neg ht1, dif_neg ht2]; rfl
  have hT4 := compIso_transport U rfl rfl (i := ⟨i.val, hiK₁⟩) (i' := ⟨i.val, hiK₁⟩) rfl
    (x := spliceAt n (K₁ + K₂b) k₃ ij x' (U.prod k₃ (subBlock n (K₁ + K₂b) k₃ ij x'))) (x' := xb)
    (fun t ht _ => congrFun hspl_xb ⟨t, ht⟩)
  -- Glue: LHS -> hT1 -> hT2 -> hnest -> hT3, hT4 -> RHS
  have hOut_eq : spliceAt n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest
        (U.prod K₂b (spliceAt n K₂b k₃ ⟨r, hrK⟩ inner (U.prod k₃ (subBlock n K₂b k₃ ⟨r, hrK⟩ inner)))) =
      spliceAt n K₁ K₂b ⟨i.val, hiK₁⟩
        (spliceAt n (K₁ + K₂b) k₃ ij x' (U.prod k₃ (subBlock n (K₁ + K₂b) k₃ ij x')))
        (U.prod K₂b (subBlock n K₁ K₂b ⟨i.val, hiK₁⟩
          (spliceAt n (K₁ + K₂b) k₃ ij x' (U.prod k₃ (subBlock n (K₁ + K₂b) k₃ ij x'))))) := by
    rw [← hspl_b, spliceAt_xr_eq U k₁ k₂ i x (r + 1) (by omega), hspl_xb]
  have hT2_eq : C.comp (C.eqToHom (congrArg (U.prod K₁) hspl_a))
      (C.comp (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x r (by omega))))
        (U.prodMap K₁ (singleMap
          (x := partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt)
          (y := partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt)
          ⟨i.val, hiK₁⟩
          (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂a (partialTuple U k₂ y r (Nat.le_of_lt hr))).symm)
            (C.comp (evalStep U k₂ y r hr).hom
              (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂b (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂b (partialTuple U k₂ y (r + 1) hr)))))
          (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))])))) =
      C.comp (U.prodMap K₁ (spliceAtMap n K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ (fun _ => C.id _) (U.compIso K₂b k₃ ⟨r, hrK⟩ inner).hom))
        (C.comp (C.eqToHom (congrArg (U.prod K₁) hOut_eq).symm)
          (C.eqToHom (congrArg (U.prod K₁) (hspl_b.trans hOut_eq)))) := by
    rw [← C.comp_assoc (C.eqToHom (congrArg (U.prod K₁) hspl_a)), eqToHom_trans', hT2, eqToHom_trans']
  rw [hT1]
  simp only [C.comp_assoc]
  rw [hT2_eq]
  rw [← C.comp_assoc (U.compIso K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest).hom,
      ← C.comp_assoc (C.comp (U.compIso K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest).hom _),
      C.comp_assoc (U.compIso K₁ (K₂b + k₃) ⟨i.val, hiK₁⟩ xNest).hom]
  rw [hnest]
  rw [hT3, hT4]
  unfold evalStep; dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
  simp only [C.comp_assoc, eqToHom_trans', eqToHom_comp_comp']


private theorem evalRangeIso_spliceAt_stage2 {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) (r : Nat) (hr : r ≤ arity n k₂) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    let K₁ := k₁ + tailRank z (i.val + 1) i.isLt
    let K₂0 := k₂ + tailRank y 0 (by unfold arity; omega)
    let K₂r := k₂ + tailRank y r hr
    let hK0 : K₁ + K₂0 = k₁ + k₂ + tailRank x i.val (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) :=
      tailRank_spliceAt_mid hn k₁ k₂ i x 0 (by unfold arity; omega)
    let hKr : K₁ + K₂r = k₁ + k₂ + tailRank x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) :=
      tailRank_spliceAt_mid hn k₁ k₂ i x r hr
    let hiK₁ : i.val < arity n K₁ := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
    let x0 : Fin (arity n (K₁ + K₂0)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x i.val (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hK0)⟩
    let xr : Fin (arity n (K₁ + K₂r)) → C.Obj :=
      fun j => partialTuple U (k₁ + k₂) x (i.val + r) (by have hi := i.isLt; unfold arity at hi hr ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hKr)⟩
    C.comp (C.eqToHom (prod_eq_of_rank_eq U hK0 (fun j _ _ => rfl)))
      (C.comp (U.compIso K₁ K₂0 ⟨i.val, hiK₁⟩ x0).hom
        (C.comp (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega))))
          (U.prodMap K₁ (singleMap
            (x := partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y r hr)) (i.val + 1) i.isLt)
            (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
            ⟨i.val, hiK₁⟩
            (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
              (C.comp (evalRangeIso U k₂ y 0 r (Nat.zero_le r) hr).hom
                (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                  partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y r hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                  U.prod K₂r (partialTuple U k₂ y r hr)))))
            (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))]))))) =
    C.comp (evalRangeIso U (k₁ + k₂) x i.val (i.val + r) (Nat.le_add_right i.val r) (by have hi := i.isLt; unfold arity at hi hr ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)).hom
      (C.comp (C.eqToHom (prod_eq_of_rank_eq U hKr (fun j _ _ => rfl)))
        (C.comp (U.compIso K₁ K₂r ⟨i.val, hiK₁⟩ xr).hom
          (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x r hr))))) := by
  induction r with
  | zero =>
    intro y z K₁ K₂0 K₂r hK0 hKr hiK₁ x0 xr
    rw [evalRangeIso_eq_self U k₂ y 0 0 rfl (Nat.zero_le 0) hr,
        evalRangeIso_eq_self U (k₁ + k₂) x i.val (i.val + 0) rfl (Nat.le_add_right i.val 0)
          (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)]
    have hsm : U.prodMap K₁ (singleMap
        (x := partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y 0 hr)) (i.val + 1) i.isLt)
        (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
        ⟨i.val, hiK₁⟩
        (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
            U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
          (C.comp (C.eqToHom rfl)
            (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y 0 hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂r (partialTuple U k₂ y 0 hr)))))
        (fun _ _ => rfl)) =
        C.id _ := by
      rw [← U.prod_id K₁]
      congr 1; funext j
      by_cases hj : j = ⟨i.val, hiK₁⟩
      · subst hj; dsimp only [singleMap]; rw [dif_pos rfl]; simp only [eqToHom_trans', eqToHom_self, C.id_comp]
      · dsimp only [singleMap]; rw [dif_neg hj]; rfl
    rw [hsm, C.comp_id, eqToHom_self, C.id_comp]; rfl
  | succ r ih =>
    intro y z K₁ K₂0 K₂s hK0 hKs hiK₁ x0 xs
    have hr_lt : r < arity n k₂ := by omega
    have hr_le : r ≤ arity n k₂ := by omega
    let K₂r := k₂ + tailRank y r hr_le
    have hsplit_y := evalRangeIso_split U k₂ y 0 r (r + 1) (Nat.zero_le r) (by omega) hr
    have hstep_y := evalRangeIso_one_step U k₂ y r (r + 1) rfl (by omega) hr
    have hsplit_x := evalRangeIso_split U (k₁ + k₂) x i.val (i.val + r) (i.val + (r + 1)) (Nat.le_add_right i.val r) (by omega) (by have hi := i.isLt; unfold arity at hi hr ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)
    have hstep_x := evalRangeIso_one_step U (k₁ + k₂) x (i.val + r) (i.val + (r + 1)) (by omega) (by omega) (by have hi := i.isLt; unfold arity at hi hr ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)
    have hsm_split : U.prodMap K₁ (singleMap
        (x := partialTupleAt U k₁ z i (U.prod K₂s (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt)
        (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
        ⟨i.val, hiK₁⟩
        (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
            U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
          (C.comp (evalRangeIso U k₂ y 0 (r + 1) (Nat.zero_le (r + 1)) hr).hom
            (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂s (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂s (partialTuple U k₂ y (r + 1) hr)))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))])) =
        C.comp
          (U.prodMap K₁ (singleMap
            (x := partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y r hr_le)) (i.val + 1) i.isLt)
            (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
            ⟨i.val, hiK₁⟩
            (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
              (C.comp (evalRangeIso U k₂ y 0 r (Nat.zero_le r) hr_le).hom
                (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                  partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y r hr_le)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                  U.prod K₂r (partialTuple U k₂ y r hr_le)))))
            (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))])))
          (U.prodMap K₁ (singleMap
            (x := partialTupleAt U k₁ z i (U.prod K₂s (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt)
            (y := partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y r hr_le)) (i.val + 1) i.isLt)
            ⟨i.val, hiK₁⟩
            (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂r (partialTuple U k₂ y r hr_le)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂r (partialTuple U k₂ y r hr_le)).symm)
              (C.comp (evalStep U k₂ y r hr_lt).hom
                (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                  partialTupleAt U k₁ z i (U.prod K₂s (partialTuple U k₂ y (r + 1) hr)) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                  U.prod K₂s (partialTuple U k₂ y (r + 1) hr)))))
            (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))]))) := by
      rw [← U.prod_comp]
      congr 1; funext j
      by_cases hj : j = ⟨i.val, hiK₁⟩
      · subst hj; dsimp only [singleMap]; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        rw [hsplit_y, hstep_y]
        simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_self, C.id_comp]
      · dsimp only [singleMap]; rw [dif_neg hj, dif_neg hj, dif_neg hj, eqToHom_trans']
    rw [hsm_split]
    rw [← C.comp_assoc (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega)))),
        ← C.comp_assoc (U.compIso K₁ K₂0 ⟨i.val, hiK₁⟩ x0).hom,
        ← C.comp_assoc (C.eqToHom (prod_eq_of_rank_eq U hK0 (fun j _ _ => rfl)))]
    have hih := ih hr_le
    dsimp only at hih
    rw [hih]
    have hnest := compIso_comm_evalStep_nested U k₁ k₂ i x r hr_lt
    dsimp only at hnest
    rw [C.comp_assoc (evalRangeIso U (k₁ + k₂) x i.val (i.val + r) _ _).hom,
        C.comp_assoc (C.eqToHom (prod_eq_of_rank_eq U (tailRank_spliceAt_mid hn k₁ k₂ i x r hr_le) (fun j _ _ => rfl))),
        C.comp_assoc (U.compIso K₁ K₂r ⟨i.val, hiK₁⟩ _).hom]
    rw [hnest]
    rw [hsplit_x, hstep_x]
    simp only [C.comp_assoc, eqToHom_comp_comp']; rfl


private theorem spliceAt_evalObj {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) :
    spliceAt n k₁ k₂ i (fun j => evalObj U (x j)) (evalObj U (strictProd hn k₂ (subBlock n k₁ k₂ i x))) =
    fun j => evalObj U (spliceAt n k₁ k₂ i x (strictProd hn k₂ (subBlock n k₁ k₂ i x)) j) := by
  funext j; dsimp only [spliceAt]
  by_cases h1 : j.val < i.val
  · rw [dif_pos h1, dif_pos h1]
  · by_cases h2 : j.val = i.val
    · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
    · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]

private theorem tailRank_full {C : SmallCat} {n : Nat} {k : Nat}
    (x : Fin (arity n k) → StrictObj C n) :
    tailRank x (arity n k) (Nat.le_refl _) = 0 := by
  unfold tailRank; simp [Nat.sub_self, finNatSlice]

private theorem partialTuple_full {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n)
    (j : Nat) (hj1 : j < arity n k) (hj2 : j < arity n (k + tailRank x (arity n k) (Nat.le_refl _))) :
    partialTuple U k x (arity n k) (Nat.le_refl _) ⟨j, hj2⟩ = evalObj U (x ⟨j, hj1⟩) := by
  simp only [partialTuple, partialList]
  have hlen : (List.ofFn (fun t : Fin (arity n k) => evalObj U (x ⟨t.val, t.isLt⟩))).length = arity n k :=
    List.length_ofFn
  rw [List.getElem_append_left (by rw [hlen]; exact hj1), List.getElem_ofFn]

private theorem partialTuple_zero_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k : Nat) (x : Fin (arity n k) → StrictObj C n) :
    U.prod (k + tailRank x 0 (Nat.zero_le _)) (partialTuple U k x 0 (Nat.zero_le _)) =
      evalObj U (strictProd hn k x) := by
  apply prod_eq_of_rank_eq U (strictRank_strictProd hn k x).symm
  intro j hj1 hj2
  simp only [partialTuple, partialList, strictTuple, strictProd]
  have hnil : List.ofFn (fun t : Fin 0 => evalObj U (x ⟨t.val, by omega⟩)) = [] := List.ofFn_zero
  simp only [hnil, List.nil_append, Nat.sub_zero]

private theorem evalFlattenIso_comp {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → StrictObj C n) :
    let y := subBlock n k₁ k₂ i x
    let z := spliceAt n k₁ k₂ i x (strictProd hn k₂ y)
    C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x)))
      (C.comp (evalFlattenIso U k₁ z).hom
        (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x)))
          (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ y).hom)))) =
    C.comp (evalFlattenIso U (k₁ + k₂) x).hom
      (U.compIso k₁ k₂ i (fun j => evalObj U (x j))).hom := by
  intro y z
  let V := U.prod k₂ (fun t => evalObj U (y t))
  let g : C.Hom V (evalObj U (z i)) :=
    C.comp (C.eqToHom (by dsimp only [z, spliceAt]; rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl] :
      evalObj U (strictProd hn k₂ y) = evalObj U (z i))) (evalFlattenIso U k₂ y).hom
  have hkz : k₁ = k₁ + tailRank z (arity n k₁) (Nat.le_refl _) := by rw [tailRank_full, Nat.add_zero]
  have hkx : k₁ + k₂ = k₁ + k₂ + tailRank x (arity n (k₁ + k₂)) (Nat.le_refl _) := by rw [tailRank_full, Nat.add_zero]
  have hfull_x : arity n k₁ + k₂ * (n - 1) = arity n (k₁ + k₂) := by unfold arity; rw [Nat.add_mul]; omega
  have hget_x : ∀ (c₁ c₂ : Nat) (_ : c₁ = c₂) (p1 : c₁ ≤ arity n (k₁ + k₂)) (p2 : c₂ ≤ arity n (k₁ + k₂))
      (j : Nat) (q1 : j < arity n (k₁ + k₂ + tailRank x c₁ p1)) (q2 : j < arity n (k₁ + k₂ + tailRank x c₂ p2)),
      partialTuple U (k₁ + k₂) x c₁ p1 ⟨j, q1⟩ = partialTuple U (k₁ + k₂) x c₂ p2 ⟨j, q2⟩ := by
    intro c₁ c₂ hc _ _ _ _ _; subst hc; rfl
  have hpa_end : ∀ (j : Nat) (h1 : j < arity n k₁) (h2 : j < arity n (k₁ + tailRank z (arity n k₁) (Nat.le_refl _))),
      spliceAt n k₁ k₂ i (fun m => evalObj U (x m)) V ⟨j, h1⟩ =
      partialTupleAt U k₁ z i V (arity n k₁) (Nat.le_refl _) ⟨j, h2⟩ := by
    intro j h1 h2
    have hpa := congrFun (partialTupleAt_spliceAt_eq U k₁ k₂ i x (arity n k₁) i.isLt (Nat.le_refl _)) ⟨j, h2⟩
    rw [hpa]; dsimp only [spliceAt]
    by_cases hj1 : j < i.val
    · rw [dif_pos hj1, dif_pos hj1]
      have hlt_j : j < arity n (k₁ + k₂) := Nat.lt_of_lt_of_le (by have := i.isLt; omega) (arity_mono (Nat.le_add_right k₁ k₂))
      rw [hget_x _ _ hfull_x _ _ j _ (by rw [← hkx]; exact hlt_j)]
      exact (partialTuple_full U (k₁ + k₂) x j hlt_j _).symm
    · by_cases hj2 : j = i.val
      · rw [dif_neg hj1, dif_pos hj2, dif_neg hj1, dif_pos hj2]
        dsimp only [V]; congr 1; funext t; dsimp only [y, subBlock]
        have hlt_it : i.val + t.val < arity n (k₁ + k₂) := by
          have hi := i.isLt; have ht := t.isLt; unfold arity at hi ht ⊢; rw [Nat.add_mul]; omega
        rw [hget_x _ _ hfull_x _ _ (i.val + t.val) _ (by rw [← hkx]; exact hlt_it)]
        exact (partialTuple_full U (k₁ + k₂) x (i.val + t.val) hlt_it _).symm
      · rw [dif_neg hj1, dif_neg hj2, dif_neg hj1, dif_neg hj2]
        have hlt_j : j + k₂ * (n - 1) < arity n (k₁ + k₂) := by unfold arity at h1 ⊢; rw [Nat.add_mul]; omega
        rw [hget_x _ _ hfull_x _ _ (j + k₂ * (n - 1)) _ (by rw [← hkx]; exact hlt_j)]
        exact (partialTuple_full U (k₁ + k₂) x (j + k₂ * (n - 1)) hlt_j _).symm
  -- Step 0: Convert U.prodMap k₁ (spliceAtMap ...) to singleMapAt U k₁ z i V g (arity n k₁)
  have hS0 : C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x)))
      (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ y).hom)) =
      C.comp (C.eqToHom (prod_eq_of_rank_eq U hkz (fun j h1 h2 => (partialTuple_full U k₁ z j h1 h2).symm)).symm)
        (C.comp (singleMapAt U k₁ z i V g (arity n k₁) i.isLt (Nat.le_refl _))
          (C.eqToHom (prod_eq_of_rank_eq U hkz hpa_end))) := by
    have hpm := prodMap_congr_eqToHom U hkz hpa_end
      (fun j h1 h2 => by
        rw [partialTuple_full U k₁ z j h1 h2]
        exact congrFun (spliceAt_evalObj U k₁ k₂ i x) ⟨j, h1⟩)
      (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ y).hom)
      (singleMap
        (x := partialTupleAt U k₁ z i V (arity n k₁) (Nat.le_refl _))
        (y := partialTuple U k₁ z (arity n k₁) (Nat.le_refl _))
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k₁ z i (arity n k₁) i.isLt (Nat.le_refl _) (Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _)))).symm)
          (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl]))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))
      (by
        intro j h1 h2
        by_cases hj1 : j < i.val
        · have hjne : (⟨j, h2⟩ : Fin (arity n (k₁ + tailRank z (arity n k₁) (Nat.le_refl _)))) ≠
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [spliceAtMap_lt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj1, C.id_comp, eqToHom_trans']
          dsimp only [singleMap]; rw [dif_neg hjne, eqToHom_trans', eqToHom_trans']
        · by_cases hj2 : j = i.val
          · subst hj2
            rw [spliceAtMap_eq3 n k₁ k₂ i _ _ ⟨i.val, h1⟩ rfl]
            simp only [singleMap, ↓reduceDIte, g, C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
          · have hjgt : i.val < j := by omega
            have hjne : (⟨j, h2⟩ : Fin (arity n (k₁ + tailRank z (arity n k₁) (Nat.le_refl _)))) ≠
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            rw [spliceAtMap_gt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hjgt, C.id_comp, eqToHom_trans']
            dsimp only [singleMap]; rw [dif_neg hjne, eqToHom_trans', eqToHom_trans'])
    rw [hpm]; unfold singleMapAt
    simp only [eqToHom_comp_comp']
  -- Unfold evalFlattenIso and split evalRangeIso U k₁ z at i.val and i.val + 1
  rw [hS0]
  unfold evalFlattenIso; dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
  have hsplit_z1 := evalRangeIso_split U k₁ z 0 i.val (arity n k₁) (Nat.zero_le _) (by have := i.isLt; omega) (Nat.le_refl _)
  have hsplit_z2 := evalRangeIso_split U k₁ z i.val (i.val + 1) (arity n k₁) (by omega) i.isLt (Nat.le_refl _)
  have hstep_z := evalRangeIso_one_step U k₁ z i.val (i.val + 1) rfl (by omega) i.isLt
  rw [hsplit_z1, hsplit_z2, hstep_z]
  simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_self, C.id_comp]
  -- Stage 1a
  have hS1a := evalRangeIso_comm_singleMapAt U k₁ z i V g (i.val + 1) (Nat.lt_succ_self _) (arity n k₁) i.isLt (Nat.le_refl _)
  let K₁ := k₁ + tailRank z (i.val + 1) i.isLt
  let K₂0 := k₂ + tailRank y 0 (by unfold arity; omega)
  let K₂e := k₂ + tailRank y (arity n k₂) (Nat.le_refl _)
  let hiK₁ : i.val < arity n K₁ := Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))
  have hK₂0_eq : strictRank (z i) = K₂0 := by
    have : z i = strictProd hn k₂ y := by dsimp only [z, spliceAt]; rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl]
    rw [this, strictRank_strictProd]
  have hzi_eq : partialTuple U k₁ z (i.val + 1) i.isLt =
      partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt := by
    funext j; dsimp only [partialTupleAt]
    by_cases hj : j.val = i.val
    · rw [if_pos hj]
      have hzi : z i = strictProd hn k₂ y := by dsimp only [z, spliceAt]; rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl]
      have hpf : partialTuple U k₁ z (i.val + 1) i.isLt j = evalObj U (z i) := by
        simp only [partialTuple, partialList]
        have hlen : (List.ofFn (fun s : Fin (i.val + 1) => evalObj U (z ⟨s.val, by have := i.isLt; omega⟩))).length = i.val + 1 := List.length_ofFn
        rw [List.getElem_append_left (by rw [hlen]; omega), List.getElem_ofFn]
        congr 2; exact Fin.ext hj
      rw [hpf, hzi]
      exact (partialTuple_zero_eq U k₂ y).symm
    · rw [if_neg hj]
  have hS3_eq : U.prod (k₁ + tailRank z i.val (by have := i.isLt; omega)) (partialTuple U k₁ z i.val (by have := i.isLt; omega)) =
      U.prod (k₁ + k₂ + tailRank x i.val (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega))
        (partialTuple U (k₁ + k₂) x i.val (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)) :=
    prod_eq_of_rank_eq U (tailRank_spliceAt_le hn k₁ k₂ i x i.val (Nat.le_refl _)) (fun j h1' h2' => by
      simp only [partialTuple]
      have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (p1 : idx < L₁.length) (p2 : idx < L₂.length),
          L₁[idx]'p1 = L₂[idx]'p2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
      exact hget _ _ (partialList_spliceAt_le U k₁ k₂ i x i.val (Nat.le_refl _)) j _ _)
  have hStepZ_tr : (evalStep U k₁ z i.val i.isLt).hom =
      C.comp (C.eqToHom hS3_eq.symm)
        (C.comp (C.eqToHom (prod_eq_of_rank_eq U (tailRank_spliceAt_mid hn k₁ k₂ i x 0 (by unfold arity; omega)) (fun j _ _ => rfl)))
          (C.comp (U.compIso K₁ K₂0 ⟨i.val, hiK₁⟩ (fun j => partialTuple U (k₁ + k₂) x i.val (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (tailRank_spliceAt_mid hn k₁ k₂ i x 0 (by unfold arity; omega)))⟩)).hom
            (C.eqToHom (congrArg (U.prod K₁) (hzi_eq.trans (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega))))))) := by
    unfold evalStep; dsimp only [SmallCat.isoTrans, SmallCat.eqToIso]
    have htr := compIso_transport U rfl hK₂0_eq (i := ⟨i.val, hiK₁⟩) (i' := ⟨i.val, hiK₁⟩) rfl
      (x := fun j => partialTuple U k₁ z i.val (by have := i.isLt; omega) ⟨j.val, by have h1 := tailRank_step z i.val i.isLt; have h2 : strictRank (z ⟨i.val, i.isLt⟩) = K₂0 := hK₂0_eq; exact Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (by dsimp only [K₁] at *; omega))⟩)
      (x' := fun j => partialTuple U (k₁ + k₂) x i.val (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (tailRank_spliceAt_mid hn k₁ k₂ i x 0 (by unfold arity; omega)))⟩)
      (fun j h1 h2 => by
        simp only [partialTuple]
        have hget : ∀ (L₁ L₂ : List C.Obj) (_hL : L₁ = L₂) (idx : Nat) (p1 : idx < L₁.length) (p2 : idx < L₂.length),
            L₁[idx]'p1 = L₂[idx]'p2 := by intro L₁ L₂ _ _ _ _; subst_vars; rfl
        exact hget _ _ (partialList_spliceAt_le U k₁ k₂ i x i.val (Nat.le_refl _)) j _ _)
    rw [htr]
    simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
  have hK₂e_eq : K₂e = k₂ := by dsimp only [K₂e]; rw [tailRank_full, Nat.add_zero]
  have hV_eq : partialTupleAt U k₁ z i V (i.val + 1) i.isLt =
      partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt := by
    funext j; dsimp only [partialTupleAt]
    by_cases hj : j.val = i.val
    · rw [if_pos hj, if_pos hj]
      exact prod_eq_of_rank_eq U hK₂e_eq.symm (fun t h1 h2 => (partialTuple_full U k₂ y t h1 h2).symm)
    · rw [if_neg hj, if_neg hj]
  have hSm2 : C.comp (C.eqToHom (congrArg (U.prod K₁) hzi_eq))
      (singleMapAt U k₁ z i V g (i.val + 1) (Nat.lt_succ_self _) i.isLt) =
      C.comp (U.prodMap K₁ (singleMap
          (x := partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt)
          (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
          ⟨i.val, hiK₁⟩
          (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
            (C.comp (evalRangeIso U k₂ y 0 (arity n k₂) (Nat.zero_le _) (Nat.le_refl _)).hom
              (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))))))
          (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))])))
        (C.eqToHom (congrArg (U.prod K₁) hV_eq)) := by
    unfold singleMapAt
    have hpm := prodMap_congr_eqToHom U (k₁ := K₁) (k₂ := K₁) rfl
      (fun j h1 _ => congrFun hV_eq ⟨j, h1⟩)
      (fun j h1 _ => congrFun hzi_eq ⟨j, h1⟩)
      (singleMap
        (x := partialTupleAt U k₁ z i V (i.val + 1) i.isLt)
        (y := partialTuple U k₁ z (i.val + 1) i.isLt)
        ⟨i.val, hiK₁⟩
        (C.comp (C.eqToHom (partialTuple_at_lt U k₁ z i (i.val + 1) (Nat.lt_succ_self _) i.isLt hiK₁).symm)
          (C.comp g (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl]))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h))]))
      (singleMap
        (x := partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt)
        (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
        ⟨i.val, hiK₁⟩
        (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
            partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
            U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
          (C.comp (evalRangeIso U k₂ y 0 (arity n k₂) (Nat.zero_le _) (Nat.le_refl _)).hom
            (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
              partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
              U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))))))
        (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))]))
      (by
        intro j h1 _
        by_cases hj : j = i.val
        · subst hj
          simp only [singleMap, ↓reduceDIte, g, evalFlattenIso, SmallCat.isoTrans, SmallCat.eqToIso, C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
        · have hjne : (⟨j, h1⟩ : Fin (arity n K₁)) ≠ ⟨i.val, hiK₁⟩ := fun h => hj (congrArg Fin.val h)
          dsimp only [singleMap]; rw [dif_neg hjne, dif_neg hjne, eqToHom_trans', eqToHom_trans'])
    rw [hpm]; simp only [eqToHom_comp_comp', eqToHom_self, C.id_comp]
  -- Middle block: evalStep_z ∘ evalRangeIso_z(i+1..end) ∘ singleMapAt(end)
  have hMid : C.comp (evalStep U k₁ z i.val i.isLt).hom
      (C.comp (evalRangeIso U k₁ z (i.val + 1) (arity n k₁) i.isLt (Nat.le_refl _)).hom
        (singleMapAt U k₁ z i V g (arity n k₁) i.isLt (Nat.le_refl _))) =
      C.comp (C.eqToHom hS3_eq.symm)
        (C.comp (evalRangeIso U (k₁ + k₂) x i.val (arity n (k₁ + k₂)) (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) (Nat.le_refl _)).hom
          (C.comp (C.eqToHom (prod_eq_of_rank_eq U hkx (fun j h1 h2 => (partialTuple_full U (k₁ + k₂) x j h1 h2).symm)))
            (C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x j))).hom
              (C.eqToHom (prod_eq_of_rank_eq U hkz hpa_end).symm)))) := by
    rw [hS1a, hStepZ_tr]
    simp only [C.comp_assoc]
    have h1 : C.comp (C.eqToHom (congrArg (U.prod K₁) (hzi_eq.trans (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega)))))
        (singleMapAt U k₁ z i V g (i.val + 1) (Nat.lt_succ_self _) i.isLt) =
        C.comp (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega))))
          (C.comp (U.prodMap K₁ (singleMap
            (x := partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt)
            (y := partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt)
            ⟨i.val, hiK₁⟩
            (C.comp (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                partialTupleAt U k₁ z i (U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                U.prod K₂0 (partialTuple U k₂ y 0 (Nat.zero_le _))).symm)
              (C.comp (evalRangeIso U k₂ y 0 (arity n k₂) (Nat.zero_le _) (Nat.le_refl _)).hom
                (C.eqToHom (by dsimp only [partialTupleAt]; rw [if_pos rfl] :
                  partialTupleAt U k₁ z i (U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))) (i.val + 1) i.isLt ⟨i.val, hiK₁⟩ =
                  U.prod K₂e (partialTuple U k₂ y (arity n k₂) (Nat.le_refl _))))))
            (fun j hj => by dsimp only [partialTupleAt]; rw [if_neg (fun h => hj (Fin.ext h)), if_neg (fun h => hj (Fin.ext h))])))
          (C.eqToHom (congrArg (U.prod K₁) hV_eq))) := by
      rw [← eqToHom_trans' (congrArg (U.prod K₁) hzi_eq) (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega))),
          C.comp_assoc, hSm2]
    rw [← C.comp_assoc (C.eqToHom (congrArg (U.prod K₁) (hzi_eq.trans (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega)))))
        (singleMapAt U k₁ z i V g (i.val + 1) (Nat.lt_succ_self _) i.isLt), h1]
    simp only [C.comp_assoc]
    have hS2 := evalRangeIso_spliceAt_stage2 U k₁ k₂ i x (arity n k₂) (Nat.le_refl _)
    dsimp only at hS2
    rw [← C.comp_assoc (C.eqToHom (congrArg (U.prod K₁) (spliceAt_xr_eq U k₁ k₂ i x 0 (by unfold arity; omega)))) (U.prodMap K₁ _),
        ← C.comp_assoc (U.compIso K₁ K₂0 ⟨i.val, hiK₁⟩ _).hom (C.comp (C.eqToHom _) (U.prodMap K₁ _)),
        ← C.comp_assoc (C.eqToHom (prod_eq_of_rank_eq U (tailRank_spliceAt_mid hn k₁ k₂ i x 0 (by unfold arity; omega)) (fun j _ _ => rfl)))
          (C.comp (U.compIso K₁ K₂0 ⟨i.val, hiK₁⟩ _).hom _)]
    rw [hS2]
    have hS1b := evalRangeIsoAt_comm_compIso U k₁ k₂ i x (arity n k₁) i.isLt (Nat.le_refl _)
    dsimp only at hS1b
    have ha'_eq : i.val + arity n k₂ = i.val + 1 + k₂ * (n - 1) := by unfold arity; omega
    have htr_e := compIso_transport U rfl hK₂e_eq (i := ⟨i.val, hiK₁⟩) (i' := ⟨i.val, hiK₁⟩) rfl
      (x := fun j => partialTuple U (k₁ + k₂) x (i.val + arity n k₂) (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (tailRank_spliceAt_mid hn k₁ k₂ i x (arity n k₂) (Nat.le_refl _)))⟩)
      (x' := fun j => partialTuple U (k₁ + k₂) x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)
        ⟨j.val, by have hgt := tailRank_spliceAt_gt hn k₁ k₂ i x (i.val + 1) (Nat.le_refl _) i.isLt (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega); exact Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (by dsimp only [K₁, z, y] at hgt ⊢; omega))⟩)
      (fun j _ _ => hget_x _ _ ha'_eq _ _ j _ _)
    rw [htr_e]
    simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans']
    have hha'_obj : U.prod (k₁ + k₂ + tailRank x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega))
          (partialTuple U (k₁ + k₂) x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)) =
        U.prod (k₁ + k₂ + tailRank x (i.val + arity n k₂) (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega))
          (partialTuple U (k₁ + k₂) x (i.val + arity n k₂) (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega)) := by
      have h : ∀ (a₁ a₂ : Nat) (_ : a₁ = a₂) (p1 : a₁ ≤ arity n (k₁ + k₂)) (p2 : a₂ ≤ arity n (k₁ + k₂)),
          U.prod (k₁ + k₂ + tailRank x a₁ p1) (partialTuple U (k₁ + k₂) x a₁ p1) =
          U.prod (k₁ + k₂ + tailRank x a₂ p2) (partialTuple U (k₁ + k₂) x a₂ p2) := by
        intro a₁ a₂ ha _ _; subst ha; rfl
      exact h _ _ ha'_eq.symm _ _
    have hka_s1b : K₁ + k₂ = k₁ + k₂ + tailRank x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega) := by
      have hgt := tailRank_spliceAt_gt hn k₁ k₂ i x (i.val + 1) (Nat.le_refl _) i.isLt (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)
      dsimp only [K₁, z, y] at hgt ⊢; omega
    have hka_obj : U.prod (K₁ + k₂)
          (fun j => partialTuple U (k₁ + k₂) x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)
            ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) hka_s1b)⟩) =
        U.prod (k₁ + k₂ + tailRank x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega))
          (partialTuple U (k₁ + k₂) x (i.val + 1 + k₂ * (n - 1)) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)) :=
      prod_eq_of_rank_eq U hka_s1b (fun _ _ _ => rfl)
    rw [← eqToHom_comp_comp' hha'_obj hka_obj]
    rw [hS1b]
    have htr_b := compIso_transport U hkz.symm rfl
      (i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (arity_mono (Nat.le_add_right k₁ _))⟩) (i' := i) rfl
      (x := fun j => partialTuple U (k₁ + k₂) x (arity n k₁ + k₂ * (n - 1)) (by unfold arity; rw [Nat.add_mul]; omega)
        ⟨j.val, by have hgt := tailRank_spliceAt_gt hn k₁ k₂ i x (arity n k₁) i.isLt (Nat.le_refl _) (by unfold arity; rw [Nat.add_mul]; omega); exact Nat.lt_of_lt_of_eq j.isLt (congrArg (arity n) (by dsimp only [z, y] at hgt ⊢; omega))⟩)
      (x' := fun j => evalObj U (x j))
      (fun j h1 h2 => by
        rw [hget_x _ _ hfull_x _ _ j _ (by rw [← hkx]; exact h2)]
        exact partialTuple_full U (k₁ + k₂) x j h2 _)
    rw [htr_b]
    have hsplit_x2 := evalRangeIso_split U (k₁ + k₂) x i.val (i.val + arity n k₂) (arity n (k₁ + k₂))
      (Nat.le_add_right _ _) (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) (Nat.le_refl _)
    have hrange_eq : (evalRangeIso U (k₁ + k₂) x (i.val + 1 + k₂ * (n - 1)) (arity n k₁ + k₂ * (n - 1))
          (by have := i.isLt; omega) (by unfold arity; rw [Nat.add_mul]; omega)).hom =
        C.comp (C.eqToHom (by
            have h : ∀ (a₁ a₂ : Nat) (_ : a₁ = a₂) (p1 : a₁ ≤ arity n (k₁ + k₂)) (p2 : a₂ ≤ arity n (k₁ + k₂)),
                U.prod (k₁ + k₂ + tailRank x a₁ p1) (partialTuple U (k₁ + k₂) x a₁ p1) =
                U.prod (k₁ + k₂ + tailRank x a₂ p2) (partialTuple U (k₁ + k₂) x a₂ p2) := by
              intro a₁ a₂ ha _ _; subst ha; rfl
            exact h _ _ ha'_eq _ _))
          (C.comp (evalRangeIso U (k₁ + k₂) x (i.val + arity n k₂) (arity n (k₁ + k₂))
              (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) (Nat.le_refl _)).hom
            (C.eqToHom (by
              have h : ∀ (b₁ b₂ : Nat) (_ : b₁ = b₂) (p1 : b₁ ≤ arity n (k₁ + k₂)) (p2 : b₂ ≤ arity n (k₁ + k₂)),
                  U.prod (k₁ + k₂ + tailRank x b₁ p1) (partialTuple U (k₁ + k₂) x b₁ p1) =
                  U.prod (k₁ + k₂ + tailRank x b₂ p2) (partialTuple U (k₁ + k₂) x b₂ p2) := by
                intro b₁ b₂ hb _ _; subst hb; rfl
              exact h _ _ hfull_x _ _))) := by
      have hgen : ∀ (a₁ a₂ b₁ b₂ : Nat) (ha : a₁ = a₂) (hb : b₁ = b₂) (hab1 : a₁ ≤ b₁) (hb1 : b₁ ≤ arity n (k₁ + k₂))
          (hab2 : a₂ ≤ b₂) (hb2 : b₂ ≤ arity n (k₁ + k₂)),
          (evalRangeIso U (k₁ + k₂) x a₁ b₁ hab1 hb1).hom =
            C.comp (C.eqToHom (by subst ha; rfl))
              (C.comp (evalRangeIso U (k₁ + k₂) x a₂ b₂ hab2 hb2).hom
                (C.eqToHom (by subst hb; rfl))) := by
        intro a₁ a₂ b₁ b₂ ha hb _ _ _ _; subst ha; subst hb; simp only [eqToHom_self, C.id_comp, C.comp_id]
      exact hgen _ _ _ _ ha'_eq.symm hfull_x _ _ _ _
    rw [hrange_eq, hsplit_x2]
    simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_trans', eqToHom_self, C.id_comp]
  -- Final assembly: Stage 3 + hMid + evalRangeIso_split
  have hS3 := evalRangeIso_spliceAt_stage3 U k₁ k₂ i x i.val (Nat.le_refl _)
  dsimp only at hS3
  have hsplit_x1 := evalRangeIso_split U (k₁ + k₂) x 0 i.val (arity n (k₁ + k₂))
    (Nat.zero_le _) (by have hi := i.isLt; unfold arity at hi ⊢; have := Nat.add_mul k₁ k₂ (n - 1); omega) (Nat.le_refl _)
  rw [← C.comp_assoc (evalRangeIso U k₁ z (i.val + 1) (arity n k₁) i.isLt (Nat.le_refl _)).hom
      (singleMapAt U k₁ z i V g (arity n k₁) i.isLt (Nat.le_refl _)),
      ← C.comp_assoc (evalStep U k₁ z i.val i.isLt).hom
        (C.comp (evalRangeIso U k₁ z (i.val + 1) (arity n k₁) i.isLt (Nat.le_refl _)).hom
          (singleMapAt U k₁ z i V g (arity n k₁) i.isLt (Nat.le_refl _)))]
  rw [hMid]
  have hS3_left : C.comp (C.eqToHom (by
      exact (partialTuple_zero_eq U k₁ z).trans ((congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x)).trans (partialTuple_zero_eq U (k₁ + k₂) x).symm) :
      U.prod (k₁ + tailRank z 0 (Nat.zero_le _)) (partialTuple U k₁ z 0 (Nat.zero_le _)) =
      U.prod (k₁ + k₂ + tailRank x 0 (Nat.zero_le _)) (partialTuple U (k₁ + k₂) x 0 (Nat.zero_le _))))
      (evalRangeIso U k₁ z 0 i.val (Nat.zero_le _) (by have := i.isLt; omega)).hom =
      C.comp (evalRangeIso U (k₁ + k₂) x 0 i.val (Nat.zero_le _) (by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega)).hom
        (C.eqToHom hS3_eq) := hS3
  have hBot_x := partialTuple_zero_eq U (k₁ + k₂) x
  have hTop_split : C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x)))
      (C.eqToHom (partialTuple_zero_eq U k₁ z)) =
      C.comp (C.eqToHom hBot_x)
        (C.eqToHom ((partialTuple_zero_eq U k₁ z).trans ((congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x)).trans hBot_x.symm))) := by
    rw [eqToHom_trans', eqToHom_trans']
  rw [← eqToHom_trans' (partialTuple_zero_eq U k₁ z) (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x)),
      hTop_split, C.comp_assoc]
  rw [← C.comp_assoc (C.eqToHom _) (evalRangeIso U k₁ z 0 i.val (Nat.zero_le _) (by have := i.isLt; omega)).hom]
  rw [hS3_left]
  simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_self, C.id_comp]
  rw [← C.comp_assoc (evalRangeIso U (k₁ + k₂) x 0 i.val _ _).hom, ← hsplit_x1]
  congr 1; congr 1; congr 1
  have hce : C.comp (C.eqToHom (prod_eq_of_rank_eq U hkz hpa_end).symm)
      (C.eqToHom (prod_eq_of_rank_eq U hkz hpa_end)) = C.id _ := by
    rw [eqToHom_trans', eqToHom_self]
  exact (congrArg (C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x j))).hom) hce).trans (C.comp_id _)

private def toStrictIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {A B : StrictObj C n}
    (e : C.Iso (evalObj U A) (evalObj U B)) : (strictCat U).Iso A B :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

private theorem strictProdMap_of_eqToHom {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) {k : Nat} {x y : Fin (arity n k) → StrictObj C n}
    (f : ∀ j : Fin (arity n k), C.Hom (evalObj U (x j)) (evalObj U (y j)))
    (hobj : ∀ j, x j = y j)
    (hf : ∀ j, f j = C.eqToHom (congrArg (evalObj U) (hobj j))) :
    C.comp (evalFlattenIso U k y).hom
      (C.comp (U.prodMap k f) (evalFlattenIso U k x).inv) =
    C.eqToHom (congrArg (evalObj U) (congrArg (strictProd hn k) (funext hobj))) := by
  have hxy : x = y := funext hobj
  subst hxy
  have hf' : f = fun j => C.id (evalObj U (x j)) := by
    funext j; rw [hf j, eqToHom_self]
  rw [hf', U.prod_id, C.id_comp, (evalFlattenIso U k x).inv_hom, eqToHom_self]

private theorem spliceAt_eq_of_eq {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) {A B : α} (hAB : A = B) (j : Fin (arity n k₁)) :
    spliceAt n k₁ k₂ i x A j = spliceAt n k₁ k₂ i x B j := by
  subst hAB; rfl

private theorem spliceAtMap_id_eqToHom {D : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → D.Obj) {A B : D.Obj} (hAB : A = B) (j : Fin (arity n k₁)) :
    spliceAtMap (C := D) n k₁ k₂ i (fun m => D.id (x m)) (D.eqToHom hAB) j =
      D.eqToHom (spliceAt_eq_of_eq n k₁ k₂ i x hAB j) := by
  subst hAB
  by_cases h1 : j.val < i.val
  · rw [spliceAtMap_lt3 (C := D) n k₁ k₂ i _ _ j h1]
    simp only [D.id_comp, eqToHom_trans', eqToHom_self]
  · by_cases h2 : j.val = i.val
    · rw [spliceAtMap_eq3 (C := D) n k₁ k₂ i _ _ j h2]
      simp only [D.id_comp, eqToHom_trans', eqToHom_self]
    · rw [spliceAtMap_gt3 (C := D) n k₁ k₂ i _ _ j (by omega)]
      simp only [D.id_comp, eqToHom_trans', eqToHom_self]

private theorem eqToHom_sandwich1 {C : SmallCat}
    {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ : C.Obj}
    (hB₁ : B₃ = B₄) (hB₂ : B₂ = B₃) (hB₃ : B₁ = B₂) (hB₄ : B₀ = B₁)
    (hA₁ : A₄ = A₃) (hA₂ : A₃ = A₂) (hA₃ : A₂ = A₁) (hA₄ : A₁ = A₀)
    (hB : B₀ = B₄) (hA : A₄ = A₀) (m : C.Hom A₀ B₀) :
    C.comp (C.eqToHom hB₁)
      (C.comp (C.comp (C.comp (C.eqToHom hB₂) (C.comp (C.id B₂) (C.eqToHom hB₃)))
        (C.comp (C.comp (C.eqToHom hB₄) (C.comp m (C.eqToHom hA₄)))
          (C.comp (C.eqToHom hA₃) (C.comp (C.id A₂) (C.eqToHom hA₂)))))
        (C.eqToHom hA₁)) =
    C.comp (C.eqToHom hB) (C.comp m (C.eqToHom hA)) := by
  subst hB₁; subst hB₂; subst hB₃; subst hB₄
  subst hA₁; subst hA₂; subst hA₃; subst hA₄
  simp only [eqToHom_self, C.id_comp, C.comp_id]

private theorem eqToHom_sandwich3 {C : SmallCat}
    {A₀ A₁ A₂ B₁ B₂ C₁ C₂ D₀ D₁ D₂ : C.Obj}
    (hD₁ : D₁ = D₂) (hD₀ : D₀ = D₁)
    (hC₂ : C₂ = C₁) (hC₁ : C₁ = C₂)
    (hB₂ : B₂ = B₁) (hB₁ : B₁ = B₂)
    (hA₁ : A₁ = A₂) (hA₀ : A₀ = A₁)
    (hB : D₀ = D₂) (hA : A₀ = A₂)
    (m₁ : C.Hom C₁ D₀) (m₂ : C.Hom B₁ C₁) (m₃ : C.Hom A₂ B₁) :
    C.comp (C.eqToHom hD₁)
      (C.comp (C.comp (C.comp (C.eqToHom hD₀) (C.comp m₁ (C.eqToHom hC₂)))
        (C.comp (C.comp (C.eqToHom hC₁) (C.comp m₂ (C.eqToHom hB₂)))
          (C.comp (C.eqToHom hB₁) (C.comp m₃ (C.eqToHom hA₁)))))
        (C.eqToHom hA₀)) =
    C.comp (C.eqToHom hB) (C.comp (C.comp m₁ (C.comp m₂ m₃)) (C.eqToHom hA)) := by
  subst hD₁; subst hD₀; subst hC₂; subst hB₂; subst hA₁; subst hA₀
  simp only [eqToHom_self, C.id_comp, C.comp_id]

private def strictUnbiased {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) : UnbiasedNAryCat (strictCat U) n hn where
  prod k x := strictProd hn k x
  prodMap k {x y} f :=
    C.comp (evalFlattenIso U k y).hom (C.comp (U.prodMap k f) (evalFlattenIso U k x).inv)
  prod_id k x := by
    let x' : Fin (arity n k) → StrictObj C n := x
    change C.comp (evalFlattenIso U k x').hom
      (C.comp (U.prodMap k (fun j => C.id (evalObj U (x' j)))) (evalFlattenIso U k x').inv) = C.id _
    rw [U.prod_id, C.id_comp, (evalFlattenIso U k x').inv_hom]
  prod_comp k {x y z} g f := by
    let x' : Fin (arity n k) → StrictObj C n := x
    let y' : Fin (arity n k) → StrictObj C n := y
    let z' : Fin (arity n k) → StrictObj C n := z
    let g' : ∀ j, C.Hom (evalObj U (y' j)) (evalObj U (z' j)) := g
    let f' : ∀ j, C.Hom (evalObj U (x' j)) (evalObj U (y' j)) := f
    change C.comp (evalFlattenIso U k z').hom
        (C.comp (U.prodMap k (fun j => C.comp (g' j) (f' j))) (evalFlattenIso U k x').inv) =
      C.comp (C.comp (evalFlattenIso U k z').hom (C.comp (U.prodMap k g') (evalFlattenIso U k y').inv))
        (C.comp (evalFlattenIso U k y').hom (C.comp (U.prodMap k f') (evalFlattenIso U k x').inv))
    rw [U.prod_comp]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (evalFlattenIso U k y').inv (evalFlattenIso U k y').hom,
        (evalFlattenIso U k y').hom_inv, C.id_comp]
  unitIso A := (strictCat U).eqToIso (strictProd_zero hn A)
  unit_nat {A B} f := by
    let A' : StrictObj C n := A
    let B' : StrictObj C n := B
    let f' : C.Hom (evalObj U A') (evalObj U B') := f
    have h1 := strictCat_eqToHom U (strictProd_zero hn B')
    have h2 := strictCat_eqToHom U (strictProd_zero hn A')
    have hbody : C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn B')))
        (C.comp (evalFlattenIso U 0 (fun _ => B')).hom
          (C.comp (U.prodMap 0 (fun _ => f')) (evalFlattenIso U 0 (fun _ => A')).inv)) =
      C.comp f' (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn A'))) := by
      have hA := evalFlattenIso_zero U A'
      have hB := evalFlattenIso_zero U B'
      have hA_inv : (evalFlattenIso U 0 (fun _ => A')).inv =
          C.comp (U.unitIso (evalObj U A')).inv
            (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn A'))) := by
        have hl : C.comp (evalFlattenIso U 0 (fun _ => A')).hom
            (C.comp (U.unitIso (evalObj U A')).inv (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn A')))) = C.id _ := by
          rw [hA]
          simp only [C.comp_assoc]
          rw [← C.comp_assoc (U.unitIso (evalObj U A')).hom (U.unitIso (evalObj U A')).inv,
              (U.unitIso (evalObj U A')).inv_hom, C.id_comp, eqToHom_trans', eqToHom_self]
        calc (evalFlattenIso U 0 (fun _ => A')).inv
            = C.comp (evalFlattenIso U 0 (fun _ => A')).inv (C.id _) := (C.comp_id _).symm
          _ = C.comp (evalFlattenIso U 0 (fun _ => A')).inv
                (C.comp (evalFlattenIso U 0 (fun _ => A')).hom
                  (C.comp (U.unitIso (evalObj U A')).inv (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn A'))))) := by
              rw [hl]
          _ = C.comp (U.unitIso (evalObj U A')).inv (C.eqToHom (congrArg (evalObj U) (strictProd_zero hn A'))) := by
              rw [← C.comp_assoc, (evalFlattenIso U 0 (fun _ => A')).hom_inv, C.id_comp]
      rw [hB, hA_inv]
      simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_self, C.id_comp]
      rw [← C.comp_assoc (U.unitIso (evalObj U B')).hom (U.prodMap 0 (fun _ => f')),
          U.unit_nat f', C.comp_assoc,
          ← C.comp_assoc (U.unitIso (evalObj U A')).hom (U.unitIso (evalObj U A')).inv,
          (U.unitIso (evalObj U A')).inv_hom, C.id_comp]
    exact (congrArg (fun m => C.comp m _) h1).trans (hbody.trans (congrArg (C.comp f') h2.symm))
  compIso k₁ k₂ i x := (strictCat U).eqToIso (strictProd_spliceAt hn k₁ k₂ i x)
  comp_nat k₁ k₂ i {x y} f := by
    let x' : Fin (arity n (k₁ + k₂)) → StrictObj C n := x
    let y' : Fin (arity n (k₁ + k₂)) → StrictObj C n := y
    let f' : ∀ j, C.Hom (evalObj U (x' j)) (evalObj U (y' j)) := f
    let yx := subBlock n k₁ k₂ i x'
    let yy := subBlock n k₁ k₂ i y'
    let zx := spliceAt n k₁ k₂ i x' (strictProd hn k₂ yx)
    let zy := spliceAt n k₁ k₂ i y' (strictProd hn k₂ yy)
    let gInner : (strictCat U).Hom (strictProd hn k₂ yx) (strictProd hn k₂ yy) :=
      C.comp (evalFlattenIso U k₂ yy).hom
        (C.comp (U.prodMap k₂ (fun m => f' ⟨i.val + m.val, by have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩))
          (evalFlattenIso U k₂ yx).inv)
    have h1 := strictCat_eqToHom U (strictProd_spliceAt hn k₁ k₂ i y')
    have h2 := strictCat_eqToHom U (strictProd_spliceAt hn k₁ k₂ i x')
    have hbody : C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i y')))
        (C.comp (evalFlattenIso U k₁ zy).hom
          (C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
            (evalFlattenIso U k₁ zx).inv)) =
      C.comp (C.comp (evalFlattenIso U (k₁ + k₂) y').hom
          (C.comp (U.prodMap (k₁ + k₂) f') (evalFlattenIso U (k₁ + k₂) x').inv))
        (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x'))) := by
      have hmid : C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')).symm)
          (C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
            (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))) =
          C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yy).hom))
            (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i f'
              (U.prodMap k₂ (fun m => f' ⟨i.val + m.val, by have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩))))
              (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))) := by
        rw [← U.prod_comp, ← U.prod_comp]
        have hpm := prodMap_congr_eqToHom U (k₁ := k₁) (k₂ := k₁) rfl
          (fun j h1 _ => (congrFun (spliceAt_evalObj U k₁ k₂ i x') ⟨j, h1⟩).symm)
          (fun j h1 _ => (congrFun (spliceAt_evalObj U k₁ k₂ i y') ⟨j, h1⟩).symm)
          (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner)
          (fun j => C.comp (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yy).hom j)
            (C.comp (spliceAtMap n k₁ k₂ i f'
              (U.prodMap k₂ (fun m => f' ⟨i.val + m.val, by have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩)) j)
              (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv j)))
          (by
            intro j h1 _
            by_cases hj1 : j < i.val
            · rw [spliceAtMap_lt3 (C := strictCat U) n k₁ k₂ i f gInner ⟨j, h1⟩ hj1,
                  spliceAtMap_lt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj1,
                  spliceAtMap_lt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj1,
                  spliceAtMap_lt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj1]
              exact (comp_congr (C := C) (strictCat_eqToHom U _) (comp_congr (C := C) rfl (strictCat_eqToHom U _))).trans
                (eqToHom_sandwich1 _ _ _ _ _ _ _ _ _ _ (f' ⟨j, _⟩)).symm
            · by_cases hj2 : j = i.val
              · rw [spliceAtMap_eq3 (C := strictCat U) n k₁ k₂ i f gInner ⟨j, h1⟩ hj2,
                    spliceAtMap_eq3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj2,
                    spliceAtMap_eq3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj2,
                    spliceAtMap_eq3 n k₁ k₂ i _ _ ⟨j, h1⟩ hj2]
                exact (comp_congr (C := C) (strictCat_eqToHom U _) (comp_congr (C := C) rfl (strictCat_eqToHom U _))).trans
                  (eqToHom_sandwich3 _ _ _ _ _ _ _ _ _ _ (evalFlattenIso U k₂ yy).hom (U.prodMap k₂ _) (evalFlattenIso U k₂ yx).inv).symm
              · have hjgt : i.val < j := by omega
                rw [spliceAtMap_gt3 (C := strictCat U) n k₁ k₂ i f gInner ⟨j, h1⟩ hjgt,
                    spliceAtMap_gt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hjgt,
                    spliceAtMap_gt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hjgt,
                    spliceAtMap_gt3 n k₁ k₂ i _ _ ⟨j, h1⟩ hjgt]
                exact (comp_congr (C := C) (strictCat_eqToHom U _) (comp_congr (C := C) rfl (strictCat_eqToHom U _))).trans
                  (eqToHom_sandwich1 _ _ _ _ _ _ _ _ _ _ (f' ⟨j + k₂ * (n - 1), _⟩)).symm)
        have hstep : C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')).symm)
            (C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
              (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))) =
            C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')).symm)
              (C.comp (C.eqToHom _)
                (C.comp (U.prodMap k₁ (fun j => C.comp (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yy).hom j)
                  (C.comp (spliceAtMap n k₁ k₂ i f'
                    (U.prodMap k₂ (fun m => f' ⟨i.val + m.val, by have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩)) j)
                    (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv j))))
                  (C.comp (C.eqToHom _) (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))))) :=
          (congrArg (C.comp _) (congrArg (fun m => C.comp m _) hpm)).trans
            (congrArg (C.comp _) ((C.comp_assoc _ _ _).trans (congrArg (C.comp _) (C.comp_assoc _ _ _))))
        refine hstep.trans ?_
        have hr : C.comp (C.eqToHom (prod_eq_of_rank_eq U rfl (fun j h1 _ => (congrFun (spliceAt_evalObj U k₁ k₂ i x') ⟨j, h1⟩).symm)))
            (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x'))) = C.id _ :=
          (eqToHom_trans' _ _).trans (eqToHom_self _)
        have hl : C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')).symm)
            (C.eqToHom (prod_eq_of_rank_eq U rfl (fun j h1 _ => (congrFun (spliceAt_evalObj U k₁ k₂ i y') ⟨j, h1⟩).symm)).symm) = C.id _ :=
          (eqToHom_trans' _ _).trans (eqToHom_self _)
        exact (C.comp_assoc _ _ _).symm.trans
          ((comp_congr hl (comp_congr rfl hr)).trans
            ((C.id_comp _).trans (C.comp_id _)))
      have hcy := evalFlattenIso_comp U k₁ k₂ i y'
      have hcx := evalFlattenIso_comp U k₁ k₂ i x'
      dsimp only at hcy hcx
      have hcx_inv : C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x' j))).hom
          (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
            (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
              (evalFlattenIso U k₁ zx).inv)) =
          C.comp (evalFlattenIso U (k₁ + k₂) x').inv
            (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x'))) := by
        have hleft : C.comp (evalFlattenIso U (k₁ + k₂) x').hom
            (C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x' j))).hom
              (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                  (evalFlattenIso U k₁ zx).inv))) =
            C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x')) := by
          have hinv_pm : C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun m => C.id (evalObj U (x' m))) (evalFlattenIso U k₂ yx).hom))
              (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun m => C.id (evalObj U (x' m))) (evalFlattenIso U k₂ yx).inv)) = C.id _ := by
            rw [← U.prod_comp, ← U.prod_id k₁]
            congr 1; funext j
            by_cases hj1 : j.val < i.val
            · rw [spliceAtMap_lt3 n k₁ k₂ i _ _ j hj1, spliceAtMap_lt3 n k₁ k₂ i _ _ j hj1]
              simp only [C.id_comp, eqToHom_trans', eqToHom_self]
            · by_cases hj2 : j.val = i.val
              · rw [spliceAtMap_eq3 n k₁ k₂ i _ _ j hj2, spliceAtMap_eq3 n k₁ k₂ i _ _ j hj2]
                simp only [C.comp_assoc, eqToHom_comp_comp', eqToHom_self, C.id_comp]
                rw [← C.comp_assoc (evalFlattenIso U k₂ yx).hom (evalFlattenIso U k₂ yx).inv,
                    (evalFlattenIso U k₂ yx).inv_hom, C.id_comp, eqToHom_trans', eqToHom_self]
              · rw [spliceAtMap_gt3 n k₁ k₂ i _ _ j (by omega), spliceAtMap_gt3 n k₁ k₂ i _ _ j (by omega)]
                simp only [C.id_comp, eqToHom_trans', eqToHom_self]
          calc C.comp (evalFlattenIso U (k₁ + k₂) x').hom
                (C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x' j))).hom
                  (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                      (evalFlattenIso U k₁ zx).inv)))
              = C.comp (C.comp (evalFlattenIso U (k₁ + k₂) x').hom (U.compIso k₁ k₂ i (fun j => evalObj U (x' j))).hom)
                  (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                      (evalFlattenIso U k₁ zx).inv)) := (C.comp_assoc _ _ _).symm
            _ = C.comp (C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x')))
                  (C.comp (evalFlattenIso U k₁ zx).hom
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))
                      (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).hom)))))
                  (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                      (evalFlattenIso U k₁ zx).inv)) := congrArg (fun m => C.comp m _) hcx.symm
            _ = C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x')))
                  (C.comp (evalFlattenIso U k₁ zx).hom
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))
                      (C.comp (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).hom))
                          (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv)))
                        (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                          (evalFlattenIso U k₁ zx).inv)))) := by
                simp only [C.comp_assoc]
            _ = C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x')) := by
                rw [hinv_pm, C.id_comp, eqToHom_comp_comp', eqToHom_self, C.id_comp,
                    (evalFlattenIso U k₁ zx).inv_hom, C.comp_id]
        calc C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x' j))).hom
              (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                  (evalFlattenIso U k₁ zx).inv))
            = C.comp (C.id _) _ := (C.id_comp _).symm
          _ = C.comp (C.comp (evalFlattenIso U (k₁ + k₂) x').inv (evalFlattenIso U (k₁ + k₂) x').hom) _ := by
              rw [(evalFlattenIso U (k₁ + k₂) x').hom_inv]
          _ = C.comp (evalFlattenIso U (k₁ + k₂) x').inv
                (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x'))) := by
              rw [C.comp_assoc, hleft]
      have hU := U.comp_nat k₁ k₂ i f'
      have hcancel_x : C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))
          (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
            (evalFlattenIso U k₁ zx).inv) = (evalFlattenIso U k₁ zx).inv :=
        (eqToHom_comp_comp' _ _ _).trans ((congrArg (fun m => C.comp m _) (eqToHom_self _)).trans (C.id_comp _))
      have hcancel_y : C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')))
          (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')).symm)
            (C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
              (evalFlattenIso U k₁ zx).inv)) =
          C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
            (evalFlattenIso U k₁ zx).inv :=
        (eqToHom_comp_comp' _ _ _).trans ((congrArg (fun m => C.comp m _) (eqToHom_self _)).trans (C.id_comp _))
      calc C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i y')))
            (C.comp (evalFlattenIso U k₁ zy).hom
              (C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
                (evalFlattenIso U k₁ zx).inv))
          = C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i y')))
              (C.comp (evalFlattenIso U k₁ zy).hom
                (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')))
                  (C.comp (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')).symm)
                    (C.comp (U.prodMap k₁ (spliceAtMap (C := strictCat U) n k₁ k₂ i f gInner))
                      (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')))))
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                      (evalFlattenIso U k₁ zx).inv)))) :=
            congrArg (C.comp _) (congrArg (C.comp _) (hcancel_y.symm.trans
              (congrArg (C.comp _) ((congrArg (C.comp _)
                ((congrArg (C.comp _) hcancel_x.symm).trans (C.comp_assoc _ _ _).symm)).trans
                (C.comp_assoc _ _ _).symm))))
        _ = C.comp (C.comp (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i y')))
              (C.comp (evalFlattenIso U k₁ zy).hom
                (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i y')))
                  (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yy).hom)))))
              (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i f'
                (U.prodMap k₂ (fun m => f' ⟨i.val + m.val, by have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩))))
                (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                  (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                    (evalFlattenIso U k₁ zx).inv))) := by
            rw [hmid]; simp only [C.comp_assoc]
        _ = C.comp (evalFlattenIso U (k₁ + k₂) y').hom
              (C.comp (C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (y' j))).hom
                (U.prodMap k₁ (spliceAtMap n k₁ k₂ i f'
                  (U.prodMap k₂ (fun m => f' ⟨i.val + m.val, by have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩)))))
                (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                  (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                    (evalFlattenIso U k₁ zx).inv))) :=
            (congrArg (fun m => C.comp m _) hcy).trans
              ((C.comp_assoc _ _ _).trans (congrArg (C.comp _) (C.comp_assoc _ _ _).symm))
        _ = C.comp (evalFlattenIso U (k₁ + k₂) y').hom
              (C.comp (U.prodMap (k₁ + k₂) f')
                (C.comp (U.compIso k₁ k₂ i (fun j => evalObj U (x' j))).hom
                  (C.comp (U.prodMap k₁ (spliceAtMap n k₁ k₂ i (fun _ => C.id _) (evalFlattenIso U k₂ yx).inv))
                    (C.comp (C.eqToHom (congrArg (U.prod k₁) (spliceAt_evalObj U k₁ k₂ i x')).symm)
                      (evalFlattenIso U k₁ zx).inv)))) :=
            congrArg (C.comp _) ((congrArg (fun m => C.comp m _) hU).trans (C.comp_assoc _ _ _))
        _ = C.comp (C.comp (evalFlattenIso U (k₁ + k₂) y').hom
              (C.comp (U.prodMap (k₁ + k₂) f') (evalFlattenIso U (k₁ + k₂) x').inv))
            (C.eqToHom (congrArg (evalObj U) (strictProd_spliceAt hn k₁ k₂ i x'))) :=
            (congrArg (C.comp _) (congrArg (C.comp _) hcx_inv)).trans
              (by simp only [C.comp_assoc])
    exact (congrArg (fun m => C.comp m _) h1).trans (hbody.trans (congrArg (C.comp _) h2.symm))
  comp_unit_left k x :=
    ((eqToHom_comp_comp' (C := strictCat U) _ _ _).trans (eqToHom_trans' (C := strictCat U) _ _)).symm
  comp_unit_right k i x := by
    have hAB : strictProd hn 0 (subBlock n k 0 i x) = x i :=
      (congrArg (strictProd hn 0) (by
        funext m; have hm := m.isLt; unfold arity at hm
        dsimp only [subBlock]; congr 1; exact Fin.ext (by dsimp only; omega))).trans (strictProd_zero hn (x i))
    have hinner : (strictCat U).comp ((strictCat U).eqToHom (strictProd_zero hn (x i)))
        ((strictCat U).eqToHom (congrArg (strictProd hn 0) (by
          funext m; have hm := m.isLt; unfold arity at hm
          dsimp only [subBlock]; congr 1; exact Fin.ext (by dsimp only; omega)))) =
        (strictCat U).eqToHom hAB :=
      eqToHom_trans' (C := strictCat U) _ _
    have hf : ∀ j : Fin (arity n k),
        spliceAtMap (C := strictCat U) n k 0 i (fun m => (strictCat U).id (x m))
          ((strictCat U).comp ((strictCat U).eqToHom (strictProd_zero hn (x i)))
            ((strictCat U).eqToHom (congrArg (strictProd hn 0) (by
              funext m; have hm := m.isLt; unfold arity at hm
              dsimp only [subBlock]; congr 1; exact Fin.ext (by dsimp only; omega))))) j =
        C.eqToHom (congrArg (evalObj U) (spliceAt_eq_of_eq n k 0 i x hAB j)) := fun j =>
      (congrArg (fun g => spliceAtMap (C := strictCat U) n k 0 i (fun m => (strictCat U).id (x m)) g j) hinner).trans
        ((spliceAtMap_id_eqToHom (D := strictCat U) n k 0 i x hAB j).trans (strictCat_eqToHom U _))
    have hpm := strictProdMap_of_eqToHom U _ (fun j => spliceAt_eq_of_eq n k 0 i x hAB j) hf
    exact (strictCat_eqToHom U _).trans
      ((eqToHom_trans' _ _).symm.trans
        (comp_congr (strictCat_eqToHom U _).symm hpm.symm))
  comp_assoc_nested k₁ k₂ k₃ i j x := by
    let inner := subBlock n k₁ (k₂ + k₃) i x
    have hAB : strictProd hn k₂ (spliceAt n k₂ k₃ j inner (strictProd hn k₃ (subBlock n k₂ k₃ j inner))) =
        strictProd hn (k₂ + k₃) inner :=
      strictProd_spliceAt hn k₂ k₃ j inner
    have hf : ∀ m : Fin (arity n k₁),
        spliceAtMap (C := strictCat U) n k₁ (k₂ + k₃) i (fun t => (strictCat U).id (x t))
          ((strictCat U).eqToHom hAB) m =
        C.eqToHom (congrArg (evalObj U) (spliceAt_eq_of_eq n k₁ (k₂ + k₃) i x hAB m)) := fun m =>
      (spliceAtMap_id_eqToHom (D := strictCat U) n k₁ (k₂ + k₃) i x hAB m).trans (strictCat_eqToHom U _)
    have hpm := strictProdMap_of_eqToHom U _ (fun m => spliceAt_eq_of_eq n k₁ (k₂ + k₃) i x hAB m) hf
    exact ((comp_congr (strictCat_eqToHom U _) (comp_congr hpm (strictCat_eqToHom U _))).trans
      ((eqToHom_comp_comp' _ _ _).trans (eqToHom_trans' _ _))).trans
      (((eqToHom_comp_comp' (C := strictCat U) _ _ _).trans
        (eqToHom_trans' (C := strictCat U) _ _)).trans (strictCat_eqToHom U _)).symm
  comp_assoc_parallel k₁ k₂ k₃ i j hij x :=
    ((eqToHom_comp_comp' (C := strictCat U) _ _ _).trans (eqToHom_trans' (C := strictCat U) _ _)).trans
      ((eqToHom_comp_comp' (C := strictCat U) _ _ _).trans (eqToHom_trans' (C := strictCat U) _ _)).symm

private theorem strictUnbiased_isStrict {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) : (strictUnbiased U).IsStrict :=
  ⟨fun A => ⟨strictProd_zero hn A, rfl⟩,
   fun k₁ k₂ i x => ⟨strictProd_spliceAt hn k₁ k₂ i x, rfl⟩⟩

private def singleObj {C : SmallCat} (n : Nat) (X : C.Obj) : StrictObj C n :=
  ⟨[X], ⟨0, by unfold arity; simp⟩⟩

private theorem singleObj_eval_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (X : C.Obj) :
    evalObj U (singleObj n X) = U.prod 0 (fun _ => X) :=
  prod_eq_of_rank_eq U (by unfold strictRank singleObj; exact Nat.zero_div _)
    (fun j hj₁ _ => by
      have hj0 : j = 0 := by
        have hlen : strictRank (singleObj n X) = 0 := by
          unfold strictRank singleObj; exact Nat.zero_div _
        rw [hlen, arity] at hj₁; omega
      subst hj0; rfl)

private def singleUnitIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) (X : C.Obj) :
    C.Iso (evalObj U (singleObj n X)) X :=
  C.isoTrans (C.eqToIso (singleObj_eval_eq U X)) (U.unitIso X)

private def strictUnbiased_equiv {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (U : UnbiasedNAryCat C n hn) : StrongNAryEquiv U (strictUnbiased U) where
  equiv :=
    { toObj := fun X => singleObj n X
      toMap := fun {X Y} f => C.comp (singleUnitIso U Y).inv (C.comp f (singleUnitIso U X).hom)
      to_id := fun X => by
        dsimp only [strictCat]
        rw [C.id_comp, (singleUnitIso U X).hom_inv]
      to_comp := fun {X Y Z} g f => by
        dsimp only [strictCat]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (singleUnitIso U Y).hom (singleUnitIso U Y).inv,
            (singleUnitIso U Y).inv_hom, C.id_comp]
      invObj := fun A => evalObj U A
      invMap := fun g => g
      inv_id := fun _ => rfl
      inv_comp := fun _ _ => rfl
      unitIso := fun X => isoSymm (singleUnitIso U X)
      unit_nat := fun {X Y} f => by
        dsimp only [isoSymm]
        simp only [C.comp_assoc]
        rw [(singleUnitIso U X).inv_hom, C.comp_id]
      counitIso := fun A => toStrictIso U (singleUnitIso U (evalObj U A))
      counit_nat := fun {A B} f => by
        dsimp only [strictCat, toStrictIso]
        rw [← C.comp_assoc (singleUnitIso U (evalObj U B)).hom (singleUnitIso U (evalObj U B)).inv,
            (singleUnitIso U (evalObj U B)).inv_hom, C.id_comp] }
  prodIso := fun k x =>
    let sx : Fin (arity n k) → StrictObj C n := fun j => singleObj n (x j)
    let unitProdIso : C.Iso (U.prod k (fun j => evalObj U (sx j))) (U.prod k x) :=
      { hom := U.prodMap k (fun j => (singleUnitIso U (x j)).hom)
        inv := U.prodMap k (fun j => (singleUnitIso U (x j)).inv)
        hom_inv := by
          rw [← U.prod_comp, ← U.prod_id]
          congr 1; funext j; exact (singleUnitIso U (x j)).hom_inv
        inv_hom := by
          rw [← U.prod_comp, ← U.prod_id]
          congr 1; funext j; exact (singleUnitIso U (x j)).inv_hom }
    toStrictIso U (C.isoTrans (isoSymm (evalFlattenIso U k sx))
      (C.isoTrans unitProdIso (isoSymm (singleUnitIso U (U.prod k x)))))
  prodIso_nat := fun k {x y} f => by
    let sx : Fin (arity n k) → StrictObj C n := fun j => singleObj n (x j)
    let sy : Fin (arity n k) → StrictObj C n := fun j => singleObj n (y j)
    dsimp only [strictCat, strictUnbiased, SmallCat.isoTrans, isoSymm, toStrictIso]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (evalFlattenIso U k sy).inv (evalFlattenIso U k sy).hom,
        (evalFlattenIso U k sy).hom_inv, C.id_comp]
    rw [← C.comp_assoc (U.prodMap k (fun j => (singleUnitIso U (y j)).hom))
        (U.prodMap k (fun j => C.comp (singleUnitIso U (y j)).inv (C.comp (f j) (singleUnitIso U (x j)).hom))),
        ← U.prod_comp]
    have hnat : U.prodMap k (fun j => C.comp (singleUnitIso U (y j)).hom
          (C.comp (singleUnitIso U (y j)).inv (C.comp (f j) (singleUnitIso U (x j)).hom))) =
        C.comp (U.prodMap k f) (U.prodMap k (fun j => (singleUnitIso U (x j)).hom)) := by
      rw [← U.prod_comp]
      congr 1; funext j
      rw [← C.comp_assoc (singleUnitIso U (y j)).hom (singleUnitIso U (y j)).inv,
          (singleUnitIso U (y j)).inv_hom, C.id_comp]
    rw [hnat, C.comp_assoc]
    rw [← C.comp_assoc (singleUnitIso U (U.prod k x)).hom (singleUnitIso U (U.prod k x)).inv,
        (singleUnitIso U (U.prod k x)).inv_hom, C.id_comp]


/-! ## Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_348286.main :=
  ⟨fun _ M => ⟨semigroupalToNAry2 M, semigroupalToNAry2_coherent M, fun _ _ => rfl⟩,
   fun _ N hCoh => ⟨nAry2ToSemigroupal N hCoh, fun _ _ => rfl⟩,
   fun _ _ _ U => ⟨unbiasedToNAry U, unbiasedToNAry_coherent U⟩,
   fun _ _ _ U => ⟨strictCat U, strictUnbiased U, strictUnbiased_isStrict U, ⟨strictUnbiased_equiv U⟩⟩,
   fun _ B => ⟨braidedSemigroupalToNAry2 B, fun _ _ => rfl⟩,
   fun _ N => ⟨braidedNAry2ToSemigroupal N, fun _ _ => rfl⟩,
   part5_explicit_braided⟩

end OMA.S_mo_348286

theorem OMA.solution : type_of% @OMA.S_mo_348286.main :=
  OMA.S_mo_348286.main_proof
