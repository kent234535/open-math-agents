import OMAStatements.S_mo_269869

namespace OMA.P_mo_269869

open OMA.S_mo_269869

/-! ## Basic algebraic helpers for DGAlgebra and DGCategory -/

private theorem dga_add_zero (A : DGAlgebra) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem dga_neg_add (A : DGAlgebra) (a : A.carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem dga_neg_zero (A : DGAlgebra) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero; rw [A.zero_add] at h; exact h

private theorem dga_neg_neg (A : DGAlgebra) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.neg (A.neg a) := by
    rw [dga_neg_add, dga_add_zero]
  rw [← A.add_assoc, dga_neg_add, A.zero_add] at h
  exact h.symm

private theorem dga_sub_self (A : DGAlgebra) (a : A.carrier) : A.sub a a = A.zero :=
  A.add_neg a

private theorem dga_sub_eq_zero (A : DGAlgebra) {a b : A.carrier} (h : A.sub a b = A.zero) : a = b := by
  have h1 : A.add (A.sub a b) b = b := by rw [h, A.zero_add]
  rw [A.add_assoc, dga_neg_add, dga_add_zero] at h1
  exact h1

private theorem dga_d_zero (A : DGAlgebra) : A.d A.zero = A.zero := by
  have h : A.d A.zero = A.add (A.d A.zero) (A.d A.zero) := by
    have := A.d_add A.zero A.zero; rw [A.zero_add] at this; exact this
  have h2 : A.add (A.d A.zero) (A.neg (A.d A.zero)) =
      A.add (A.add (A.d A.zero) (A.d A.zero)) (A.neg (A.d A.zero)) := by rw [← h]
  rw [A.add_neg, A.add_assoc, A.add_neg, dga_add_zero] at h2
  exact h2.symm

private theorem dga_hom_zero {A B : DGAlgebra} (f : DGAHom A B) : f.toFun A.zero = B.zero := by
  have h : f.toFun A.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    have := f.map_add A.zero A.zero; rw [A.zero_add] at this; exact this
  have h2 : B.add (f.toFun A.zero) (B.neg (f.toFun A.zero)) =
      B.add (B.add (f.toFun A.zero) (f.toFun A.zero)) (B.neg (f.toFun A.zero)) := by rw [← h]
  rw [B.add_neg, B.add_assoc, B.add_neg, dga_add_zero] at h2
  exact h2.symm

private theorem dga_hom_neg {A B : DGAlgebra} (f : DGAHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, A.add_neg, dga_hom_zero]
  have h2 : B.add (B.neg (f.toFun a)) (B.add (f.toFun a) (f.toFun (A.neg a))) = B.neg (f.toFun a) := by
    rw [h, dga_add_zero]
  rw [← B.add_assoc, dga_neg_add, B.zero_add] at h2
  exact h2

private theorem dgc_add_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem dgc_neg_add.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

private theorem dgc_neg_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} :
    C.neg (C.zero (x := x) (y := y)) = C.zero := by
  have h := C.add_neg (C.zero (x := x) (y := y)); rw [C.zero_add] at h; exact h

private theorem dgc_neg_neg.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.neg (C.neg a) = a := by
  have h : C.add (C.neg (C.neg a)) (C.add (C.neg a) a) = C.neg (C.neg a) := by
    rw [dgc_neg_add, dgc_add_zero]
  rw [← C.add_assoc, dgc_neg_add, C.zero_add] at h
  exact h.symm

private theorem dgc_neg_add_dist.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a b : C.Hom x y) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
        = C.add (C.add (C.add a b) (C.neg a)) (C.neg b) := (C.add_assoc (C.add a b) (C.neg a) (C.neg b)).symm
      _ = C.add (C.add (C.add a (C.neg a)) b) (C.neg b) := by
            rw [C.add_assoc a b (C.neg a), C.add_comm b (C.neg a), ← C.add_assoc]
      _ = C.add (C.add C.zero b) (C.neg b) := by rw [C.add_neg]
      _ = C.add b (C.neg b) := by rw [C.zero_add]
      _ = C.zero := C.add_neg b
  have h2 : C.add (C.neg (C.add a b)) (C.add (C.add a b) (C.add (C.neg a) (C.neg b))) =
      C.neg (C.add a b) := by rw [h, dgc_add_zero]
  rw [← C.add_assoc, dgc_neg_add, C.zero_add] at h2
  exact h2.symm

private theorem dgc_add_left_cancel.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} {a b c : C.Hom x y}
    (h : C.add a b = C.add a c) : b = c := by
  have h1 : C.add (C.neg a) (C.add a b) = C.add (C.neg a) (C.add a c) := by rw [h]
  rw [← C.add_assoc, ← C.add_assoc, dgc_neg_add, C.zero_add, C.zero_add] at h1
  exact h1

private theorem dgc_eq_of_sub_eq_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} {a b : C.Hom x y}
    (h : C.add a (C.neg b) = C.zero) : a = b := by
  have h1 : C.add (C.add a (C.neg b)) b = b := by rw [h, C.zero_add]
  rw [C.add_assoc, dgc_neg_add, dgc_add_zero] at h1
  exact h1

private theorem dgc_comp_zero_left.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj} (f : C.Hom x y) :
    C.comp (C.zero (x := y) (y := z)) f = C.zero := by
  let w : C.Hom x z := C.comp (C.zero (x := y) (y := z)) f
  have h : w = C.add w w := by
    have := C.comp_add_left (C.zero (x := y) (y := z)) C.zero f
    rw [C.zero_add] at this; exact this
  have h2 : C.add w (C.neg w) = C.add (C.add w w) (C.neg w) := by rw [← h]
  rw [C.add_neg, C.add_assoc, C.add_neg, dgc_add_zero] at h2
  exact h2.symm

private theorem dgc_comp_zero_right.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj} (g : C.Hom y z) :
    C.comp g (C.zero (x := x) (y := y)) = C.zero := by
  let w : C.Hom x z := C.comp g (C.zero (x := x) (y := y))
  have h : w = C.add w w := by
    have := C.comp_add_right g (C.zero (x := x) (y := y)) C.zero
    rw [C.zero_add] at this; exact this
  have h2 : C.add w (C.neg w) = C.add (C.add w w) (C.neg w) := by rw [← h]
  rw [C.add_neg, C.add_assoc, C.add_neg, dgc_add_zero] at h2
  exact h2.symm

private theorem dgc_comp_neg_left.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) : C.comp (C.neg g) f = C.neg (C.comp g f) := by
  have h : C.add (C.comp g f) (C.comp (C.neg g) f) = C.zero := by
    rw [← C.comp_add_left, C.add_neg, dgc_comp_zero_left]
  have h2 : C.add (C.neg (C.comp g f)) (C.add (C.comp g f) (C.comp (C.neg g) f)) =
      C.neg (C.comp g f) := by rw [h, dgc_add_zero]
  rw [← C.add_assoc, dgc_neg_add, C.zero_add] at h2
  exact h2

private theorem dgc_comp_neg_right.{u, v} (C : DGCategory.{u, v}) {x y z : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) : C.comp g (C.neg f) = C.neg (C.comp g f) := by
  have h : C.add (C.comp g f) (C.comp g (C.neg f)) = C.zero := by
    rw [← C.comp_add_right, C.add_neg, dgc_comp_zero_right]
  have h2 : C.add (C.neg (C.comp g f)) (C.add (C.comp g f) (C.comp g (C.neg f))) =
      C.neg (C.comp g f) := by rw [h, dgc_add_zero]
  rw [← C.add_assoc, dgc_neg_add, C.zero_add] at h2
  exact h2

private theorem dgc_d_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} :
    C.d (C.zero (x := x) (y := y)) = C.zero := by
  let z : C.Hom x y := C.d (C.zero (x := x) (y := y))
  have h : z = C.add z z := by
    have := C.d_add (C.zero (x := x) (y := y)) C.zero; rw [C.zero_add] at this; exact this
  have h2 : C.add z (C.neg z) = C.add (C.add z z) (C.neg z) := by rw [← h]
  rw [C.add_neg, C.add_assoc, C.add_neg, dgc_add_zero] at h2
  exact h2.symm

private theorem dgc_d_neg.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.d (C.neg a) = C.neg (C.d a) := by
  have h : C.add (C.d a) (C.d (C.neg a)) = C.zero := by
    rw [← C.d_add, C.add_neg, dgc_d_zero]
  have h2 : C.add (C.neg (C.d a)) (C.add (C.d a) (C.d (C.neg a))) = C.neg (C.d a) := by
    rw [h, dgc_add_zero]
  rw [← C.add_assoc, dgc_neg_add, C.zero_add] at h2
  exact h2

private theorem dgc_eps_zero.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} :
    C.eps (C.zero (x := x) (y := y)) = C.zero := by
  have h := C.isDeg_eps 0 (C.zero (x := x) (y := y)) (C.isDeg_zero 0)
  simpa using h

private theorem dgc_eps_neg.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.eps (C.neg a) = C.neg (C.eps a) := by
  have h : C.add (C.eps a) (C.eps (C.neg a)) = C.zero := by
    rw [← C.eps_add, C.add_neg, dgc_eps_zero]
  have h2 : C.add (C.neg (C.eps a)) (C.add (C.eps a) (C.eps (C.neg a))) = C.neg (C.eps a) := by
    rw [h, dgc_add_zero]
  rw [← C.add_assoc, dgc_neg_add, C.zero_add] at h2
  exact h2

private theorem dgc_d_eps.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a : C.Hom x y) :
    C.d (C.eps a) = C.neg (C.eps (C.d a)) := by
  have h := C.eps_d a
  have h1 : C.neg (C.eps (C.d a)) = C.neg (C.neg (C.d (C.eps a))) := congrArg C.neg h
  rw [dgc_neg_neg] at h1
  exact h1.symm

private theorem dgc_eps_deg0.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} {a : C.Hom x y}
    (ha : C.isDeg 0 a) : C.eps a = a := by
  have h := C.isDeg_eps 0 a ha; simpa using h

private theorem dgc_eps_degm1.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} {a : C.Hom x y}
    (ha : C.isDeg (-1) a) : C.eps a = C.neg a := by
  have h := C.isDeg_eps (-1) a ha; simpa using h

private theorem dgc_d_id.{u, v} (C : DGCategory.{u, v}) (x : C.Obj) : C.d (C.id x) = C.zero := by
  have h := C.d_comp (C.id x) (C.id x)
  rw [C.id_comp, C.comp_id, dgc_eps_deg0 C (C.isDeg_id x), C.id_comp] at h
  have h2 : C.add (C.d (C.id x)) (C.neg (C.d (C.id x))) =
      C.add (C.add (C.d (C.id x)) (C.d (C.id x))) (C.neg (C.d (C.id x))) := by rw [← h]
  rw [C.add_neg, C.add_assoc, C.add_neg, dgc_add_zero] at h2
  exact h2.symm

private theorem dgc_add_comm_four.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a b c d : C.Hom x y) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b (C.add c d), ← C.add_assoc b c d, C.add_comm b c,
      C.add_assoc c b d, ← C.add_assoc a c (C.add b d)]

/-! ## Part 1: Cond1 A B -> Cond2 A B -/

private def idDGAHom (A : DGAlgebra) : DGAHom A A where
  toFun a := a
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h

private theorem isQuasiIso_id (A : DGAlgebra) : IsQuasiIso (idDGAHom A) := by
  constructor
  · intro n y hy hdy
    refine ⟨y, A.zero, hy, hdy, A.isDeg_zero (n - 1), ?_⟩
    dsimp only [idDGAHom, DGAlgebra.sub]
    rw [A.add_neg, dga_d_zero]
  · intro n x _ _ hb
    exact hb

private theorem part1_cond1_to_cond2 (A B : DGAlgebra) (h : Cond1 A B) : Cond2 A B := by
  rcases h with ⟨f, hf⟩
  exact ⟨A, idDGAHom A, f, isQuasiIso_id A, hf⟩

/-! ## Part 2: Cond3 A B -> Cond2 A B (Homotopy Pullback DG-Algebra) -/

private def compDGAHom {A B C : DGAlgebra} (g : DGAHom B C) (f : DGAHom A B) : DGAHom A C where
  toFun a := g.toFun (f.toFun a)
  map_one := by rw [f.map_one, g.map_one]
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_d a := by rw [f.map_d, g.map_d]
  map_eps a := by rw [f.map_eps, g.map_eps]
  map_deg n a ha := g.map_deg n _ (f.map_deg n a ha)

private theorem isQuasiIso_comp_iso_left {A B C : DGAlgebra}
    (e : DGAIso B C) (f : DGAHom A B) (hf : IsQuasiIso f) :
    IsQuasiIso (compDGAHom e.toHom f) := by
  constructor
  · intro n z hz hdz
    have hy : B.isDeg n (e.invHom.toFun z) := e.invHom.map_deg n z hz
    have hdy : B.d (e.invHom.toFun z) = B.zero := by
      rw [← e.invHom.map_d, hdz, dga_hom_zero]
    rcases hf.1 n (e.invHom.toFun z) hy hdy with ⟨x, b, hx, hdx, hb, hsub⟩
    refine ⟨x, e.toHom.toFun b, hx, hdx, e.toHom.map_deg (n - 1) b hb, ?_⟩
    dsimp only [compDGAHom, DGAlgebra.sub]
    have h1 := congrArg e.toHom.toFun hsub
    dsimp only [DGAlgebra.sub] at h1
    rw [e.toHom.map_add, dga_hom_neg, e.right_inv, e.toHom.map_d] at h1
    exact h1
  · intro n x hx hdx ⟨c, hc, hfc⟩
    apply hf.2 n x hx hdx
    refine ⟨e.invHom.toFun c, e.invHom.map_deg (n - 1) c hc, ?_⟩
    have h1 := congrArg e.invHom.toFun hfc
    dsimp only [compDGAHom] at h1
    rw [e.left_inv, e.invHom.map_d] at h1
    exact h1

/-- Homotopy pullback DG-algebra P = End(x) x^h_{Hom(x,y)} End(y) along a closed degree-0
    morphism f : x -> y in a DG-category C. -/
private def PullbackDGA (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (hf0 : C.isDeg 0 f) (hdf : C.d f = C.zero) : DGAlgebra where
  carrier := C.Hom x x × C.Hom y y × C.Hom x y
  zero := (C.zero, C.zero, C.zero)
  one := (C.id x, C.id y, C.zero)
  add u v := (C.add u.1 v.1, C.add u.2.1 v.2.1, C.add u.2.2 v.2.2)
  neg u := (C.neg u.1, C.neg u.2.1, C.neg u.2.2)
  mul u v := (C.comp u.1 v.1, C.comp u.2.1 v.2.1,
    C.add (C.comp u.2.2 v.1) (C.comp (C.eps u.2.1) v.2.2))
  d u := (C.d u.1, C.d u.2.1,
    C.add (C.add (C.comp f u.1) (C.neg (C.comp u.2.1 f))) (C.neg (C.d u.2.2)))
  eps u := (C.eps u.1, C.eps u.2.1, C.neg (C.eps u.2.2))
  isDeg n u := C.isDeg n u.1 ∧ C.isDeg n u.2.1 ∧ C.isDeg (n - 1) u.2.2
  add_assoc a b c := by
    refine Prod.ext (C.add_assoc _ _ _) (Prod.ext (C.add_assoc _ _ _) (C.add_assoc _ _ _))
  add_comm a b := by
    refine Prod.ext (C.add_comm _ _) (Prod.ext (C.add_comm _ _) (C.add_comm _ _))
  zero_add a := by
    refine Prod.ext (C.zero_add _) (Prod.ext (C.zero_add _) (C.zero_add _))
  add_neg a := by
    refine Prod.ext (C.add_neg _) (Prod.ext (C.add_neg _) (C.add_neg _))
  mul_assoc a b c := by
    refine Prod.ext (C.comp_assoc _ _ _) (Prod.ext (C.comp_assoc _ _ _) ?_)
    dsimp only
    rw [C.comp_add_left, C.comp_add_right, C.comp_assoc, C.comp_assoc,
        C.eps_comp, C.comp_assoc, C.add_assoc]
  one_mul a := by
    refine Prod.ext (C.id_comp _) (Prod.ext (C.id_comp _) ?_)
    dsimp only
    rw [dgc_comp_zero_left, C.zero_add, dgc_eps_deg0 C (C.isDeg_id y), C.id_comp]
  mul_one a := by
    refine Prod.ext (C.comp_id _) (Prod.ext (C.comp_id _) ?_)
    dsimp only
    rw [C.comp_id, dgc_comp_zero_right, dgc_add_zero]
  left_distrib a b c := by
    refine Prod.ext (C.comp_add_right _ _ _) (Prod.ext (C.comp_add_right _ _ _) ?_)
    dsimp only
    rw [C.comp_add_right, C.comp_add_right, dgc_add_comm_four]
  right_distrib a b c := by
    refine Prod.ext (C.comp_add_left _ _ _) (Prod.ext (C.comp_add_left _ _ _) ?_)
    dsimp only
    rw [C.comp_add_left, C.eps_add, C.comp_add_left, dgc_add_comm_four]
  d_add a b := by
    refine Prod.ext (C.d_add _ _) (Prod.ext (C.d_add _ _) ?_)
    dsimp only
    rw [C.comp_add_right, C.comp_add_left, dgc_neg_add_dist, C.d_add, dgc_neg_add_dist,
        dgc_add_comm_four C (C.comp f a.1), dgc_add_comm_four]
  d_d a := by
    refine Prod.ext (C.d_d _) (Prod.ext (C.d_d _) ?_)
    dsimp only
    rw [C.d_add, C.d_add, C.d_comp, hdf, dgc_comp_zero_left, C.zero_add,
        dgc_eps_deg0 C hf0, dgc_d_neg, C.d_comp, hdf, dgc_comp_zero_right, dgc_add_zero,
        dgc_d_neg, C.d_d, dgc_neg_zero, dgc_add_zero]
    exact C.add_neg _
  d_mul a b := by
    refine Prod.ext (C.d_comp _ _) (Prod.ext (C.d_comp _ _) ?_)
    dsimp only
    rw [C.d_add, C.d_comp, C.d_comp, dgc_d_eps, C.eps_eps, dgc_comp_neg_left,
        dgc_neg_add_dist, dgc_neg_add_dist, dgc_neg_add_dist, dgc_neg_neg,
        C.comp_add_left, C.comp_add_left, dgc_comp_neg_left, dgc_comp_neg_left,
        C.comp_add_right, C.comp_add_right, dgc_comp_neg_right, dgc_comp_neg_right,
        dgc_comp_neg_left, C.comp_assoc, C.comp_assoc, C.comp_assoc]
    -- Simplify both sides by cancelling b.1-f-a.2? No: a.2.1 * f * b.1 cancels on RHS!
    -- LHS = ((f*a1*b1 - a2*b2*f) - ((d m1)*b1 + eps(m1)*(d b1))) - (-eps(d a2)*m2 + a2*(d m2))
    -- RHS = (((f*a1*b1 - a2*f*b1) - (d m1)*b1) + eps(d a2)*m2) + ((-eps(m1)*(d b1)) + ((a2*f*b1 - a2*b2*f) - a2*(d m2)))
    -- Wait: let's abbreviate the 7 atomic terms!
    let t1 := C.comp f (C.comp a.1 b.1)
    let t2 := C.comp a.2.1 (C.comp b.2.1 f)
    let t3 := C.comp (C.d a.2.2) b.1
    let t4 := C.comp (C.eps a.2.2) (C.d b.1)
    let t5 := C.comp (C.eps (C.d a.2.1)) b.2.2
    let t6 := C.comp a.2.1 (C.d b.2.2)
    let t7 := C.comp a.2.1 (C.comp f b.1)
    -- Now cancel -t7 and +t7 on RHS and rearrange!
    -- RHS = (((t1 + -t7) + -t3) + t5) + (-t4 + ((t7 + -t2) + -t6))
    -- LHS = (t1 + -t2) + ((-t3 + -t4) + (t5 + -t6))
    have hcancel : C.add (C.neg t7) t7 = C.zero := dgc_neg_add C t7
    symm
    calc C.add (C.add (C.add (C.add t1 (C.neg t7)) (C.neg t3)) t5)
          (C.add (C.neg t4) (C.add (C.add t7 (C.neg t2)) (C.neg t6)))
        = C.add (C.add (C.add t1 (C.neg t7)) (C.add (C.neg t3) t5))
          (C.add (C.add t7 (C.neg t2)) (C.add (C.neg t4) (C.neg t6))) := by
            rw [C.add_assoc (C.add t1 (C.neg t7)) (C.neg t3) t5,
                C.add_comm (C.neg t4) (C.add (C.add t7 (C.neg t2)) (C.neg t6)),
                C.add_assoc (C.add t7 (C.neg t2)) (C.neg t6) (C.neg t4),
                C.add_comm (C.neg t6) (C.neg t4)]
      _ = C.add (C.add (C.add t1 (C.neg t7)) (C.add t7 (C.neg t2)))
          (C.add (C.add (C.neg t3) t5) (C.add (C.neg t4) (C.neg t6))) :=
            dgc_add_comm_four C _ _ _ _
      _ = C.add (C.add t1 (C.neg t2))
          (C.add (C.add (C.neg t3) (C.neg t4)) (C.add t5 (C.neg t6))) := by
            have hleft : C.add (C.add t1 (C.neg t7)) (C.add t7 (C.neg t2)) = C.add t1 (C.neg t2) := by
              rw [C.add_assoc t1 (C.neg t7), ← C.add_assoc (C.neg t7) t7, hcancel, C.zero_add]
            rw [hleft, dgc_add_comm_four C (C.neg t3) t5 (C.neg t4) (C.neg t6)]
  eps_add a b := by
    refine Prod.ext (C.eps_add _ _) (Prod.ext (C.eps_add _ _) ?_)
    dsimp only; rw [C.eps_add, dgc_neg_add_dist]
  eps_mul a b := by
    refine Prod.ext (C.eps_comp _ _) (Prod.ext (C.eps_comp _ _) ?_)
    dsimp only
    rw [C.eps_add, dgc_neg_add_dist, C.eps_comp, C.eps_comp,
        dgc_comp_neg_left, dgc_comp_neg_right]
  eps_eps a := by
    refine Prod.ext (C.eps_eps _) (Prod.ext (C.eps_eps _) ?_)
    dsimp only; rw [dgc_eps_neg, C.eps_eps, dgc_neg_neg]
  eps_d a := by
    refine Prod.ext (C.eps_d _) (Prod.ext (C.eps_d _) ?_)
    dsimp only
    rw [C.eps_add, C.eps_add, dgc_eps_neg, dgc_eps_neg, C.eps_comp, C.eps_comp,
        dgc_eps_deg0 C hf0, C.eps_d, dgc_d_neg, dgc_neg_neg]
  isDeg_zero n := ⟨C.isDeg_zero n, C.isDeg_zero n, C.isDeg_zero (n - 1)⟩
  isDeg_one := ⟨C.isDeg_id x, C.isDeg_id y, C.isDeg_zero (0 - 1)⟩
  isDeg_add n a b ha hb :=
    ⟨C.isDeg_add n _ _ ha.1 hb.1, C.isDeg_add n _ _ ha.2.1 hb.2.1,
     C.isDeg_add (n - 1) _ _ ha.2.2 hb.2.2⟩
  isDeg_neg n a ha :=
    ⟨C.isDeg_neg n _ ha.1, C.isDeg_neg n _ ha.2.1, C.isDeg_neg (n - 1) _ ha.2.2⟩
  isDeg_mul p q a b ha hb := by
    refine ⟨C.isDeg_comp p q _ _ ha.1 hb.1, C.isDeg_comp p q _ _ ha.2.1 hb.2.1, ?_⟩
    have h1 : C.isDeg (p + q - 1) (C.comp a.2.2 b.1) := by
      have := C.isDeg_comp (p - 1) q a.2.2 b.1 ha.2.2 hb.1
      have heq : p - 1 + q = p + q - 1 := by omega
      rw [heq] at this; exact this
    have h2 : C.isDeg (p + q - 1) (C.comp (C.eps a.2.1) b.2.2) := by
      have heps : C.isDeg p (C.eps a.2.1) := by
        rw [C.isDeg_eps p a.2.1 ha.2.1]
        split
        · exact ha.2.1
        · exact C.isDeg_neg p _ ha.2.1
      have := C.isDeg_comp p (q - 1) (C.eps a.2.1) b.2.2 heps hb.2.2
      have heq : p + (q - 1) = p + q - 1 := by omega
      rw [heq] at this; exact this
    exact C.isDeg_add (p + q - 1) _ _ h1 h2
  isDeg_d n a ha := by
    refine ⟨C.isDeg_d n _ ha.1, C.isDeg_d n _ ha.2.1, ?_⟩
    have h1 : C.isDeg (n + 1 - 1) (C.comp f a.1) := by
      have := C.isDeg_comp 0 n f a.1 hf0 ha.1
      have heq : 0 + n = n + 1 - 1 := by omega
      rw [heq] at this; exact this
    have h2 : C.isDeg (n + 1 - 1) (C.neg (C.comp a.2.1 f)) := by
      have := C.isDeg_comp n 0 a.2.1 f ha.2.1 hf0
      have heq : n + 0 = n + 1 - 1 := by omega
      rw [heq] at this; exact C.isDeg_neg _ _ this
    have h3 : C.isDeg (n + 1 - 1) (C.neg (C.d a.2.2)) := by
      have := C.isDeg_d (n - 1) a.2.2 ha.2.2
      have heq : n - 1 + 1 = n + 1 - 1 := by omega
      rw [heq] at this; exact C.isDeg_neg _ _ this
    exact C.isDeg_add _ _ _ (C.isDeg_add _ _ _ h1 h2) h3
  isDeg_eps n a ha := by
    by_cases hn : n % 2 = 0
    · have hn1 : ¬ (n - 1) % 2 = 0 := by omega
      rw [if_pos hn]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · have h := C.isDeg_eps n a.1 ha.1; rw [if_pos hn] at h; exact h
      · have h := C.isDeg_eps n a.2.1 ha.2.1; rw [if_pos hn] at h; exact h
      · have h := C.isDeg_eps (n - 1) a.2.2 ha.2.2; rw [if_neg hn1] at h
        dsimp only; rw [h, dgc_neg_neg]
    · have hn1 : (n - 1) % 2 = 0 := by omega
      rw [if_neg hn]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · have h := C.isDeg_eps n a.1 ha.1; rw [if_neg hn] at h; exact h
      · have h := C.isDeg_eps n a.2.1 ha.2.1; rw [if_neg hn] at h; exact h
      · have h := C.isDeg_eps (n - 1) a.2.2 ha.2.2; rw [if_pos hn1] at h
        dsimp only; rw [h]
  isDeg_disjoint p q a hpq hp hq := by
    refine Prod.ext (C.isDeg_disjoint p q a.1 hpq hp.1 hq.1)
      (Prod.ext (C.isDeg_disjoint p q a.2.1 hpq hp.2.1 hq.2.1)
        (C.isDeg_disjoint (p - 1) (q - 1) a.2.2 (by omega) hp.2.2 hq.2.2))

private def pullbackPiX (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (hf0 : C.isDeg 0 f) (hdf : C.d f = C.zero) :
    DGAHom (PullbackDGA C x y f hf0 hdf) (EndDGA C x) where
  toFun u := u.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h.1

private def pullbackPiY (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (hf0 : C.isDeg 0 f) (hdf : C.d f = C.zero) :
    DGAHom (PullbackDGA C x y f hf0 hdf) (EndDGA C y) where
  toFun u := u.2.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h.2.1

private theorem isDeg_eps_hom (C : DGCategory.{1, 0}) {x y : C.Obj} (n : Int) (a : C.Hom x y)
    (ha : C.isDeg n a) : C.isDeg n (C.eps a) := by
  rw [C.isDeg_eps n a ha]
  split
  · exact ha
  · exact C.isDeg_neg n a ha

private theorem pullbackPiX_qiso (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (g : C.Hom y x) (hx : C.Hom x x) (hy : C.Hom y y)
    (hf0 : C.isDeg 0 f) (hdf : C.d f = C.zero)
    (hg0 : C.isDeg 0 g) (hdg : C.d g = C.zero)
    (hhx : C.isDeg (-1) hx) (hgf : C.add (C.comp g f) (C.neg (C.id x)) = C.d hx)
    (hhy : C.isDeg (-1) hy) (hfg : C.add (C.comp f g) (C.neg (C.id y)) = C.d hy) :
    IsQuasiIso (pullbackPiX C x y f hf0 hdf) := by
  have hgf' : C.comp g f = C.add (C.id x) (C.d hx) := by
    have h1 : C.add (C.add (C.comp g f) (C.neg (C.id x))) (C.id x) = C.add (C.d hx) (C.id x) := by rw [hgf]
    rw [C.add_assoc, dgc_neg_add, dgc_add_zero, C.add_comm] at h1
    exact h1
  have hfg' : C.comp f g = C.add (C.id y) (C.d hy) := by
    have h1 : C.add (C.add (C.comp f g) (C.neg (C.id y))) (C.id y) = C.add (C.d hy) (C.id y) := by rw [hfg]
    rw [C.add_assoc, dgc_neg_add, dgc_add_zero, C.add_comm] at h1
    exact h1
  constructor
  · -- Surjectivity on H^n
    intro n (a : C.Hom x x) ha hda
    dsimp only [EndDGA] at hda
    let b : C.Hom y y := C.comp f (C.comp a g)
    let m : C.Hom x y := C.neg (C.comp (C.eps (C.comp f a)) hx)
    have hb_deg : C.isDeg n b := by
      have h1 := C.isDeg_comp n 0 a g ha hg0
      have h2 := C.isDeg_comp 0 (n + 0) f (C.comp a g) hf0 h1
      have heq : 0 + (n + 0) = n := by omega
      rw [heq] at h2; exact h2
    have hm_deg : C.isDeg (n - 1) m := by
      have h1 : C.isDeg n (C.comp f a) := by
        have := C.isDeg_comp 0 n f a hf0 ha
        rw [Int.zero_add] at this; exact this
      have h2 := C.isDeg_comp n (-1) (C.eps (C.comp f a)) hx (isDeg_eps_hom C n _ h1) hhx
      have heq : n + -1 = n - 1 := by omega
      rw [heq] at h2; exact C.isDeg_neg _ _ h2
    have hdb : C.d b = C.zero := by
      dsimp only [b]
      rw [C.d_comp, hdf, dgc_comp_zero_left, C.zero_add, C.d_comp, hda, dgc_comp_zero_left,
          C.zero_add, hdg, dgc_comp_zero_right, dgc_comp_zero_right]
    have hdm : C.d m = C.add (C.comp f a) (C.neg (C.comp b f)) := by
      dsimp only [m, b]
      have hdfa : C.d (C.comp f a) = C.zero := by
        rw [C.d_comp, hdf, hda, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add]
      rw [dgc_d_neg, C.d_comp, dgc_d_eps, hdfa, dgc_eps_zero, dgc_neg_zero,
          dgc_comp_zero_left, C.zero_add, C.eps_eps, ← hgf,
          C.comp_add_right, dgc_comp_neg_right, C.comp_id,
          dgc_neg_add_dist, dgc_neg_neg, C.add_comm,
          C.comp_assoc f a (C.comp g f), ← C.comp_assoc a g f, ← C.comp_assoc f (C.comp a g) f]
    refine ⟨(a, b, m), C.zero, ⟨ha, hb_deg, hm_deg⟩, ?_, C.isDeg_zero (n - 1), ?_⟩
    · refine Prod.ext hda (Prod.ext hdb ?_)
      dsimp only [PullbackDGA]
      rw [hdm, C.add_neg]
    · dsimp only [pullbackPiX, EndDGA, DGAlgebra.sub]
      rw [C.add_neg, dgc_d_zero]
  · -- Injectivity on H^n
    intro n u hu hdu ⟨(a' : C.Hom x x), ha', ha_eq⟩
    rcases u with ⟨a, b, m⟩
    dsimp only [pullbackPiX, EndDGA] at ha_eq
    have hda : C.d a = C.zero := congrArg Prod.fst hdu
    have hdb : C.d b = C.zero := congrArg (fun p => p.2.1) hdu
    have hdm_eq : C.add (C.add (C.comp f a) (C.neg (C.comp b f))) (C.neg (C.d m)) = C.zero :=
      congrArg (fun p => p.2.2) hdu
    have hdm : C.d m = C.add (C.comp f a) (C.neg (C.comp b f)) :=
      (dgc_eq_of_sub_eq_zero C hdm_eq).symm
    let w : C.Hom x y := C.add (C.comp f a') (C.neg m)
    have hdw : C.d w = C.comp b f := by
      dsimp only [w]
      rw [C.d_add, C.d_comp, hdf, dgc_comp_zero_left, C.zero_add, dgc_eps_deg0 C hf0,
          ← ha_eq, dgc_d_neg, hdm, dgc_neg_add_dist, dgc_neg_neg,
          ← C.add_assoc, C.add_neg, C.zero_add]
    let z : C.Hom x y := C.add (C.comp hy f) (C.neg (C.comp f hx))
    have hdz : C.d z = C.zero := by
      dsimp only [z]
      rw [C.d_add, C.d_comp, hdf, dgc_comp_zero_right, dgc_add_zero,
          dgc_d_neg, C.d_comp, hdf, dgc_comp_zero_left, C.zero_add, dgc_eps_deg0 C hf0,
          ← hfg, ← hgf]
      rw [C.comp_add_left, dgc_comp_neg_left, C.id_comp,
          C.comp_add_right, dgc_comp_neg_right, C.comp_id, C.comp_assoc,
          C.add_neg]
    let b' : C.Hom y y :=
      C.add (C.add (C.comp w g) (C.neg (C.comp (C.eps b) hy)))
        (C.comp (C.eps b) (C.comp z g))
    have hdb' : C.d b' = b := by
      dsimp only [b']
      have hdeb : C.d (C.eps b) = C.zero := by
        rw [dgc_d_eps, hdb, dgc_eps_zero, dgc_neg_zero]
      have hdzg : C.d (C.comp z g) = C.zero := by
        rw [C.d_comp, hdz, hdg, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add]
      rw [C.d_add, C.d_add, C.d_comp, hdw, hdg, dgc_comp_zero_right, dgc_add_zero,
          dgc_d_neg, C.d_comp, hdeb, dgc_comp_zero_left, C.zero_add, C.eps_eps,
          C.d_comp, hdeb, hdzg, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add, dgc_add_zero,
          ← hfg, C.comp_assoc, hfg']
      rw [C.comp_add_right, C.comp_id, C.comp_add_right, dgc_comp_neg_right, C.comp_id,
          ← hfg']
      -- Simplify (b + b*(d hy)) - (b*(fg) - b) = (b + b*(fg - 1)) - (b*(fg) - b) = b
      -- Easier: rewrite C.comp b (C.d hy) directly via hfg!
      rw [← hfg]
      rw [C.comp_add_right, dgc_comp_neg_right, C.comp_id, dgc_neg_add_dist, dgc_neg_neg,
          C.add_assoc]
      have hcancel : ∀ (p q : C.Hom y y),
          C.add p (C.add (C.add q (C.neg p)) (C.add (C.neg q) p)) = p := fun p q => by
        rw [← C.add_assoc (C.add q (C.neg p)) (C.neg q) p, C.add_comm q (C.neg p),
            C.add_assoc (C.neg p) q (C.neg q), C.add_neg, dgc_add_zero, dgc_neg_add, dgc_add_zero]
      exact hcancel _ _
    let m' : C.Hom x y :=
      C.add (C.neg (C.comp (C.eps w) hx))
        (C.neg (C.comp (C.eps (C.comp (C.eps b) z)) hx))
    have hdm' : C.d m' = C.add (C.add (C.comp f a') (C.neg (C.comp b' f))) (C.neg m) := by
      have hdeb : C.d (C.eps b) = C.zero := by
        rw [dgc_d_eps, hdb, dgc_eps_zero, dgc_neg_zero]
      have hdebz : C.d (C.comp (C.eps b) z) = C.zero := by
        rw [C.d_comp, hdeb, hdz, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add]
      have hdm'_lhs : C.d m' =
          C.add (C.add (C.comp (C.eps b) (C.comp f hx)) (C.neg (C.comp w (C.d hx))))
            (C.neg (C.comp (C.comp (C.eps b) z) (C.d hx))) := by
        dsimp only [m']
        rw [C.d_add, dgc_d_neg, dgc_d_neg, C.d_comp, dgc_d_eps, hdw, C.eps_comp,
            dgc_eps_deg0 C hf0, dgc_comp_neg_left, C.eps_eps, dgc_neg_add_dist, dgc_neg_neg,
            C.d_comp, dgc_d_eps, hdebz, dgc_eps_zero, dgc_neg_zero,
            dgc_comp_zero_left, C.zero_add, C.eps_eps, C.comp_assoc]
      rw [hdm'_lhs]
      -- Now expand RHS: (f*a' - b'*f) - m = w - b'*f
      have hrhs1 : C.add (C.add (C.comp f a') (C.neg (C.comp b' f))) (C.neg m) =
          C.add w (C.neg (C.comp b' f)) := by
        dsimp only [w]
        rw [C.add_assoc (C.comp f a'), C.add_comm (C.neg (C.comp b' f)) (C.neg m), ← C.add_assoc]
      rw [hrhs1]
      dsimp only [b']
      rw [C.comp_add_left _ _ f, C.comp_add_left _ _ f, dgc_comp_neg_left,
          dgc_neg_add_dist, dgc_neg_add_dist, dgc_neg_neg,
          C.comp_assoc w g f, C.comp_assoc (C.eps b) hy f,
          C.comp_assoc (C.eps b) (C.comp z g) f, C.comp_assoc z g f,
          hgf', C.comp_add_right w (C.id x) (C.d hx), C.comp_id,
          C.comp_add_right z (C.id x) (C.d hx), C.comp_id,
          C.comp_add_right (C.eps b) z (C.comp z (C.d hx)),
          dgc_neg_add_dist C w (C.comp w (C.d hx)),
          dgc_neg_add_dist C (C.comp (C.eps b) z) (C.comp (C.eps b) (C.comp z (C.d hx)))]
      -- Simplify w + ((-w + -w*(d hx)) + eps(b)*(hy*f)) + (-eps(b)*z + -eps(b)*(z*(d hx)))
      have hhyf : C.add (C.comp (C.eps b) (C.comp hy f)) (C.neg (C.comp (C.eps b) z)) =
          C.comp (C.eps b) (C.comp f hx) := by
        dsimp only [z]
        rw [C.comp_add_right, dgc_comp_neg_right, dgc_neg_add_dist, dgc_neg_neg,
            ← C.add_assoc, C.add_neg, C.zero_add]
      have hw_cancel : C.add w (C.add (C.neg w) (C.neg (C.comp w (C.d hx)))) =
          C.neg (C.comp w (C.d hx)) := by
        rw [← C.add_assoc, C.add_neg, C.zero_add]
      rw [← C.add_assoc, ← C.add_assoc, ← C.add_assoc w, hw_cancel,
          C.add_assoc (C.neg (C.comp w (C.d hx))) (C.comp (C.eps b) (C.comp hy f)) (C.neg (C.comp (C.eps b) z)),
          hhyf, C.add_comm (C.neg (C.comp w (C.d hx))) (C.comp (C.eps b) (C.comp f hx)),
          C.comp_assoc (C.eps b) z (C.d hx)]
    -- Check degrees of (a', b', m')
    have hw_deg : C.isDeg (n - 1) w := by
      have h1 : C.isDeg (n - 1) (C.comp f a') := by
        have := C.isDeg_comp 0 (n - 1) f a' hf0 ha'
        rw [Int.zero_add] at this; exact this
      exact C.isDeg_add (n - 1) _ _ h1 (C.isDeg_neg (n - 1) m hu.2.2)
    have hz_deg : C.isDeg (-1) z := by
      have h1 : C.isDeg (-1) (C.comp hy f) := by
        have := C.isDeg_comp (-1) 0 hy f hhy hf0
        rw [Int.add_zero] at this; exact this
      have h2 : C.isDeg (-1) (C.comp f hx) := by
        have := C.isDeg_comp 0 (-1) f hx hf0 hhx
        rw [Int.zero_add] at this; exact this
      exact C.isDeg_add (-1) _ _ h1 (C.isDeg_neg (-1) _ h2)
    have hb'_deg : C.isDeg (n - 1) b' := by
      have h1 : C.isDeg (n - 1) (C.comp w g) := by
        have := C.isDeg_comp (n - 1) 0 w g hw_deg hg0
        rw [Int.add_zero] at this; exact this
      have h2 : C.isDeg (n - 1) (C.comp (C.eps b) hy) := by
        have := C.isDeg_comp n (-1) (C.eps b) hy (isDeg_eps_hom C n b hu.2.1) hhy
        have heq : n + -1 = n - 1 := by omega
        rw [heq] at this; exact this
      have h3 : C.isDeg (n - 1) (C.comp (C.eps b) (C.comp z g)) := by
        have hzg : C.isDeg (-1) (C.comp z g) := by
          have := C.isDeg_comp (-1) 0 z g hz_deg hg0
          rw [Int.add_zero] at this; exact this
        have := C.isDeg_comp n (-1) (C.eps b) (C.comp z g) (isDeg_eps_hom C n b hu.2.1) hzg
        have heq : n + -1 = n - 1 := by omega
        rw [heq] at this; exact this
      exact C.isDeg_add (n - 1) _ _ (C.isDeg_add (n - 1) _ _ h1 (C.isDeg_neg _ _ h2)) h3
    have hm'_deg : C.isDeg (n - 1 - 1) m' := by
      have h1 : C.isDeg (n - 1 - 1) (C.comp (C.eps w) hx) := by
        have := C.isDeg_comp (n - 1) (-1) (C.eps w) hx (isDeg_eps_hom C (n - 1) w hw_deg) hhx
        have heq : n - 1 + -1 = n - 1 - 1 := by omega
        rw [heq] at this; exact this
      have h2 : C.isDeg (n - 1 - 1) (C.comp (C.eps (C.comp (C.eps b) z)) hx) := by
        have hbz : C.isDeg (n - 1) (C.comp (C.eps b) z) := by
          have := C.isDeg_comp n (-1) (C.eps b) z (isDeg_eps_hom C n b hu.2.1) hz_deg
          have heq : n + -1 = n - 1 := by omega
          rw [heq] at this; exact this
        have := C.isDeg_comp (n - 1) (-1) (C.eps (C.comp (C.eps b) z)) hx
          (isDeg_eps_hom C (n - 1) _ hbz) hhx
        have heq : n - 1 + -1 = n - 1 - 1 := by omega
        rw [heq] at this; exact this
      exact C.isDeg_add _ _ _ (C.isDeg_neg _ _ h1) (C.isDeg_neg _ _ h2)
    refine ⟨(a', b', m'), ⟨ha', hb'_deg, hm'_deg⟩, ?_⟩
    refine Prod.ext ha_eq (Prod.ext hdb'.symm ?_)
    dsimp only [PullbackDGA]
    rw [hdm', dgc_neg_add_dist, dgc_neg_neg, ← C.add_assoc, C.add_neg, C.zero_add]

private theorem pullbackPiY_qiso (C : DGCategory.{1, 0}) (x y : C.Obj)
    (f : C.Hom x y) (g : C.Hom y x) (hx : C.Hom x x) (hy : C.Hom y y)
    (hf0 : C.isDeg 0 f) (hdf : C.d f = C.zero)
    (hg0 : C.isDeg 0 g) (hdg : C.d g = C.zero)
    (hhx : C.isDeg (-1) hx) (hgf : C.add (C.comp g f) (C.neg (C.id x)) = C.d hx)
    (hhy : C.isDeg (-1) hy) (hfg : C.add (C.comp f g) (C.neg (C.id y)) = C.d hy) :
    IsQuasiIso (pullbackPiY C x y f hf0 hdf) := by
  have hgf' : C.comp g f = C.add (C.id x) (C.d hx) := by
    have h1 : C.add (C.add (C.comp g f) (C.neg (C.id x))) (C.id x) = C.add (C.d hx) (C.id x) := by rw [hgf]
    rw [C.add_assoc, dgc_neg_add, dgc_add_zero, C.add_comm] at h1
    exact h1
  have hfg' : C.comp f g = C.add (C.id y) (C.d hy) := by
    have h1 : C.add (C.add (C.comp f g) (C.neg (C.id y))) (C.id y) = C.add (C.d hy) (C.id y) := by rw [hfg]
    rw [C.add_assoc, dgc_neg_add, dgc_add_zero, C.add_comm] at h1
    exact h1
  constructor
  · -- Surjectivity on H^n
    intro n (b : C.Hom y y) hb hdb
    dsimp only [EndDGA] at hdb
    let a : C.Hom x x := C.comp g (C.comp b f)
    let m : C.Hom x y := C.comp hy (C.comp b f)
    have ha_deg : C.isDeg n a := by
      have h1 := C.isDeg_comp n 0 b f hb hf0
      have h2 := C.isDeg_comp 0 (n + 0) g (C.comp b f) hg0 h1
      have heq : 0 + (n + 0) = n := by omega
      rw [heq] at h2; exact h2
    have hm_deg : C.isDeg (n - 1) m := by
      have h1 : C.isDeg n (C.comp b f) := by
        have := C.isDeg_comp n 0 b f hb hf0
        rw [Int.add_zero] at this; exact this
      have h2 := C.isDeg_comp (-1) n hy (C.comp b f) hhy h1
      have heq : -1 + n = n - 1 := by omega
      rw [heq] at h2; exact h2
    have hda : C.d a = C.zero := by
      dsimp only [a]
      rw [C.d_comp, hdg, dgc_comp_zero_left, C.zero_add, C.d_comp, hdb, dgc_comp_zero_left,
          C.zero_add, hdf, dgc_comp_zero_right, dgc_comp_zero_right]
    have hdm : C.d m = C.add (C.comp f a) (C.neg (C.comp b f)) := by
      dsimp only [m, a]
      have hdbf : C.d (C.comp b f) = C.zero := by
        rw [C.d_comp, hdb, hdf, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add]
      rw [C.d_comp, hdbf, dgc_comp_zero_right, dgc_add_zero, ← hfg]
      rw [C.comp_add_left, dgc_comp_neg_left, C.id_comp, C.comp_assoc]
    refine ⟨(a, b, m), C.zero, ⟨ha_deg, hb, hm_deg⟩, ?_, C.isDeg_zero (n - 1), ?_⟩
    · refine Prod.ext hda (Prod.ext hdb ?_)
      dsimp only [PullbackDGA]
      rw [hdm, C.add_neg]
    · dsimp only [pullbackPiY, EndDGA, DGAlgebra.sub]
      rw [C.add_neg, dgc_d_zero]
  · -- Injectivity on H^n
    intro n u hu hdu ⟨(b' : C.Hom y y), hb', hb_eq⟩
    rcases u with ⟨a, b, m⟩
    dsimp only [pullbackPiY, EndDGA] at hb_eq
    have hda : C.d a = C.zero := congrArg Prod.fst hdu
    have hdb : C.d b = C.zero := congrArg (fun p => p.2.1) hdu
    have hdm_eq : C.add (C.add (C.comp f a) (C.neg (C.comp b f))) (C.neg (C.d m)) = C.zero :=
      congrArg (fun p => p.2.2) hdu
    have hdm : C.d m = C.add (C.comp f a) (C.neg (C.comp b f)) :=
      (dgc_eq_of_sub_eq_zero C hdm_eq).symm
    let w : C.Hom x y := C.add (C.comp b' f) m
    have hdw : C.d w = C.comp f a := by
      dsimp only [w]
      rw [C.d_add, C.d_comp, hdf, dgc_comp_zero_right, dgc_add_zero, ← hb_eq, hdm,
          C.add_comm (C.comp f a) (C.neg (C.comp b f)), ← C.add_assoc, C.add_neg, C.zero_add]
    let z : C.Hom x y := C.add (C.comp hy f) (C.neg (C.comp f hx))
    have hdz : C.d z = C.zero := by
      dsimp only [z]
      rw [C.d_add, C.d_comp, hdf, dgc_comp_zero_right, dgc_add_zero,
          dgc_d_neg, C.d_comp, hdf, dgc_comp_zero_left, C.zero_add, dgc_eps_deg0 C hf0,
          ← hfg, ← hgf]
      rw [C.comp_add_left, dgc_comp_neg_left, C.id_comp,
          C.comp_add_right, dgc_comp_neg_right, C.comp_id, C.comp_assoc, C.add_neg]
    let a' : C.Hom x x :=
      C.add (C.add (C.comp g w) (C.neg (C.comp hx a)))
        (C.neg (C.comp g (C.comp z a)))
    have hda' : C.d a' = a := by
      dsimp only [a']
      have hdza : C.d (C.comp z a) = C.zero := by
        rw [C.d_comp, hdz, hda, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add]
      rw [C.d_add, C.d_add, C.d_comp, hdg, dgc_comp_zero_left, C.zero_add,
          dgc_eps_deg0 C hg0, hdw, dgc_d_neg, C.d_comp, hda, dgc_comp_zero_right, dgc_add_zero,
          dgc_d_neg, C.d_comp, hdg, hdza, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add,
          dgc_neg_zero, dgc_add_zero, ← hgf, ← C.comp_assoc]
      rw [C.comp_add_left, dgc_comp_neg_left, C.id_comp,
          dgc_neg_add_dist, dgc_neg_neg, ← C.add_assoc, C.add_neg, C.zero_add]
    let m' : C.Hom x y := C.add (C.comp hy w) (C.neg (C.comp hy (C.comp z a)))
    have hdm' : C.d m' = C.add (C.add (C.comp f a') (C.neg (C.comp b' f))) (C.neg m) := by
      have hdza : C.d (C.comp z a) = C.zero := by
        rw [C.d_comp, hdz, hda, dgc_comp_zero_left, dgc_comp_zero_right, C.zero_add]
      have hdm'_lhs : C.d m' =
          C.add (C.add (C.comp (C.d hy) w) (C.neg (C.comp hy (C.comp f a))))
            (C.neg (C.comp (C.d hy) (C.comp z a))) := by
        dsimp only [m']
        rw [C.d_add, C.d_comp, dgc_eps_degm1 C hhy, dgc_comp_neg_left, hdw,
            dgc_d_neg, C.d_comp, hdza, dgc_comp_zero_right, dgc_add_zero]
      rw [hdm'_lhs]
      -- RHS = f*a' - w
      have hrhs1 : C.add (C.add (C.comp f a') (C.neg (C.comp b' f))) (C.neg m) =
          C.add (C.comp f a') (C.neg w) := by
        dsimp only [w]
        rw [dgc_neg_add_dist, C.add_assoc]
      rw [hrhs1]
      dsimp only [a']
      rw [C.comp_add_right f, C.comp_add_right f, dgc_comp_neg_right, dgc_comp_neg_right,
          ← C.comp_assoc f g w, ← C.comp_assoc f hx a, ← C.comp_assoc f g (C.comp z a),
          hfg', C.comp_add_left (C.id y) (C.d hy) w, C.id_comp,
          C.comp_add_left (C.id y) (C.d hy) (C.comp z a), C.id_comp,
          dgc_neg_add_dist]
      -- Simplify ((w + (d hy)*w) + -(f*hx)*a) + (-(z*a) + -(d hy)*(z*a)) + -w
      have hza : C.add (C.neg (C.comp (C.comp f hx) a)) (C.neg (C.comp z a)) =
          C.neg (C.comp hy (C.comp f a)) := by
        dsimp only [z]
        rw [C.comp_add_left, dgc_comp_neg_left, dgc_neg_add_dist, dgc_neg_neg,
            C.add_comm (C.neg (C.comp (C.comp hy f) a)) (C.comp (C.comp f hx) a),
            ← C.add_assoc, dgc_neg_add, C.zero_add, C.comp_assoc]
      calc C.add (C.add (C.comp (C.d hy) w) (C.neg (C.comp hy (C.comp f a))))
            (C.neg (C.comp (C.d hy) (C.comp z a)))
          = C.add (C.add (C.comp (C.d hy) w)
              (C.add (C.neg (C.comp (C.comp f hx) a)) (C.neg (C.comp z a))))
            (C.neg (C.comp (C.d hy) (C.comp z a))) := by rw [hza]
        _ = C.add (C.add (C.add (C.add w (C.comp (C.d hy) w)) (C.neg (C.comp (C.comp f hx) a)))
              (C.add (C.neg (C.comp z a)) (C.neg (C.comp (C.d hy) (C.comp z a))))) (C.neg w) := by
              rw [C.add_assoc w (C.comp (C.d hy) w),
                  C.add_assoc w (C.add (C.comp (C.d hy) w) (C.neg (C.comp (C.comp f hx) a))),
                  C.add_comm w _, C.add_assoc _ w (C.neg w), C.add_neg, dgc_add_zero,
                  ← C.add_assoc (C.comp (C.d hy) w) (C.neg (C.comp (C.comp f hx) a)) (C.neg (C.comp z a)),
                  C.add_assoc (C.add (C.comp (C.d hy) w) (C.neg (C.comp (C.comp f hx) a)))
                    (C.neg (C.comp z a)) (C.neg (C.comp (C.d hy) (C.comp z a)))]
    have hw_deg : C.isDeg (n - 1) w := by
      have h1 : C.isDeg (n - 1) (C.comp b' f) := by
        have := C.isDeg_comp (n - 1) 0 b' f hb' hf0
        rw [Int.add_zero] at this; exact this
      exact C.isDeg_add (n - 1) _ _ h1 hu.2.2
    have hz_deg : C.isDeg (-1) z := by
      have h1 : C.isDeg (-1) (C.comp hy f) := by
        have := C.isDeg_comp (-1) 0 hy f hhy hf0
        rw [Int.add_zero] at this; exact this
      have h2 : C.isDeg (-1) (C.comp f hx) := by
        have := C.isDeg_comp 0 (-1) f hx hf0 hhx
        rw [Int.zero_add] at this; exact this
      exact C.isDeg_add (-1) _ _ h1 (C.isDeg_neg (-1) _ h2)
    have ha'_deg : C.isDeg (n - 1) a' := by
      have h1 : C.isDeg (n - 1) (C.comp g w) := by
        have := C.isDeg_comp 0 (n - 1) g w hg0 hw_deg
        rw [Int.zero_add] at this; exact this
      have h2 : C.isDeg (n - 1) (C.comp hx a) := by
        have := C.isDeg_comp (-1) n hx a hhx hu.1
        have heq : -1 + n = n - 1 := by omega
        rw [heq] at this; exact this
      have h3 : C.isDeg (n - 1) (C.comp g (C.comp z a)) := by
        have hza : C.isDeg (n - 1) (C.comp z a) := by
          have := C.isDeg_comp (-1) n z a hz_deg hu.1
          have heq : -1 + n = n - 1 := by omega
          rw [heq] at this; exact this
        have := C.isDeg_comp 0 (n - 1) g (C.comp z a) hg0 hza
        rw [Int.zero_add] at this; exact this
      exact C.isDeg_add (n - 1) _ _ (C.isDeg_add (n - 1) _ _ h1 (C.isDeg_neg _ _ h2))
        (C.isDeg_neg _ _ h3)
    have hm'_deg : C.isDeg (n - 1 - 1) m' := by
      have h1 : C.isDeg (n - 1 - 1) (C.comp hy w) := by
        have := C.isDeg_comp (-1) (n - 1) hy w hhy hw_deg
        have heq : -1 + (n - 1) = n - 1 - 1 := by omega
        rw [heq] at this; exact this
      have h2 : C.isDeg (n - 1 - 1) (C.comp hy (C.comp z a)) := by
        have hza : C.isDeg (n - 1) (C.comp z a) := by
          have := C.isDeg_comp (-1) n z a hz_deg hu.1
          have heq : -1 + n = n - 1 := by omega
          rw [heq] at this; exact this
        have := C.isDeg_comp (-1) (n - 1) hy (C.comp z a) hhy hza
        have heq : -1 + (n - 1) = n - 1 - 1 := by omega
        rw [heq] at this; exact this
      exact C.isDeg_add _ _ _ h1 (C.isDeg_neg _ _ h2)
    refine ⟨(a', b', m'), ⟨ha'_deg, hb', hm'_deg⟩, ?_⟩
    refine Prod.ext hda'.symm (Prod.ext hb_eq ?_)
    dsimp only [PullbackDGA]
    rw [hdm', dgc_neg_add_dist, dgc_neg_neg, ← C.add_assoc, C.add_neg, C.zero_add]

private theorem part2_cond3_to_cond2 (A B : DGAlgebra) (h : Cond3 A B) : Cond2 A B := by
  rcases h with ⟨C, x, y, ⟨f, g, hx, hy, hf0, hdf, hg0, hdg, hhx, hgf, hhy, hfg⟩, ⟨eA⟩, ⟨eB⟩⟩
  let P := PullbackDGA C x y f hf0 hdf
  let eA' : DGAIso (EndDGA C x) A := ⟨eA.invHom, eA.toHom, eA.right_inv, eA.left_inv⟩
  let eB' : DGAIso (EndDGA C y) B := ⟨eB.invHom, eB.toHom, eB.right_inv, eB.left_inv⟩
  refine ⟨P, compDGAHom eA'.toHom (pullbackPiX C x y f hf0 hdf),
             compDGAHom eB'.toHom (pullbackPiY C x y f hf0 hdf),
             isQuasiIso_comp_iso_left eA' _ (pullbackPiX_qiso C x y f g hx hy hf0 hdf hg0 hdg hhx hgf hhy hfg),
             isQuasiIso_comp_iso_left eB' _ (pullbackPiY_qiso C x y f g hx hy hf0 hdf hg0 hdg hhx hgf hhy hfg)⟩

/-! ## Part 3: Witness for Cond1 A B ∧ ¬ Cond3 A B -/

/-- The DG-algebra Z concentrated in degree 0 with zero differential. -/
private def ZDGA : DGAlgebra where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  d _ := 0
  eps a := a
  isDeg n a := n = 0 ∨ a = 0
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  d_add _ _ := rfl
  d_d _ := rfl
  d_mul _ _ := by simp
  eps_add _ _ := rfl
  eps_mul _ _ := rfl
  eps_eps _ := rfl
  eps_d _ := rfl
  isDeg_zero _ := Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add n a b ha hb := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  isDeg_neg n a ha := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  isDeg_mul p q a b ha hb := by
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Int.mul_zero a)
    · exact Or.inr (Int.zero_mul b)
  isDeg_d _ _ _ := Or.inr rfl
  isDeg_eps n a ha := by
    rcases ha with rfl | rfl
    · simp
    · split <;> rfl
  isDeg_disjoint p q a hpq hp hq := by
    rcases hp with rfl | rfl
    · rcases hq with h | rfl
      · exact absurd h.symm hpq
      · rfl
    · rfl

/-- The DG-algebra B = Z + Z*x + Z*y with |x| = 1, |y| = 2, dx = y, B^{>0} * B^{>0} = 0. -/
private def AcycExtDGA : DGAlgebra where
  carrier := Int × Int × Int
  zero := (0, 0, 0)
  one := (1, 0, 0)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2)
  mul u v := (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2 + u.2.2 * v.1)
  d u := (0, 0, u.2.1)
  eps u := (u.1, -u.2.1, u.2.2)
  isDeg n u :=
    (n = 0 ∧ u.2.1 = 0 ∧ u.2.2 = 0) ∨
    (n = 1 ∧ u.1 = 0 ∧ u.2.2 = 0) ∨
    (n = 2 ∧ u.1 = 0 ∧ u.2.1 = 0) ∨
    (u.1 = 0 ∧ u.2.1 = 0 ∧ u.2.2 = 0)
  add_assoc a b c := by
    refine Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  add_comm a b := by
    refine Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  zero_add a := by
    refine Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_neg a := by
    refine Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _))
  mul_assoc a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    refine Prod.ext (Int.mul_assoc _ _ _) (Prod.ext ?_ ?_)
    · dsimp only
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
    · dsimp only
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul a := by
    rcases a with ⟨a0, a1, a2⟩; simp
  mul_one a := by
    rcases a with ⟨a0, a1, a2⟩; simp
  left_distrib a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    refine Prod.ext (Int.mul_add _ _ _) (Prod.ext ?_ ?_) <;>
    · dsimp only
      rw [Int.mul_add, Int.mul_add]
      omega
  right_distrib a b c := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
    refine Prod.ext (Int.add_mul _ _ _) (Prod.ext ?_ ?_) <;>
    · dsimp only
      rw [Int.add_mul, Int.add_mul]
      omega
  d_add a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; simp
  d_d a := rfl
  d_mul a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    simp [Int.add_comm]
  eps_add a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; omega
  eps_mul a b := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; rw [Int.mul_neg, Int.neg_mul]; omega
  eps_eps a := by
    rcases a with ⟨a0, a1, a2⟩; simp
  eps_d a := by
    rcases a with ⟨a0, a1, a2⟩; simp
  isDeg_zero _ := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  isDeg_one := Or.inl ⟨rfl, rfl, rfl⟩
  isDeg_add n a b ha hb := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hb with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first
      | omega
      | (left; exact ⟨by omega, by simp, by simp⟩)
      | (right; left; exact ⟨by omega, by simp, by simp⟩)
      | (right; right; left; exact ⟨by omega, by simp, by simp⟩)
      | (right; right; right; exact ⟨by simp, by simp, by simp⟩)
  isDeg_neg n a ha := by
    rcases a with ⟨a0, a1, a2⟩
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; simp
    · right; left; simp
    · right; right; left; simp
    · right; right; right; simp
  isDeg_mul p q a b ha hb := by
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first
      | (left; exact ⟨by omega, by simp, by simp⟩)
      | (right; left; exact ⟨by omega, by simp, by simp⟩)
      | (right; right; left; exact ⟨by omega, by simp, by simp⟩)
      | (right; right; right; exact ⟨by simp, by simp, by simp⟩)
  isDeg_d n a ha := by
    rcases a with ⟨a0, a1, a2⟩
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; right; right; simp
    · right; right; left; simp
    · right; right; right; simp
    · right; right; right; simp
  isDeg_eps n a ha := by
    rcases a with ⟨a0, a1, a2⟩
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp
    · simp
    · simp
    · split <;> simp
  isDeg_disjoint p q a hpq hp hq := by
    rcases a with ⟨a0, a1, a2⟩
    rcases hp with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    rcases hq with ⟨h, k1, k2⟩ | ⟨h, k1, k2⟩ | ⟨h, k1, k2⟩ | ⟨k0, k1, k2⟩ <;>
    first | omega | (dsimp only at *; simp_all)

private def zToAcycExt : DGAHom ZDGA AcycExtDGA where
  toFun a := (a, 0, 0)
  map_one := rfl
  map_add _ _ := rfl
  map_mul := fun (a b : Int) => by
    show (Int.mul a b, (0 : Int), (0 : Int)) = (a * b, a * 0 + 0 * b, a * 0 + 0 * b)
    simp [Int.mul_zero, Int.zero_mul]
  map_d _ := rfl
  map_eps _ := rfl
  map_deg n a ha := by
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

private theorem part3_cond1_not_cond3 : ∃ A B, Cond1 A B ∧ ¬ Cond3 A B := by
  refine ⟨ZDGA, AcycExtDGA, ?_, ?_⟩
  · refine ⟨zToAcycExt, ?_, ?_⟩
    · intro n y hy hdy
      rcases y with ⟨y0, y1, y2⟩
      have hy1 : y1 = 0 := congrArg (fun p => p.2.2) hdy
      subst hy1
      rcases hy with ⟨rfl, _, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _, rfl⟩
      · refine ⟨y0, (0, 0, 0), Or.inl rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ?_⟩
        simp [DGAlgebra.sub, zToAcycExt, AcycExtDGA]; omega
      · refine ⟨(0 : Int), (0, 0, 0), Or.inr rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ?_⟩
        simp [DGAlgebra.sub, zToAcycExt, AcycExtDGA]
      · refine ⟨(0 : Int), (0, -y2, 0), Or.inr rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
        simp [DGAlgebra.sub, zToAcycExt, AcycExtDGA]
      · refine ⟨(0 : Int), (0, 0, 0), Or.inr rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ?_⟩
        simp [DGAlgebra.sub, zToAcycExt, AcycExtDGA]
    · intro n x hx _ ⟨b, hb, hfb⟩
      rcases b with ⟨b0, b1, b2⟩
      have hx0 : x = (0 : Int) := congrArg Prod.fst hfb
      subst hx0
      exact ⟨(0 : Int), Or.inr rfl, rfl⟩
  · rintro ⟨C, u, v, ⟨f, g, hu, hv, hf0, hdf, hg0, hdg, hhu, hgf, hhv, hfg⟩, ⟨eA⟩, ⟨eB⟩⟩
    -- Degree -1 vanishes in both ZDGA and AcycExtDGA, so hu = 0 and hv = 0!
    have hu_zero : hu = C.zero := by
      have hdeg := eA.invHom.map_deg (-1) hu hhu
      have h0 : eA.invHom.toFun hu = ZDGA.zero := by
        rcases hdeg with h | h
        · omega
        · exact h
      exact (eA.right_inv hu).symm.trans ((congrArg eA.toHom.toFun h0).trans (dga_hom_zero eA.toHom))
    have hv_zero : hv = C.zero := by
      have hdeg := eB.invHom.map_deg (-1) hv hhv
      have h0 : eB.invHom.toFun hv = AcycExtDGA.zero := by
        rcases hdeg with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h1, h2, h3⟩
        · omega
        · omega
        · omega
        · exact Prod.ext h1 (Prod.ext h2 h3)
      exact (eB.right_inv hv).symm.trans ((congrArg eB.toHom.toFun h0).trans (dga_hom_zero eB.toHom))
    rw [hu_zero, dgc_d_zero] at hgf
    rw [hv_zero, dgc_d_zero] at hfg
    have hgf_strict : C.comp g f = C.id u := dgc_eq_of_sub_eq_zero C hgf
    have hfg_strict : C.comp f g = C.id v := dgc_eq_of_sub_eq_zero C hfg
    -- Now transport the degree-1 element (0, 1, 0) in AcycExtDGA to ZDGA!
    let xB : AcycExtDGA.carrier := (0, 1, 0)
    have hxB_deg : AcycExtDGA.isDeg 1 xB := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    let k : C.Hom v v := eB.toHom.toFun xB
    have hk_deg : C.isDeg 1 k := eB.toHom.map_deg 1 xB hxB_deg
    let k' : C.Hom u u := C.comp g (C.comp k f)
    have hk'_deg : C.isDeg 1 k' := by
      have h1 := C.isDeg_comp 1 0 k f hk_deg hf0
      have h2 := C.isDeg_comp 0 (1 + 0) g (C.comp k f) hg0 h1
      simpa using h2
    have hk'_zero : k' = C.zero := by
      have hdeg := eA.invHom.map_deg 1 k' hk'_deg
      have h0 : eA.invHom.toFun k' = ZDGA.zero := by
        rcases hdeg with h | h
        · omega
        · exact h
      exact (eA.right_inv k').symm.trans ((congrArg eA.toHom.toFun h0).trans (dga_hom_zero eA.toHom))
    have hk_zero : k = C.zero := by
      dsimp only [k'] at hk'_zero
      calc k = C.comp (C.id v) (C.comp k (C.id v)) := by rw [C.comp_id, C.id_comp]
        _ = C.comp (C.comp f g) (C.comp k (C.comp f g)) := by rw [hfg_strict]
        _ = C.comp f (C.comp g (C.comp (C.comp k f) g)) := by
              rw [C.comp_assoc, ← C.comp_assoc k f g]
        _ = C.comp f (C.comp (C.comp g (C.comp k f)) g) := by
              rw [← C.comp_assoc g (C.comp k f) g]
        _ = C.comp f (C.comp C.zero g) := by rw [hk'_zero]
        _ = C.zero := by rw [dgc_comp_zero_left, dgc_comp_zero_right]
    have hxB_zero : xB = AcycExtDGA.zero :=
      (eB.left_inv xB).symm.trans ((congrArg eB.invHom.toFun hk_zero).trans (dga_hom_zero eB.invHom))
    have h10 : (1 : Int) = 0 := congrArg (fun p => p.2.1) hxB_zero
    omega

/-! ## Part 4: Witness for Cond3 A B ∧ ¬ Cond1 A B -/

/-- Additive maps between simple finite-rank free abelian groups used for the 2-term complex V. -/
private structure TwoTermComplex where
  C0 : Type
  C1 : Type
  zero0 : C0
  add0 : C0 → C0 → C0
  neg0 : C0 → C0
  zero1 : C1
  add1 : C1 → C1 → C1
  neg1 : C1 → C1
  d : C0 → C1
  add0_assoc : ∀ a b c, add0 (add0 a b) c = add0 a (add0 b c)
  add0_comm : ∀ a b, add0 a b = add0 b a
  zero0_add : ∀ a, add0 zero0 a = a
  add0_neg : ∀ a, add0 a (neg0 a) = zero0
  add1_assoc : ∀ a b c, add1 (add1 a b) c = add1 a (add1 b c)
  add1_comm : ∀ a b, add1 a b = add1 b a
  zero1_add : ∀ a, add1 zero1 a = a
  add1_neg : ∀ a, add1 a (neg1 a) = zero1
  d_add : ∀ a b, d (add0 a b) = add1 (d a) (d b)

private theorem ttc_add0_zero (X : TwoTermComplex) (a : X.C0) : X.add0 a X.zero0 = a := by
  rw [X.add0_comm, X.zero0_add]

private theorem ttc_neg0_add (X : TwoTermComplex) (a : X.C0) : X.add0 (X.neg0 a) a = X.zero0 := by
  rw [X.add0_comm, X.add0_neg]

private theorem ttc_neg0_zero (X : TwoTermComplex) : X.neg0 X.zero0 = X.zero0 := by
  have h := X.add0_neg X.zero0; rw [X.zero0_add] at h; exact h

private theorem ttc_neg0_neg (X : TwoTermComplex) (a : X.C0) : X.neg0 (X.neg0 a) = a := by
  have h : X.add0 (X.neg0 (X.neg0 a)) (X.add0 (X.neg0 a) a) = X.neg0 (X.neg0 a) := by
    rw [ttc_neg0_add, ttc_add0_zero]
  rw [← X.add0_assoc, ttc_neg0_add, X.zero0_add] at h
  exact h.symm

private theorem ttc_neg0_add_dist (X : TwoTermComplex) (a b : X.C0) :
    X.neg0 (X.add0 a b) = X.add0 (X.neg0 a) (X.neg0 b) := by
  have h : X.add0 (X.add0 a b) (X.add0 (X.neg0 a) (X.neg0 b)) = X.zero0 := by
    rw [X.add0_assoc, ← X.add0_assoc b, X.add0_comm b, X.add0_assoc, ← X.add0_assoc a,
        X.add0_neg, X.zero0_add, X.add0_neg]
  have h2 : X.add0 (X.neg0 (X.add0 a b)) (X.add0 (X.add0 a b) (X.add0 (X.neg0 a) (X.neg0 b))) =
      X.neg0 (X.add0 a b) := by rw [h, ttc_add0_zero]
  rw [← X.add0_assoc, ttc_neg0_add, X.zero0_add] at h2
  exact h2.symm

private theorem ttc_add1_zero (X : TwoTermComplex) (a : X.C1) : X.add1 a X.zero1 = a := by
  rw [X.add1_comm, X.zero1_add]

private theorem ttc_neg1_add (X : TwoTermComplex) (a : X.C1) : X.add1 (X.neg1 a) a = X.zero1 := by
  rw [X.add1_comm, X.add1_neg]

private theorem ttc_neg1_zero (X : TwoTermComplex) : X.neg1 X.zero1 = X.zero1 := by
  have h := X.add1_neg X.zero1; rw [X.zero1_add] at h; exact h

private theorem ttc_neg1_neg (X : TwoTermComplex) (a : X.C1) : X.neg1 (X.neg1 a) = a := by
  have h : X.add1 (X.neg1 (X.neg1 a)) (X.add1 (X.neg1 a) a) = X.neg1 (X.neg1 a) := by
    rw [ttc_neg1_add, ttc_add1_zero]
  rw [← X.add1_assoc, ttc_neg1_add, X.zero1_add] at h
  exact h.symm

private theorem ttc_neg1_add_dist (X : TwoTermComplex) (a b : X.C1) :
    X.neg1 (X.add1 a b) = X.add1 (X.neg1 a) (X.neg1 b) := by
  have h : X.add1 (X.add1 a b) (X.add1 (X.neg1 a) (X.neg1 b)) = X.zero1 := by
    rw [X.add1_assoc, ← X.add1_assoc b, X.add1_comm b, X.add1_assoc, ← X.add1_assoc a,
        X.add1_neg, X.zero1_add, X.add1_neg]
  have h2 : X.add1 (X.neg1 (X.add1 a b)) (X.add1 (X.add1 a b) (X.add1 (X.neg1 a) (X.neg1 b))) =
      X.neg1 (X.add1 a b) := by rw [h, ttc_add1_zero]
  rw [← X.add1_assoc, ttc_neg1_add, X.zero1_add] at h2
  exact h2.symm

private theorem ttc_d_zero (X : TwoTermComplex) : X.d X.zero0 = X.zero1 := by
  have h : X.d X.zero0 = X.add1 (X.d X.zero0) (X.d X.zero0) := by
    have := X.d_add X.zero0 X.zero0; rw [X.zero0_add] at this; exact this
  have h2 : X.add1 (X.d X.zero0) (X.neg1 (X.d X.zero0)) =
      X.add1 (X.add1 (X.d X.zero0) (X.d X.zero0)) (X.neg1 (X.d X.zero0)) := by rw [← h]
  rw [X.add1_neg, X.add1_assoc, X.add1_neg, ttc_add1_zero] at h2
  exact h2.symm

private theorem ttc_d_neg (X : TwoTermComplex) (a : X.C0) : X.d (X.neg0 a) = X.neg1 (X.d a) := by
  have h : X.add1 (X.d a) (X.d (X.neg0 a)) = X.zero1 := by
    rw [← X.d_add, X.add0_neg, ttc_d_zero]
  have h2 : X.add1 (X.neg1 (X.d a)) (X.add1 (X.d a) (X.d (X.neg0 a))) = X.neg1 (X.d a) := by
    rw [h, ttc_add1_zero]
  rw [← X.add1_assoc, ttc_neg1_add, X.zero1_add] at h2
  exact h2

private theorem ttc_add0_four (X : TwoTermComplex) (a b c d : X.C0) :
    X.add0 (X.add0 a b) (X.add0 c d) = X.add0 (X.add0 a c) (X.add0 b d) := by
  rw [X.add0_assoc a b, ← X.add0_assoc b c d, X.add0_comm b c, X.add0_assoc c b d, ← X.add0_assoc a c]

private theorem ttc_add1_four (X : TwoTermComplex) (a b c d : X.C1) :
    X.add1 (X.add1 a b) (X.add1 c d) = X.add1 (X.add1 a c) (X.add1 b d) := by
  rw [X.add1_assoc a b, ← X.add1_assoc b c d, X.add1_comm b c, X.add1_assoc c b d, ← X.add1_assoc a c]

/-- Graded Hom-complex between two 2-term complexes (degrees -1, 0, 1). -/
private structure TTCHom (X Y : TwoTermComplex) where
  fm1 : X.C1 → Y.C0
  f00 : X.C0 → Y.C0
  f11 : X.C1 → Y.C1
  fp1 : X.C0 → Y.C1
  fm1_add : ∀ a b, fm1 (X.add1 a b) = Y.add0 (fm1 a) (fm1 b)
  f00_add : ∀ a b, f00 (X.add0 a b) = Y.add0 (f00 a) (f00 b)
  f11_add : ∀ a b, f11 (X.add1 a b) = Y.add1 (f11 a) (f11 b)
  fp1_add : ∀ a b, fp1 (X.add0 a b) = Y.add1 (fp1 a) (fp1 b)

private theorem TTCHom.ext {X Y : TwoTermComplex} {f g : TTCHom X Y}
    (hm1 : ∀ x, f.fm1 x = g.fm1 x) (h00 : ∀ x, f.f00 x = g.f00 x)
    (h11 : ∀ x, f.f11 x = g.f11 x) (hp1 : ∀ x, f.fp1 x = g.fp1 x) : f = g := by
  cases f; cases g
  have e1 := funext hm1; have e2 := funext h00; have e3 := funext h11; have e4 := funext hp1
  subst e1; subst e2; subst e3; subst e4; rfl

private theorem ttc_map00_zero {X Y : TwoTermComplex} (f : TTCHom X Y) : f.f00 X.zero0 = Y.zero0 := by
  have h : f.f00 X.zero0 = Y.add0 (f.f00 X.zero0) (f.f00 X.zero0) := by
    have := f.f00_add X.zero0 X.zero0; rw [X.zero0_add] at this; exact this
  have h2 : Y.add0 (f.f00 X.zero0) (Y.neg0 (f.f00 X.zero0)) =
      Y.add0 (Y.add0 (f.f00 X.zero0) (f.f00 X.zero0)) (Y.neg0 (f.f00 X.zero0)) := by rw [← h]
  rw [Y.add0_neg, Y.add0_assoc, Y.add0_neg, ttc_add0_zero] at h2; exact h2.symm

private theorem ttc_map00_neg {X Y : TwoTermComplex} (f : TTCHom X Y) (a : X.C0) :
    f.f00 (X.neg0 a) = Y.neg0 (f.f00 a) := by
  have h : Y.add0 (f.f00 a) (f.f00 (X.neg0 a)) = Y.zero0 := by
    rw [← f.f00_add, X.add0_neg, ttc_map00_zero]
  have h2 : Y.add0 (Y.neg0 (f.f00 a)) (Y.add0 (f.f00 a) (f.f00 (X.neg0 a))) = Y.neg0 (f.f00 a) := by
    rw [h, ttc_add0_zero]
  rw [← Y.add0_assoc, ttc_neg0_add, Y.zero0_add] at h2; exact h2

private theorem ttc_mapm1_zero {X Y : TwoTermComplex} (f : TTCHom X Y) : f.fm1 X.zero1 = Y.zero0 := by
  have h : f.fm1 X.zero1 = Y.add0 (f.fm1 X.zero1) (f.fm1 X.zero1) := by
    have := f.fm1_add X.zero1 X.zero1; rw [X.zero1_add] at this; exact this
  have h2 : Y.add0 (f.fm1 X.zero1) (Y.neg0 (f.fm1 X.zero1)) =
      Y.add0 (Y.add0 (f.fm1 X.zero1) (f.fm1 X.zero1)) (Y.neg0 (f.fm1 X.zero1)) := by rw [← h]
  rw [Y.add0_neg, Y.add0_assoc, Y.add0_neg, ttc_add0_zero] at h2; exact h2.symm

private theorem ttc_mapm1_neg {X Y : TwoTermComplex} (f : TTCHom X Y) (a : X.C1) :
    f.fm1 (X.neg1 a) = Y.neg0 (f.fm1 a) := by
  have h : Y.add0 (f.fm1 a) (f.fm1 (X.neg1 a)) = Y.zero0 := by
    rw [← f.fm1_add, X.add1_neg, ttc_mapm1_zero]
  have h2 : Y.add0 (Y.neg0 (f.fm1 a)) (Y.add0 (f.fm1 a) (f.fm1 (X.neg1 a))) = Y.neg0 (f.fm1 a) := by
    rw [h, ttc_add0_zero]
  rw [← Y.add0_assoc, ttc_neg0_add, Y.zero0_add] at h2; exact h2

private theorem ttc_map11_zero {X Y : TwoTermComplex} (f : TTCHom X Y) : f.f11 X.zero1 = Y.zero1 := by
  have h : f.f11 X.zero1 = Y.add1 (f.f11 X.zero1) (f.f11 X.zero1) := by
    have := f.f11_add X.zero1 X.zero1; rw [X.zero1_add] at this; exact this
  have h2 : Y.add1 (f.f11 X.zero1) (Y.neg1 (f.f11 X.zero1)) =
      Y.add1 (Y.add1 (f.f11 X.zero1) (f.f11 X.zero1)) (Y.neg1 (f.f11 X.zero1)) := by rw [← h]
  rw [Y.add1_neg, Y.add1_assoc, Y.add1_neg, ttc_add1_zero] at h2; exact h2.symm

private theorem ttc_map11_neg {X Y : TwoTermComplex} (f : TTCHom X Y) (a : X.C1) :
    f.f11 (X.neg1 a) = Y.neg1 (f.f11 a) := by
  have h : Y.add1 (f.f11 a) (f.f11 (X.neg1 a)) = Y.zero1 := by
    rw [← f.f11_add, X.add1_neg, ttc_map11_zero]
  have h2 : Y.add1 (Y.neg1 (f.f11 a)) (Y.add1 (f.f11 a) (f.f11 (X.neg1 a))) = Y.neg1 (f.f11 a) := by
    rw [h, ttc_add1_zero]
  rw [← Y.add1_assoc, ttc_neg1_add, Y.zero1_add] at h2; exact h2

private theorem ttc_mapp1_zero {X Y : TwoTermComplex} (f : TTCHom X Y) : f.fp1 X.zero0 = Y.zero1 := by
  have h : f.fp1 X.zero0 = Y.add1 (f.fp1 X.zero0) (f.fp1 X.zero0) := by
    have := f.fp1_add X.zero0 X.zero0; rw [X.zero0_add] at this; exact this
  have h2 : Y.add1 (f.fp1 X.zero0) (Y.neg1 (f.fp1 X.zero0)) =
      Y.add1 (Y.add1 (f.fp1 X.zero0) (f.fp1 X.zero0)) (Y.neg1 (f.fp1 X.zero0)) := by rw [← h]
  rw [Y.add1_neg, Y.add1_assoc, Y.add1_neg, ttc_add1_zero] at h2; exact h2.symm

private theorem ttc_mapp1_neg {X Y : TwoTermComplex} (f : TTCHom X Y) (a : X.C0) :
    f.fp1 (X.neg0 a) = Y.neg1 (f.fp1 a) := by
  have h : Y.add1 (f.fp1 a) (f.fp1 (X.neg0 a)) = Y.zero1 := by
    rw [← f.fp1_add, X.add0_neg, ttc_mapp1_zero]
  have h2 : Y.add1 (Y.neg1 (f.fp1 a)) (Y.add1 (f.fp1 a) (f.fp1 (X.neg0 a))) = Y.neg1 (f.fp1 a) := by
    rw [h, ttc_add1_zero]
  rw [← Y.add1_assoc, ttc_neg1_add, Y.zero1_add] at h2; exact h2

/-- The DG-category of 2-term cochain complexes of abelian groups. -/
private def TTCCat : DGCategory.{1, 0} where
  Obj := TwoTermComplex
  Hom X Y := TTCHom X Y
  zero {X Y} := {
    fm1 := fun _ => Y.zero0
    f00 := fun _ => Y.zero0
    f11 := fun _ => Y.zero1
    fp1 := fun _ => Y.zero1
    fm1_add := fun _ _ => (Y.zero0_add _).symm
    f00_add := fun _ _ => (Y.zero0_add _).symm
    f11_add := fun _ _ => (Y.zero1_add _).symm
    fp1_add := fun _ _ => (Y.zero1_add _).symm
  }
  add {X Y} f g := {
    fm1 := fun x => Y.add0 (f.fm1 x) (g.fm1 x)
    f00 := fun x => Y.add0 (f.f00 x) (g.f00 x)
    f11 := fun x => Y.add1 (f.f11 x) (g.f11 x)
    fp1 := fun x => Y.add1 (f.fp1 x) (g.fp1 x)
    fm1_add := fun a b => by rw [f.fm1_add, g.fm1_add, ttc_add0_four]
    f00_add := fun a b => by rw [f.f00_add, g.f00_add, ttc_add0_four]
    f11_add := fun a b => by rw [f.f11_add, g.f11_add, ttc_add1_four]
    fp1_add := fun a b => by rw [f.fp1_add, g.fp1_add, ttc_add1_four]
  }
  neg {X Y} f := {
    fm1 := fun x => Y.neg0 (f.fm1 x)
    f00 := fun x => Y.neg0 (f.f00 x)
    f11 := fun x => Y.neg1 (f.f11 x)
    fp1 := fun x => Y.neg1 (f.fp1 x)
    fm1_add := fun a b => by rw [f.fm1_add, ttc_neg0_add_dist]
    f00_add := fun a b => by rw [f.f00_add, ttc_neg0_add_dist]
    f11_add := fun a b => by rw [f.f11_add, ttc_neg1_add_dist]
    fp1_add := fun a b => by rw [f.fp1_add, ttc_neg1_add_dist]
  }
  id X := {
    fm1 := fun _ => X.zero0
    f00 := fun x => x
    f11 := fun x => x
    fp1 := fun _ => X.zero1
    fm1_add := fun _ _ => (X.zero0_add _).symm
    f00_add := fun _ _ => rfl
    f11_add := fun _ _ => rfl
    fp1_add := fun _ _ => (X.zero1_add _).symm
  }
  comp {X Y Z} g f := {
    fm1 := fun x => Z.add0 (g.fm1 (f.f11 x)) (g.f00 (f.fm1 x))
    f00 := fun x => Z.add0 (g.f00 (f.f00 x)) (g.fm1 (f.fp1 x))
    f11 := fun x => Z.add1 (g.f11 (f.f11 x)) (g.fp1 (f.fm1 x))
    fp1 := fun x => Z.add1 (g.f11 (f.fp1 x)) (g.fp1 (f.f00 x))
    fm1_add := fun a b => by rw [f.f11_add, g.fm1_add, f.fm1_add, g.f00_add, ttc_add0_four]
    f00_add := fun a b => by rw [f.f00_add, g.f00_add, f.fp1_add, g.fm1_add, ttc_add0_four]
    f11_add := fun a b => by rw [f.f11_add, g.f11_add, f.fm1_add, g.fp1_add, ttc_add1_four]
    fp1_add := fun a b => by rw [f.fp1_add, g.f11_add, f.f00_add, g.fp1_add, ttc_add1_four]
  }
  d {X Y} f := {
    fm1 := fun _ => Y.zero0
    f00 := fun x => f.fm1 (X.d x)
    f11 := fun x => Y.d (f.fm1 x)
    fp1 := fun x => Y.add1 (Y.d (f.f00 x)) (Y.neg1 (f.f11 (X.d x)))
    fm1_add := fun _ _ => (Y.zero0_add _).symm
    f00_add := fun a b => by rw [X.d_add, f.fm1_add]
    f11_add := fun a b => by rw [f.fm1_add, Y.d_add]
    fp1_add := fun a b => by rw [f.f00_add, Y.d_add, X.d_add, f.f11_add, ttc_neg1_add_dist, ttc_add1_four]
  }
  eps {X Y} f := {
    fm1 := fun x => Y.neg0 (f.fm1 x)
    f00 := fun x => f.f00 x
    f11 := fun x => f.f11 x
    fp1 := fun x => Y.neg1 (f.fp1 x)
    fm1_add := fun a b => by rw [f.fm1_add, ttc_neg0_add_dist]
    f00_add := f.f00_add
    f11_add := f.f11_add
    fp1_add := fun a b => by rw [f.fp1_add, ttc_neg1_add_dist]
  }
  isDeg {X Y} n f :=
    (n = -1 ∧ (∀ x, f.f00 x = Y.zero0) ∧ (∀ x, f.f11 x = Y.zero1) ∧ (∀ x, f.fp1 x = Y.zero1)) ∨
    (n = 0 ∧ (∀ x, f.fm1 x = Y.zero0) ∧ (∀ x, f.fp1 x = Y.zero1)) ∨
    (n = 1 ∧ (∀ x, f.fm1 x = Y.zero0) ∧ (∀ x, f.f00 x = Y.zero0) ∧ (∀ x, f.f11 x = Y.zero1)) ∨
    ((∀ x, f.fm1 x = Y.zero0) ∧ (∀ x, f.f00 x = Y.zero0) ∧ (∀ x, f.f11 x = Y.zero1) ∧ (∀ x, f.fp1 x = Y.zero1))
  add_assoc {X Y} a b c :=
    TTCHom.ext (fun _ => Y.add0_assoc _ _ _) (fun _ => Y.add0_assoc _ _ _)
      (fun _ => Y.add1_assoc _ _ _) (fun _ => Y.add1_assoc _ _ _)
  add_comm {X Y} a b :=
    TTCHom.ext (fun _ => Y.add0_comm _ _) (fun _ => Y.add0_comm _ _)
      (fun _ => Y.add1_comm _ _) (fun _ => Y.add1_comm _ _)
  zero_add {X Y} a :=
    TTCHom.ext (fun _ => Y.zero0_add _) (fun _ => Y.zero0_add _)
      (fun _ => Y.zero1_add _) (fun _ => Y.zero1_add _)
  add_neg {X Y} a :=
    TTCHom.ext (fun _ => Y.add0_neg _) (fun _ => Y.add0_neg _)
      (fun _ => Y.add1_neg _) (fun _ => Y.add1_neg _)
  comp_assoc {W X Y Z} h g f := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [h.fm1_add, h.f00_add, ttc_add0_four, ttc_add0_four,
          Z.add0_comm (h.f00 (g.f00 (f.fm1 x))), ttc_add0_four]
    · rw [h.f00_add, h.fm1_add, ttc_add0_four, Z.add0_comm (h.fm1 (g.fp1 (f.f00 x))),
          ttc_add0_four]
    · rw [h.f11_add, h.fp1_add, ttc_add1_four]
    · rw [h.f11_add, h.fp1_add, ttc_add1_four, Z.add1_comm (h.fp1 (g.fm1 (f.fp1 x)))]
  id_comp {X Y} f := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [Y.zero0_add]
    · rw [ttc_add0_zero]
    · rw [ttc_add1_zero]
    · rw [ttc_add1_zero]
  comp_id {X Y} f := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [ttc_map00_zero, ttc_add0_zero]
    · rw [ttc_mapm1_zero, ttc_add0_zero]
    · rw [ttc_mapp1_zero, ttc_add1_zero]
    · rw [ttc_map11_zero, Y.zero1_add]
  comp_add_left {X Y Z} g₁ g₂ f := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · exact ttc_add0_four Z _ _ _ _
    · exact ttc_add0_four Z _ _ _ _
    · exact ttc_add1_four Z _ _ _ _
    · exact ttc_add1_four Z _ _ _ _
  comp_add_right {X Y Z} g f₁ f₂ := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [g.fm1_add, g.f00_add, ttc_add0_four]
    · rw [g.f00_add, g.fm1_add, ttc_add0_four]
    · rw [g.f11_add, g.fp1_add, ttc_add1_four]
    · rw [g.f11_add, g.fp1_add, ttc_add1_four]
  d_add {X Y} a b := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [Y.zero0_add]
    · exact Y.d_add _ _
    · rw [Y.d_add, ttc_neg1_add_dist, ttc_add1_four]
  d_d {X Y} a := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · exact ttc_d_zero Y
    · exact Y.add1_neg _
  d_comp {X Y Z} g f := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [Z.zero0_add, ttc_map00_zero, ttc_add0_zero, Z.add0_neg]
    · rw [ttc_add0_zero, g.fm1_add, ttc_mapm1_neg, ttc_neg0_add_dist, ttc_neg0_neg,
          Z.add0_comm (g.f00 (f.fm1 (X.d x))), ← Z.add0_assoc, ← Z.add0_assoc,
          Z.add0_neg, Z.zero0_add, Z.add0_comm]
    · rw [Z.d_add, ttc_mapp1_zero, ttc_neg1_zero, ttc_add1_zero,
          Z.add1_assoc (Z.d (g.fm1 (f.f11 x))), Z.add1_assoc (Z.d (g.f00 (f.fm1 x))),
          ttc_neg1_add, ttc_add1_zero]
    · rw [Z.d_add, ttc_neg1_add_dist, g.f11_add, ttc_map11_neg]
      have hcancel : ∀ (a b c d e : Z.C1),
          Z.add1 (Z.add1 a b) (Z.add1 c d) =
          Z.add1 (Z.add1 b (Z.add1 a (Z.neg1 e))) (Z.add1 (Z.add1 e c) d) := by
        intro a b c d e
        rw [Z.add1_assoc e c d, Z.add1_comm b, Z.add1_assoc (Z.add1 a (Z.neg1 e)) b,
            Z.add1_comm b (Z.add1 e (Z.add1 c d)), ← Z.add1_assoc (Z.add1 a (Z.neg1 e)),
            Z.add1_assoc a (Z.neg1 e), ← Z.add1_assoc (Z.neg1 e) e,
            ttc_neg1_add, Z.zero1_add, Z.add1_assoc a (Z.add1 c d) b,
            Z.add1_comm (Z.add1 c d) b, ← Z.add1_assoc a b (Z.add1 c d)]
      exact hcancel _ _ _ _ _
  eps_add {X Y} a b := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · exact ttc_neg0_add_dist Y _ _
    · exact ttc_neg1_add_dist Y _ _
  eps_comp {X Y Z} g f := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · rw [ttc_neg0_add_dist, ttc_map00_neg]
    · rw [ttc_mapm1_neg, ttc_neg0_neg]
    · rw [ttc_mapp1_neg, ttc_neg1_neg]
    · rw [ttc_neg1_add_dist, ttc_map11_neg]
  eps_eps {X Y} a :=
    TTCHom.ext (fun _ => ttc_neg0_neg Y _) (fun _ => rfl) (fun _ => rfl) (fun _ => ttc_neg1_neg Y _)
  eps_d {X Y} a := by
    apply TTCHom.ext <;> intro x <;> dsimp only
    · exact (ttc_neg0_neg Y _).symm
    · rw [ttc_d_neg, ttc_neg1_neg]
  isDeg_zero _ := Or.inr (Or.inr (Or.inr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩))
  isDeg_id _ := Or.inr (Or.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩)
  isDeg_add {X Y} n a b ha hb := by
    rcases ha with ⟨rfl, ha0, ha1, hap⟩ | ⟨rfl, ham, hap⟩ | ⟨rfl, ham, ha0, ha1⟩ | ⟨ham, ha0, ha1, hap⟩ <;>
    rcases hb with ⟨h, hb0, hb1, hbp⟩ | ⟨h, hbm, hbp⟩ | ⟨h, hbm, hb0, hb1⟩ | ⟨hbm, hb0, hb1, hbp⟩ <;>
    first
      | omega
      | exact Or.inl ⟨by omega, (fun x => by dsimp only; rw [ha0, hb0, Y.zero0_add]),
          (fun x => by dsimp only; rw [ha1, hb1, Y.zero1_add]),
          (fun x => by dsimp only; rw [hap, hbp, Y.zero1_add])⟩
      | exact Or.inr (Or.inl ⟨by omega, (fun x => by dsimp only; rw [ham, hbm, Y.zero0_add]),
          (fun x => by dsimp only; rw [hap, hbp, Y.zero1_add])⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, (fun x => by dsimp only; rw [ham, hbm, Y.zero0_add]),
          (fun x => by dsimp only; rw [ha0, hb0, Y.zero0_add]),
          (fun x => by dsimp only; rw [ha1, hb1, Y.zero1_add])⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨(fun x => by dsimp only; rw [ham, hbm, Y.zero0_add]),
          (fun x => by dsimp only; rw [ha0, hb0, Y.zero0_add]),
          (fun x => by dsimp only; rw [ha1, hb1, Y.zero1_add]),
          (fun x => by dsimp only; rw [hap, hbp, Y.zero1_add])⟩))
  isDeg_neg {X Y} n a ha := by
    rcases ha with ⟨rfl, h0, h1, hp⟩ | ⟨rfl, hm, hp⟩ | ⟨rfl, hm, h0, h1⟩ | ⟨hm, h0, h1, hp⟩
    · exact Or.inl ⟨rfl, (fun x => by dsimp only; rw [h0, ttc_neg0_zero]),
        (fun x => by dsimp only; rw [h1, ttc_neg1_zero]),
        (fun x => by dsimp only; rw [hp, ttc_neg1_zero])⟩
    · exact Or.inr (Or.inl ⟨rfl, (fun x => by dsimp only; rw [hm, ttc_neg0_zero]),
        (fun x => by dsimp only; rw [hp, ttc_neg1_zero])⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, (fun x => by dsimp only; rw [hm, ttc_neg0_zero]),
        (fun x => by dsimp only; rw [h0, ttc_neg0_zero]),
        (fun x => by dsimp only; rw [h1, ttc_neg1_zero])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(fun x => by dsimp only; rw [hm, ttc_neg0_zero]),
        (fun x => by dsimp only; rw [h0, ttc_neg0_zero]),
        (fun x => by dsimp only; rw [h1, ttc_neg1_zero]),
        (fun x => by dsimp only; rw [hp, ttc_neg1_zero])⟩))
  isDeg_comp {X Y Z} q p g f hg hf := by
    rcases hg with ⟨rfl, hg0, hg1, hgp⟩ | ⟨rfl, hgm, hgp⟩ | ⟨rfl, hgm, hg0, hg1⟩ | ⟨hgm, hg0, hg1, hgp⟩ <;>
    rcases hf with ⟨rfl, hf0, hf1, hfp⟩ | ⟨rfl, hfm, hfp⟩ | ⟨rfl, hfm, hf0, hf1⟩ | ⟨hfm, hf0, hf1, hfp⟩ <;>
    first
      | exact Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hg0, hfp, ttc_mapm1_zero, Z.zero0_add]),
          (fun x => by dsimp only; rw [hg1, hgp, Z.zero1_add]),
          (fun x => by dsimp only; rw [hg1, hgp, Z.zero1_add])⟩
      | exact Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hf0, ttc_map00_zero, hgm, Z.zero0_add]),
          (fun x => by dsimp only; rw [hf1, ttc_map11_zero, hgp, Z.zero1_add]),
          (fun x => by dsimp only; rw [hfp, ttc_map11_zero, hgp, Z.zero1_add])⟩
      | exact Or.inr (Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hgm, hfm, ttc_map00_zero, Z.zero0_add]),
          (fun x => by dsimp only; rw [hfp, ttc_map11_zero, hgp, Z.zero1_add])⟩)
      | exact Or.inr (Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hf1, ttc_mapm1_zero, hg0, Z.zero0_add]),
          (fun x => by dsimp only; rw [hg1, hgp, Z.zero1_add])⟩)
      | exact Or.inr (Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hgm, hg0, Z.zero0_add]),
          (fun x => by dsimp only; rw [hg1, hf0, ttc_mapp1_zero, Z.zero1_add])⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hgm, hg0, Z.zero0_add]),
          (fun x => by dsimp only; rw [hg0, hgm, Z.zero0_add]),
          (fun x => by dsimp only; rw [hg1, hfm, ttc_mapp1_zero, Z.zero1_add])⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨by omega,
          (fun x => by dsimp only; rw [hgm, hfm, ttc_map00_zero, Z.zero0_add]),
          (fun x => by dsimp only; rw [hf0, ttc_map00_zero, hgm, Z.zero0_add]),
          (fun x => by dsimp only; rw [hf1, ttc_map11_zero, hgp, Z.zero1_add])⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨
          (fun x => by
            dsimp only
            first
              | rw [hf1, ttc_mapm1_zero, hg0, Z.zero0_add]
              | rw [hgm, hg0, Z.zero0_add]
              | rw [hgm, hfm, ttc_map00_zero, Z.zero0_add]
              | rw [hf1, ttc_mapm1_zero, hfm, ttc_map00_zero, Z.zero0_add]),
          (fun x => by
            dsimp only
            first
              | rw [hg0, hgm, Z.zero0_add]
              | rw [hf0, ttc_map00_zero, hfp, ttc_mapm1_zero, Z.zero0_add]
              | rw [hg0, hfp, ttc_mapm1_zero, Z.zero0_add]
              | rw [hf0, ttc_map00_zero, hgm, Z.zero0_add]),
          (fun x => by
            dsimp only
            first
              | rw [hg1, hgp, Z.zero1_add]
              | rw [hf1, ttc_map11_zero, hfm, ttc_mapp1_zero, Z.zero1_add]
              | rw [hg1, hfm, ttc_mapp1_zero, Z.zero1_add]
              | rw [hf1, ttc_map11_zero, hgp, Z.zero1_add]),
          (fun x => by
            dsimp only
            first
              | rw [hg1, hgp, Z.zero1_add]
              | rw [hfp, ttc_map11_zero, hf0, ttc_mapp1_zero, Z.zero1_add]
              | rw [hg1, hf0, ttc_mapp1_zero, Z.zero1_add]
              | rw [hfp, ttc_map11_zero, hgp, Z.zero1_add])⟩))
  isDeg_d {X Y} n a ha := by
    rcases ha with ⟨rfl, h0, h1, hp⟩ | ⟨rfl, hm, hp⟩ | ⟨rfl, hm, h0, h1⟩ | ⟨hm, h0, h1, hp⟩
    · exact Or.inr (Or.inl ⟨by omega, fun _ => rfl,
        (fun x => by dsimp only; rw [h0, ttc_d_zero, h1, ttc_neg1_zero, Y.zero1_add])⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, fun _ => rfl,
        (fun x => by dsimp only; rw [hm]),
        (fun x => by dsimp only; rw [hm, ttc_d_zero])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fun _ => rfl,
        (fun x => by dsimp only; rw [hm]),
        (fun x => by dsimp only; rw [hm, ttc_d_zero]),
        (fun x => by dsimp only; rw [h0, ttc_d_zero, h1, ttc_neg1_zero, Y.zero1_add])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fun _ => rfl,
        (fun x => by dsimp only; rw [hm]),
        (fun x => by dsimp only; rw [hm, ttc_d_zero]),
        (fun x => by dsimp only; rw [h0, ttc_d_zero, h1, ttc_neg1_zero, Y.zero1_add])⟩))
  isDeg_eps {X Y} n a ha := by
    rcases ha with ⟨rfl, h0, h1, hp⟩ | ⟨rfl, hm, hp⟩ | ⟨rfl, hm, h0, h1⟩ | ⟨hm, h0, h1, hp⟩
    · simp only [show ¬ ((-1 : Int) % 2 = 0) by omega, ite_false]
      exact TTCHom.ext (fun _ => rfl) (fun x => by dsimp only; rw [h0, ttc_neg0_zero])
        (fun x => by dsimp only; rw [h1, ttc_neg1_zero]) (fun _ => rfl)
    · simp only [show (0 : Int) % 2 = 0 by omega, ite_true]
      exact TTCHom.ext (fun x => by dsimp only; rw [hm, ttc_neg0_zero]) (fun _ => rfl)
        (fun _ => rfl) (fun x => by dsimp only; rw [hp, ttc_neg1_zero])
    · simp only [show ¬ ((1 : Int) % 2 = 0) by omega, ite_false]
      exact TTCHom.ext (fun _ => rfl) (fun x => by dsimp only; rw [h0, ttc_neg0_zero])
        (fun x => by dsimp only; rw [h1, ttc_neg1_zero]) (fun _ => rfl)
    · split
      · exact TTCHom.ext (fun x => by dsimp only; rw [hm, ttc_neg0_zero]) (fun _ => rfl)
          (fun _ => rfl) (fun x => by dsimp only; rw [hp, ttc_neg1_zero])
      · exact TTCHom.ext (fun _ => rfl) (fun x => by dsimp only; rw [h0, ttc_neg0_zero])
          (fun x => by dsimp only; rw [h1, ttc_neg1_zero]) (fun _ => rfl)
  isDeg_disjoint {X Y} p q a hpq hp hq := by
    rcases hp with ⟨rfl, hp0, hp1, hpp⟩ | ⟨rfl, hpm, hpp⟩ | ⟨rfl, hpm, hp0, hp1⟩ | ⟨hpm, hp0, hp1, hpp⟩ <;>
    rcases hq with ⟨h, hq0, hq1, hqp⟩ | ⟨h, hqm, hqp⟩ | ⟨h, hqm, hq0, hq1⟩ | ⟨hqm, hq0, hq1, hqp⟩ <;>
    first
      | omega
      | exact TTCHom.ext hpm hp0 hp1 hpp
      | exact TTCHom.ext hqm hq0 hq1 hqp
      | exact TTCHom.ext hqm hp0 hp1 hpp
      | exact TTCHom.ext hpm hq0 hq1 hpp
      | exact TTCHom.ext hpm hq0 hq1 hqp
      | exact TTCHom.ext hqm hp0 hp1 hqp
      | exact TTCHom.ext hpm hp0 hp1 hqp

-- Fix the three `d_comp` components in TTCCat above before compiling!
-- Wait: let's define V = (Z^3 -> Z^2) and W = (Z -> Unit) cleanly.

/-- The 2-term complex V = (Z^3 -> Z^2) with d(a, b, c) = (b, c), having H*(V) = Z. -/
private def complexV : TwoTermComplex where
  C0 := Int × Int × Int
  C1 := Int × Int
  zero0 := (0, 0, 0)
  add0 u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg0 u := (-u.1, -u.2.1, -u.2.2)
  zero1 := (0, 0)
  add1 u v := (u.1 + v.1, u.2 + v.2)
  neg1 u := (-u.1, -u.2)
  d u := (u.2.1, u.2.2)
  add0_assoc _ _ _ := Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  add0_comm _ _ := Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  zero0_add _ := Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add0_neg _ := Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _))
  add1_assoc _ _ _ := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add1_comm _ _ := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero1_add _ := Prod.ext (Int.zero_add _) (Int.zero_add _)
  add1_neg _ := Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
  d_add _ _ := rfl

/-- The 2-term complex W = (Z -> 0) representing Z in degree 0. -/
private def complexW : TwoTermComplex where
  C0 := Int
  C1 := Unit
  zero0 := 0
  add0 := Int.add
  neg0 := Int.neg
  zero1 := ()
  add1 _ _ := ()
  neg1 _ := ()
  d _ := ()
  add0_assoc := Int.add_assoc
  add0_comm := Int.add_comm
  zero0_add := Int.zero_add
  add0_neg := Int.add_right_neg
  add1_assoc _ _ _ := rfl
  add1_comm _ _ := rfl
  zero1_add _ := rfl
  add1_neg _ := rfl
  d_add _ _ := rfl

private theorem int_add_hom_eq (f : Int → Int) (hf : ∀ a b, f (a + b) = f a + f b) (x : Int) :
    f x = f 1 * x := by
  have hf0 : f 0 = 0 := by
    have h := hf 0 0; rw [Int.add_zero] at h; omega
  have hneg : ∀ a, f (-a) = - f a := by
    intro a; have h := hf a (-a); rw [Int.add_right_neg, hf0] at h; omega
  have hnat : ∀ n : Nat, f (n : Int) = f 1 * (n : Int) := by
    intro n; induction n with
    | zero => simp [hf0]
    | succ k ih =>
      have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [h1, hf, ih, Int.mul_add, Int.mul_one]
  rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
  · exact hnat n
  · rw [hneg, hnat, Int.mul_neg]

private def isoZEndW : DGAIso ZDGA (EndDGA TTCCat complexW) where
  toHom := {
    toFun := fun (c : Int) => {
      fm1 := fun _ => (0 : Int)
      f00 := fun (x : Int) => c * x
      f11 := fun _ => ()
      fp1 := fun _ => ()
      fm1_add := fun _ _ => rfl
      f00_add := fun a b => Int.mul_add c a b
      f11_add := fun _ _ => rfl
      fp1_add := fun _ _ => rfl
    }
    map_one := TTCHom.ext (fun _ => rfl) (fun (x : Int) => Int.one_mul x) (fun _ => rfl) (fun _ => rfl)
    map_add := fun (a b : Int) => TTCHom.ext (fun _ => rfl) (fun (x : Int) => Int.add_mul a b x) (fun _ => rfl) (fun _ => rfl)
    map_mul := fun (a b : Int) => TTCHom.ext (fun _ => by show (0 : Int) = 0 + a * 0; omega) (fun (x : Int) => by show (a * b) * x = a * (b * x) + 0; rw [Int.mul_assoc, Int.add_zero]) (fun _ => rfl) (fun _ => rfl)
    map_d := fun _ => TTCHom.ext (fun _ => rfl) (fun (x : Int) => Int.zero_mul x) (fun _ => rfl) (fun _ => rfl)
    map_eps := fun _ => TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    map_deg := fun n a ha => by
      rcases ha with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨fun _ => rfl, fun (x : Int) => Int.zero_mul x, fun _ => rfl, fun _ => rfl⟩))
  }
  invHom := {
    toFun := fun f => f.f00 (1 : Int)
    map_one := rfl
    map_add := fun _ _ => rfl
    map_mul := fun (g f : TTCHom complexW complexW) => by
      have h0 : g.fm1 (f.fp1 (1 : Int)) = (0 : Int) := by
        have hu : f.fp1 (1 : Int) = complexW.zero1 := rfl
        rw [hu]; exact ttc_mapm1_zero g
      change Int.add (g.f00 (f.f00 (1 : Int))) (g.fm1 (f.fp1 (1 : Int))) = Int.mul (g.f00 (1 : Int)) (f.f00 (1 : Int))
      rw [h0]
      exact (Int.add_zero _).trans (int_add_hom_eq g.f00 g.f00_add (f.f00 (1 : Int)))
    map_d := fun f => by
      dsimp only [EndDGA, TTCCat, complexW]
      exact ttc_mapm1_zero f
    map_eps := fun _ => rfl
    map_deg := fun n f hf => by
      rcases hf with ⟨_, h0, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩
      · exact Or.inr (h0 (1 : Int))
      · exact Or.inl rfl
      · exact Or.inr (h0 (1 : Int))
      · exact Or.inr (h0 (1 : Int))
  }
  left_inv c := Int.mul_one c
  right_inv f := TTCHom.ext
    (fun u => by cases u; exact (ttc_mapm1_zero f).symm)
    (fun x => (int_add_hom_eq f.f00 f.f00_add x).symm)
    (fun u => by cases u; rfl)
    (fun _ => rfl)

private theorem part4_cond3_not_cond1 : ∃ A B, Cond3 A B ∧ ¬ Cond1 A B := by
  refine ⟨EndDGA TTCCat complexV, ZDGA, ?_, ?_⟩
  · refine ⟨TTCCat, complexV, complexW, ?_,
      ⟨⟨idDGAHom _, idDGAHom _, fun _ => rfl, fun _ => rfl⟩⟩, ⟨isoZEndW⟩⟩
    -- Homotopy equivalence V <-> W
    let f : TTCHom complexV complexW := {
      fm1 := fun _ => (0 : Int)
      f00 := fun u => u.1
      f11 := fun _ => ()
      fp1 := fun _ => ()
      fm1_add := fun _ _ => rfl
      f00_add := fun _ _ => rfl
      f11_add := fun _ _ => rfl
      fp1_add := fun _ _ => rfl
    }
    let g : TTCHom complexW complexV := {
      fm1 := fun _ => (0, 0, 0)
      f00 := fun a => (a, 0, 0)
      f11 := fun _ => (0, 0)
      fp1 := fun _ => (0, 0)
      fm1_add := fun _ _ => rfl
      f00_add := fun _ _ => rfl
      f11_add := fun _ _ => rfl
      fp1_add := fun _ _ => rfl
    }
    let hx : TTCHom complexV complexV := {
      fm1 := fun u => (0, -u.1, -u.2)
      f00 := fun _ => (0, 0, 0)
      f11 := fun _ => (0, 0)
      fp1 := fun _ => (0, 0)
      fm1_add := fun a b => by dsimp only [complexV]; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      f00_add := fun _ _ => rfl
      f11_add := fun _ _ => rfl
      fp1_add := fun _ _ => rfl
    }
    refine ⟨f, g, hx, TTCCat.zero,
      Or.inr (Or.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩),
      TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      Or.inr (Or.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩),
      TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      Or.inl ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      ?_, TTCCat.isDeg_zero (-1), ?_⟩
    · apply TTCHom.ext
      · intro u; rfl
      · intro u; rcases u with ⟨a, b, c⟩; simp only [TTCCat, complexV, f, g, hx]
        refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · intro u; rcases u with ⟨a, b⟩; simp only [TTCCat, complexV, f, g, hx]
        refine Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · intro u; rfl
    · apply TTCHom.ext
      · intro u; rfl
      · intro (a : Int); change (a + 0) + -a = 0; omega
      · intro u; rfl
      · intro a; rfl
  · rintro ⟨φ, _⟩
    -- No unital ring hom End^0(V) = M_3(Z) x M_2(Z) -> Z exists!
    let mkEnd0 (m0 : Int × Int × Int → Int × Int × Int) (m1 : Int × Int → Int × Int)
        (h0 : ∀ a b, m0 (complexV.add0 a b) = complexV.add0 (m0 a) (m0 b))
        (h1 : ∀ a b, m1 (complexV.add1 a b) = complexV.add1 (m1 a) (m1 b)) :
        (EndDGA TTCCat complexV).carrier := {
      fm1 := fun _ => (0, 0, 0)
      f00 := m0
      f11 := m1
      fp1 := fun _ => (0, 0)
      fm1_add := fun _ _ => rfl
      f00_add := h0
      f11_add := h1
      fp1_add := fun _ _ => rfl
    }
    let p12 := mkEnd0 (fun u => (u.2.1, 0, 0)) (fun _ => (0, 0))
      (fun _ _ => rfl) (fun _ _ => rfl)
    let p21 := mkEnd0 (fun u => (0, u.1, 0)) (fun _ => (0, 0))
      (fun _ _ => rfl) (fun _ _ => rfl)
    let p13 := mkEnd0 (fun u => (u.2.2, 0, 0)) (fun _ => (0, 0))
      (fun _ _ => rfl) (fun _ _ => rfl)
    let p31 := mkEnd0 (fun u => (0, 0, u.1)) (fun _ => (0, 0))
      (fun _ _ => rfl) (fun _ _ => rfl)
    let e12 := mkEnd0 (fun _ => (0, 0, 0)) (fun u => (u.2, 0))
      (fun _ _ => rfl) (fun _ _ => rfl)
    let e21 := mkEnd0 (fun _ => (0, 0, 0)) (fun u => (0, u.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
    have sq_zero : ∀ u : (EndDGA TTCCat complexV).carrier,
        (EndDGA TTCCat complexV).mul u u = (EndDGA TTCCat complexV).zero → φ.toFun u = ZDGA.zero := by
      intro u hu
      have h1 : Int.mul (φ.toFun u) (φ.toFun u) = 0 := by
        show ZDGA.mul (φ.toFun u) (φ.toFun u) = ZDGA.zero
        rw [← φ.map_mul, hu, dga_hom_zero]
      rcases Int.mul_eq_zero.mp h1 with h | h <;> exact h
    have hp12 : φ.toFun p12 = ZDGA.zero := sq_zero p12 (TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have hp21 : φ.toFun p21 = ZDGA.zero := sq_zero p21 (TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have hp13 : φ.toFun p13 = ZDGA.zero := sq_zero p13 (TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have hp31 : φ.toFun p31 = ZDGA.zero := sq_zero p31 (TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have he12 : φ.toFun e12 = ZDGA.zero := sq_zero e12 (TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have he21 : φ.toFun e21 = ZDGA.zero := sq_zero e21 (TTCHom.ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    let E := EndDGA TTCCat complexV
    have hid : E.one = E.add (E.add (E.add (E.add (E.mul p12 p21) (E.mul p21 p12))
        (E.mul p31 p13)) (E.mul e12 e21)) (E.mul e21 e12) := by
      apply TTCHom.ext
      · intro _; rfl
      · intro u; rcases u with ⟨a, b, c⟩; simp only [E, EndDGA, TTCCat, complexV, p12, p21, p13, p31, e12, e21, mkEnd0]
        refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · intro u; rcases u with ⟨a, b⟩; simp only [E, EndDGA, TTCCat, complexV, p12, p21, p13, p31, e12, e21, mkEnd0]
        refine Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · intro _; rfl
    have h1 : ZDGA.one = ZDGA.zero := by
      calc ZDGA.one = φ.toFun E.one := φ.map_one.symm
        _ = φ.toFun (E.add (E.add (E.add (E.add (E.mul p12 p21) (E.mul p21 p12))
              (E.mul p31 p13)) (E.mul e12 e21)) (E.mul e21 e12)) := by rw [hid]
        _ = ZDGA.zero := by
              rw [φ.map_add, φ.map_add, φ.map_add, φ.map_add,
                  φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
                  hp12, hp21, hp13, hp31, he12, he21]
              rfl
    exact absurd h1 (by change (1 : Int) ≠ 0; decide)

/-! ## Part 5: Witness for Cond4 A B ∧ ¬ Cond2 A B (Morita equivalence of Z and M_2(Z)) -/

/-- 2x2 integer matrices concentrated in degree 0 with zero differential. -/
private def M2ZDGA : DGAlgebra where
  carrier := Int × Int × Int × Int
  zero := (0, 0, 0, 0)
  one := (1, 0, 0, 1)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)
  mul u v :=
    (u.1 * v.1 + u.2.1 * v.2.2.1,
     u.1 * v.2.1 + u.2.1 * v.2.2.2,
     u.2.2.1 * v.1 + u.2.2.2 * v.2.2.1,
     u.2.2.1 * v.2.1 + u.2.2.2 * v.2.2.2)
  d _ := (0, 0, 0, 0)
  eps u := u
  isDeg n u := n = 0 ∨ u = (0, 0, 0, 0)
  add_assoc a b c := Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _)
    (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)))
  add_comm a b := Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _)
    (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)))
  zero_add a := Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _)
    (Prod.ext (Int.zero_add _) (Int.zero_add _)))
  add_neg a := Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _)
    (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)))
  mul_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      omega
  one_mul a := by rcases a with ⟨a1, a2, a3, a4⟩; simp
  mul_one a := by rcases a with ⟨a1, a2, a3, a4⟩; simp
  left_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only; simp only [Int.mul_add]; omega
  right_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only; simp only [Int.add_mul]; omega
  d_add _ _ := rfl
  d_d _ := rfl
  d_mul _ _ := by simp
  eps_add _ _ := rfl
  eps_mul _ _ := rfl
  eps_eps _ := rfl
  eps_d _ := rfl
  isDeg_zero _ := Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add n a b ha hb := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  isDeg_neg n a ha := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  isDeg_mul p q a b ha hb := by
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by rcases a with ⟨a1, a2, a3, a4⟩; simp)
    · exact Or.inr (by rcases b with ⟨b1, b2, b3, b4⟩; simp)
  isDeg_d _ _ _ := Or.inr rfl
  isDeg_eps n a ha := by
    rcases ha with rfl | rfl
    · simp
    · split <;> rfl
  isDeg_disjoint p q a hpq hp hq := by
    rcases hp with rfl | rfl
    · rcases hq with h | rfl
      · exact absurd h.symm hpq
      · rfl
    · rfl

private theorem mod_add_zero' {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add x M.zero = x := by rw [M.add_comm, M.zero_add]

private theorem mod_neg_add' {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add (M.neg x) x = M.zero := by rw [M.add_comm, M.add_neg]

private theorem mod_neg_zero' {A : DGAlgebra} (M : DGMod A) : M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero; rw [M.zero_add] at h; exact h

private theorem mod_zero_smul' {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.smul A.zero x = M.zero := by
  have h : M.smul A.zero x = M.add (M.smul A.zero x) (M.smul A.zero x) := by
    have := M.add_smul A.zero A.zero x; rw [A.zero_add] at this; exact this
  have h2 : M.add (M.smul A.zero x) (M.neg (M.smul A.zero x)) =
      M.add (M.add (M.smul A.zero x) (M.smul A.zero x)) (M.neg (M.smul A.zero x)) := by rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, mod_add_zero'] at h2; exact h2.symm

private theorem mod_smul_zero' {A : DGAlgebra} (M : DGMod A) (a : A.carrier) :
    M.smul a M.zero = M.zero := by
  have h : M.smul a M.zero = M.add (M.smul a M.zero) (M.smul a M.zero) := by
    have := M.smul_add a M.zero M.zero; rw [M.zero_add] at this; exact this
  have h2 : M.add (M.smul a M.zero) (M.neg (M.smul a M.zero)) =
      M.add (M.add (M.smul a M.zero) (M.smul a M.zero)) (M.neg (M.smul a M.zero)) := by rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, mod_add_zero'] at h2; exact h2.symm

private theorem mod_d_zero' {A : DGAlgebra} (M : DGMod A) : M.d M.zero = M.zero := by
  have h : M.d M.zero = M.add (M.d M.zero) (M.d M.zero) := by
    have := M.d_add M.zero M.zero; rw [M.zero_add] at this; exact this
  have h2 : M.add (M.d M.zero) (M.neg (M.d M.zero)) =
      M.add (M.add (M.d M.zero) (M.d M.zero)) (M.neg (M.d M.zero)) := by rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, mod_add_zero'] at h2; exact h2.symm

private theorem mod_add_four' {A : DGAlgebra} (M : DGMod A) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc a b, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc a c]

/-- Morita functor Z-mod -> M_2(Z)-mod sending N to N x N. -/
private theorem zmod_add_smul (N : DGMod ZDGA) (a b : Int) (u : N.carrier) :
    N.smul (a + b) u = N.add (N.smul a u) (N.smul b u) := N.add_smul a b u

private theorem zmod_mul_smul (N : DGMod ZDGA) (a b : Int) (u : N.carrier) :
    N.smul (a * b) u = N.smul a (N.smul b u) := N.smul_assoc a b u

private theorem zmod_zero_smul (N : DGMod ZDGA) (u : N.carrier) :
    N.smul (0 : Int) u = N.zero := mod_zero_smul' N u

private theorem zmod_one_smul (N : DGMod ZDGA) (u : N.carrier) :
    N.smul (1 : Int) u = u := N.one_smul u

private theorem zmod_smul_add (N : DGMod ZDGA) (a : Int) (x y : N.carrier) :
    N.smul a (N.add x y) = N.add (N.smul a x) (N.smul a y) := N.smul_add a x y

private theorem zmod_d_smul (N : DGMod ZDGA) (a : Int) (u : N.carrier) :
    N.d (N.smul a u) = N.smul a (N.d u) := by
  have h := N.d_smul a u
  rw [show ZDGA.d a = ZDGA.zero from rfl, mod_zero_smul', N.zero_add] at h
  exact h

private theorem zmod_eps_smul (N : DGMod ZDGA) (a : Int) (u : N.carrier) :
    N.eps (N.smul a u) = N.smul a (N.eps u) := N.eps_smul a u

private theorem zmod_map_smul {N₁ N₂ : DGMod ZDGA} (f : DGModHom ZDGA N₁ N₂) (n : Int)
    (a : Int) (u : N₁.carrier) :
    f.comp n (N₁.smul a u) = N₂.smul a (f.comp n u) := by
  have h := f.map_smul n a u
  by_cases hc : n % 2 = 0
  · simp only [hc] at h; exact h
  · simp only [hc] at h; exact h

private def moritaObj (N : DGMod ZDGA) : DGMod M2ZDGA where
  carrier := N.carrier × N.carrier
  zero := (N.zero, N.zero)
  add u v := (N.add u.1 v.1, N.add u.2 v.2)
  neg u := (N.neg u.1, N.neg u.2)
  d u := (N.d u.1, N.d u.2)
  eps u := (N.eps u.1, N.eps u.2)
  isDeg n u := N.isDeg n u.1 ∧ N.isDeg n u.2
  smul m u :=
    (N.add (N.smul m.1 u.1) (N.smul m.2.1 u.2),
     N.add (N.smul m.2.2.1 u.1) (N.smul m.2.2.2 u.2))
  add_assoc a b c := Prod.ext (N.add_assoc _ _ _) (N.add_assoc _ _ _)
  add_comm a b := Prod.ext (N.add_comm _ _) (N.add_comm _ _)
  zero_add a := Prod.ext (N.zero_add _) (N.zero_add _)
  add_neg a := Prod.ext (N.add_neg _) (N.add_neg _)
  smul_assoc a b u := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases u with ⟨u1, u2⟩
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [M2ZDGA]
      rw [zmod_add_smul, zmod_add_smul, zmod_smul_add, zmod_smul_add,
          zmod_mul_smul, zmod_mul_smul, zmod_mul_smul, zmod_mul_smul, mod_add_four']
  one_smul u := by
    rcases u with ⟨u1, u2⟩; dsimp only [M2ZDGA]
    rw [zmod_one_smul, zmod_one_smul, zmod_zero_smul, zmod_zero_smul, mod_add_zero', N.zero_add]
  smul_add a u v := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    refine Prod.ext ?_ ?_ <;>
    · dsimp only; rw [zmod_smul_add, zmod_smul_add, mod_add_four']
  add_smul a b u := by
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [M2ZDGA]; rw [zmod_add_smul, zmod_add_smul, mod_add_four']
  d_add u v := Prod.ext (N.d_add _ _) (N.d_add _ _)
  d_d u := Prod.ext (N.d_d _) (N.d_d _)
  d_smul a u := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases u with ⟨u1, u2⟩
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [M2ZDGA]
      rw [N.d_add, zmod_d_smul, zmod_d_smul, zmod_zero_smul, zmod_zero_smul, N.zero_add, N.zero_add]
  eps_add u v := Prod.ext (N.eps_add _ _) (N.eps_add _ _)
  eps_smul a u := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases u with ⟨u1, u2⟩
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [M2ZDGA]; rw [N.eps_add, zmod_eps_smul, zmod_eps_smul]
  eps_eps u := Prod.ext (N.eps_eps _) (N.eps_eps _)
  eps_d u := Prod.ext (N.eps_d _) (N.eps_d _)
  isDeg_zero n := ⟨N.isDeg_zero n, N.isDeg_zero n⟩
  isDeg_add n u v hu hv := ⟨N.isDeg_add n _ _ hu.1 hv.1, N.isDeg_add n _ _ hu.2 hv.2⟩
  isDeg_neg n u hu := ⟨N.isDeg_neg n _ hu.1, N.isDeg_neg n _ hu.2⟩
  isDeg_smul p q a u ha hu := by
    rcases ha with rfl | rfl
    · exact ⟨N.isDeg_add (0 + q) _ _ (N.isDeg_smul 0 q a.1 u.1 (Or.inl rfl) hu.1)
               (N.isDeg_smul 0 q a.2.1 u.2 (Or.inl rfl) hu.2),
             N.isDeg_add (0 + q) _ _ (N.isDeg_smul 0 q a.2.2.1 u.1 (Or.inl rfl) hu.1)
               (N.isDeg_smul 0 q a.2.2.2 u.2 (Or.inl rfl) hu.2)⟩
    · dsimp only
      rw [zmod_zero_smul, zmod_zero_smul, N.zero_add]
      exact ⟨N.isDeg_zero (p + q), N.isDeg_zero (p + q)⟩
  isDeg_d n u hu := ⟨N.isDeg_d n _ hu.1, N.isDeg_d n _ hu.2⟩
  isDeg_eps n u hu := by
    have h1 := N.isDeg_eps n u.1 hu.1
    have h2 := N.isDeg_eps n u.2 hu.2
    split <;> exact Prod.ext (by simp_all) (by simp_all)
  isDeg_disjoint p q u hpq hp hq :=
    Prod.ext (N.isDeg_disjoint p q u.1 hpq hp.1 hq.1) (N.isDeg_disjoint p q u.2 hpq hp.2 hq.2)

private def moritaMap {N₁ N₂ : DGMod ZDGA} (f : DGModHom ZDGA N₁ N₂) :
    DGModHom M2ZDGA (moritaObj N₁) (moritaObj N₂) where
  comp n u := (f.comp n u.1, f.comp n u.2)
  map_add n u v := Prod.ext (f.map_add n u.1 v.1) (f.map_add n u.2 v.2)
  map_deg n k u hu := ⟨f.map_deg n k u.1 hu.1, f.map_deg n k u.2 hu.2⟩
  map_smul n m u := by
    have heps : (if n % 2 = 0 then m else M2ZDGA.eps m) = m := by split <;> rfl
    rw [heps]
    rcases m with ⟨m1, m2, m3, m4⟩; rcases u with ⟨u1, u2⟩
    refine Prod.ext ?_ ?_ <;>
    · dsimp only [moritaObj]
      rw [f.map_add, zmod_map_smul, zmod_map_smul]
  finite_support := by
    rcases f.finite_support with ⟨lo, hi, hf⟩
    exact ⟨lo, hi, fun n hn u => Prod.ext (hf n hn u.1) (hf n hn u.2)⟩

private theorem modSum_moritaObj {N : DGMod ZDGA} (lo : Int) (len : Nat)
    (F : Int → N.carrier) (G : Int → N.carrier) :
    modSum (moritaObj N) lo len (fun k => (F k, G k)) =
      (modSum N lo len F, modSum N lo len G) := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih]; rfl

private theorem morita_comp_eq {N₁ N₂ N₃ : DGMod ZDGA}
    (g : DGModHom ZDGA N₂ N₃) (f : DGModHom ZDGA N₁ N₂) :
    moritaMap ((DGModCat ZDGA).comp g f) =
      (DGModCat M2ZDGA).comp (moritaMap g) (moritaMap f) := by
  have ext : ∀ {A : DGAlgebra} {M N : DGMod A} {u v : DGModHom A M N},
      (∀ n x, u.comp n x = v.comp n x) → u = v := by
    intro A M N u v h; cases u; cases v
    have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
  apply ext; intro n u
  rcases f.finite_support with ⟨lo, hi, hf⟩
  have h1 : ∀ {A : DGAlgebra} {M N P : DGMod A} (g' : DGModHom A N P) (f' : DGModHom A M N)
      (n' : Int) (x' : M.carrier) (lo' hi' : Int),
      (∀ p, (p < lo' ∨ hi' < p) → ∀ y, f'.comp p y = N.zero) →
      (DGModHom.compMod g' f').comp n' x' =
        modSum P lo' (hi' - lo' + 1).toNat (fun p => g'.comp (n' - p) (f'.comp p x')) := by
    intro A M N P g' f' n' x' lo' hi' hsupp
    -- Use the fact that DGModCat.comp is DGModHom.compMod, and compare via support
    dsimp only [DGModHom.compMod]
    have h0 := Classical.choose_spec (Classical.choose_spec f'.finite_support)
    have hzero : ∀ {X Y : DGMod A} (h : DGModHom A X Y) (k : Int), h.comp k X.zero = Y.zero := by
      intro X Y h k
      have h1 : h.comp k X.zero = Y.add (h.comp k X.zero) (h.comp k X.zero) := by
        have := h.map_add k X.zero X.zero; rw [X.zero_add] at this; exact this
      have h2 : Y.add (h.comp k X.zero) (Y.neg (h.comp k X.zero)) =
          Y.add (Y.add (h.comp k X.zero) (h.comp k X.zero)) (Y.neg (h.comp k X.zero)) := by rw [← h1]
      rw [Y.add_neg, Y.add_assoc, Y.add_neg, mod_add_zero'] at h2; exact h2.symm
    -- Re-prove modSum_eq_of_support locally in 12 lines
    let lo1 := Classical.choose f'.finite_support
    let hi1 := Classical.choose (Classical.choose_spec f'.finite_support)
    let len1 := (hi1 - lo1 + 1).toNat
    let len2 := (hi' - lo' + 1).toNat
    let F : Int → P.carrier := fun p => g'.comp (n' - p) (f'.comp p x')
    have hms_zero : ∀ (l : Int) (m : Nat), (∀ k, l ≤ k → k < l + (m : Int) → F k = P.zero) →
        modSum P l m F = P.zero := by
      intro l m; induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro hF; simp only [modSum]
        rw [ih (fun j hj1 hj2 => hF j hj1 (by omega)), hF (l + ↑k) (by omega) (by omega), P.zero_add]
    have hms_split : ∀ (l : Int) (a b : Nat),
        modSum P l (a + b) F = P.add (modSum P l a F) (modSum P (l + (a : Int)) b F) := by
      intro l a b; induction b with
      | zero => simp only [Nat.add_zero, modSum]; rw [mod_add_zero']
      | succ k ih =>
        rw [Nat.add_succ]; simp only [modSum]; rw [ih, P.add_assoc]
        have heq : l + (a : Int) + (k : Int) = l + ((a + k : Nat) : Int) := by omega
        rw [heq]
    let L := min lo1 lo'
    let R := max (lo1 + (len1 : Int)) (lo' + (len2 : Int))
    have step : ∀ (l : Int) (m : Nat), L ≤ l → l + (m : Int) ≤ R →
        (∀ k, (k < l ∨ l + (m : Int) ≤ k) → F k = P.zero) →
        modSum P l m F = modSum P L (R - L).toNat F := by
      intro l m hl hr hF
      have hlen : (l - L).toNat + m + (R - (l + (m : Int))).toNat = (R - L).toNat := by omega
      rw [← hlen, hms_split, hms_split]
      have hz1 : modSum P L (l - L).toNat F = P.zero :=
        hms_zero L _ (fun k _ hk => hF k (Or.inl (by omega)))
      have hz2 : modSum P (L + ((l - L).toNat + m : Nat)) (R - (l + (m : Int))).toNat F = P.zero :=
        hms_zero _ _ (fun k hk _ => hF k (Or.inr (by omega)))
      have hl' : L + ((l - L).toNat : Int) = l := by omega
      rw [hz1, P.zero_add, hl', hz2, mod_add_zero']
    rw [step lo1 len1 (Int.min_le_left _ _) (Int.le_max_left _ _) (fun k hk => by
          dsimp only [F]; rw [h0 k (by omega) x', hzero]),
        step lo' len2 (Int.min_le_right _ _) (Int.le_max_right _ _) (fun k hk => by
          dsimp only [F]; rw [hsupp k (by omega) x', hzero])]
  dsimp only [DGModCat]
  rw [h1 (moritaMap g) (moritaMap f) n u lo hi (fun p hp v => Prod.ext (hf p hp v.1) (hf p hp v.2))]
  dsimp only [moritaMap]
  rw [h1 g f n u.1 lo hi hf, h1 g f n u.2 lo hi hf, modSum_moritaObj]

private def moritaFunctor : DGFunctor (DGModCat ZDGA) (DGModCat M2ZDGA) where
  obj := moritaObj
  map := moritaMap
  map_id N := by
    have ext : ∀ {A : DGAlgebra} {M N : DGMod A} {u v : DGModHom A M N},
        (∀ n x, u.comp n x = v.comp n x) → u = v := by
      intro A M N u v h; cases u; cases v
      have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
    apply ext; intro n u
    rcases u with ⟨u1, u2⟩
    dsimp only [DGModCat, DGModHom.idMod, moritaMap, moritaObj]
    by_cases h : n = 0 <;> simp [h]
  map_comp g f := morita_comp_eq g f
  map_add a b := by
    have ext : ∀ {A : DGAlgebra} {M N : DGMod A} {u v : DGModHom A M N},
        (∀ n x, u.comp n x = v.comp n x) → u = v := by
      intro A M N u v h; cases u; cases v
      have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
    apply ext; intro n u; rfl
  map_d a := by
    have ext : ∀ {A : DGAlgebra} {M N : DGMod A} {u v : DGModHom A M N},
        (∀ n x, u.comp n x = v.comp n x) → u = v := by
      intro A M N u v h; cases u; cases v
      have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
    apply ext; intro n u
    dsimp only [DGModCat, DGModHom.dMod, moritaMap, moritaObj]
    split <;> rfl
  map_eps a := by
    have ext : ∀ {A : DGAlgebra} {M N : DGMod A} {u v : DGModHom A M N},
        (∀ n x, u.comp n x = v.comp n x) → u = v := by
      intro A M N u v h; cases u; cases v
      have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
    apply ext; intro n u
    dsimp only [DGModCat, DGModHom.epsMod, moritaMap, moritaObj]
    split <;> rfl
  map_deg n a ha k hk u := Prod.ext (ha k hk u.1) (ha k hk u.2)

private def idDGFunctor (C : DGCategory.{1, 0}) : DGFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h

private theorem idDGFunctor_qequiv (C : DGCategory.{1, 0}) : IsQuasiEquiv (idDGFunctor C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y n g hg hdg
    refine ⟨g, C.zero, hg, hdg, C.isDeg_zero (n - 1), ?_⟩
    exact (C.add_neg g).trans (dgc_d_zero C).symm
  · intro x y n f _ _ hh
    exact hh
  · intro y
    refine ⟨y, C.id y, C.id y, C.zero, C.zero, C.isDeg_id y, dgc_d_id C y,
            C.isDeg_id y, dgc_d_id C y, C.isDeg_zero (-1), ?_, C.isDeg_zero (-1), ?_⟩ <;>
    exact (congrArg (fun t => C.add t (C.neg (C.id y))) (C.id_comp (C.id y))).trans
      ((C.add_neg (C.id y)).trans (dgc_d_zero C).symm)

private theorem dMod_eq_zero_of_deg0 {A : DGAlgebra} {X Y : DGMod A} (f : DGModHom A X Y)
    (hf0 : ∀ n, n ≠ 0 → ∀ x, f.comp n x = Y.zero)
    (hcomm : ∀ x, Y.d (f.comp 0 x) = f.comp 0 (X.d x)) :
    (DGModCat A).d f = (DGModCat A).zero := by
  have ext : ∀ {u v : DGModHom A X Y}, (∀ n x, u.comp n x = v.comp n x) → u = v := by
    intro u v h; cases u; cases v
    have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
  apply ext; intro n x
  dsimp only [DGModCat, DGModHom.dMod, DGModHom.zeroMod]
  by_cases hn1 : n - 1 = 0
  · rw [hn1]
    have hpar : (0 : Int) % 2 = 0 := rfl
    rw [if_pos hpar, hcomm x, Y.add_neg]
  · rw [hf0 (n - 1) hn1 x, hf0 (n - 1) hn1 (X.d x), mod_d_zero']
    by_cases hpar : (n - 1) % 2 = 0
    · rw [if_pos hpar, mod_neg_zero', Y.zero_add]
    · rw [if_neg hpar, mod_neg_zero', mod_neg_zero', Y.zero_add]

private theorem sub_id_eq_d_zero_of_comp0 {A : DGAlgebra} {X Y : DGMod A}
    (g : DGModHom A Y X) (f : DGModHom A X Y)
    (hf0 : ∀ n, n ≠ 0 → ∀ x, f.comp n x = Y.zero)
    (hg0 : ∀ n, n ≠ 0 → ∀ y, g.comp n y = X.zero)
    (hgf : ∀ x, g.comp 0 (f.comp 0 x) = x) :
    (DGModCat A).sub ((DGModCat A).comp g f) ((DGModCat A).id X) =
      (DGModCat A).d (DGModCat A).zero := by
  have ext : ∀ {u v : DGModHom A X X}, (∀ n x, u.comp n x = v.comp n x) → u = v := by
    intro u v h; cases u; cases v
    have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
  have hcomp0 : ∀ (n : Int) (x : X.carrier),
      (DGModHom.compMod g f).comp n x = g.comp n (f.comp 0 x) := by
    intro n x
    dsimp only [DGModHom.compMod]
    let lo1 := Classical.choose f.finite_support
    let hi1 := Classical.choose (Classical.choose_spec f.finite_support)
    have h0 := Classical.choose_spec (Classical.choose_spec f.finite_support)
    have hzero : ∀ (k : Int), g.comp k Y.zero = X.zero := by
      intro k
      have h1 : g.comp k Y.zero = X.add (g.comp k Y.zero) (g.comp k Y.zero) := by
        have := g.map_add k Y.zero Y.zero; rw [Y.zero_add] at this; exact this
      have h2 : X.add (g.comp k Y.zero) (X.neg (g.comp k Y.zero)) =
          X.add (X.add (g.comp k Y.zero) (g.comp k Y.zero)) (X.neg (g.comp k Y.zero)) := by rw [← h1]
      rw [X.add_neg, X.add_assoc, X.add_neg, mod_add_zero'] at h2; exact h2.symm
    let F : Int → X.carrier := fun p => g.comp (n - p) (f.comp p x)
    have hF0 : ∀ p, p ≠ 0 → F p = X.zero := fun p hp => by dsimp only [F]; rw [hf0 p hp x, hzero]
    have hms_zero : ∀ (l : Int) (m : Nat), (∀ k, l ≤ k → k < l + (m : Int) → F k = X.zero) →
        modSum X l m F = X.zero := by
      intro l m; induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro hF; simp only [modSum]
        rw [ih (fun j hj1 hj2 => hF j hj1 (by omega)), hF (l + ↑k) (by omega) (by omega), X.zero_add]
    have hms_split : ∀ (l : Int) (a b : Nat),
        modSum X l (a + b) F = X.add (modSum X l a F) (modSum X (l + (a : Int)) b F) := by
      intro l a b; induction b with
      | zero => simp only [Nat.add_zero, modSum]; rw [mod_add_zero']
      | succ k ih =>
        rw [Nat.add_succ]; simp only [modSum]; rw [ih, X.add_assoc]
        have heq : l + (a : Int) + (k : Int) = l + ((a + k : Nat) : Int) := by omega
        rw [heq]
    by_cases h0in : lo1 ≤ 0 ∧ 0 ≤ hi1
    · have hlen : (0 - lo1).toNat + 1 + (hi1 - 0).toNat = (hi1 - lo1 + 1).toNat := by omega
      rw [← hlen, hms_split, hms_split]
      have hz1 : modSum X lo1 (0 - lo1).toNat F = X.zero :=
        hms_zero lo1 _ (fun k _ hk => hF0 k (by omega))
      have hz2 : modSum X (lo1 + ((0 - lo1).toNat + 1 : Nat)) (hi1 - 0).toNat F = X.zero :=
        hms_zero _ _ (fun k hk _ => hF0 k (by omega))
      have hmid : lo1 + ((0 - lo1).toNat : Int) = 0 := by omega
      rw [hz1, X.zero_add, hmid, hz2, mod_add_zero']
      simp only [modSum, Int.ofNat_zero, Int.add_zero, X.zero_add, F, Int.sub_zero]
    · have hf00 : f.comp 0 x = Y.zero := h0 0 (by omega) x
      rw [hf00, hzero]
      exact hms_zero lo1 _ (fun k _ _ => hF0 k (by omega))
  have hcomp_eq : (DGModCat A).comp g f = (DGModCat A).id X := by
    apply ext; intro n x
    dsimp only [DGModCat, DGModHom.idMod]
    rw [hcomp0 n x]
    by_cases hn : n = 0
    · rw [hn, if_pos rfl, hgf x]
    · rw [if_neg hn, hg0 n hn (f.comp 0 x)]
  rw [hcomp_eq]
  exact ((DGModCat A).add_neg ((DGModCat A).id X)).trans (dgc_d_zero _).symm

private theorem moritaFunctor_qequiv : IsQuasiEquiv moritaFunctor := by
  have ext : ∀ {A : DGAlgebra} {M N : DGMod A} {u v : DGModHom A M N},
      (∀ n x, u.comp n x = v.comp n x) → u = v := by
    intro A M N u v h; cases u; cases v
    have hc := funext (fun n => funext (fun x => h n x)); subst hc; rfl
  let E11 : M2ZDGA.carrier := (1, 0, 0, 0)
  let E12 : M2ZDGA.carrier := (0, 1, 0, 0)
  let E21 : M2ZDGA.carrier := (0, 0, 1, 0)
  let E22 : M2ZDGA.carrier := (0, 0, 0, 1)
  have inv_hom : ∀ {N₁ N₂ : DGMod ZDGA} (Φ : DGModHom M2ZDGA (moritaObj N₁) (moritaObj N₂)),
      ∃ φ : DGModHom ZDGA N₁ N₂, moritaMap φ = Φ := by
    intro N₁ N₂ Φ
    let φ : DGModHom ZDGA N₁ N₂ := {
      comp := fun n x => (Φ.comp n (x, N₁.zero)).1
      map_add := fun n x y => by
        have h := Φ.map_add n (x, N₁.zero) (y, N₁.zero)
        have h1 := congrArg Prod.fst h
        dsimp only [moritaObj] at h1
        rw [N₁.zero_add] at h1
        exact h1
      map_deg := fun n k x hx => (Φ.map_deg n k (x, N₁.zero) ⟨hx, N₁.isDeg_zero k⟩).1
      map_smul := fun n a x => by
        let ma : M2ZDGA.carrier := (a, 0, 0, 0)
        have h := Φ.map_smul n ma (x, N₁.zero)
        have hepsM : (if n % 2 = 0 then ma else M2ZDGA.eps ma) = ma := by
          by_cases hc : n % 2 = 0 <;> simp [hc]; rfl
        have hepsZ : (if n % 2 = 0 then a else ZDGA.eps a) = a := by
          by_cases hc : n % 2 = 0 <;> simp [hc]; rfl
        rw [hepsM] at h; rw [hepsZ]
        have h1 := congrArg Prod.fst h
        dsimp only [moritaObj, ma] at h1
        simp only [zmod_zero_smul, mod_add_zero', N₁.zero_add] at h1
        exact h1
      finite_support := by
        rcases Φ.finite_support with ⟨lo, hi, hΦ⟩
        exact ⟨lo, hi, fun n hn x => congrArg Prod.fst (hΦ n hn (x, N₁.zero))⟩
    }
    refine ⟨φ, ?_⟩
    apply ext; intro n u
    rcases u with ⟨u1, u2⟩
    have hE11 : ∀ x : N₁.carrier, (moritaObj N₁).smul E11 (x, N₁.zero) = (x, N₁.zero) := by
      intro x; dsimp only [moritaObj, E11]
      simp only [zmod_one_smul, zmod_zero_smul, mod_add_zero', N₁.zero_add]
    have hE21 : ∀ x : N₁.carrier, (moritaObj N₁).smul E21 (x, N₁.zero) = (N₁.zero, x) := by
      intro x; dsimp only [moritaObj, E21]
      simp only [zmod_one_smul, zmod_zero_smul, N₁.zero_add, mod_add_zero']
    have hΦ_E11 : ∀ x : N₁.carrier, Φ.comp n (x, N₁.zero) = ((Φ.comp n (x, N₁.zero)).1, N₂.zero) := by
      intro x
      have h := Φ.map_smul n E11 (x, N₁.zero)
      have heps : (if n % 2 = 0 then E11 else M2ZDGA.eps E11) = E11 := by
        by_cases hc : n % 2 = 0 <;> simp [hc]; rfl
      rw [heps, hE11] at h
      dsimp only [moritaObj, E11] at h
      simp only [zmod_one_smul, zmod_zero_smul, mod_add_zero', N₂.zero_add] at h
      exact h
    have hΦ_E21 : ∀ x : N₁.carrier, Φ.comp n (N₁.zero, x) = (N₂.zero, (Φ.comp n (x, N₁.zero)).1) := by
      intro x
      have h := Φ.map_smul n E21 (x, N₁.zero)
      have heps : (if n % 2 = 0 then E21 else M2ZDGA.eps E21) = E21 := by
        by_cases hc : n % 2 = 0 <;> simp [hc]; rfl
      rw [heps, hE21] at h
      dsimp only [moritaObj, E21] at h
      simp only [zmod_one_smul, zmod_zero_smul, N₂.zero_add, mod_add_zero'] at h
      exact h
    have hadd := Φ.map_add n (u1, N₁.zero) (N₁.zero, u2)
    have hu' : (moritaObj N₁).add (u1, N₁.zero) (N₁.zero, u2) = (u1, u2) :=
      Prod.ext (mod_add_zero' N₁ u1) (N₁.zero_add u2)
    rw [hu', hΦ_E11 u1, hΦ_E21 u2] at hadd
    rw [hadd]
    dsimp only [moritaMap, moritaObj, φ]
    exact Prod.ext (mod_add_zero' N₂ _).symm (N₂.zero_add _).symm
  have morita_inj : ∀ {N₁ N₂ : DGMod ZDGA} {f₁ f₂ : DGModHom ZDGA N₁ N₂},
      moritaMap f₁ = moritaMap f₂ → f₁ = f₂ := by
    intro N₁ N₂ f₁ f₂ h
    apply ext; intro n x
    have h1 : (moritaMap f₁).comp n (x, N₁.zero) = (moritaMap f₂).comp n (x, N₁.zero) := by rw [h]
    exact congrArg Prod.fst h1
  refine ⟨?_, ?_, ?_⟩
  · -- Surjective on H^n(Hom)
    intro N₁ N₂ n g hg hdg
    rcases inv_hom g with ⟨f, rfl⟩
    have hf_deg : (DGModCat ZDGA).isDeg n f := by
      intro k hk x
      have := hg k hk (x, N₁.zero)
      exact congrArg Prod.fst this
    have hdf : (DGModCat ZDGA).d f = (DGModCat ZDGA).zero := by
      apply morita_inj
      exact (moritaFunctor.map_d f).trans (hdg.trans (by apply ext; intro k u; rfl))
    refine ⟨f, (DGModCat M2ZDGA).zero, hf_deg, hdf, (DGModCat M2ZDGA).isDeg_zero (n - 1), ?_⟩
    exact ((DGModCat M2ZDGA).add_neg (moritaMap f)).trans (dgc_d_zero _).symm
  · -- Injective on H^n(Hom)
    intro N₁ N₂ n f _ _ ⟨h, hh, hfh⟩
    rcases inv_hom h with ⟨k, rfl⟩
    have hk_deg : (DGModCat ZDGA).isDeg (n - 1) k := by
      intro m hm x
      exact congrArg Prod.fst (hh m hm (x, N₁.zero))
    have hfk : f = (DGModCat ZDGA).d k := by
      apply morita_inj
      exact hfh.trans (moritaFunctor.map_d k).symm
    exact ⟨k, hk_deg, hfk⟩
  · -- Essentially surjective on H^0 (strictly isomorphic!)
    intro (M : DGMod M2ZDGA)
    let embedM (a : ZDGA.carrier) : M2ZDGA.carrier := (a, 0, 0, 0)
    let N : DGMod ZDGA := {
      carrier := { m : M.carrier // M.smul E11 m = m }
      zero := ⟨M.zero, mod_smul_zero' M E11⟩
      add := fun x y => ⟨M.add x.1 y.1, by rw [M.smul_add, x.2, y.2]⟩
      neg := fun x => ⟨M.neg x.1, by
        have h : M.add (M.smul E11 x.1) (M.smul E11 (M.neg x.1)) = M.zero := by
          rw [← M.smul_add, M.add_neg, mod_smul_zero']
        rw [x.2] at h
        have h2 : M.add (M.neg x.1) (M.add x.1 (M.smul E11 (M.neg x.1))) = M.neg x.1 := by
          rw [h, mod_add_zero']
        rw [← M.add_assoc, mod_neg_add', M.zero_add] at h2; exact h2⟩
      d := fun x => ⟨M.d x.1, by
        have h := M.d_smul E11 x.1
        rw [x.2, show M2ZDGA.d E11 = M2ZDGA.zero from rfl, mod_zero_smul', M.zero_add] at h
        exact h.symm⟩
      eps := fun x => ⟨M.eps x.1, by
        have h := M.eps_smul E11 x.1
        rw [x.2] at h; exact h.symm⟩
      isDeg := fun n x => M.isDeg n x.1
      smul := fun (a : Int) x => ⟨M.smul (embedM a) x.1, by
        rw [← M.smul_assoc]
        have hmul : M2ZDGA.mul E11 (embedM a) = embedM a := by
          show ((1 : Int) * a + 0 * 0, (1 : Int) * 0 + 0 * 0, (0 : Int) * a + 0 * 0, (0 : Int) * 0 + 0 * 0) = (a, 0, 0, 0)
          simp
        rw [hmul]⟩
      add_assoc := fun a b c => Subtype.ext (M.add_assoc a.1 b.1 c.1)
      add_comm := fun a b => Subtype.ext (M.add_comm a.1 b.1)
      zero_add := fun a => Subtype.ext (M.zero_add a.1)
      add_neg := fun a => Subtype.ext (M.add_neg a.1)
      smul_assoc := fun (a b : Int) x => Subtype.ext (by
        change M.smul (embedM (ZDGA.mul a b)) x.1 = M.smul (embedM a) (M.smul (embedM b) x.1)
        rw [← M.smul_assoc]
        have hmul : M2ZDGA.mul (embedM a) (embedM b) = embedM (ZDGA.mul a b) := by
          show (a * b + 0 * 0, a * 0 + 0 * 0, (0 : Int) * b + 0 * 0, (0 : Int) * 0 + 0 * 0) = (a * b, 0, 0, 0)
          simp
        rw [hmul])
      one_smul := fun x => Subtype.ext x.2
      smul_add := fun a x y => Subtype.ext (M.smul_add (embedM a) x.1 y.1)
      add_smul := fun (a b : Int) x => Subtype.ext (by
        change M.smul (embedM (ZDGA.add a b)) x.1 = M.add (M.smul (embedM a) x.1) (M.smul (embedM b) x.1)
        have hadd : M2ZDGA.add (embedM a) (embedM b) = embedM (ZDGA.add a b) := by
          show (a + b, (0 : Int) + 0, (0 : Int) + 0, (0 : Int) + 0) = (a + b, 0, 0, 0)
          simp
        rw [← hadd, M.add_smul])
      d_add := fun x y => Subtype.ext (M.d_add x.1 y.1)
      d_d := fun x => Subtype.ext (M.d_d x.1)
      d_smul := fun a x => Subtype.ext (M.d_smul (embedM a) x.1)
      eps_add := fun x y => Subtype.ext (M.eps_add x.1 y.1)
      eps_smul := fun a x => Subtype.ext (M.eps_smul (embedM a) x.1)
      eps_eps := fun x => Subtype.ext (M.eps_eps x.1)
      eps_d := fun x => Subtype.ext (M.eps_d x.1)
      isDeg_zero := fun n => M.isDeg_zero n
      isDeg_add := fun n x y hx hy => M.isDeg_add n x.1 y.1 hx hy
      isDeg_neg := fun n x hx => M.isDeg_neg n x.1 hx
      isDeg_smul := fun p q a x ha hx => by
        rcases ha with rfl | rfl
        · exact M.isDeg_smul 0 q (embedM a) x.1 (Or.inl rfl) hx
        · change M.isDeg (p + q) (M.smul M2ZDGA.zero x.1)
          rw [mod_zero_smul']; exact M.isDeg_zero (p + q)
      isDeg_d := fun n x hx => M.isDeg_d n x.1 hx
      isDeg_eps := fun n x hx => by
        have h := M.isDeg_eps n x.1 hx
        split <;> exact Subtype.ext (by simp_all)
      isDeg_disjoint := fun p q x hpq hp hq => Subtype.ext (M.isDeg_disjoint p q x.1 hpq hp hq)
    }
    let α : DGModHom M2ZDGA (moritaObj N) M := {
      comp := fun n u => if n = 0 then M.add u.1.1 (M.smul E21 u.2.1) else M.zero
      map_add := fun n u v => by
        split
        · dsimp only [moritaObj, N]; rw [M.smul_add, mod_add_four']
        · exact (M.zero_add M.zero).symm
      map_deg := fun n k u hu => by
        split
        · rename_i h; subst h; rw [Int.add_zero]
          have h2 : M.isDeg k (M.smul E21 u.2.1) := by
            have := M.isDeg_smul 0 k E21 u.2.1 (Or.inl rfl) hu.2
            rw [Int.zero_add] at this; exact this
          exact M.isDeg_add k _ _ hu.1 h2
        · exact M.isDeg_zero (k + n)
      map_smul := fun n m u => by
        have heps : (if n % 2 = 0 then m else M2ZDGA.eps m) = m := by
          by_cases hc : n % 2 = 0 <;> simp [hc]; rfl
        rw [heps]
        split
        · rcases m with ⟨a, b, c, d⟩; rcases u with ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
          let m0 : M2ZDGA.carrier := (a, b, c, d)
          change M.add (M.add (M.smul (embedM a) u1) (M.smul (embedM b) u2))
              (M.smul E21 (M.add (M.smul (embedM c) u1) (M.smul (embedM d) u2))) =
            M.smul m0 (M.add u1 (M.smul E21 u2))
          rw [M.smul_add, ← M.smul_assoc, M.smul_add, ← M.smul_assoc, ← M.smul_assoc]
          have hm1 : M2ZDGA.mul m0 E11 = M2ZDGA.add (embedM a) (M2ZDGA.mul E21 (embedM c)) := by
            dsimp only [M2ZDGA, E11, E21, embedM, m0]; simp
          have hm2 : M2ZDGA.mul m0 E21 = M2ZDGA.add (embedM b) (M2ZDGA.mul E21 (embedM d)) := by
            dsimp only [M2ZDGA, E21, embedM, m0]; simp
          have h_u1 : M.smul m0 u1 = M.smul (M2ZDGA.mul m0 E11) u1 := by
            rw [M.smul_assoc, hu1]
          rw [h_u1, hm1, hm2, M.add_smul, M.add_smul, mod_add_four']
        · exact (mod_smul_zero' M m).symm
      finite_support := ⟨0, 0, fun n hn _ => if_neg (by omega)⟩
    }
    let β : DGModHom M2ZDGA M (moritaObj N) := {
      comp := fun n m => if n = 0 then
          (⟨M.smul E11 m, by
              rw [← M.smul_assoc]
              have h : M2ZDGA.mul E11 E11 = E11 := rfl
              rw [h]⟩,
           ⟨M.smul E12 m, by
              rw [← M.smul_assoc]
              have h : M2ZDGA.mul E11 E12 = E12 := rfl
              rw [h]⟩)
        else (moritaObj N).zero
      map_add := fun n x y => by
        by_cases hn : n = 0
        · simp only [hn]
          exact Prod.ext (Subtype.ext (M.smul_add E11 x y)) (Subtype.ext (M.smul_add E12 x y))
        · simp only [hn]
          exact ((moritaObj N).zero_add _).symm
      map_deg := fun n k m hm => by
        by_cases h : n = 0
        · subst h; simp only; rw [Int.add_zero]
          have h1 := M.isDeg_smul 0 k E11 m (Or.inl rfl) hm
          have h2 := M.isDeg_smul 0 k E12 m (Or.inl rfl) hm
          rw [Int.zero_add] at h1 h2; exact ⟨h1, h2⟩
        · simp only [h]; exact (moritaObj N).isDeg_zero (k + n)
      map_smul := fun n a m => by
        have heps : (if n % 2 = 0 then a else M2ZDGA.eps a) = a := by
          by_cases hc : n % 2 = 0 <;> simp [hc]; rfl
        rw [heps]
        by_cases hn : n = 0
        · simp only [hn]
          rcases a with ⟨a1, a2, a3, a4⟩
          let a0 : M2ZDGA.carrier := (a1, a2, a3, a4)
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · change M.smul E11 (M.smul a0 m) =
              M.add (M.smul (embedM a1) (M.smul E11 m)) (M.smul (embedM a2) (M.smul E12 m))
            rw [← M.smul_assoc, ← M.smul_assoc, ← M.smul_assoc, ← M.add_smul]
            have h : M2ZDGA.mul E11 a0 =
                M2ZDGA.add (M2ZDGA.mul (embedM a1) E11) (M2ZDGA.mul (embedM a2) E12) := by
              dsimp only [M2ZDGA, E11, E12, embedM, a0]; simp
            rw [h]
          · change M.smul E12 (M.smul a0 m) =
              M.add (M.smul (embedM a3) (M.smul E11 m)) (M.smul (embedM a4) (M.smul E12 m))
            rw [← M.smul_assoc, ← M.smul_assoc, ← M.smul_assoc, ← M.add_smul]
            have h : M2ZDGA.mul E12 a0 =
                M2ZDGA.add (M2ZDGA.mul (embedM a3) E11) (M2ZDGA.mul (embedM a4) E12) := by
              dsimp only [M2ZDGA, E11, E12, embedM, a0]; simp
            rw [h]
        · simp only [hn]; exact (mod_smul_zero' (moritaObj N) a).symm
      finite_support := ⟨0, 0, fun n hn _ => if_neg (by omega)⟩
    }
    refine ⟨N, α, β, (DGModCat M2ZDGA).zero, (DGModCat M2ZDGA).zero,
      fun n hn _ => if_neg hn, ?_, fun n hn _ => if_neg hn, ?_,
      (DGModCat M2ZDGA).isDeg_zero (-1), ?_, (DGModCat M2ZDGA).isDeg_zero (-1), ?_⟩
    · exact dMod_eq_zero_of_deg0 α (fun n hn _ => if_neg hn) (fun u => by
        show M.d (M.add u.1.1 (M.smul E21 u.2.1)) = M.add (M.d u.1.1) (M.smul E21 (M.d u.2.1))
        rw [M.d_add, M.d_smul, show M2ZDGA.d E21 = M2ZDGA.zero from rfl, mod_zero_smul', M.zero_add]
        rfl)
    · exact dMod_eq_zero_of_deg0 β (fun n hn _ => if_neg hn) (fun m => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show M.d (M.smul E11 m) = M.smul E11 (M.d m)
          rw [M.d_smul, show M2ZDGA.d E11 = M2ZDGA.zero from rfl, mod_zero_smul', M.zero_add]; rfl
        · show M.d (M.smul E12 m) = M.smul E12 (M.d m)
          rw [M.d_smul, show M2ZDGA.d E12 = M2ZDGA.zero from rfl, mod_zero_smul', M.zero_add]; rfl)
    · exact sub_id_eq_d_zero_of_comp0 β α (fun n hn _ => if_neg hn) (fun n hn _ => if_neg hn) (fun u => by
        rcases u with ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show M.smul E11 (M.add u1 (M.smul E21 u2)) = u1
          rw [M.smul_add, hu1, ← M.smul_assoc]
          have hm : M2ZDGA.mul E11 E21 = M2ZDGA.zero := rfl
          rw [hm, mod_zero_smul', mod_add_zero']
        · show M.smul E12 (M.add u1 (M.smul E21 u2)) = u2
          rw [M.smul_add, ← M.smul_assoc]
          have hm1 : M.smul E12 u1 = M.zero := by
            rw [← hu1, ← M.smul_assoc]
            have hm : M2ZDGA.mul E12 E11 = M2ZDGA.zero := rfl
            rw [hm, mod_zero_smul']
          have hm2 : M2ZDGA.mul E12 E21 = E11 := rfl
          rw [hm1, M.zero_add, hm2, hu2])
    · exact sub_id_eq_d_zero_of_comp0 α β (fun n hn _ => if_neg hn) (fun n hn _ => if_neg hn) (fun m => by
        show M.add (M.smul E11 m) (M.smul E21 (M.smul E12 m)) = m
        rw [← M.smul_assoc, ← M.add_smul]
        have h1 : M2ZDGA.add E11 (M2ZDGA.mul E21 E12) = M2ZDGA.one := rfl
        rw [h1, M.one_smul])

private theorem part5_cond4_not_cond2 : ∃ A B, Cond4 A B ∧ ¬ Cond2 A B := by
  refine ⟨ZDGA, M2ZDGA, ?_, ?_⟩
  · exact ⟨DGModCat ZDGA, idDGFunctor (DGModCat ZDGA), moritaFunctor,
      idDGFunctor_qequiv (DGModCat ZDGA), moritaFunctor_qequiv⟩
  · rintro ⟨C, u, v, hu, hv⟩
    let E12 : M2ZDGA.carrier := (0, 1, 0, 0)
    let E21 : M2ZDGA.carrier := (0, 0, 1, 0)
    rcases hv.1 0 E12 (Or.inl rfl) rfl with ⟨x, _, hx0, hdx, _, hx_eq⟩
    rcases hv.1 0 E21 (Or.inl rfl) rfl with ⟨y, _, hy0, hdy, _, hy_eq⟩
    have hvx : v.toFun x = E12 := dga_sub_eq_zero M2ZDGA hx_eq
    have hvy : v.toFun y = E21 := dga_sub_eq_zero M2ZDGA hy_eq
    let comm : C.carrier := C.sub (C.mul x y) (C.mul y x)
    have hcomm_deg : C.isDeg 0 comm :=
      C.isDeg_add 0 _ _ (C.isDeg_mul 0 0 x y hx0 hy0)
        (C.isDeg_neg 0 _ (C.isDeg_mul 0 0 y x hy0 hx0))
    have hcomm_d : C.d comm = C.zero := by
      dsimp only [comm, DGAlgebra.sub]
      have hdxy : C.d (C.mul x y) = C.zero := by
        rw [C.d_mul, hdx, hdy]
        have hz1 : C.mul C.zero y = C.zero := by
          have h : C.mul C.zero y = C.add (C.mul C.zero y) (C.mul C.zero y) := by
            have := C.right_distrib C.zero C.zero y; rw [C.zero_add] at this; exact this
          have h2 : C.add (C.mul C.zero y) (C.neg (C.mul C.zero y)) =
              C.add (C.add (C.mul C.zero y) (C.mul C.zero y)) (C.neg (C.mul C.zero y)) := by rw [← h]
          rw [C.add_neg, C.add_assoc, C.add_neg, dga_add_zero] at h2; exact h2.symm
        have hz2 : C.mul (C.eps x) C.zero = C.zero := by
          have h : C.mul (C.eps x) C.zero = C.add (C.mul (C.eps x) C.zero) (C.mul (C.eps x) C.zero) := by
            have := C.left_distrib (C.eps x) C.zero C.zero; rw [C.zero_add] at this; exact this
          have h2 : C.add (C.mul (C.eps x) C.zero) (C.neg (C.mul (C.eps x) C.zero)) =
              C.add (C.add (C.mul (C.eps x) C.zero) (C.mul (C.eps x) C.zero)) (C.neg (C.mul (C.eps x) C.zero)) := by rw [← h]
          rw [C.add_neg, C.add_assoc, C.add_neg, dga_add_zero] at h2; exact h2.symm
        rw [hz1, hz2, C.zero_add]
      have hdyx : C.d (C.mul y x) = C.zero := by
        rw [C.d_mul, hdy, hdx]
        have hz1 : C.mul C.zero x = C.zero := by
          have h : C.mul C.zero x = C.add (C.mul C.zero x) (C.mul C.zero x) := by
            have := C.right_distrib C.zero C.zero x; rw [C.zero_add] at this; exact this
          have h2 : C.add (C.mul C.zero x) (C.neg (C.mul C.zero x)) =
              C.add (C.add (C.mul C.zero x) (C.mul C.zero x)) (C.neg (C.mul C.zero x)) := by rw [← h]
          rw [C.add_neg, C.add_assoc, C.add_neg, dga_add_zero] at h2; exact h2.symm
        have hz2 : C.mul (C.eps y) C.zero = C.zero := by
          have h : C.mul (C.eps y) C.zero = C.add (C.mul (C.eps y) C.zero) (C.mul (C.eps y) C.zero) := by
            have := C.left_distrib (C.eps y) C.zero C.zero; rw [C.zero_add] at this; exact this
          have h2 : C.add (C.mul (C.eps y) C.zero) (C.neg (C.mul (C.eps y) C.zero)) =
              C.add (C.add (C.mul (C.eps y) C.zero) (C.mul (C.eps y) C.zero)) (C.neg (C.mul (C.eps y) C.zero)) := by rw [← h]
          rw [C.add_neg, C.add_assoc, C.add_neg, dga_add_zero] at h2; exact h2.symm
        rw [hz1, hz2, C.zero_add]
      have hdneg : C.d (C.neg (C.mul y x)) = C.zero := by
        have h : C.add (C.d (C.mul y x)) (C.d (C.neg (C.mul y x))) = C.zero := by
          rw [← C.d_add, C.add_neg, dga_d_zero]
        rw [hdyx, C.zero_add] at h; exact h
      rw [C.d_add, hdxy, hdneg, C.zero_add]
    have hu_comm : u.toFun comm = ZDGA.zero := by
      dsimp only [comm, DGAlgebra.sub]
      rw [u.map_add, dga_hom_neg, u.map_mul, u.map_mul]
      let ux : Int := u.toFun x
      let uy : Int := u.toFun y
      change ux * uy + -(uy * ux) = 0
      rw [Int.mul_comm uy ux, Int.add_right_neg]
    rcases hu.2 0 comm hcomm_deg hcomm_d ⟨ZDGA.zero, Or.inr rfl, hu_comm⟩ with ⟨c, _, hcomm_dc⟩
    have hv_comm : v.toFun comm = M2ZDGA.zero := by
      rw [hcomm_dc, v.map_d]; rfl
    dsimp only [comm, DGAlgebra.sub] at hv_comm
    rw [v.map_add, dga_hom_neg, v.map_mul, v.map_mul, hvx, hvy] at hv_comm
    have h10 : (1 : Int) = 0 := congrArg Prod.fst hv_comm
    omega

end OMA.P_mo_269869

theorem OMA.solution : type_of% @OMA.S_mo_269869.main :=
  ⟨OMA.P_mo_269869.part1_cond1_to_cond2,
   OMA.P_mo_269869.part2_cond3_to_cond2,
   OMA.P_mo_269869.part3_cond1_not_cond3,
   OMA.P_mo_269869.part4_cond3_not_cond1,
   OMA.P_mo_269869.part5_cond4_not_cond2⟩
