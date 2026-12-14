import OMAStatements.S_mo_234456

open OMA.S_mo_234456

namespace OMA.P_mo_234456

/-! ### Basic Ring0 and LeftMod algebraic lemmas -/

private theorem ring_add_zero (R : Ring0) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_neg_cancel (R : Ring0) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private theorem ring_add_left_cancel (R : Ring0) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h2 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h2
  exact h2

private theorem ring_zero_mul (R : Ring0) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, ring_add_zero]
  exact ring_add_left_cancel R h

private theorem ring_mul_zero (R : Ring0) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  exact ring_add_left_cancel R h

private theorem ring_neg_mul (R : Ring0) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h : R.add (R.mul (R.neg a) b) (R.mul a b) = R.add (R.neg (R.mul a b)) (R.mul a b) := by
    rw [← R.right_distrib, R.neg_add_cancel, ring_zero_mul, R.neg_add_cancel]
  rw [R.add_comm (R.mul (R.neg a) b), R.add_comm (R.neg (R.mul a b))] at h
  exact ring_add_left_cancel R h

private theorem ring_mul_neg (R : Ring0) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a (R.neg b)) (R.mul a b) = R.add (R.neg (R.mul a b)) (R.mul a b) := by
    rw [← R.left_distrib, R.neg_add_cancel, ring_mul_zero, R.neg_add_cancel]
  rw [R.add_comm (R.mul a (R.neg b)), R.add_comm (R.neg (R.mul a b))] at h
  exact ring_add_left_cancel R h

private theorem ringHom_ext {A B : Ring0} {f g : RingHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  congr 1; funext a; exact h a

private theorem ringHom_map_zero {A B : Ring0} (f : RingHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ring_add_zero]
  exact ring_add_left_cancel B h

private theorem ringHom_map_neg {A B : Ring0} (f : RingHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.add (f.toFun a) (B.neg (f.toFun a)) := by
    rw [← f.map_add, ring_add_neg_cancel, ringHom_map_zero, ring_add_neg_cancel]
  exact ring_add_left_cancel B h

private theorem ringHom_map_sumList {A B : Ring0} (f : RingHom A B) (xs : List A.Carrier) :
    f.toFun (ringSumList A xs) = ringSumList B (xs.map f.toFun) := by
  induction xs with
  | nil => exact ringHom_map_zero f
  | cons x xs ih =>
    change f.toFun (A.add x (ringSumList A xs)) = B.add (f.toFun x) (ringSumList B (xs.map f.toFun))
    rw [f.map_add, ih]

private theorem ringSumList_zero (R : Ring0) (xs : List R.Carrier)
    (h : ∀ x ∈ xs, x = R.zero) : ringSumList R xs = R.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = R.zero := h x (List.mem_cons_self ..)
    have hxs : ringSumList R xs = R.zero := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change R.add x (ringSumList R xs) = R.zero
    rw [hx, hxs, R.zero_add]

private theorem ringSumList_mul_left (R : Ring0) (c : R.Carrier) (xs : List R.Carrier) :
    R.mul c (ringSumList R xs) = ringSumList R (xs.map (R.mul c)) := by
  induction xs with
  | nil => exact ring_mul_zero R c
  | cons x xs ih =>
    change R.mul c (R.add x (ringSumList R xs)) = R.add (R.mul c x) (ringSumList R (xs.map (R.mul c)))
    rw [R.left_distrib, ih]

private theorem ringSumList_mul_right (R : Ring0) (xs : List R.Carrier) (c : R.Carrier) :
    R.mul (ringSumList R xs) c = ringSumList R (xs.map (fun x => R.mul x c)) := by
  induction xs with
  | nil => exact ring_zero_mul R c
  | cons x xs ih =>
    change R.mul (R.add x (ringSumList R xs)) c =
      R.add (R.mul x c) (ringSumList R (xs.map (fun y => R.mul y c)))
    rw [R.right_distrib, ih]

private theorem mod_add_zero {A : Ring0} (M : LeftMod A) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_left_cancel {A : Ring0} (M : LeftMod A) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h2
  exact h2

private theorem modHom_map_zero {A : Ring0} {M N : LeftMod A} (f : ModHom M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero]
  exact mod_add_left_cancel N h

/-! ### Part 1: Preprojective Algebra Vertex Decomposition & Opposite Anti-Involution -/

private def mkPath (Q : FinQuiver) (e : PathExpr Q) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) e

private theorem mk_sumList (Q : FinQuiver) (xs : List (PathExpr Q)) :
    mkPath Q (PathExpr.sumList xs) =
      ringSumList (doublePathAlg Q) (xs.map (mkPath Q)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (doublePathAlg Q).add (mkPath Q x) (mkPath Q (PathExpr.sumList xs)) =
      (doublePathAlg Q).add (mkPath Q x) (ringSumList (doublePathAlg Q) (xs.map (mkPath Q)))
    rw [ih]

private theorem idemp_mul_rho_eq_vertex (Q : FinQuiver) (v : Q.V) :
    (doublePathAlg Q).mul (Quotient.mk (pathAlgSetoid Q) (.idemp v)) (rhoElem Q) =
      rhoVertexElem Q v := by
  let R := doublePathAlg Q
  let ev : R.Carrier := Quotient.mk (pathAlgSetoid Q) (.idemp v)
  let term : Q.E → R.Carrier := fun α =>
    R.add
      (R.mul (Quotient.mk (pathAlgSetoid Q) (.arrow (Sum.inl α)))
             (Quotient.mk (pathAlgSetoid Q) (.arrow (Sum.inr α))))
      (R.neg (R.mul (Quotient.mk (pathAlgSetoid Q) (.arrow (Sum.inr α)))
                    (Quotient.mk (pathAlgSetoid Q) (.arrow (Sum.inl α)))))
  have hrho : rhoElem Q = ringSumList R (Q.arrows.map term) := by
    change mkPath Q (PathExpr.sumList _) = _
    rw [mk_sumList, List.map_map]
    rfl
  have hterm : ∀ α : Q.E, R.mul ev (term α) = R.mul (R.mul ev (term α)) ev := by
    intro α
    let a : R.Carrier := Quotient.mk (pathAlgSetoid Q) (.arrow (Sum.inl α))
    let astar : R.Carrier := Quotient.mk (pathAlgSetoid Q) (.arrow (Sum.inr α))
    have h1 : R.mul ev (R.mul a astar) = R.mul (R.mul ev (R.mul a astar)) ev := by
      cases Q.decEqV v (Q.tgt α) with
      | isTrue hvt =>
        have hright : R.mul astar ev = astar := by
          subst hvt
          exact Quotient.sound (PathAlgRel.arrow_right_idemp (Sum.inr α))
        rw [R.mul_assoc ev (R.mul a astar) ev, R.mul_assoc a astar ev, hright]
      | isFalse hvt =>
        let et : R.Carrier := mkPath Q (.idemp (Q.tgt α))
        have hleft : R.mul et a = a :=
          Quotient.sound (PathAlgRel.arrow_left_idemp (Sum.inl α))
        have hzero : R.mul ev et = R.zero :=
          Quotient.sound (PathAlgRel.idemp_mul_diff v (Q.tgt α) hvt)
        have hz : R.mul ev (R.mul a astar) = R.zero := by
          calc
            R.mul ev (R.mul a astar)
              = R.mul ev (R.mul (R.mul et a) astar) := by rw [hleft]
            _ = R.mul (R.mul ev et) (R.mul a astar) := by rw [R.mul_assoc, R.mul_assoc]
            _ = R.zero := by rw [hzero, ring_zero_mul]
        rw [hz, ring_zero_mul]
    have h2 : R.mul ev (R.mul astar a) = R.mul (R.mul ev (R.mul astar a)) ev := by
      cases Q.decEqV v (Q.src α) with
      | isTrue hvs =>
        have hright : R.mul a ev = a := by
          subst hvs
          exact Quotient.sound (PathAlgRel.arrow_right_idemp (Sum.inl α))
        rw [R.mul_assoc ev (R.mul astar a) ev, R.mul_assoc astar a ev, hright]
      | isFalse hvs =>
        let es : R.Carrier := mkPath Q (.idemp (Q.src α))
        have hleft : R.mul es astar = astar :=
          Quotient.sound (PathAlgRel.arrow_left_idemp (Sum.inr α))
        have hzero : R.mul ev es = R.zero :=
          Quotient.sound (PathAlgRel.idemp_mul_diff v (Q.src α) hvs)
        have hz : R.mul ev (R.mul astar a) = R.zero := by
          calc
            R.mul ev (R.mul astar a)
              = R.mul ev (R.mul (R.mul es astar) a) := by rw [hleft]
            _ = R.mul (R.mul ev es) (R.mul astar a) := by rw [R.mul_assoc, R.mul_assoc]
            _ = R.zero := by rw [hzero, ring_zero_mul]
        rw [hz, ring_zero_mul]
    change R.mul ev (R.add (R.mul a astar) (R.neg (R.mul astar a))) =
      R.mul (R.mul ev (R.add (R.mul a astar) (R.neg (R.mul astar a)))) ev
    rw [R.left_distrib, R.right_distrib, ring_mul_neg, ring_neg_mul, ← h1, ← h2]
  change R.mul ev (rhoElem Q) = R.mul (R.mul ev (rhoElem Q)) ev
  rw [hrho, ringSumList_mul_left, ringSumList_mul_right, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro α _
  exact hterm α

private theorem rho_vertex_decomp (Q : FinQuiver) :
    rhoElem Q = ringSumList (doublePathAlg Q) (Q.verts.map (rhoVertexElem Q)) := by
  let R := doublePathAlg Q
  let mkV : Q.V → R.Carrier := fun v => Quotient.mk (pathAlgSetoid Q) (.idemp v)
  have hsum_one : ringSumList R (Q.verts.map mkV) = R.one := by
    have h1 : mkPath Q (PathExpr.sumList (Q.verts.map PathExpr.idemp)) = R.one :=
      Quotient.sound PathAlgRel.idemp_sum_one
    rw [mk_sumList, List.map_map] at h1
    exact h1
  calc
    rhoElem Q = R.mul R.one (rhoElem Q) := (R.one_mul (rhoElem Q)).symm
    _ = R.mul (ringSumList R (Q.verts.map mkV)) (rhoElem Q) := by rw [hsum_one]
    _ = ringSumList R ((Q.verts.map mkV).map (fun x => R.mul x (rhoElem Q))) :=
        ringSumList_mul_right R _ _
    _ = ringSumList R (Q.verts.map (rhoVertexElem Q)) := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro v _
      exact idemp_mul_rho_eq_vertex Q v

private theorem rho_hom_iff_vertex (Q : FinQuiver) (R : Ring0)
    (f : RingHom (doublePathAlg Q) R) :
    f.toFun (rhoElem Q) = R.zero ↔ ∀ v ∈ Q.verts, f.toFun (rhoVertexElem Q v) = R.zero := by
  constructor
  · intro hrho v _
    let ev : (doublePathAlg Q).Carrier := Quotient.mk (pathAlgSetoid Q) (.idemp v)
    change f.toFun ((doublePathAlg Q).mul ((doublePathAlg Q).mul ev (rhoElem Q)) ev) = R.zero
    rw [f.map_mul, f.map_mul, hrho, ring_mul_zero, ring_zero_mul]
  · intro hv
    rw [rho_vertex_decomp Q, ringHom_map_sumList, List.map_map]
    apply ringSumList_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv_mem, rfl⟩
    exact hv v hv_mem

private def revDoubleArrow {Q : FinQuiver} : DoubleArrow Q → DoubleArrow Q
  | Sum.inl α => Sum.inr α
  | Sum.inr α => Sum.inl α

private theorem revDoubleArrow_invol {Q : FinQuiver} (a : DoubleArrow Q) :
    revDoubleArrow (revDoubleArrow a) = a := by
  cases a <;> rfl

private theorem dSrc_rev {Q : FinQuiver} (a : DoubleArrow Q) :
    dSrc Q (revDoubleArrow a) = dTgt Q a := by
  cases a <;> rfl

private theorem dTgt_rev {Q : FinQuiver} (a : DoubleArrow Q) :
    dTgt Q (revDoubleArrow a) = dSrc Q a := by
  cases a <;> rfl

private def revPathExpr {Q : FinQuiver} : PathExpr Q → PathExpr Q
  | .zero => .zero
  | .one => .one
  | .idemp v => .idemp v
  | .arrow a => .arrow (revDoubleArrow a)
  | .add x y => .add (revPathExpr x) (revPathExpr y)
  | .neg x => .neg (revPathExpr x)
  | .mul x y => .mul (revPathExpr y) (revPathExpr x)

private theorem revPathExpr_invol {Q : FinQuiver} (x : PathExpr Q) :
    revPathExpr (revPathExpr x) = x := by
  induction x with
  | zero => rfl
  | one => rfl
  | idemp _ => rfl
  | arrow a => exact congrArg PathExpr.arrow (revDoubleArrow_invol a)
  | add x y ihx ihy => change PathExpr.add _ _ = _; rw [ihx, ihy]
  | neg x ihx => change PathExpr.neg _ = _; rw [ihx]
  | mul x y ihx ihy => change PathExpr.mul _ _ = _; rw [ihx, ihy]

private theorem revPathExpr_sumList {Q : FinQuiver} (xs : List (PathExpr Q)) :
    revPathExpr (PathExpr.sumList xs) = PathExpr.sumList (xs.map revPathExpr) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change PathExpr.add (revPathExpr x) (revPathExpr (PathExpr.sumList xs)) = _
    rw [ih]
    rfl

private theorem revPathExpr_idemp_sum (Q : FinQuiver) :
    revPathExpr (PathExpr.sumList (Q.verts.map PathExpr.idemp)) =
      PathExpr.sumList (Q.verts.map PathExpr.idemp) := by
  rw [revPathExpr_sumList, List.map_map]
  rfl

private theorem revPathExpr_rho (Q : FinQuiver) :
    revPathExpr (rhoExpr Q) = rhoExpr Q := by
  change revPathExpr (PathExpr.sumList _) = PathExpr.sumList _
  rw [revPathExpr_sumList, List.map_map]
  rfl

private theorem revPathExpr_pathRel {Q : FinQuiver} {x y : PathExpr Q}
    (h : PathAlgRel Q x y) : PathAlgRel Q (revPathExpr x) (revPathExpr y) := by
  induction h with
  | refl x => exact PathAlgRel.refl _
  | symm _ ih => exact PathAlgRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PathAlgRel.trans ih₁ ih₂
  | add_cong _ _ ih₁ ih₂ => exact PathAlgRel.add_cong ih₁ ih₂
  | neg_cong _ ih => exact PathAlgRel.neg_cong ih
  | mul_cong _ _ ih₁ ih₂ => exact PathAlgRel.mul_cong ih₂ ih₁
  | add_assoc _ _ _ => exact PathAlgRel.add_assoc _ _ _
  | zero_add _ => exact PathAlgRel.zero_add _
  | add_comm _ _ => exact PathAlgRel.add_comm _ _
  | neg_add_cancel _ => exact PathAlgRel.neg_add_cancel _
  | mul_assoc _ _ _ => exact PathAlgRel.symm (PathAlgRel.mul_assoc _ _ _)
  | one_mul _ => exact PathAlgRel.mul_one _
  | mul_one _ => exact PathAlgRel.one_mul _
  | left_distrib _ _ _ => exact PathAlgRel.right_distrib _ _ _
  | right_distrib _ _ _ => exact PathAlgRel.left_distrib _ _ _
  | idemp_mul_same v => exact PathAlgRel.idemp_mul_same v
  | idemp_mul_diff v w hne => exact PathAlgRel.idemp_mul_diff w v hne.symm
  | idemp_sum_one =>
    rw [revPathExpr_idemp_sum]
    exact PathAlgRel.idemp_sum_one
  | arrow_left_idemp a =>
    change PathAlgRel Q (.mul (.arrow (revDoubleArrow a)) (.idemp (dTgt Q a)))
      (.arrow (revDoubleArrow a))
    rw [← dSrc_rev a]
    exact PathAlgRel.arrow_right_idemp (revDoubleArrow a)
  | arrow_right_idemp a =>
    change PathAlgRel Q (.mul (.idemp (dSrc Q a)) (.arrow (revDoubleArrow a)))
      (.arrow (revDoubleArrow a))
    rw [← dTgt_rev a]
    exact PathAlgRel.arrow_left_idemp (revDoubleArrow a)

private theorem revPathExpr_preprojRel {Q : FinQuiver} {x y : PathExpr Q}
    (h : PreprojRel Q x y) : PreprojRel Q (revPathExpr x) (revPathExpr y) := by
  induction h with
  | of_path hp => exact PreprojRel.of_path (revPathExpr_pathRel hp)
  | rho_zero =>
    rw [revPathExpr_rho]
    exact PreprojRel.rho_zero
  | symm _ ih => exact PreprojRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PreprojRel.trans ih₁ ih₂
  | add_cong _ _ ih₁ ih₂ => exact PreprojRel.add_cong ih₁ ih₂
  | neg_cong _ ih => exact PreprojRel.neg_cong ih
  | mul_cong _ _ ih₁ ih₂ => exact PreprojRel.mul_cong ih₂ ih₁

private def preprojOpIso (Q : FinQuiver) :
    RingIso (preprojAlg Q) (oppositeRing (preprojAlg Q)) where
  toHom :=
    { toFun := Quotient.lift (fun x => Quotient.mk (preprojSetoid Q) (revPathExpr x))
        (fun _ _ h => Quotient.sound (revPathExpr_preprojRel h))
      map_one := rfl
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_mul := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl) }
  invHom :=
    { toFun := Quotient.lift (fun x => Quotient.mk (preprojSetoid Q) (revPathExpr x))
        (fun _ _ h => Quotient.sound (revPathExpr_preprojRel h))
      map_one := rfl
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_mul := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl) }
  left_inv := fun a => Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (preprojSetoid Q)) (revPathExpr_invol x))
  right_inv := fun a => Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (preprojSetoid Q)) (revPathExpr_invol x))

/-! ### Part 2: Intrinsic Tensor Algebra `T_A(M)` -/

private def evalTensorExpr {A B : Ring0} {M : Bimod A}
    (f : RingHom A B) (g : M.Carrier → B.Carrier) : TensorExpr A M → B.Carrier
  | .ofA a => f.toFun a
  | .ofM m => g m
  | .add x y => B.add (evalTensorExpr f g x) (evalTensorExpr f g y)
  | .neg x => B.neg (evalTensorExpr f g x)
  | .mul x y => B.mul (evalTensorExpr f g x) (evalTensorExpr f g y)

private theorem evalTensorExpr_respects {A B : Ring0} {M : Bimod A}
    (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hg_add : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hg_l : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hg_r : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a))
    {x y : TensorExpr A M} (h : TensorRel A M x y) :
    evalTensorExpr f g x = evalTensorExpr f g y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_cong _ _ ih₁ ih₂ => exact congrArg₂ B.add ih₁ ih₂
  | neg_cong _ ih => exact congrArg B.neg ih
  | mul_cong _ _ ih₁ ih₂ => exact congrArg₂ B.mul ih₁ ih₂
  | add_assoc _ _ _ => exact B.add_assoc _ _ _
  | zero_add _ => change B.add (f.toFun A.zero) _ = _; rw [ringHom_map_zero, B.zero_add]
  | add_comm _ _ => exact B.add_comm _ _
  | neg_add_cancel _ => change B.add (B.neg _) _ = f.toFun A.zero; rw [B.neg_add_cancel, ringHom_map_zero]
  | mul_assoc _ _ _ => exact B.mul_assoc _ _ _
  | one_mul _ => change B.mul (f.toFun A.one) _ = _; rw [f.map_one, B.one_mul]
  | mul_one _ => change B.mul _ (f.toFun A.one) = _; rw [f.map_one, B.mul_one]
  | left_distrib _ _ _ => exact B.left_distrib _ _ _
  | right_distrib _ _ _ => exact B.right_distrib _ _ _
  | ofA_add a b => exact f.map_add a b
  | ofA_mul a b => exact f.map_mul a b
  | ofM_add m n => exact hg_add m n
  | ofM_lsmul a m => exact hg_l a m
  | ofM_rsmul m a => exact hg_r m a

private def tensorLift {A B : Ring0} {M : Bimod A}
    (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hg_add : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hg_l : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hg_r : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) :
    RingHom (tensorAlg A M) B where
  toFun := Quotient.lift (evalTensorExpr f g)
    (fun _ _ h => evalTensorExpr_respects f g hg_add hg_l hg_r h)
  map_one := f.map_one
  map_add a b := Quotient.inductionOn₂ a b (fun _ _ => rfl)
  map_mul a b := Quotient.inductionOn₂ a b (fun _ _ => rfl)

private theorem tensorAlg_universal (A B : Ring0) (M : Bimod A)
    (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hg_add : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hg_l : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hg_r : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) :
    ∃ h : RingHom (tensorAlg A M) B,
      ((∀ a, h.toFun ((tensorInA A M).toFun a) = f.toFun a) ∧
       (∀ m, h.toFun (tensorInM A M m) = g m)) ∧
      ∀ h' : RingHom (tensorAlg A M) B,
        (∀ a, h'.toFun ((tensorInA A M).toFun a) = f.toFun a) →
        (∀ m, h'.toFun (tensorInM A M m) = g m) →
        h' = h := by
  let h := tensorLift f g hg_add hg_l hg_r
  refine ⟨h, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro h' hA hM
  apply ringHom_ext
  intro q
  refine Quotient.inductionOn q (fun e => ?_)
  induction e with
  | ofA a => exact hA a
  | ofM m => exact hM m
  | add x y ihx ihy =>
    let qx : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x
    let qy : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) y
    change h'.toFun ((tensorAlg A M).add qx qy) = h.toFun ((tensorAlg A M).add qx qy)
    rw [h'.map_add, h.map_add, ihx, ihy]
  | neg x ihx =>
    let qx : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x
    change h'.toFun ((tensorAlg A M).neg qx) = h.toFun ((tensorAlg A M).neg qx)
    rw [ringHom_map_neg, ringHom_map_neg, ihx]
  | mul x y ihx ihy =>
    let qx : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x
    let qy : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) y
    change h'.toFun ((tensorAlg A M).mul qx qy) = h.toFun ((tensorAlg A M).mul qx qy)
    rw [h'.map_mul, h.map_mul, ihx, ihy]

private def ringHomComp {A B C : Ring0} (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun a := g.toFun (f.toFun a)
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

private def tensorAlgIso {A B : Ring0} (φ : RingIso A B) (M : Bimod A) (N : Bimod B)
    (ψ : BimodIsoAlong φ M N) : RingIso (tensorAlg A M) (tensorAlg B N) :=
  let toH : RingHom (tensorAlg A M) (tensorAlg B N) :=
    tensorLift (ringHomComp (tensorInA B N) φ.toHom) (fun m => tensorInM B N (ψ.toFun m))
      (fun x y => by
        change Quotient.mk (tensorSetoid B N) (.ofM (ψ.toFun (M.add x y))) = _
        rw [ψ.map_add]
        exact Quotient.sound (TensorRel.ofM_add _ _))
      (fun a x => by
        change Quotient.mk (tensorSetoid B N) (.ofM (ψ.toFun (M.lsmul a x))) = _
        rw [ψ.map_lsmul]
        exact Quotient.sound (TensorRel.ofM_lsmul _ _))
      (fun x a => by
        change Quotient.mk (tensorSetoid B N) (.ofM (ψ.toFun (M.rsmul x a))) = _
        rw [ψ.map_rsmul]
        exact Quotient.sound (TensorRel.ofM_rsmul _ _))
  let invH : RingHom (tensorAlg B N) (tensorAlg A M) :=
    tensorLift (ringHomComp (tensorInA A M) φ.invHom) (fun n => tensorInM A M (ψ.invFun n))
      (fun x y => by
        have hadd : ψ.invFun (N.add x y) = M.add (ψ.invFun x) (ψ.invFun y) := by
          have h1 : ψ.toFun (M.add (ψ.invFun x) (ψ.invFun y)) = N.add x y := by
            rw [ψ.map_add, ψ.right_inv, ψ.right_inv]
          rw [← h1, ψ.left_inv]
        change Quotient.mk (tensorSetoid A M) (.ofM (ψ.invFun (N.add x y))) = _
        rw [hadd]
        exact Quotient.sound (TensorRel.ofM_add _ _))
      (fun b y => by
        have hl : ψ.invFun (N.lsmul b y) = M.lsmul (φ.invHom.toFun b) (ψ.invFun y) := by
          have h1 : ψ.toFun (M.lsmul (φ.invHom.toFun b) (ψ.invFun y)) = N.lsmul b y := by
            rw [ψ.map_lsmul, φ.right_inv, ψ.right_inv]
          rw [← h1, ψ.left_inv]
        change Quotient.mk (tensorSetoid A M) (.ofM (ψ.invFun (N.lsmul b y))) = _
        rw [hl]
        exact Quotient.sound (TensorRel.ofM_lsmul _ _))
      (fun y b => by
        have hr : ψ.invFun (N.rsmul y b) = M.rsmul (ψ.invFun y) (φ.invHom.toFun b) := by
          have h1 : ψ.toFun (M.rsmul (ψ.invFun y) (φ.invHom.toFun b)) = N.rsmul y b := by
            rw [ψ.map_rsmul, φ.right_inv, ψ.right_inv]
          rw [← h1, ψ.left_inv]
        change Quotient.mk (tensorSetoid A M) (.ofM (ψ.invFun (N.rsmul y b))) = _
        rw [hr]
        exact Quotient.sound (TensorRel.ofM_rsmul _ _))
  { toHom := toH
    invHom := invH
    left_inv := fun q => Quotient.inductionOn q (fun e => by
      induction e with
      | ofA a =>
        change Quotient.mk (tensorSetoid A M) (.ofA (φ.invHom.toFun (φ.toHom.toFun a))) = _
        rw [φ.left_inv]
      | ofM m =>
        change Quotient.mk (tensorSetoid A M) (.ofM (ψ.invFun (ψ.toFun m))) = _
        rw [ψ.left_inv]
      | add x y ihx ihy =>
        let qx : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x
        let qy : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) y
        change invH.toFun (toH.toFun ((tensorAlg A M).add qx qy)) = (tensorAlg A M).add qx qy
        rw [toH.map_add, invH.map_add, ihx, ihy]
      | neg x ihx =>
        let qx : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x
        change invH.toFun (toH.toFun ((tensorAlg A M).neg qx)) = (tensorAlg A M).neg qx
        rw [ringHom_map_neg, ringHom_map_neg, ihx]
      | mul x y ihx ihy =>
        let qx : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x
        let qy : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) y
        change invH.toFun (toH.toFun ((tensorAlg A M).mul qx qy)) = (tensorAlg A M).mul qx qy
        rw [toH.map_mul, invH.map_mul, ihx, ihy])
    right_inv := fun q => Quotient.inductionOn q (fun e => by
      induction e with
      | ofA b =>
        change Quotient.mk (tensorSetoid B N) (.ofA (φ.toHom.toFun (φ.invHom.toFun b))) = _
        rw [φ.right_inv]
      | ofM n =>
        change Quotient.mk (tensorSetoid B N) (.ofM (ψ.toFun (ψ.invFun n))) = _
        rw [ψ.right_inv]
      | add x y ihx ihy =>
        let qx : (tensorAlg B N).Carrier := Quotient.mk (tensorSetoid B N) x
        let qy : (tensorAlg B N).Carrier := Quotient.mk (tensorSetoid B N) y
        change toH.toFun (invH.toFun ((tensorAlg B N).add qx qy)) = (tensorAlg B N).add qx qy
        rw [invH.map_add, toH.map_add, ihx, ihy]
      | neg x ihx =>
        let qx : (tensorAlg B N).Carrier := Quotient.mk (tensorSetoid B N) x
        change toH.toFun (invH.toFun ((tensorAlg B N).neg qx)) = (tensorAlg B N).neg qx
        rw [ringHom_map_neg, ringHom_map_neg, ihx]
      | mul x y ihx ihy =>
        let qx : (tensorAlg B N).Carrier := Quotient.mk (tensorSetoid B N) x
        let qy : (tensorAlg B N).Carrier := Quotient.mk (tensorSetoid B N) y
        change toH.toFun (invH.toFun ((tensorAlg B N).mul qx qy)) = (tensorAlg B N).mul qx qy
        rw [invH.map_mul, toH.map_mul, ihx, ihy]) }

private def tensorAlgZeroIso (A : Ring0) : RingIso (tensorAlg A (zeroBimod A)) A :=
  let idA : RingHom A A := ⟨fun a => a, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let toH : RingHom (tensorAlg A (zeroBimod A)) A :=
    tensorLift idA (fun _ => A.zero)
      (fun _ _ => (A.zero_add A.zero).symm)
      (fun a _ => (ring_mul_zero A a).symm)
      (fun _ a => (ring_zero_mul A a).symm)
  let invH : RingHom A (tensorAlg A (zeroBimod A)) := tensorInA A (zeroBimod A)
  { toHom := toH
    invHom := invH
    left_inv := fun q => Quotient.inductionOn q (fun e => by
      induction e with
      | ofA _ => rfl
      | ofM m =>
        have hm0 : Quotient.mk (tensorSetoid A (zeroBimod A)) (.ofM m) =
            (tensorAlg A (zeroBimod A)).zero :=
          (Quotient.sound (TensorRel.ofM_lsmul A.zero m)).trans
            (ring_zero_mul (tensorAlg A (zeroBimod A))
              (Quotient.mk (tensorSetoid A (zeroBimod A)) (.ofM m)))
        exact hm0.symm
      | add x y ihx ihy =>
        let qx : (tensorAlg A (zeroBimod A)).Carrier := Quotient.mk (tensorSetoid A (zeroBimod A)) x
        let qy : (tensorAlg A (zeroBimod A)).Carrier := Quotient.mk (tensorSetoid A (zeroBimod A)) y
        change invH.toFun (toH.toFun ((tensorAlg A (zeroBimod A)).add qx qy)) =
          (tensorAlg A (zeroBimod A)).add qx qy
        rw [toH.map_add, invH.map_add, ihx, ihy]
      | neg x ihx =>
        let qx : (tensorAlg A (zeroBimod A)).Carrier := Quotient.mk (tensorSetoid A (zeroBimod A)) x
        change invH.toFun (toH.toFun ((tensorAlg A (zeroBimod A)).neg qx)) =
          (tensorAlg A (zeroBimod A)).neg qx
        rw [ringHom_map_neg, ringHom_map_neg, ihx]
      | mul x y ihx ihy =>
        let qx : (tensorAlg A (zeroBimod A)).Carrier := Quotient.mk (tensorSetoid A (zeroBimod A)) x
        let qy : (tensorAlg A (zeroBimod A)).Carrier := Quotient.mk (tensorSetoid A (zeroBimod A)) y
        change invH.toFun (toH.toFun ((tensorAlg A (zeroBimod A)).mul qx qy)) =
          (tensorAlg A (zeroBimod A)).mul qx qy
        rw [toH.map_mul, invH.map_mul, ihx, ihy])
    right_inv := fun _ => rfl }

/-! ### Part 3: Admissible Presentation Non-Uniqueness -/

private def swapBoundIso : RingIso boundAlgI boundAlgJ where
  toHom :=
    { toFun := fun u => ⟨u.c1, u.cy, u.cx, u.csq⟩
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl }
  invHom :=
    { toFun := fun u => ⟨u.c1, u.cy, u.cx, u.csq⟩
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem admissible_non_uniqueness :
    (∃ u : TwoLoop7,
      projBoundI.toFun u = boundAlgI.zero ∧ projBoundJ.toFun u ≠ boundAlgJ.zero) ∧
    (∀ u : TwoLoop7, projBoundI.toFun u = boundAlgI.zero → inArrowSq u) ∧
    (∀ u : TwoLoop7, projBoundJ.toFun u = boundAlgJ.zero → inArrowSq u) ∧
    Nonempty (RingIso boundAlgI boundAlgJ) := by
  refine ⟨⟨⟨false, false, false, true, false, false, false⟩, rfl, fun h => Bool.noConfusion (congrArg Bound4.csq h)⟩, ?_, ?_, ⟨swapBoundIso⟩⟩
  · intro u hu
    have h1 := congrArg Bound4.c1 hu
    have h2 := congrArg Bound4.cx hu
    have h3 := congrArg Bound4.cy hu
    exact ⟨h1, h2, h3⟩
  · intro u hu
    have h1 := congrArg Bound4.c1 hu
    have h2 := congrArg Bound4.cx hu
    have h3 := congrArg Bound4.cy hu
    exact ⟨h1, h2, h3⟩

/-! ### Part 4a: Self-Injective Collapse for `F₂[x]/(x²)` -/

private def dualNumFrobeniusIso : ModIso dualNumRegMod dualNumDualMod where
  toHom :=
    { toFun := fun u =>
        { toFun := fun s => xor (u.1 && s.2) (u.2 && s.1)
          map_add := fun x y => by
            rcases u with ⟨u1, u2⟩; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            cases u1 <;> cases u2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl }
      map_add := fun u v => by
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        congr 1; funext s; rcases s with ⟨s1, s2⟩
        cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases s1 <;> cases s2 <;> rfl
      map_smul := fun r u => by
        rcases r with ⟨r1, r2⟩; rcases u with ⟨u1, u2⟩
        congr 1; funext s; rcases s with ⟨s1, s2⟩
        cases r1 <;> cases r2 <;> cases u1 <;> cases u2 <;> cases s1 <;> cases s2 <;> rfl }
  invHom :=
    { toFun := fun φ => (φ.toFun (false, true), φ.toFun (true, false))
      map_add := fun _ _ => rfl
      map_smul := fun r φ => by
        rcases r with ⟨r1, r2⟩
        have h0 : φ.toFun (false, false) = false := by
          have h := φ.map_add (false, false) (false, false)
          change φ.toFun (false, false) = xor (φ.toFun (false, false)) (φ.toFun (false, false)) at h
          cases hval : φ.toFun (false, false)
          · rfl
          · rw [hval] at h; exact Bool.noConfusion h
        apply Prod.ext
        · cases r1 <;> cases r2
          · exact h0
          · exact h0
          · simp [dualNumDualMod, dualNumRegMod, dualNumRing]
          · simp [dualNumDualMod, dualNumRegMod, dualNumRing]
        · cases r1 <;> cases r2
          · exact h0
          · simp [dualNumDualMod, dualNumRegMod, dualNumRing]
          · simp [dualNumDualMod, dualNumRegMod, dualNumRing]
          · have hadd := φ.map_add (true, false) (false, true)
            change φ.toFun (true, true) = xor (φ.toFun (true, false)) (φ.toFun (false, true)) at hadd
            dsimp [dualNumDualMod, dualNumRegMod, dualNumRing]
            exact hadd }
  left_inv := fun u => by rcases u with ⟨u1, u2⟩; cases u1 <;> cases u2 <;> rfl
  right_inv := fun φ => by
    cases φ with
    | mk f hf =>
      dsimp only
      congr 1; funext s
      have h0 : f (false, false) = false := by
        have h := hf (false, false) (false, false)
        change f (false, false) = xor (f (false, false)) (f (false, false)) at h
        cases hval : f (false, false)
        · rfl
        · rw [hval] at h; exact Bool.noConfusion h
      rcases s with ⟨s1, s2⟩
      cases s1 <;> cases s2
      · simp [h0]
      · simp
      · simp
      · simp
        rw [Bool.xor_comm, ← hf (true, false) (false, true)]
        rfl

private theorem dualNumDualMod_projective : IsProjectiveMod dualNumDualMod := by
  intro L M ses
  let oneMod : dualNumRegMod.Carrier := dualNumRing.one
  let φ₁ := dualNumFrobeniusIso.toHom.toFun oneMod
  rcases ses.p_surj φ₁ with ⟨m, hm⟩
  refine ⟨{ toFun := fun φ => M.smul (dualNumFrobeniusIso.invHom.toFun φ) m
            map_add := fun x y => by rw [dualNumFrobeniusIso.invHom.map_add]; exact M.add_smul (dualNumFrobeniusIso.invHom.toFun x) (dualNumFrobeniusIso.invHom.toFun y) m
            map_smul := fun a x => by rw [dualNumFrobeniusIso.invHom.map_smul]; exact M.mul_smul a (dualNumFrobeniusIso.invHom.toFun x) m }, ?_⟩
  intro φ
  let r : dualNumRing.Carrier := dualNumFrobeniusIso.invHom.toFun φ
  change ses.p.toFun (M.smul r m) = φ
  rw [ses.p.map_smul, hm]
  change dualNumDualMod.smul r (dualNumFrobeniusIso.toHom.toFun oneMod) = φ
  rw [← dualNumFrobeniusIso.toHom.map_smul]
  change dualNumFrobeniusIso.toHom.toFun (dualNumRing.mul r dualNumRing.one) = φ
  rw [dualNumRing.mul_one]
  exact dualNumFrobeniusIso.right_inv φ

private theorem dualNumNonSplitSES_not_splits : ¬ dualNumNonSplitSES.Splits := by
  rintro ⟨s, hs⟩
  let t : dualNumSimpleMod.Carrier := true
  have h1 : (s.toFun t).1 = true := hs t
  let x : dualNumRing.Carrier := (false, true)
  have hsmul0 : dualNumSimpleMod.smul x t = dualNumSimpleMod.zero := rfl
  have hlhs : s.toFun (dualNumSimpleMod.smul x t) = dualNumRegMod.zero := by
    rw [hsmul0]
    exact modHom_map_zero s
  have hrhs : dualNumRegMod.smul x (s.toFun t) = (false, true) := by
    change (false && (s.toFun t).1, xor (false && (s.toFun t).2) (true && (s.toFun t).1)) =
      (false, true)
    rw [h1]
    rfl
  have hmap := s.map_smul x t
  rw [hrhs] at hmap
  rw [hmap] at hlhs
  exact Bool.noConfusion (congrArg Prod.snd hlhs)

/-! ### Part 4b: Higher Global Dimension for Bound `A₃` -/

private theorem a3P1_projective : IsProjectiveMod a3P1 := by
  intro L M ses
  let e1 : boundA3Ring.Carrier := ⟨true, false, false, false, false⟩
  rcases ses.p_surj (true, false) with ⟨m₀, hm₀⟩
  let m := M.smul e1 m₀
  have hm : ses.p.toFun m = (true, false) := by
    dsimp only [m]
    rw [ses.p.map_smul, hm₀]
    rfl
  refine ⟨{ toFun := fun u => M.smul ⟨u.1, false, false, u.2, false⟩ m
            map_add := fun u v => by
              rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
              exact M.add_smul ⟨u1, false, false, u2, false⟩ ⟨v1, false, false, v2, false⟩ m
            map_smul := fun a u => by
              let r₁ : boundA3Ring.Carrier := ⟨(a3P1.smul a u).1, false, false, (a3P1.smul a u).2, false⟩
              let r₂ : boundA3Ring.Carrier := ⟨u.1, false, false, u.2, false⟩
              have hmul : boundA3Ring.mul r₁ e1 = boundA3Ring.mul a (boundA3Ring.mul r₂ e1) := by
                rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases u with ⟨u1, u2⟩
                dsimp only [r₁, r₂, e1, boundA3Ring, a3P1]
                cases a1 <;> cases a2 <;> cases a4 <;> cases u1 <;> cases u2 <;> simp
              exact (M.mul_smul r₁ e1 m₀).symm.trans
                ((congrArg (fun r => M.smul r m₀) hmul).trans
                  ((M.mul_smul a (boundA3Ring.mul r₂ e1) m₀).trans
                    (congrArg (M.smul a) (M.mul_smul r₂ e1 m₀)))) }, ?_⟩
  intro u
  rcases u with ⟨u1, u2⟩
  let r : boundA3Ring.Carrier := ⟨u1, false, false, u2, false⟩
  change ses.p.toFun (M.smul r m) = (u1, u2)
  rw [ses.p.map_smul, hm]
  cases u1 <;> cases u2 <;> rfl

private theorem a3P2_projective : IsProjectiveMod a3P2 := by
  intro L M ses
  let e2 : boundA3Ring.Carrier := ⟨false, true, false, false, false⟩
  rcases ses.p_surj (true, false) with ⟨m₀, hm₀⟩
  let m := M.smul e2 m₀
  have hm : ses.p.toFun m = (true, false) := by
    dsimp only [m]
    rw [ses.p.map_smul, hm₀]
    rfl
  refine ⟨{ toFun := fun u => M.smul ⟨false, u.1, false, false, u.2⟩ m
            map_add := fun u v => by
              rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
              exact M.add_smul ⟨false, u1, false, false, u2⟩ ⟨false, v1, false, false, v2⟩ m
            map_smul := fun a u => by
              let r₁ : boundA3Ring.Carrier := ⟨false, (a3P2.smul a u).1, false, false, (a3P2.smul a u).2⟩
              let r₂ : boundA3Ring.Carrier := ⟨false, u.1, false, false, u.2⟩
              have hmul : boundA3Ring.mul r₁ e2 = boundA3Ring.mul a (boundA3Ring.mul r₂ e2) := by
                rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases u with ⟨u1, u2⟩
                dsimp only [r₁, r₂, e2, boundA3Ring, a3P2]
                cases a2 <;> cases a3 <;> cases a5 <;> cases u1 <;> cases u2 <;> simp
              exact (M.mul_smul r₁ e2 m₀).symm.trans
                ((congrArg (fun r => M.smul r m₀) hmul).trans
                  ((M.mul_smul a (boundA3Ring.mul r₂ e2) m₀).trans
                    (congrArg (M.smul a) (M.mul_smul r₂ e2 m₀)))) }, ?_⟩
  intro u
  rcases u with ⟨u1, u2⟩
  let r : boundA3Ring.Carrier := ⟨false, u1, false, false, u2⟩
  change ses.p.toFun (M.smul r m) = (u1, u2)
  rw [ses.p.map_smul, hm]
  cases u1 <;> cases u2 <;> rfl

private theorem a3P3_projective : IsProjectiveMod a3P3 := by
  intro L M ses
  let e3 : boundA3Ring.Carrier := ⟨false, false, true, false, false⟩
  rcases ses.p_surj true with ⟨m₀, hm₀⟩
  let m := M.smul e3 m₀
  have hm : ses.p.toFun m = true := by
    dsimp only [m]
    rw [ses.p.map_smul, hm₀]
    rfl
  refine ⟨{ toFun := fun u => M.smul ⟨false, false, u, false, false⟩ m
            map_add := fun u v => M.add_smul ⟨false, false, u, false, false⟩
              ⟨false, false, v, false, false⟩ m
            map_smul := fun a u => by
              let r₁ : boundA3Ring.Carrier := ⟨false, false, a3P3.smul a u, false, false⟩
              let r₂ : boundA3Ring.Carrier := ⟨false, false, u, false, false⟩
              have hmul : boundA3Ring.mul r₁ e3 = boundA3Ring.mul a (boundA3Ring.mul r₂ e3) := by
                rcases a with ⟨a1, a2, a3, a4, a5⟩
                dsimp only [r₁, r₂, e3, boundA3Ring, a3P3]
                cases a3 <;> cases u <;> simp
              exact (M.mul_smul r₁ e3 m₀).symm.trans
                ((congrArg (fun r => M.smul r m₀) hmul).trans
                  ((M.mul_smul a (boundA3Ring.mul r₂ e3) m₀).trans
                    (congrArg (M.smul a) (M.mul_smul r₂ e3 m₀)))) }, ?_⟩
  intro u
  let r : boundA3Ring.Carrier := ⟨false, false, u, false, false⟩
  change ses.p.toFun (M.smul r m) = u
  rw [ses.p.map_smul, hm]
  cases u <;> rfl

private theorem a3ResSES2_not_splits : ¬ a3ResSES2.Splits := by
  rintro ⟨s, hs⟩
  let t : a3RadP1.Carrier := true
  have h1 : (s.toFun t).1 = true := hs t
  let be : boundA3Ring.Carrier := ⟨false, false, false, false, true⟩
  have hsmul0 : a3RadP1.smul be t = a3RadP1.zero := rfl
  have hlhs : s.toFun (a3RadP1.smul be t) = a3P2.zero := by
    rw [hsmul0]
    exact modHom_map_zero s
  have hrhs : a3P2.smul be (s.toFun t) = (false, true) := by
    change (false && (s.toFun t).1, xor (false && (s.toFun t).2) (true && (s.toFun t).1)) =
      (false, true)
    rw [h1]
    rfl
  have hmap := s.map_smul be t
  rw [hrhs] at hmap
  rw [hmap] at hlhs
  exact Bool.noConfusion (congrArg Prod.snd hlhs)

end OMA.P_mo_234456

theorem OMA.solution : type_of% @OMA.S_mo_234456.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    exact ⟨OMA.P_mo_234456.rho_vertex_decomp Q,
           OMA.P_mo_234456.rho_hom_iff_vertex Q,
           ⟨OMA.P_mo_234456.preprojOpIso Q⟩⟩
  · exact OMA.P_mo_234456.tensorAlg_universal
  · intro _ _ φ M N ψ
    exact ⟨OMA.P_mo_234456.tensorAlgIso φ M N ψ⟩
  · intro A
    exact ⟨OMA.P_mo_234456.tensorAlgZeroIso A⟩
  · exact OMA.P_mo_234456.admissible_non_uniqueness
  · exact ⟨⟨OMA.P_mo_234456.dualNumFrobeniusIso⟩,
           OMA.P_mo_234456.dualNumDualMod_projective,
           OMA.P_mo_234456.dualNumNonSplitSES_not_splits⟩
  · exact ⟨OMA.P_mo_234456.a3P1_projective,
           OMA.P_mo_234456.a3P2_projective,
           OMA.P_mo_234456.a3P3_projective,
           a3ResSES1.exact,
           OMA.P_mo_234456.a3ResSES2_not_splits⟩
