import OMAStatements.S_mo_203888

/-!
# Proof of MO 203888: Role of Fiber Functors in Deligne's Super-Tannakian Theorem

We prove `OMA.S_mo_203888.main` completely from first principles using only `Mathlib.Init`
(standard axioms `[propext, Classical.choice, Quot.sound]`):
1. Universal property, canonical counit, and Koszul super-commutativity of the
   Joyal–Street super-coend `SuperCoend R C ω`.
2. Preservation of superdimensions under Deligne's base-change / specialization
   `baseChangeFiberFunctor χ ω`.
3. Exact superdimension formula `catDim R d = p - q`, multiplicativity
   `catDim R (d₁.tensor d₂) = catDim R d₁ * catDim R d₂`, `catDim R ⟨0, 1⟩ = -1`,
   and non-existence of any symmetric monoidal functor `sVec_R → Vec_R`.
4. Schur functor annihilation separating `Vec_R`, `Π R`, and `R^{1|1}`:
   pigeonhole vanishing of `Λ^n(R^p)` for `n > p`, non-vanishing of `Λ^n(Π R)` and
   vanishing of `Sym^2(Π R)`, non-vanishing of both `Λ^n(R^{1|1})` and `Sym^n(R^{1|1})`,
   and exact vanishing of the `(2, 2)` Young symmetrizer `youngSym22` on `(R^{1|1})^{⊗ 4}`
   (while `youngSym22` is nonzero on `(R^{2|0})^{⊗ 4}`).
-/

open OMA.S_mo_203888

namespace OMA.P_mo_203888

/-! ## Section 0: Elementary Characteristic-Zero Ring & Module Lemmas -/

private theorem add_zero (R : CharZeroCommRing) (a : R.Carrier) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem add_right_neg (R : CharZeroCommRing) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem add_left_cancel (R : CharZeroCommRing) (a b c : R.Carrier)
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero (R : CharZeroCommRing) (a b : R.Carrier)
    (h : R.add a b = R.zero) : R.neg a = b := by
  apply add_left_cancel R a
  rw [add_right_neg, h]

private theorem neg_zero (R : CharZeroCommRing) : R.neg R.zero = R.zero :=
  neg_eq_of_add_eq_zero R R.zero R.zero (R.zero_add R.zero)

private theorem neg_neg (R : CharZeroCommRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  neg_eq_of_add_eq_zero R (R.neg a) a (R.add_left_neg a)

private theorem neg_add (R : CharZeroCommRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply neg_eq_of_add_eq_zero R (R.add a b)
  calc
    R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by
          rw [← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc]
    _ = R.add a (R.add (R.neg a) R.zero) := by rw [add_right_neg]
    _ = R.add a (R.neg a) := by rw [add_zero]
    _ = R.zero := add_right_neg R a

private theorem mul_one (R : CharZeroCommRing) (a : R.Carrier) :
    R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem right_distrib (R : CharZeroCommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem mul_zero_r (R : CharZeroCommRing) (a : R.Carrier) :
    R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero]
  exact add_left_cancel R _ _ _ h

private theorem mul_neg (R : CharZeroCommRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero R (R.mul a b)
  rw [← R.left_distrib, add_right_neg, mul_zero_r]

private theorem neg_mul (R : CharZeroCommRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_one_mul (R : CharZeroCommRing) (a : R.Carrier) :
    R.mul (R.neg R.one) a = R.neg a := by
  rw [neg_mul, R.one_mul]

private theorem ofNat_add (R : CharZeroCommRing) (m n : Nat) :
    R.ofNat (m + n) = R.add (R.ofNat m) (R.ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero, R.ofNat_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, R.ofNat_succ, ih, R.ofNat_succ, R.add_assoc]

private theorem ofNat_mul (R : CharZeroCommRing) (m n : Nat) :
    R.ofNat (m * n) = R.mul (R.ofNat m) (R.ofNat n) := by
  induction n with
  | zero => rw [Nat.mul_zero, R.ofNat_zero, mul_zero_r]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, R.ofNat_succ, R.left_distrib, mul_one]

private theorem eq_zero_of_add_self_eq_zero (R : CharZeroCommRing) (x : R.Carrier)
    (hx : R.add x x = R.zero) : x = R.zero := by
  have h2 : R.ofNat 2 ≠ R.zero := R.char_zero 1
  have h2x : R.mul (R.ofNat 2) x = R.zero := by
    have hof2 : R.ofNat 2 = R.add R.one R.one := by
      rw [R.ofNat_succ, R.ofNat_succ, R.ofNat_zero, R.zero_add]
    rw [hof2, right_distrib, R.one_mul, hx]
  have h1 := congrArg (R.mul (R.inv (R.ofNat 2))) h2x
  rw [mul_zero_r, ← R.mul_assoc, R.mul_comm (R.inv (R.ofNat 2)),
      R.mul_inv_cancel _ h2, R.one_mul] at h1
  exact h1

private theorem eq_zero_of_eq_neg (R : CharZeroCommRing) (x : R.Carrier)
    (hx : x = R.neg x) : x = R.zero := by
  apply eq_zero_of_add_self_eq_zero R x
  have h := congrArg (R.add x) hx
  rw [add_right_neg] at h
  exact h

private theorem mod_add_zero (R : CharZeroCommRing) (M : RModule R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_left_cancel (R : CharZeroCommRing) (M : RModule R)
    (x y z : M.Carrier) (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_neg_unique (R : CharZeroCommRing) (M : RModule R)
    (x y : M.Carrier) (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel R M x
  rw [h, M.add_comm, M.add_left_neg]

private theorem lin_map_zero (R : CharZeroCommRing) {M N : RModule R}
    (f : RLinearMap R M N) : f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero]
  exact mod_add_left_cancel R N _ _ _ h

private theorem lin_map_neg (R : CharZeroCommRing) {M N : RModule R}
    (f : RLinearMap R M N) (x : M.Carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_unique R N (f.toFun x)
  rw [← f.map_add, M.add_comm, M.add_left_neg, lin_map_zero]

/-! ## Section 1: Joyal–Street Super-Coend Universal Property, Counit & Braiding -/

private def evalCoendExpr (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C)
    (W : RModule R) (α : SuperDinat R C ω W) : CoendExpr R C ω → W.Carrier
  | .zero => W.zero
  | .gen g => α.comp g.obj g.row g.col
  | .add x y => W.add (evalCoendExpr R C ω W α x) (evalCoendExpr R C ω W α y)
  | .neg x => W.neg (evalCoendExpr R C ω W α x)
  | .smul r x => W.smul r (evalCoendExpr R C ω W α x)

private theorem evalCoendExpr_finSum (R : CharZeroCommRing) (C : SmallCat)
    (ω : SuperFiberFunctor R C) (W : RModule R) (α : SuperDinat R C ω W) :
    ∀ (n : Nat) (f : Fin n → CoendExpr R C ω),
      evalCoendExpr R C ω W α (finSumExpr R C ω f) =
      finSumMod R W (fun i => evalCoendExpr R C ω W α (f i)) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro f
    show W.add (evalCoendExpr R C ω W α (finSumExpr R C ω _)) _ =
         W.add (finSumMod R W _) _
    rw [ih]

private theorem evalCoendExpr_superSum (R : CharZeroCommRing) (C : SmallCat)
    (ω : SuperFiberFunctor R C) (W : RModule R) (α : SuperDinat R C ω W)
    (d : SuperDim) (f : SuperIdx d → CoendExpr R C ω) :
    evalCoendExpr R C ω W α (superSumExpr R C ω d f) =
    superSumMod R W d (fun i => evalCoendExpr R C ω W α (f i)) := by
  show W.add (evalCoendExpr R C ω W α (finSumExpr R C ω _))
             (evalCoendExpr R C ω W α (finSumExpr R C ω _)) =
       W.add (finSumMod R W _) (finSumMod R W _)
  rw [evalCoendExpr_finSum, evalCoendExpr_finSum]

private theorem evalCoendExpr_sound (R : CharZeroCommRing) (C : SmallCat)
    (ω : SuperFiberFunctor R C) (W : RModule R) (α : SuperDinat R C ω W)
    {x y : CoendExpr R C ω} (h : CoendRel R C ω x y) :
    evalCoendExpr R C ω W α x = evalCoendExpr R C ω W α y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => show W.add _ _ = W.add _ _; rw [ih₁, ih₂]
  | neg_congr _ ih => show W.neg _ = W.neg _; rw [ih]
  | smul_congr r _ ih => show W.smul r _ = W.smul r _; rw [ih]
  | add_assoc _ _ _ => exact W.add_assoc _ _ _
  | add_comm _ _ => exact W.add_comm _ _
  | zero_add _ => exact W.zero_add _
  | add_left_neg _ => exact W.add_left_neg _
  | smul_add _ _ _ => exact W.smul_add _ _ _
  | add_smul _ _ _ => exact W.add_smul _ _ _
  | smul_smul _ _ _ => exact W.smul_smul _ _ _
  | one_smul _ => exact W.one_smul _
  | dinat f i j =>
    rw [evalCoendExpr_superSum, evalCoendExpr_superSum]
    exact α.dinat f i j

private theorem superCoend_universal (R : CharZeroCommRing) (C : SmallCat)
    (ω : SuperFiberFunctor R C) (W : RModule R) (α : SuperDinat R C ω W) :
    ∃ Φ : RLinearMap R (SuperCoend R C ω) W,
      (∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
        Φ.toFun (SuperCoend.ofGen X i j) = α.comp X i j) ∧
      (∀ Ψ : RLinearMap R (SuperCoend R C ω) W,
        (∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
          Ψ.toFun (SuperCoend.ofGen X i j) = α.comp X i j) →
        ∀ x : (SuperCoend R C ω).Carrier, Ψ.toFun x = Φ.toFun x) := by
  let Φ : RLinearMap R (SuperCoend R C ω) W :=
    { toFun := Quot.lift (evalCoendExpr R C ω W α) (fun _ _ h => evalCoendExpr_sound R C ω W α h)
      map_add := Quot.ind fun _ => Quot.ind fun _ => rfl
      map_smul := fun _ => Quot.ind fun _ => rfl }
  refine ⟨Φ, fun _ _ _ => rfl, fun Ψ hΨ => Quot.ind fun e => ?_⟩
  induction e with
  | zero => exact lin_map_zero R Ψ
  | gen g => exact hΨ g.obj g.row g.col
  | add e₁ e₂ ih₁ ih₂ =>
    let q₁ : (SuperCoend R C ω).Carrier := Quot.mk _ e₁
    let q₂ : (SuperCoend R C ω).Carrier := Quot.mk _ e₂
    have h1 : Ψ.toFun ((SuperCoend R C ω).add q₁ q₂) = W.add (Ψ.toFun q₁) (Ψ.toFun q₂) :=
      Ψ.map_add q₁ q₂
    exact h1.trans (by rw [ih₁, ih₂]; rfl)
  | neg e ih =>
    let q : (SuperCoend R C ω).Carrier := Quot.mk _ e
    have h1 : Ψ.toFun ((SuperCoend R C ω).neg q) = W.neg (Ψ.toFun q) :=
      lin_map_neg R Ψ q
    exact h1.trans (by rw [ih]; rfl)
  | smul r e ih =>
    let q : (SuperCoend R C ω).Carrier := Quot.mk _ e
    have h1 : Ψ.toFun ((SuperCoend R C ω).smul r q) = W.smul r (Ψ.toFun q) :=
      Ψ.map_smul r q
    exact h1.trans (by rw [ih]; rfl)

private def ringAsModule (R : CharZeroCommRing) : RModule R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  smul_add := R.left_distrib
  add_smul := fun r s x => right_distrib R r s x
  smul_smul := fun r s x => (R.mul_assoc r s x).symm
  one_smul := R.one_mul

private theorem finSumMod_ring_zero (R : CharZeroCommRing) :
    ∀ (n : Nat) (h : Fin n → R.Carrier),
      (∀ m, h m = R.zero) → finSumMod R (ringAsModule R) h = R.zero := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h hh
    show R.add (finSumMod R (ringAsModule R) _) (h ⟨n, Nat.lt_succ_self n⟩) = R.zero
    rw [ih _ (fun m => hh _), hh, R.zero_add]

private theorem finSumMod_ring_delta (R : CharZeroCommRing) :
    ∀ (n : Nat) (a : Fin n) (h : Fin n → R.Carrier),
      finSumMod R (ringAsModule R)
        (fun m => R.mul (h m) (if decide (a = m) then R.one else R.zero)) = h a := by
  intro n
  induction n with
  | zero => intro a; exact Fin.elim0 a
  | succ n ih =>
    intro a h
    show R.add (finSumMod R (ringAsModule R) _)
      (R.mul (h ⟨n, Nat.lt_succ_self n⟩) (if decide (a = ⟨n, Nat.lt_succ_self n⟩) then R.one else R.zero)) = h a
    by_cases ha : a.val = n
    · have haeq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha
      subst haeq
      have hl : finSumMod R (ringAsModule R) (fun i : Fin n =>
          R.mul (h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (if decide ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             then R.one else R.zero)) = R.zero := by
        apply finSumMod_ring_zero
        intro m
        have hne : ¬ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ :=
          fun heq => Nat.ne_of_gt m.isLt (congrArg Fin.val heq)
        rw [decide_eq_false hne]
        exact mul_zero_r R _
      rw [hl, R.zero_add, decide_eq_true rfl]
      exact mul_one R _
    · have hlt : a.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) ha
      have hne : ¬ a = ⟨n, Nat.lt_succ_self n⟩ := fun heq => ha (congrArg Fin.val heq)
      have hterm : R.mul (h ⟨n, Nat.lt_succ_self n⟩)
          (if decide (a = ⟨n, Nat.lt_succ_self n⟩) then R.one else R.zero) = R.zero := by
        rw [decide_eq_false hne]
        exact mul_zero_r R _
      rw [hterm]
      refine (add_zero R _).trans ?_
      have hcongr : (fun m : Fin n =>
          (R.mul (h ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩)
            (if decide (a = ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩) then R.one else R.zero) : (ringAsModule R).Carrier)) =
          (fun m : Fin n =>
            (R.mul (h ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩)
              (if decide ((⟨a.val, hlt⟩ : Fin n) = m) then R.one else R.zero) : (ringAsModule R).Carrier)) := by
        funext m
        by_cases hm : a.val = m.val
        · have e1 : a = ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ := Fin.ext hm
          have e2 : (⟨a.val, hlt⟩ : Fin n) = m := Fin.ext hm
          rw [decide_eq_true e1, decide_eq_true e2]
        · have e1 : ¬ a = ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ := fun heq => hm (congrArg Fin.val heq)
          have e2 : ¬ (⟨a.val, hlt⟩ : Fin n) = m := fun heq => hm (congrArg Fin.val heq)
          rw [decide_eq_false e1, decide_eq_false e2]
      exact (congrArg (finSumMod R (ringAsModule R)) hcongr).trans
        (ih ⟨a.val, hlt⟩ (fun m => h ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩))

private theorem finSumMod_ring_delta_r (R : CharZeroCommRing) (n : Nat) (a : Fin n)
    (h : Fin n → R.Carrier) :
    finSumMod R (ringAsModule R)
      (fun m => R.mul (h m) (if decide (m = a) then R.one else R.zero)) = h a := by
  have hsym : (fun m : Fin n => R.mul (h m) (if decide (m = a) then R.one else R.zero)) =
      (fun m : Fin n => R.mul (h m) (if decide (a = m) then R.one else R.zero)) := by
    funext m
    by_cases hm : a = m
    · subst hm; rw [decide_eq_true rfl]
    · rw [decide_eq_false (Ne.symm hm), decide_eq_false hm]
  rw [hsym]
  exact finSumMod_ring_delta R n a h

private theorem superCoend_counit_exists (R : CharZeroCommRing) (C : SmallCat)
    (ω : SuperFiberFunctor R C) :
    ∃ ε : RLinearMap R (SuperCoend R C ω) (ringAsModule R),
      ∀ (X : C.Obj) (i j : SuperIdx (ω.obj X)),
        ε.toFun (SuperCoend.ofGen X i j) = SuperIdx.delta R i j := by
  let α : SuperDinat R C ω (ringAsModule R) :=
    { comp := fun _ i j => SuperIdx.delta R i j
      dinat := fun {X Y} f i j => by
        cases i with
        | inl i0 =>
          cases j with
          | inl j0 =>
            have hL1 := finSumMod_ring_delta R _ i0 (fun k => (ω.map f).entry (.inl k) (.inl j0))
            have hL2 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inr k) (.inl j0)) R.zero) (fun _ => mul_zero_r R _)
            have hR1 := finSumMod_ring_delta_r R _ j0 (fun k => (ω.map f).entry (.inl i0) (.inl k))
            have hR2 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inl i0) (.inr k)) R.zero) (fun _ => mul_zero_r R _)
            have hL : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl k) (.inl j0)) (if decide (i0 = k) then R.one else R.zero)))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr k) (.inl j0)) R.zero)) =
                      (ω.map f).entry (.inl i0) (.inl j0) := by
              rw [hL1, hL2, add_zero]
            have hR : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl i0) (.inl k)) (if decide (k = j0) then R.one else R.zero)))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl i0) (.inr k)) R.zero)) =
                      (ω.map f).entry (.inl i0) (.inl j0) := by
              rw [hR1, hR2, add_zero]
            exact hL.trans hR.symm
          | inr j0 =>
            have hL1 := finSumMod_ring_delta R _ i0 (fun k => (ω.map f).entry (.inl k) (.inr j0))
            have hL2 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inr k) (.inr j0)) R.zero) (fun _ => mul_zero_r R _)
            have hR1 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inl i0) (.inl k)) R.zero) (fun _ => mul_zero_r R _)
            have hR2 := finSumMod_ring_delta_r R _ j0 (fun k => (ω.map f).entry (.inl i0) (.inr k))
            have hL : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl k) (.inr j0)) (if decide (i0 = k) then R.one else R.zero)))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr k) (.inr j0)) R.zero)) =
                      (ω.map f).entry (.inl i0) (.inr j0) := by
              rw [hL1, hL2, add_zero]
            have hR : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl i0) (.inl k)) R.zero))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl i0) (.inr k)) (if decide (k = j0) then R.one else R.zero))) =
                      (ω.map f).entry (.inl i0) (.inr j0) := by
              rw [hR1, hR2, R.zero_add]
            exact hL.trans hR.symm
        | inr i0 =>
          cases j with
          | inl j0 =>
            have hL1 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inl k) (.inl j0)) R.zero) (fun _ => mul_zero_r R _)
            have hL2 := finSumMod_ring_delta R _ i0 (fun k => (ω.map f).entry (.inr k) (.inl j0))
            have hR1 := finSumMod_ring_delta_r R _ j0 (fun k => (ω.map f).entry (.inr i0) (.inl k))
            have hR2 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inr i0) (.inr k)) R.zero) (fun _ => mul_zero_r R _)
            have hL : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl k) (.inl j0)) R.zero))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr k) (.inl j0)) (if decide (i0 = k) then R.one else R.zero))) =
                      (ω.map f).entry (.inr i0) (.inl j0) := by
              rw [hL1, hL2, R.zero_add]
            have hR : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr i0) (.inl k)) (if decide (k = j0) then R.one else R.zero)))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr i0) (.inr k)) R.zero)) =
                      (ω.map f).entry (.inr i0) (.inl j0) := by
              rw [hR1, hR2, add_zero]
            exact hL.trans hR.symm
          | inr j0 =>
            have hL1 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inl k) (.inr j0)) R.zero) (fun _ => mul_zero_r R _)
            have hL2 := finSumMod_ring_delta R _ i0 (fun k => (ω.map f).entry (.inr k) (.inr j0))
            have hR1 := finSumMod_ring_zero R _ (fun k => R.mul ((ω.map f).entry (.inr i0) (.inl k)) R.zero) (fun _ => mul_zero_r R _)
            have hR2 := finSumMod_ring_delta_r R _ j0 (fun k => (ω.map f).entry (.inr i0) (.inr k))
            have hL : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inl k) (.inr j0)) R.zero))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr k) (.inr j0)) (if decide (i0 = k) then R.one else R.zero))) =
                      (ω.map f).entry (.inr i0) (.inr j0) := by
              rw [hL1, hL2, R.zero_add]
            have hR : R.add (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr i0) (.inl k)) R.zero))
                            (finSumMod R (ringAsModule R) (fun k => R.mul ((ω.map f).entry (.inr i0) (.inr k)) (if decide (k = j0) then R.one else R.zero))) =
                      (ω.map f).entry (.inr i0) (.inr j0) := by
              rw [hR1, hR2, R.zero_add]
            exact hL.trans hR.symm }
  obtain ⟨ε, hε, _⟩ := superCoend_universal R C ω (ringAsModule R) α
  exact ⟨ε, hε⟩

private theorem coendBraidSign_laws (R : CharZeroCommRing) (p₁ p₂ : Parity) :
    coendBraidSign R p₁ p₁ p₂ p₂ = R.one ∧
    coendBraidSign R .even .odd .even .odd = R.neg R.one := by
  constructor
  · cases p₁ <;> cases p₂
    · exact R.one_mul R.one
    · exact R.one_mul R.one
    · exact R.one_mul R.one
    · show R.mul (R.neg R.one) (R.neg R.one) = R.one
      rw [neg_one_mul, neg_neg]
  · show R.mul R.one (R.neg R.one) = R.neg R.one
    exact R.one_mul (R.neg R.one)

/-! ## Section 2: Base-Change Preservation & Signed Superdimension -/

private theorem finSum_const_one (R : CharZeroCommRing) (n : Nat) :
    finSum R (fun _ : Fin n => R.one) = R.ofNat n := by
  induction n with
  | zero => exact R.ofNat_zero.symm
  | succ n ih =>
    show R.add (finSum R (fun _ : Fin n => R.one)) R.one = R.ofNat (n + 1)
    rw [ih, R.ofNat_succ]

private theorem finSum_const_neg_one (R : CharZeroCommRing) (n : Nat) :
    finSum R (fun _ : Fin n => R.neg R.one) = R.neg (R.ofNat n) := by
  induction n with
  | zero => rw [R.ofNat_zero, neg_zero]; rfl
  | succ n ih =>
    show R.add (finSum R (fun _ : Fin n => R.neg R.one)) (R.neg R.one) = R.neg (R.ofNat (n + 1))
    rw [ih, R.ofNat_succ, neg_add]

private theorem catDim_eq_sdim (R : CharZeroCommRing) (d : SuperDim) :
    catDim R d = R.add (R.ofNat d.evenDim) (R.neg (R.ofNat d.oddDim)) := by
  show R.add (finSum R (fun _ : Fin d.evenDim => R.one))
             (finSum R (fun _ : Fin d.oddDim => R.neg R.one)) = _
  rw [finSum_const_one, finSum_const_neg_one]

private theorem catDim_tensor (R : CharZeroCommRing) (d₁ d₂ : SuperDim) :
    catDim R (d₁.tensor d₂) = R.mul (catDim R d₁) (catDim R d₂) := by
  rw [catDim_eq_sdim, catDim_eq_sdim, catDim_eq_sdim]
  dsimp only [SuperDim.tensor]
  rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, neg_add]
  rw [right_distrib, R.left_distrib, R.left_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg]
  generalize R.mul (R.ofNat d₁.evenDim) (R.ofNat d₂.evenDim) = a
  generalize R.mul (R.ofNat d₁.oddDim) (R.ofNat d₂.oddDim) = b
  generalize R.mul (R.ofNat d₁.evenDim) (R.ofNat d₂.oddDim) = c
  generalize R.mul (R.ofNat d₁.oddDim) (R.ofNat d₂.evenDim) = e
  calc
    R.add (R.add a b) (R.add (R.neg c) (R.neg e))
      = R.add a (R.add b (R.add (R.neg c) (R.neg e))) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.neg c) (R.add b (R.neg e))) := by
          rw [← R.add_assoc b, R.add_comm b (R.neg c), R.add_assoc]
    _ = R.add (R.add a (R.neg c)) (R.add (R.neg e) b) := by
          rw [← R.add_assoc, R.add_comm b (R.neg e)]

private theorem catDim_oddLine (R : CharZeroCommRing) :
    catDim R ⟨0, 1⟩ = R.neg R.one := by
  rw [catDim_eq_sdim]
  dsimp only
  rw [R.ofNat_zero, R.zero_add, R.ofNat_succ, R.ofNat_zero, R.zero_add]

private theorem baseChange_preserves_catDim (R S : CharZeroCommRing) (χ : CRingHom R S)
    (C : SmallCat) (ω : SuperFiberFunctor R C) (d : SuperDim) :
    (baseChangeFiberFunctor χ ω).obj = ω.obj ∧
    χ.toFun (catDim R d) = catDim S d := by
  refine ⟨rfl, ?_⟩
  have hofNat : ∀ n : Nat, χ.toFun (R.ofNat n) = S.ofNat n := by
    intro n
    induction n with
    | zero => rw [R.ofNat_zero, S.ofNat_zero, χ.map_zero]
    | succ n ih => rw [R.ofNat_succ, S.ofNat_succ, χ.map_add, ih, χ.map_one]
  rw [catDim_eq_sdim R d, catDim_eq_sdim S d, χ.map_add, χ.map_neg, hofNat, hofNat]

private theorem no_svec_to_vec_functor (R : CharZeroCommRing) :
    SVecToVecFunctor R → False := by
  intro F
  have h := F.preserves_catDim ⟨0, 1⟩
  rw [catDim_oddLine, catDim_eq_sdim] at h
  dsimp only at h
  rw [R.ofNat_zero, neg_zero, add_zero] at h
  have hsum : R.ofNat (F.objDim ⟨0, 1⟩ + 1) = R.zero := by
    rw [R.ofNat_succ, ← h, R.add_left_neg]
  exact R.char_zero (F.objDim ⟨0, 1⟩) hsum

/-! ## Section 3: Schur Functor Annihilation (`Vec_R` vs. `Π R` vs. `R^{1|1}`) -/

private theorem pigeonhole_fin :
    ∀ {n p : Nat}, p < n → ∀ g : Fin n → Fin p,
      ∃ i j : Fin n, i.val < j.val ∧ g i = g j := by
  intro n
  induction n with
  | zero => intro _ hp; omega
  | succ n ih =>
    intro p hp g
    cases p with
    | zero => exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ n⟩)
    | succ p =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let gl := g last
      have hsearch : ∀ (m : Nat) (hm : m ≤ n),
          (∃ i : Fin (n + 1), i.val < m ∧ g i = gl) ∨
          (∀ i : Fin (n + 1), i.val < m → g i ≠ gl) := by
        intro m
        induction m with
        | zero => intro _; exact Or.inr (fun _ hi => by omega)
        | succ m ihm =>
          intro hm
          rcases ihm (Nat.le_of_succ_le hm) with ⟨i, hi, hgi⟩ | hnone
          · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hgi⟩
          · let cur : Fin (n + 1) := ⟨m, by omega⟩
            by_cases hcur : g cur = gl
            · exact Or.inl ⟨cur, Nat.lt_succ_self m, hcur⟩
            · refine Or.inr (fun i hi => ?_)
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
              · exact hnone i hlt
              · have : i = cur := Fin.ext heq
                rw [this]; exact hcur
      rcases hsearch n (Nat.le_refl n) with ⟨i, hi, hgi⟩ | hnone
      · exact ⟨i, last, hi, hgi⟩
      · let g' : Fin n → Fin p := fun k =>
          let fk := g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
          if hlt : fk.val < gl.val then
            ⟨fk.val, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp gl.isLt)⟩
          else
            ⟨fk.val - 1, by
              have hne : fk.val ≠ gl.val := fun heq =>
                hnone ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ k.isLt (Fin.ext heq)
              omega⟩
        have hp' : p < n := Nat.lt_of_succ_lt_succ hp
        obtain ⟨i, j, hij, hge⟩ := ih hp' g'
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
        have hval := congrArg Fin.val hge
        dsimp only [g'] at hval
        have hnei : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ gl.val :=
          fun heq => hnone ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt (Fin.ext heq)
        have hnej : (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ gl.val :=
          fun heq => hnone ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j.isLt (Fin.ext heq)
        split at hval <;> split at hval <;> (apply Fin.ext; dsimp only at hval; omega)

private theorem vec_alt_vanishes (R : CharZeroCommRing) (p n : Nat) (hpn : p < n)
    (T : TensorPow R ⟨p, 0⟩ n) (hT : IsAlternating R ⟨p, 0⟩ n T) :
    T = TensorPow.zero R ⟨p, 0⟩ n := by
  have hstep : ∀ (dist : Nat) (f : Fin n → SuperIdx ⟨p, 0⟩) (i j : Fin n),
      i.val < j.val → j.val - i.val = dist → f i = f j → T f = R.zero := by
    intro dist
    induction dist with
    | zero => intro _ _ _ hij h0; omega
    | succ d ih =>
      intro f i j hij hsub hfij
      have hi1 : i.val + 1 < n := by omega
      let swapF : Fin n → SuperIdx ⟨p, 0⟩ := fun k =>
        if k.val = i.val then f ⟨i.val + 1, hi1⟩
        else if k.val = i.val + 1 then f ⟨i.val, Nat.lt_of_succ_lt hi1⟩
        else f k
      have hpar : ∀ x : SuperIdx ⟨p, 0⟩, x.parity = .even := fun x => by
        cases x with
        | inl _ => rfl
        | inr z => exact Fin.elim0 z
      have htransp : T swapF = R.neg (T f) := by
        have h1 := hT i.val hi1 f
        dsimp only [adjTransp] at h1
        rw [hpar, hpar] at h1
        change R.mul R.one (T swapF) = R.neg (T f) at h1
        rw [R.one_mul] at h1
        exact h1
      cases d with
      | zero =>
        have hjval : j.val = i.val + 1 := by omega
        have hswap_eq : swapF = f := by
          funext k
          dsimp only [swapF]
          by_cases hk1 : k.val = i.val
          · rw [if_pos hk1]
            have hki : k = i := Fin.ext hk1
            have hi1j : (⟨i.val + 1, hi1⟩ : Fin n) = j := Fin.ext hjval.symm
            rw [hki, hi1j, hfij]
          · rw [if_neg hk1]
            by_cases hk2 : k.val = i.val + 1
            · rw [if_pos hk2]
              have hkj : k = j := Fin.ext (hk2.trans hjval.symm)
              have hii : (⟨i.val, Nat.lt_of_succ_lt hi1⟩ : Fin n) = i := Fin.ext rfl
              rw [hkj, hii, hfij]
            · rw [if_neg hk2]
        rw [hswap_eq] at htransp
        exact eq_zero_of_eq_neg R (T f) htransp
      | succ d' =>
        have hlt2 : i.val + 1 < j.val := by omega
        have hsub2 : j.val - (i.val + 1) = d' + 1 := by omega
        have hfeq2 : swapF ⟨i.val + 1, hi1⟩ = swapF j := by
          dsimp only [swapF]
          have hne1 : ¬ (i.val + 1 = i.val) := by omega
          have hne2 : ¬ (j.val = i.val) := by omega
          have hne3 : ¬ (j.val = i.val + 1) := by omega
          rw [if_neg hne1, if_pos rfl, if_neg hne2, if_neg hne3]
          have hii : (⟨i.val, Nat.lt_of_succ_lt hi1⟩ : Fin n) = i := Fin.ext rfl
          rw [hii, hfij]
        have hzero : T swapF = R.zero := ih swapF ⟨i.val + 1, hi1⟩ j hlt2 hsub2 hfeq2
        rw [hzero] at htransp
        have hneg0 : R.neg (R.neg (T f)) = R.neg R.zero := congrArg R.neg htransp.symm
        rw [neg_neg, neg_zero] at hneg0
        exact hneg0
  funext f
  let g : Fin n → Fin p := fun k =>
    match f k with
    | .inl x => x
    | .inr z => Fin.elim0 z
  obtain ⟨i, j, hij, hgij⟩ := pigeonhole_fin hpn g
  have hfij : f i = f j := by
    cases hfi : f i with
    | inr z => exact Fin.elim0 z
    | inl xi =>
      cases hfj : f j with
      | inr z => exact Fin.elim0 z
      | inl xj =>
        dsimp only [g] at hgij
        rw [hfi, hfj] at hgij
        exact congrArg Sum.inl hgij
  exact hstep (j.val - i.val) f i j hij rfl hfij

private theorem one_ne_zero (R : CharZeroCommRing) : R.one ≠ R.zero := by
  have h := R.char_zero 0
  rw [R.ofNat_succ, R.ofNat_zero, R.zero_add] at h
  exact h

private theorem oddLine_alt_nonzero (R : CharZeroCommRing) (n : Nat) (_ : 1 ≤ n) :
    ∃ T : TensorPow R ⟨0, 1⟩ n,
      IsAlternating R ⟨0, 1⟩ n T ∧ T ≠ TensorPow.zero R ⟨0, 1⟩ n := by
  let T : TensorPow R ⟨0, 1⟩ n := fun _ => R.one
  refine ⟨T, ?_, ?_⟩
  · intro i hi f
    dsimp only [adjTransp, T]
    cases h1 : f ⟨i, Nat.lt_of_succ_lt hi⟩ with
    | inl z => exact Fin.elim0 z
    | inr _ =>
      cases h2 : f ⟨i + 1, hi⟩ with
      | inl z => exact Fin.elim0 z
      | inr _ =>
        change R.mul (R.neg R.one) R.one = R.neg R.one
        exact mul_one R (R.neg R.one)
  · intro h
    have h0 := congrFun h (fun _ => .inr ⟨0, Nat.zero_lt_one⟩)
    exact one_ne_zero R h0

private theorem oddLine_sym2_vanishes (R : CharZeroCommRing) (T : TensorPow R ⟨0, 1⟩ 2)
    (hT : IsSymmetric R ⟨0, 1⟩ 2 T) : T = TensorPow.zero R ⟨0, 1⟩ 2 := by
  funext f
  have h01 : (0 : Nat) + 1 < 2 := by omega
  have h1 := hT 0 h01 f
  dsimp only [adjTransp] at h1
  have hfi : ∀ k : Fin 2, f k = .inr ⟨0, Nat.zero_lt_one⟩ := fun k => by
    cases hk : f k with
    | inl z => exact Fin.elim0 z
    | inr y => exact congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.mp y.isLt))
  have hswap : (fun k : Fin 2 =>
      if k.val = 0 then f ⟨1, h01⟩ else if k.val = 1 then f ⟨0, Nat.lt_of_succ_lt h01⟩ else f k) = f := by
    funext k
    split
    · exact (hfi _).trans (hfi k).symm
    · split
      · exact (hfi _).trans (hfi k).symm
      · rfl
  rw [hswap] at h1
  rw [hfi ⟨0, Nat.lt_of_succ_lt h01⟩, hfi ⟨1, h01⟩] at h1
  change R.mul (R.neg R.one) (T f) = T f at h1
  rw [neg_one_mul] at h1
  exact eq_zero_of_eq_neg R (T f) h1.symm

private def allParityGo (p : Parity) (n : Nat) (f : Fin n → SuperIdx ⟨1, 1⟩) :
    (m : Nat) → m ≤ n → Bool
  | 0, _ => true
  | m + 1, hm =>
    if (f ⟨m, hm⟩).parity = p then allParityGo p n f m (Nat.le_of_succ_le hm)
    else false

private theorem allParityGo_iff (p : Parity) (n : Nat) (f : Fin n → SuperIdx ⟨1, 1⟩) :
    ∀ (m : Nat) (hm : m ≤ n),
      allParityGo p n f m hm = true ↔ ∀ k : Fin n, k.val < m → (f k).parity = p := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun _ _ hk => by omega, fun _ => rfl⟩
  | succ m ih =>
    intro hm
    dsimp only [allParityGo]
    by_cases hp : (f ⟨m, hm⟩).parity = p
    · rw [if_pos hp, ih (Nat.le_of_succ_le hm)]
      constructor
      · intro hall k hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
        · exact hall k hlt
        · have : k = ⟨m, hm⟩ := Fin.ext heq
          rw [this]; exact hp
      · intro hall k hk
        exact hall k (Nat.lt_succ_of_lt hk)
    · rw [if_neg hp]
      constructor
      · intro h; cases h
      · intro hall
        exact absurd (hall ⟨m, hm⟩ (Nat.lt_succ_self m)) hp

private theorem mixed11_alt_and_sym_nonzero (R : CharZeroCommRing) (n : Nat) (_ : 1 ≤ n) :
    (∃ T : TensorPow R ⟨1, 1⟩ n,
      IsAlternating R ⟨1, 1⟩ n T ∧ T ≠ TensorPow.zero R ⟨1, 1⟩ n) ∧
    (∃ T : TensorPow R ⟨1, 1⟩ n,
      IsSymmetric R ⟨1, 1⟩ n T ∧ T ≠ TensorPow.zero R ⟨1, 1⟩ n) := by
  have hall_iff : ∀ (p : Parity) (f : Fin n → SuperIdx ⟨1, 1⟩),
      allParityGo p n f n (Nat.le_refl n) = true ↔ ∀ k : Fin n, (f k).parity = p :=
    fun p f =>
      ⟨fun h k => (allParityGo_iff p n f n (Nat.le_refl n)).mp h k k.isLt,
       fun h => (allParityGo_iff p n f n (Nat.le_refl n)).mpr (fun k _ => h k)⟩
  have hswap_pres : ∀ (p : Parity) (i : Nat) (hi : i + 1 < n) (f : Fin n → SuperIdx ⟨1, 1⟩),
      allParityGo p n (fun k =>
        if k.val = i then f ⟨i + 1, hi⟩
        else if k.val = i + 1 then f ⟨i, Nat.lt_of_succ_lt hi⟩
        else f k) n (Nat.le_refl n) = allParityGo p n f n (Nat.le_refl n) := by
    intro p i hi f
    let swapF : Fin n → SuperIdx ⟨1, 1⟩ := fun k =>
      if k.val = i then f ⟨i + 1, hi⟩
      else if k.val = i + 1 then f ⟨i, Nat.lt_of_succ_lt hi⟩
      else f k
    cases h1 : allParityGo p n f n (Nat.le_refl n) with
    | true =>
      have hall := (hall_iff p f).mp h1
      apply (hall_iff p swapF).mpr
      intro k
      dsimp only [swapF]
      by_cases hk1 : k.val = i
      · rw [if_pos hk1]; exact hall _
      · rw [if_neg hk1]
        by_cases hk2 : k.val = i + 1
        · rw [if_pos hk2]; exact hall _
        · rw [if_neg hk2]; exact hall _
    | false =>
      cases h2 : allParityGo p n swapF n (Nat.le_refl n) with
      | false => rfl
      | true =>
        have hall := (hall_iff p swapF).mp h2
        have hallf : ∀ k : Fin n, (f k).parity = p := fun k => by
          by_cases hk1 : k.val = i
          · have h' := hall ⟨i + 1, hi⟩
            dsimp only [swapF] at h'
            have hne : ¬ (i + 1 = i) := by omega
            rw [if_neg hne, if_pos rfl] at h'
            have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hk1
            rw [hk]; exact h'
          · by_cases hk2 : k.val = i + 1
            · have h' := hall ⟨i, Nat.lt_of_succ_lt hi⟩
              dsimp only [swapF] at h'
              rw [if_pos rfl] at h'
              have hk : k = ⟨i + 1, hi⟩ := Fin.ext hk2
              rw [hk]; exact h'
            · have h' := hall k
              dsimp only [swapF] at h'
              rw [if_neg hk1, if_neg hk2] at h'
              exact h'
        have ht := (hall_iff p f).mpr hallf
        rw [h1] at ht; cases ht
  constructor
  · let T : TensorPow R ⟨1, 1⟩ n := fun f =>
      if allParityGo .odd n f n (Nat.le_refl n) then R.one else R.zero
    refine ⟨T, ?_, ?_⟩
    · intro i hi f
      dsimp only [adjTransp, T]
      rw [hswap_pres .odd i hi f]
      cases hf : allParityGo .odd n f n (Nat.le_refl n) with
      | false =>
        exact (mul_zero_r R _).trans (neg_zero R).symm
      | true =>
        have hall := (hall_iff .odd f).mp hf
        rw [hall ⟨i, Nat.lt_of_succ_lt hi⟩, hall ⟨i + 1, hi⟩]
        dsimp only [Parity.sign]
        exact mul_one R (R.neg R.one)
    · intro h
      have h0 := congrFun h (fun _ => .inr ⟨0, Nat.zero_lt_one⟩)
      dsimp only [T, TensorPow.zero] at h0
      have ht : allParityGo .odd n (fun _ => .inr ⟨0, Nat.zero_lt_one⟩) n (Nat.le_refl n) = true :=
        (hall_iff .odd _).mpr (fun _ => rfl)
      rw [ht] at h0
      exact one_ne_zero R h0
  · let T : TensorPow R ⟨1, 1⟩ n := fun f =>
      if allParityGo .even n f n (Nat.le_refl n) then R.one else R.zero
    refine ⟨T, ?_, ?_⟩
    · intro i hi f
      dsimp only [adjTransp, T]
      rw [hswap_pres .even i hi f]
      cases hf : allParityGo .even n f n (Nat.le_refl n) with
      | false =>
        exact mul_zero_r R _
      | true =>
        have hall := (hall_iff .even f).mp hf
        rw [hall ⟨i, Nat.lt_of_succ_lt hi⟩, hall ⟨i + 1, hi⟩]
        dsimp only [Parity.sign]
        exact R.one_mul R.one
    · intro h
      have h0 := congrFun h (fun _ => .inl ⟨0, Nat.zero_lt_one⟩)
      dsimp only [T, TensorPow.zero] at h0
      have ht : allParityGo .even n (fun _ => .inl ⟨0, Nat.zero_lt_one⟩) n (Nat.le_refl n) = true :=
        (hall_iff .even _).mpr (fun _ => rfl)
      rw [ht] at h0
      exact one_ne_zero R h0

/-! ## Section 4: Exact Vanishing of `youngSym22` on `R^{1|1}` and Non-Vanishing on `R^{2|0}` -/

private theorem fin1_eq (x : Fin 1) : x = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (Nat.lt_one_iff.mp x.isLt)

private theorem youngSym22_mixed11_vanishes (R : CharZeroCommRing)
    (T : Tensor4 R ⟨1, 1⟩) (a b c e : SuperIdx ⟨1, 1⟩) :
    youngSym22 R ⟨1, 1⟩ T a b c e = R.zero := by
  let e0 : SuperIdx ⟨1, 1⟩ := .inl ⟨0, Nat.zero_lt_one⟩
  let o0 : SuperIdx ⟨1, 1⟩ := .inr ⟨0, Nat.zero_lt_one⟩
  have he0p : e0.parity = .even := rfl
  have ho0p : o0.parity = .odd := rfl
  let T1 : Tensor4 R ⟨1, 1⟩ := Tensor4.add R T (tau12 R T)
  let T2 : Tensor4 R ⟨1, 1⟩ := Tensor4.add R T1 (tau34 R T1)
  let T3 : Tensor4 R ⟨1, 1⟩ := Tensor4.sub R T2 (tau24 R T2)
  have hT1_oo : ∀ x y, T1 o0 o0 x y = R.zero := fun x y => by
    dsimp only [T1, Tensor4.add, tau12]
    rw [ho0p]
    dsimp only [Parity.sign]
    rw [neg_one_mul, add_right_neg]
  have hT1_sym : ∀ x y, T1 e0 o0 x y = T1 o0 e0 x y := fun x y => by
    dsimp only [T1, Tensor4.add, tau12]
    rw [he0p, ho0p]
    dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.add_comm]
  have hT2_oo_l : ∀ x y, T2 o0 o0 x y = R.zero := fun x y => by
    dsimp only [T2, Tensor4.add, tau34]
    rw [hT1_oo x y, hT1_oo y x, mul_zero_r, R.zero_add]
  have hT2_oo_r : ∀ x y, T2 x y o0 o0 = R.zero := fun x y => by
    dsimp only [T2, Tensor4.add, tau34]
    rw [ho0p]
    dsimp only [Parity.sign]
    rw [neg_one_mul, add_right_neg]
  have hT2_sym_l : ∀ x y, T2 e0 o0 x y = T2 o0 e0 x y := fun x y => by
    dsimp only [T2, Tensor4.add, tau34]
    rw [hT1_sym x y, hT1_sym y x]
  have hT2_sym_r : ∀ x y, T2 x y e0 o0 = T2 x y o0 e0 := fun x y => by
    dsimp only [T2, Tensor4.add, tau34]
    rw [he0p, ho0p]
    dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.add_comm]
  have hD1 : T2 e0 o0 o0 e0 = T2 o0 e0 e0 o0 := by
    rw [hT2_sym_l, hT2_sym_r]
  have h3_eeoe : T3 e0 e0 o0 e0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  have h3_eeoo : T3 e0 e0 o0 o0 = T2 o0 e0 e0 o0 := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_r, R.zero_add, neg_one_mul, R.one_mul, R.one_mul, neg_neg, hD1]
  have h3_eooe : T3 e0 o0 o0 e0 = T2 o0 e0 e0 o0 := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_r, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, add_zero, hD1]
  have h3_eooo : T3 e0 o0 o0 o0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_r, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  have h3_oeee : T3 o0 e0 e0 e0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  have h3_oeeo : T3 o0 e0 e0 o0 = T2 o0 e0 e0 o0 := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_l, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, add_zero]
  have h3_oeoe : T3 o0 e0 o0 e0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  have h3_oeoo : T3 o0 e0 o0 o0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_r, hT2_oo_l, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  have h3_ooee : T3 o0 o0 e0 e0 = R.neg (T2 o0 e0 e0 o0) := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_l, R.zero_add, R.one_mul, R.one_mul, R.one_mul]
  have h3_ooeo : T3 o0 o0 e0 o0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_l, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  have h3_oooe : T3 o0 o0 o0 e0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_l, hT2_oo_r, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  have h3_oooo : T3 o0 o0 o0 o0 = R.zero := by
    dsimp only [T3, Tensor4.sub, tau24]
    rw [ho0p]; dsimp only [Parity.sign]
    rw [hT2_oo_l, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  have hidx : ∀ x : SuperIdx ⟨1, 1⟩, x = e0 ∨ x = o0 := fun x => by
    cases x with
    | inl i => exact Or.inl (congrArg Sum.inl (fin1_eq i))
    | inr i => exact Or.inr (congrArg Sum.inr (fin1_eq i))
  change Tensor4.sub R T3 (tau13 R T3) a b c e = R.zero
  rcases hidx a with rfl | rfl <;> rcases hidx b with rfl | rfl <;>
    rcases hidx c with rfl | rfl <;> rcases hidx e with rfl | rfl
  · dsimp only [Tensor4.sub, tau13]; rw [he0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_eeoe, h3_oeee, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_eeoo, h3_oeeo, R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_eooe, h3_ooee, neg_one_mul, neg_neg, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_eooo, h3_ooeo, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_oeee, h3_eeoe, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_oeeo, h3_eeoo, R.one_mul, R.one_mul, R.one_mul, add_right_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_oeoe, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_oeoo, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_ooee, h3_eooe, R.one_mul, R.one_mul, neg_one_mul, neg_neg, R.add_left_neg]
  · dsimp only [Tensor4.sub, tau13]; rw [he0p, ho0p]; dsimp only [Parity.sign]
    rw [h3_ooeo, h3_eooo, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [ho0p]; dsimp only [Parity.sign]
    rw [h3_oooe, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]
  · dsimp only [Tensor4.sub, tau13]; rw [ho0p]; dsimp only [Parity.sign]
    rw [h3_oooo, mul_zero_r, mul_zero_r, mul_zero_r, neg_zero, R.zero_add]

private theorem youngSym22_vec2_nonzero (R : CharZeroCommRing) :
    ∃ (T : Tensor4 R ⟨2, 0⟩) (a b c e : SuperIdx ⟨2, 0⟩),
      youngSym22 R ⟨2, 0⟩ T a b c e ≠ R.zero := by
  let i0 : SuperIdx ⟨2, 0⟩ := .inl ⟨0, Nat.zero_lt_two⟩
  let i1 : SuperIdx ⟨2, 0⟩ := .inl ⟨1, Nat.one_lt_two⟩
  let T : Tensor4 R ⟨2, 0⟩ := fun a b c e =>
    if SuperIdx.beq a i0 && SuperIdx.beq b i0 && SuperIdx.beq c i1 && SuperIdx.beq e i1
    then R.one else R.zero
  have hp0 : i0.parity = .even := rfl
  have hp1 : i1.parity = .even := rfl
  have hT_0011 : T i0 i0 i1 i1 = R.one := rfl
  have hT_0110 : T i0 i1 i1 i0 = R.zero := rfl
  have hT_1010 : T i1 i0 i1 i0 = R.zero := rfl
  have hT_0101 : T i0 i1 i0 i1 = R.zero := rfl
  have hT_1001 : T i1 i0 i0 i1 = R.zero := rfl
  have hT_1100 : T i1 i1 i0 i0 = R.zero := rfl
  refine ⟨T, i0, i0, i1, i1, ?_⟩
  dsimp only [youngSym22, Tensor4.add, Tensor4.sub, tau12, tau34, tau13, tau24]
  simp only [hp0, hp1, Parity.sign, hT_0011, hT_0110, hT_1010, hT_0101, hT_1001, hT_1100,
             R.one_mul, R.zero_add, add_zero, neg_zero]
  have h4 : R.add (R.add R.one R.one) (R.add R.one R.one) = R.ofNat 4 := by
    rw [R.ofNat_succ, R.ofNat_succ, R.ofNat_succ, R.ofNat_succ, R.ofNat_zero, R.zero_add, ← R.add_assoc]
  rw [h4]
  exact R.char_zero 3

end OMA.P_mo_203888

/-- Complete formal proof of `OMA.S_mo_203888.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_203888.main :=
  ⟨OMA.P_mo_203888.superCoend_universal,
   OMA.P_mo_203888.superCoend_counit_exists,
   OMA.P_mo_203888.coendBraidSign_laws,
   OMA.P_mo_203888.baseChange_preserves_catDim,
   fun R => ⟨OMA.P_mo_203888.catDim_eq_sdim R,
             OMA.P_mo_203888.catDim_tensor R,
             OMA.P_mo_203888.catDim_oddLine R,
             OMA.P_mo_203888.no_svec_to_vec_functor R⟩,
   fun R => ⟨OMA.P_mo_203888.vec_alt_vanishes R,
             OMA.P_mo_203888.oddLine_alt_nonzero R,
             OMA.P_mo_203888.oddLine_sym2_vanishes R,
             OMA.P_mo_203888.mixed11_alt_and_sym_nonzero R,
             OMA.P_mo_203888.youngSym22_mixed11_vanishes R,
             OMA.P_mo_203888.youngSym22_vec2_nonzero R⟩⟩
