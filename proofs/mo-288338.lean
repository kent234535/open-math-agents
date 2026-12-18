import OMAStatements.S_mo_288338

namespace OMA.P_mo_288338

open OMA.S_mo_288338

/-! ## Section 1: F2Space Algebra and Ryba Cocycle Characterization -/

private theorem add_zero (V : F2Space) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem add_left_comm (V : F2Space) (a b c : V.Carrier) :
    V.add a (V.add b c) = V.add b (V.add a c) := by
  rw [← V.add_assoc, V.add_comm a b, V.add_assoc]

private theorem add_four_swap (V : F2Space) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, add_left_comm V b c d, ← V.add_assoc]

private theorem add_eq_zero_iff (V : F2Space) (x y : V.Carrier) :
    V.add x y = V.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = V.add x V.zero := (add_zero V x).symm
      _ = V.add x (V.add y y) := by rw [V.add_self]
      _ = V.add (V.add x y) y := (V.add_assoc x y y).symm
      _ = V.add V.zero y := by rw [h]
      _ = y := V.zero_add y
  · intro h
    rw [h, V.add_self]

private theorem add_eq_iff (V : F2Space) (a b c d : V.Carrier) :
    V.add a b = V.add c d ↔ V.add b d = V.add a c := by
  rw [← add_eq_zero_iff V (V.add a b) (V.add c d),
      add_four_swap V a b c d,
      V.add_comm (V.add a c) (V.add b d),
      add_eq_zero_iff V (V.add b d) (V.add a c)]

private theorem f2Smul_false (V : F2Space) (v : V.Carrier) :
    f2Smul V false v = V.zero := rfl

private theorem f2Smul_true (V : F2Space) (v : V.Carrier) :
    f2Smul V true v = v := rfl

private theorem f2Smul_add (V : F2Space) (c : Bool) (x y : V.Carrier) :
    f2Smul V c (V.add x y) = V.add (f2Smul V c x) (f2Smul V c y) := by
  cases c
  · rw [f2Smul_false, f2Smul_false, f2Smul_false]
    exact (V.zero_add V.zero).symm
  · rfl

private theorem ryba_alternating (V : F2Space) (I : Type) (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t : I) :
    rybaMul S lam t t = V.zero ↔
    lam t (S.axis t) = f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) := by
  unfold rybaMul
  rw [S.axis_fixed t, V.add_self, V.zero_add, V.add_comm]
  exact add_eq_zero_iff V (lam t (S.axis t)) (f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t))

private theorem ryba_comm_cocycle (V : F2Space) (I : Type) (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t t' : I) :
    rybaMul S lam t t' = rybaMul S lam t' t ↔
    V.add (lam t (S.axis t')) (lam t' (S.axis t)) =
      V.add (V.add (V.add (S.act t (S.axis t')) (S.act t' (S.axis t)))
                   (V.add (S.axis t') (S.axis t)))
            (f2Smul V (S.form.B (S.axis t') (S.axis t)) (V.add (S.axis t) (S.axis t'))) := by
  unfold rybaMul
  rw [add_eq_iff]
  have hsum :
      V.add
        (V.add (V.add (S.act t (S.axis t')) (S.axis t'))
               (f2Smul V (S.form.B (S.axis t') (S.axis t)) (S.axis t)))
        (V.add (V.add (S.act t' (S.axis t)) (S.axis t))
               (f2Smul V (S.form.B (S.axis t) (S.axis t')) (S.axis t'))) =
      V.add (V.add (V.add (S.act t (S.axis t')) (S.act t' (S.axis t)))
                   (V.add (S.axis t') (S.axis t)))
            (f2Smul V (S.form.B (S.axis t') (S.axis t)) (V.add (S.axis t) (S.axis t'))) := by
    rw [add_four_swap V
          (V.add (S.act t (S.axis t')) (S.axis t'))
          (f2Smul V (S.form.B (S.axis t') (S.axis t)) (S.axis t))
          (V.add (S.act t' (S.axis t)) (S.axis t))
          (f2Smul V (S.form.B (S.axis t) (S.axis t')) (S.axis t')),
        add_four_swap V (S.act t (S.axis t')) (S.axis t') (S.act t' (S.axis t)) (S.axis t),
        S.form.symm (S.axis t) (S.axis t'),
        ← f2Smul_add]
  rw [hsum]

/-! ## Section 2: Exact Vanishing Criterion for lam = 0 -/

private theorem zeroLam_criterion (V : F2Space) (I : Type) (S : RybaAxisSystem V I) :
    ((∀ t, rybaMul S (zeroLam V I) t t = V.zero) ∧
     (∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t)) ↔
    ((∀ t, f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero) ∧
     (∀ t t',
       (S.form.B (S.axis t) (S.axis t') = false →
         V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
       (S.form.B (S.axis t) (S.axis t') = true →
         S.act t (S.axis t') = S.act t' (S.axis t)))) := by
  have halt : (∀ t, rybaMul S (zeroLam V I) t t = V.zero) ↔
      (∀ t, f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero) := by
    constructor
    · intro h t
      exact ((ryba_alternating V I S (zeroLam V I) t).mp (h t)).symm
    · intro h t
      exact (ryba_alternating V I S (zeroLam V I) t).mpr (h t).symm
  have hcomm : (∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t) ↔
      (∀ t t',
        (S.form.B (S.axis t) (S.axis t') = false →
          V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
        (S.form.B (S.axis t) (S.axis t') = true →
          S.act t (S.axis t') = S.act t' (S.axis t))) := by
    constructor
    · intro h t t'
      have hc := (ryba_comm_cocycle V I S (zeroLam V I) t t').mp (h t t')
      dsimp only [zeroLam] at hc
      rw [V.zero_add, S.form.symm (S.axis t') (S.axis t)] at hc
      constructor
      · intro hfalse
        rw [hfalse, f2Smul_false, add_zero, add_four_swap] at hc
        exact (add_eq_zero_iff V _ _).mp hc.symm
      · intro htrue
        rw [htrue, f2Smul_true, V.add_comm (S.axis t) (S.axis t'), V.add_assoc, V.add_self,
          add_zero] at hc
        exact (add_eq_zero_iff V _ _).mp hc.symm
    · intro h t t'
      rw [ryba_comm_cocycle V I S (zeroLam V I) t t']
      dsimp only [zeroLam]
      rw [V.zero_add, S.form.symm (S.axis t') (S.axis t)]
      cases hB : S.form.B (S.axis t) (S.axis t')
      · rw [f2Smul_false, add_zero, add_four_swap]
        exact ((add_eq_zero_iff V _ _).mpr ((h t t').1 hB)).symm
      · rw [f2Smul_true, V.add_comm (S.axis t) (S.axis t'), V.add_assoc, V.add_self, add_zero]
        exact ((add_eq_zero_iff V _ _).mpr ((h t t').2 hB)).symm
  exact ⟨fun ⟨h1, h2⟩ => ⟨halt.mp h1, hcomm.mp h2⟩, fun ⟨h1, h2⟩ => ⟨halt.mpr h1, hcomm.mpr h2⟩⟩

/-! ## Section 3: Concrete S_3 (3A-Type, lam = 0) Realization on F_2^3 -/

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem extMul3_eval (M : Fin 3 → Fin 3 → (Fin 3 → Bool)) (x y : Fin 3 → Bool) (i : Fin 3) :
    extMul M x y i =
      xor (xor (xor false
        (xor (xor (xor false
          (if and (x ⟨0, by decide⟩) (y ⟨0, by decide⟩) then M ⟨0, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨0, by decide⟩) (y ⟨1, by decide⟩) then M ⟨0, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨0, by decide⟩) (y ⟨2, by decide⟩) then M ⟨0, by decide⟩ ⟨2, by decide⟩ i else false)))
        (xor (xor (xor false
          (if and (x ⟨1, by decide⟩) (y ⟨0, by decide⟩) then M ⟨1, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨1, by decide⟩) (y ⟨1, by decide⟩) then M ⟨1, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨1, by decide⟩) (y ⟨2, by decide⟩) then M ⟨1, by decide⟩ ⟨2, by decide⟩ i else false)))
        (xor (xor (xor false
          (if and (x ⟨2, by decide⟩) (y ⟨0, by decide⟩) then M ⟨2, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨2, by decide⟩) (y ⟨1, by decide⟩) then M ⟨2, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨2, by decide⟩) (y ⟨2, by decide⟩) then M ⟨2, by decide⟩ ⟨2, by decide⟩ i else false)) := by
  have hf : ∀ (b : Bool) (v : Fin 3 → Bool),
      (if b then v else fun _ => false) i = if b then v i else false := by
    intro b v; cases b <;> rfl
  simp only [extMul, extMul.loopX, extMul.loopX.loopY, f2VecSpace, f2Smul,
    show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide, show (2 : Nat) < 3 by decide,
    dite_true, hf]

private theorem s3_M3_eval :
    ∀ t t' i : Fin 3,
      rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)) t t' i = decide (t ≠ t') := by
  apply fin3_all <;> apply fin3_all <;> apply fin3_all <;> decide

private theorem s3_extMul_eq_form (x y : Fin 3 → Bool) (i : Fin 3) :
    extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y i = s3Form.B x y := by
  refine Eq.trans (extMul3_eval (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y i) ?_
  rw [s3_M3_eval ⟨0, by decide⟩ ⟨0, by decide⟩ i,
      s3_M3_eval ⟨0, by decide⟩ ⟨1, by decide⟩ i,
      s3_M3_eval ⟨0, by decide⟩ ⟨2, by decide⟩ i,
      s3_M3_eval ⟨1, by decide⟩ ⟨0, by decide⟩ i,
      s3_M3_eval ⟨1, by decide⟩ ⟨1, by decide⟩ i,
      s3_M3_eval ⟨1, by decide⟩ ⟨2, by decide⟩ i,
      s3_M3_eval ⟨2, by decide⟩ ⟨0, by decide⟩ i,
      s3_M3_eval ⟨2, by decide⟩ ⟨1, by decide⟩ i,
      s3_M3_eval ⟨2, by decide⟩ ⟨2, by decide⟩ i]
  dsimp only [s3Form]
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
  cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> rfl

private theorem s3Form_const (c : Bool) (z : Fin 3 → Bool) :
    s3Form.B (fun _ => c) z = false := by
  dsimp only [s3Form]
  cases c <;> cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> cases z ⟨2, by decide⟩ <;> rfl

private theorem s3_realization :
    let M3 := rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))
    (∀ x y, extMul M3 x y = extMul M3 y x) ∧
    (∀ x, extMul M3 x x = (f2VecSpace 3).zero) ∧
    (∀ t x y, s3System.act t (extMul M3 x y) = extMul M3 (s3System.act t x) (s3System.act t y)) ∧
    (∀ x y z, extMul M3 (extMul M3 x y) z = (f2VecSpace 3).zero) ∧
    (M3 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ (f2VecSpace 3).zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    funext i
    exact Eq.trans (s3_extMul_eq_form x y i)
      (Eq.trans (s3Form.symm x y) (s3_extMul_eq_form y x i).symm)
  · intro x
    funext i
    refine Eq.trans (s3_extMul_eq_form x x i) ?_
    dsimp only [s3Form, f2VecSpace]
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> rfl
  · intro t x y
    funext i
    exact Eq.trans (s3_extMul_eq_form x y (s3Swap t i))
      (Eq.trans (s3System.act_form t x y).symm
        (s3_extMul_eq_form (s3System.act t x) (s3System.act t y) i).symm)
  · intro x y z
    funext i
    have hconst : extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y =
        fun _ => s3Form.B x y := funext (s3_extMul_eq_form x y)
    exact Eq.trans (s3_extMul_eq_form _ z i)
      (Eq.trans (congrArg (fun v => s3Form.B v z) hconst) (s3Form_const (s3Form.B x y) z))
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    rw [s3_M3_eval ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩] at h0
    revert h0
    decide

/-! ## Section 4: Concrete D_8 (4A-Type) Obstruction and Direct Realization on F_2^4 -/

private theorem fin4_all {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem extMul4_eval (M : Fin 4 → Fin 4 → (Fin 4 → Bool)) (x y : Fin 4 → Bool) (i : Fin 4) :
    extMul M x y i =
      xor (xor (xor (xor false
        (xor (xor (xor (xor false
          (if and (x ⟨0, by decide⟩) (y ⟨0, by decide⟩) then M ⟨0, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨0, by decide⟩) (y ⟨1, by decide⟩) then M ⟨0, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨0, by decide⟩) (y ⟨2, by decide⟩) then M ⟨0, by decide⟩ ⟨2, by decide⟩ i else false))
          (if and (x ⟨0, by decide⟩) (y ⟨3, by decide⟩) then M ⟨0, by decide⟩ ⟨3, by decide⟩ i else false)))
        (xor (xor (xor (xor false
          (if and (x ⟨1, by decide⟩) (y ⟨0, by decide⟩) then M ⟨1, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨1, by decide⟩) (y ⟨1, by decide⟩) then M ⟨1, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨1, by decide⟩) (y ⟨2, by decide⟩) then M ⟨1, by decide⟩ ⟨2, by decide⟩ i else false))
          (if and (x ⟨1, by decide⟩) (y ⟨3, by decide⟩) then M ⟨1, by decide⟩ ⟨3, by decide⟩ i else false)))
        (xor (xor (xor (xor false
          (if and (x ⟨2, by decide⟩) (y ⟨0, by decide⟩) then M ⟨2, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨2, by decide⟩) (y ⟨1, by decide⟩) then M ⟨2, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨2, by decide⟩) (y ⟨2, by decide⟩) then M ⟨2, by decide⟩ ⟨2, by decide⟩ i else false))
          (if and (x ⟨2, by decide⟩) (y ⟨3, by decide⟩) then M ⟨2, by decide⟩ ⟨3, by decide⟩ i else false)))
        (xor (xor (xor (xor false
          (if and (x ⟨3, by decide⟩) (y ⟨0, by decide⟩) then M ⟨3, by decide⟩ ⟨0, by decide⟩ i else false))
          (if and (x ⟨3, by decide⟩) (y ⟨1, by decide⟩) then M ⟨3, by decide⟩ ⟨1, by decide⟩ i else false))
          (if and (x ⟨3, by decide⟩) (y ⟨2, by decide⟩) then M ⟨3, by decide⟩ ⟨2, by decide⟩ i else false))
          (if and (x ⟨3, by decide⟩) (y ⟨3, by decide⟩) then M ⟨3, by decide⟩ ⟨3, by decide⟩ i else false)) := by
  have hf : ∀ (b : Bool) (v : Fin 4 → Bool),
      (if b then v else fun _ => false) i = if b then v i else false := by
    intro b v; cases b <;> rfl
  simp only [extMul, extMul.loopX, extMul.loopX.loopY, f2VecSpace, f2Smul,
    show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
    dite_true, hf]

private theorem d8_zeroLam_fails :
    ∃ t t' : Fin 4,
      rybaMul d8System (zeroLam (f2VecSpace 4) (Fin 4)) t t' ≠
      rybaMul d8System (zeroLam (f2VecSpace 4) (Fin 4)) t' t := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  intro h
  have h2 := congrFun h ⟨2, by decide⟩
  revert h2
  decide

private theorem d8_M4_eval :
    ∀ t t' i : Fin 4,
      rybaMul d8System d8DirectLam t t' i = decide (t.val % 2 ≠ t'.val % 2) := by
  apply fin4_all <;> apply fin4_all <;> apply fin4_all <;> decide

private theorem bool_d8_bilinear (x0 x1 x2 x3 y0 y1 y2 y3 : Bool) :
    xor (xor (xor (xor false
        (xor (xor (xor (xor false false) (if and x0 y1 then true else false)) false)
             (if and x0 y3 then true else false)))
        (xor (xor (xor (xor false (if and x1 y0 then true else false)) false)
             (if and x1 y2 then true else false)) false))
        (xor (xor (xor (xor false false) (if and x2 y1 then true else false)) false)
             (if and x2 y3 then true else false)))
        (xor (xor (xor (xor false (if and x3 y0 then true else false)) false)
             (if and x3 y2 then true else false)) false) =
    xor (and (xor x0 x2) (xor y1 y3)) (and (xor x1 x3) (xor y0 y2)) := by
  have h1 : ∀ a b c : Bool,
      xor (xor (xor (xor false false) (if and a b then true else false)) false)
          (if and a c then true else false) = and a (xor b c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have h2 : ∀ a b c : Bool,
      xor (xor (xor (xor false (if and a b then true else false)) false)
          (if and a c then true else false)) false = and a (xor b c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [h1 x0 y1 y3, h2 x1 y0 y2, h1 x2 y1 y3, h2 x3 y0 y2]
  generalize xor y1 y3 = p
  generalize xor y0 y2 = q
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases p <;> cases q <;> rfl

private theorem d8_extMul_eq_form (x y : Fin 4 → Bool) (i : Fin 4) :
    extMul (rybaMul d8System d8DirectLam) x y i = d8Form.B x y := by
  refine Eq.trans (extMul4_eval (rybaMul d8System d8DirectLam) x y i) ?_
  rw [d8_M4_eval ⟨0, by decide⟩ ⟨0, by decide⟩ i,
      d8_M4_eval ⟨0, by decide⟩ ⟨1, by decide⟩ i,
      d8_M4_eval ⟨0, by decide⟩ ⟨2, by decide⟩ i,
      d8_M4_eval ⟨0, by decide⟩ ⟨3, by decide⟩ i,
      d8_M4_eval ⟨1, by decide⟩ ⟨0, by decide⟩ i,
      d8_M4_eval ⟨1, by decide⟩ ⟨1, by decide⟩ i,
      d8_M4_eval ⟨1, by decide⟩ ⟨2, by decide⟩ i,
      d8_M4_eval ⟨1, by decide⟩ ⟨3, by decide⟩ i,
      d8_M4_eval ⟨2, by decide⟩ ⟨0, by decide⟩ i,
      d8_M4_eval ⟨2, by decide⟩ ⟨1, by decide⟩ i,
      d8_M4_eval ⟨2, by decide⟩ ⟨2, by decide⟩ i,
      d8_M4_eval ⟨2, by decide⟩ ⟨3, by decide⟩ i,
      d8_M4_eval ⟨3, by decide⟩ ⟨0, by decide⟩ i,
      d8_M4_eval ⟨3, by decide⟩ ⟨1, by decide⟩ i,
      d8_M4_eval ⟨3, by decide⟩ ⟨2, by decide⟩ i,
      d8_M4_eval ⟨3, by decide⟩ ⟨3, by decide⟩ i]
  dsimp only [d8Form]
  have hite : ∀ b : Bool, (if b then false else false) = false := by
    intro b; cases b <;> rfl
  simp only [show (0 : Nat) % 2 = 0 by decide, show (1 : Nat) % 2 = 1 by decide,
    show decide ((0 : Nat) ≠ 0) = false by decide, show decide ((1 : Nat) ≠ 1) = false by decide,
    show decide ((0 : Nat) ≠ 1) = true by decide, show decide ((1 : Nat) ≠ 0) = true by decide,
    hite]
  exact bool_d8_bilinear
    (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩)
    (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) (y ⟨3, by decide⟩)

private theorem d8Form_const (c : Bool) (z : Fin 4 → Bool) :
    d8Form.B (fun _ => c) z = false := by
  dsimp only [d8Form]
  generalize xor (z ⟨1, by decide⟩) (z ⟨3, by decide⟩) = p
  generalize xor (z ⟨0, by decide⟩) (z ⟨2, by decide⟩) = q
  cases c <;> cases p <;> cases q <;> rfl

private theorem d8_realization :
    let M4 := rybaMul d8System d8DirectLam
    (∀ x y, extMul M4 x y = extMul M4 y x) ∧
    (∀ x, extMul M4 x x = (f2VecSpace 4).zero) ∧
    (∀ t x y, d8System.act t (extMul M4 x y) = extMul M4 (d8System.act t x) (d8System.act t y)) ∧
    (∀ x y z, extMul M4 (extMul M4 x y) z = (f2VecSpace 4).zero) ∧
    (M4 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ (f2VecSpace 4).zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    funext i
    exact Eq.trans (d8_extMul_eq_form x y i)
      (Eq.trans (d8Form.symm x y) (d8_extMul_eq_form y x i).symm)
  · intro x
    funext i
    refine Eq.trans (d8_extMul_eq_form x x i) ?_
    dsimp only [d8Form, f2VecSpace]
    generalize xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) = a
    generalize xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩) = b
    cases a <;> cases b <;> rfl
  · intro t x y
    funext i
    exact Eq.trans (d8_extMul_eq_form x y (d8Refl t i))
      (Eq.trans (d8System.act_form t x y).symm
        (d8_extMul_eq_form (d8System.act t x) (d8System.act t y) i).symm)
  · intro x y z
    funext i
    have hconst : extMul (rybaMul d8System d8DirectLam) x y =
        fun _ => d8Form.B x y := funext (d8_extMul_eq_form x y)
    exact Eq.trans (d8_extMul_eq_form _ z i)
      (Eq.trans (congrArg (fun v => d8Form.B v z) hconst) (d8Form_const (d8Form.B x y) z))
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    rw [d8_M4_eval ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩] at h0
    revert h0
    decide

end OMA.P_mo_288338

theorem OMA.solution : type_of% @OMA.S_mo_288338.main :=
  ⟨OMA.P_mo_288338.ryba_alternating,
   OMA.P_mo_288338.ryba_comm_cocycle,
   OMA.P_mo_288338.zeroLam_criterion,
   OMA.P_mo_288338.s3_realization,
   ⟨OMA.P_mo_288338.d8_zeroLam_fails, OMA.P_mo_288338.d8_realization⟩⟩
