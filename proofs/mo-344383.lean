import OMAStatements.S_mo_344383
import Mathlib.Init

open OMA.S_mo_344383

/-!
# First-Principles Proof for `mo-344383`

Complete proof of all four parts:
1. Steinberg-Kac-Garland integration of locally nilpotent operators (`expTrunc` bound
   independence, 1-parameter group law via direct factorial-binomial induction, and
   linear-order differential recovery).
2. Automatic highest-weight integrality for `sl_2` and level quantization (`0 <= lam <= k`)
   for affine `\hat{sl}_2`.
3. Strict separation on the Verma module `M(-1)` (`e` locally nilpotent, `f` not locally
   nilpotent, highest weight `-1` non-integral).
4. Concrete integrable witness on `fundSl2 F` (`s(x, y) = (y, -x)`) and non-vacuity `ratField`.
-/

/-! ## Section 1: Characteristic-0 Field & Vector Space Toolkit -/

private theorem f_add_zero (F : CharZeroField) (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add (F : CharZeroField) (a : F.carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem f_add_left_cancel (F : CharZeroField) (u v w : F.carrier)
    (h : F.add u v = F.add u w) : v = w := by
  have h' := congrArg (fun z => F.add (F.neg u) z) h
  rw [← F.add_assoc, ← F.add_assoc, f_neg_add, F.zero_add, F.zero_add] at h'
  exact h'

private theorem f_neg_zero (F : CharZeroField) : F.neg F.zero = F.zero := by
  have h := F.add_neg F.zero
  rw [F.zero_add] at h
  exact h

private theorem f_neg_add_dist (F : CharZeroField) (a b : F.carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply f_add_left_cancel F (F.add a b)
  rw [F.add_neg, F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b),
    F.add_comm b (F.neg a), F.add_assoc (F.neg a) b (F.neg b),
    F.add_neg, f_add_zero, F.add_neg]

private theorem f_neg_neg (F : CharZeroField) (a : F.carrier) : F.neg (F.neg a) = a := by
  apply f_add_left_cancel F (F.neg a)
  rw [F.add_neg, f_neg_add]

private theorem f_mul_zero (F : CharZeroField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  apply f_add_left_cancel F (F.mul a F.zero)
  rw [f_add_zero]
  exact h.symm

private theorem f_zero_mul (F : CharZeroField) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_one (F : CharZeroField) (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : CharZeroField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_neg_r (F : CharZeroField) (a b : F.carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_add_left_cancel F (F.mul a b)
  rw [F.add_neg, ← F.left_distrib, F.add_neg, f_mul_zero]

private theorem f_mul_neg_l (F : CharZeroField) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg_r, F.mul_comm]

private theorem f_inv_mul (F : CharZeroField) (a : F.carrier) (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

private theorem f_mul_ne_zero (F : CharZeroField) {a b : F.carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h' := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, f_inv_mul F a ha, F.one_mul, f_mul_zero] at h'
  exact hb h'

private theorem f_inv_mul_eq (F : CharZeroField) {a b : F.carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab : F.mul a b ≠ F.zero := f_mul_ne_zero F ha hb
  have h1 : F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) = F.one := by
    rw [F.mul_assoc a b, ← F.mul_assoc b (F.inv a) (F.inv b), F.mul_comm b (F.inv a),
      F.mul_assoc (F.inv a) b (F.inv b), F.mul_inv b hb, f_mul_one, F.mul_inv a ha]
  have h2 := congrArg (F.mul (F.inv (F.mul a b))) h1
  rw [← F.mul_assoc, f_inv_mul F _ hab, F.one_mul, f_mul_one] at h2
  exact h2.symm

private theorem f_inv_one (F : CharZeroField) : F.inv F.one = F.one := by
  have h := F.mul_inv F.one F.one_ne_zero
  rw [F.one_mul] at h
  exact h

private theorem ofNatF_rec_eq (F : CharZeroField) :
    ∀ n : Nat, ofNatF F n = Nat.rec F.zero (fun _ acc => F.add acc F.one) n
  | 0 => rfl
  | n + 1 => congrArg (fun x => F.add x F.one) (ofNatF_rec_eq F n)

private theorem ofNatF_ne_zero (F : CharZeroField) {n : Nat} (hn : n ≠ 0) :
    ofNatF F n ≠ F.zero := by
  rw [ofNatF_rec_eq]
  exact F.ofNat_ne_zero n hn

private theorem ofNatF_add (F : CharZeroField) :
    ∀ a b : Nat, ofNatF F (a + b) = F.add (ofNatF F a) (ofNatF F b)
  | a, 0 => (f_add_zero F (ofNatF F a)).symm
  | a, b + 1 => by
      show F.add (ofNatF F (a + b)) F.one = F.add (ofNatF F a) (F.add (ofNatF F b) F.one)
      rw [ofNatF_add F a b, F.add_assoc]

private theorem ofNatF_mul (F : CharZeroField) :
    ∀ a b : Nat, ofNatF F (a * b) = F.mul (ofNatF F a) (ofNatF F b)
  | a, 0 => (f_mul_zero F (ofNatF F a)).symm
  | a, b + 1 => by
      rw [Nat.mul_succ, ofNatF_add, ofNatF_mul F a b]
      show F.add (F.mul (ofNatF F a) (ofNatF F b)) (ofNatF F a) =
        F.mul (ofNatF F a) (F.add (ofNatF F b) F.one)
      rw [F.left_distrib, f_mul_one]

private theorem natFact_ne_zero : ∀ k : Nat, natFact k ≠ 0
  | 0 => by decide
  | k + 1 => Nat.mul_ne_zero (Nat.succ_ne_zero k) (natFact_ne_zero k)

private theorem v_add_zero {F : CharZeroField} (V : VecSpace F) (u : V.carrier) :
    V.add u V.zero = u := by
  rw [V.add_comm, V.zero_add]

private theorem v_neg_add {F : CharZeroField} (V : VecSpace F) (u : V.carrier) :
    V.add (V.neg u) u = V.zero := by
  rw [V.add_comm, V.add_neg]

private theorem v_add_left_cancel {F : CharZeroField} (V : VecSpace F) (u v w : V.carrier)
    (h : V.add u v = V.add u w) : v = w := by
  have h' := congrArg (fun z => V.add (V.neg u) z) h
  rw [← V.add_assoc, ← V.add_assoc, v_neg_add, V.zero_add, V.zero_add] at h'
  exact h'

private theorem v_four_rearr {F : CharZeroField} (V : VecSpace F) (a b c d : V.carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private theorem v_zero_smul {F : CharZeroField} (V : VecSpace F) (u : V.carrier) :
    V.smul F.zero u = V.zero := by
  have h : V.smul F.zero u = V.add (V.smul F.zero u) (V.smul F.zero u) := by
    rw [← V.add_smul, F.zero_add]
  apply v_add_left_cancel V (V.smul F.zero u)
  rw [v_add_zero]
  exact h.symm

private theorem v_smul_zero {F : CharZeroField} (V : VecSpace F) (a : F.carrier) :
    V.smul a V.zero = V.zero := by
  have h : V.smul a V.zero = V.add (V.smul a V.zero) (V.smul a V.zero) := by
    rw [← V.smul_add, V.zero_add]
  apply v_add_left_cancel V (V.smul a V.zero)
  rw [v_add_zero]
  exact h.symm

private theorem v_neg_smul {F : CharZeroField} (V : VecSpace F) (a : F.carrier) (u : V.carrier) :
    V.smul (F.neg a) u = V.neg (V.smul a u) := by
  apply v_add_left_cancel V (V.smul a u)
  rw [V.add_neg, ← V.add_smul, F.add_neg, v_zero_smul]

private theorem lin_map_zero {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) :
    T.toFun V.zero = V.zero := by
  have h := T.map_smul F.zero V.zero
  rw [v_zero_smul, v_zero_smul] at h
  exact h

private theorem iterLin_zero {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) :
    ∀ k : Nat, iterLin T k V.zero = V.zero
  | 0 => rfl
  | k + 1 => by show T.toFun (iterLin T k V.zero) = V.zero; rw [iterLin_zero T k, lin_map_zero]

private theorem iterLin_add {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) :
    ∀ (k : Nat) (u v : V.carrier),
      iterLin T k (V.add u v) = V.add (iterLin T k u) (iterLin T k v)
  | 0, _, _ => rfl
  | k + 1, u, v => by
      show T.toFun (iterLin T k (V.add u v)) = V.add (T.toFun (iterLin T k u)) (T.toFun (iterLin T k v))
      rw [iterLin_add T k u v, T.map_add]

private theorem iterLin_smul {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) :
    ∀ (k : Nat) (a : F.carrier) (u : V.carrier),
      iterLin T k (V.smul a u) = V.smul a (iterLin T k u)
  | 0, _, _ => rfl
  | k + 1, a, u => by
      show T.toFun (iterLin T k (V.smul a u)) = V.smul a (T.toFun (iterLin T k u))
      rw [iterLin_smul T k a u, T.map_smul]

private theorem iterLin_compose {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) :
    ∀ (a b : Nat) (v : V.carrier),
      iterLin T a (iterLin T b v) = iterLin T (a + b) v
  | 0, b, v => by rw [Nat.zero_add]; rfl
  | a + 1, b, v => by
      rw [Nat.succ_add]
      show T.toFun (iterLin T a (iterLin T b v)) = T.toFun (iterLin T (a + b) v)
      rw [iterLin_compose T a b v]

private theorem iterLin_zero_of_ge {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V)
    {v : V.carrier} {N : Nat} (hN : iterLin T N v = V.zero) :
    ∀ k : Nat, N ≤ k → iterLin T k v = V.zero := by
  intro k hk
  have hdecomp : k = (k - N) + N := by omega
  rw [hdecomp, ← iterLin_compose, hN, iterLin_zero]

private theorem iterLin_finSum {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V)
    (k : Nat) : ∀ (m : Nat) (g : Fin m → V.carrier),
      iterLin T k (finSumV V m g) = finSumV V m (fun i => iterLin T k (g i))
  | 0, _ => iterLin_zero T k
  | m + 1, g => by
      show iterLin T k (V.add (finSumV V m _) _) = V.add (finSumV V m _) _
      rw [iterLin_add, iterLin_finSum T k m]

private theorem finSumV_congr {F : CharZeroField} (V : VecSpace F) :
    ∀ (m : Nat) (f g : Fin m → V.carrier), (∀ i, f i = g i) → finSumV V m f = finSumV V m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      show V.add (finSumV V m _) _ = V.add (finSumV V m _) _
      rw [finSumV_congr V m _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSumV_add {F : CharZeroField} (V : VecSpace F) :
    ∀ (m : Nat) (f g : Fin m → V.carrier),
      finSumV V m (fun i => V.add (f i) (g i)) = V.add (finSumV V m f) (finSumV V m g)
  | 0, _, _ => (V.zero_add V.zero).symm
  | m + 1, f, g => by
      show V.add (finSumV V m _) (V.add _ _) = V.add (V.add (finSumV V m _) _) (V.add (finSumV V m _) _)
      rw [finSumV_add V m, v_four_rearr]

private theorem finSumV_smul {F : CharZeroField} (V : VecSpace F) (a : F.carrier) :
    ∀ (m : Nat) (f : Fin m → V.carrier),
      V.smul a (finSumV V m f) = finSumV V m (fun i => V.smul a (f i))
  | 0, _ => v_smul_zero V a
  | m + 1, f => by
      show V.smul a (V.add (finSumV V m _) _) = V.add (finSumV V m _) _
      rw [V.smul_add, finSumV_smul V a m]

private theorem finSumV_split_head {F : CharZeroField} (V : VecSpace F) :
    ∀ (m : Nat) (f : Fin (m + 1) → V.carrier),
      finSumV V (m + 1) f =
        V.add (f ⟨0, Nat.zero_lt_succ m⟩)
              (finSumV V m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by
      show V.add V.zero (f ⟨0, Nat.zero_lt_succ 0⟩) = V.add (f ⟨0, Nat.zero_lt_succ 0⟩) V.zero
      rw [V.add_comm]
  | m + 1, f => by
      let f' : Fin (m + 1) → V.carrier := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      show V.add (finSumV V (m + 1) f') (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
        V.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
          (V.add (finSumV V m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
                 (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
      rw [finSumV_split_head V m f', V.add_assoc]

private theorem finSumV_trunc {F : CharZeroField} (V : VecSpace F) (f : Nat → V.carrier)
    {N : Nat} (hN : ∀ k, N ≤ k → f k = V.zero) :
    ∀ M : Nat, N ≤ M → finSumV V M (fun k => f k.val) = finSumV V N (fun k => f k.val) := by
  intro M hNM
  induction M with
  | zero =>
      have h0 : N = 0 := by omega
      subst h0; rfl
  | succ M ih =>
      by_cases hle : N ≤ M
      · show V.add (finSumV V M (fun k => f k.val)) (f M) = finSumV V N (fun k => f k.val)
        rw [ih hle, hN M hle, v_add_zero]
      · have heq : N = M + 1 := by omega
        subst heq; rfl

/-! ## Section 2: Part 1 — Steinberg-Kac-Garland Integration (`expTrunc`) -/

private theorem expTrunc_indep {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V)
    (v : V.carrier) (N M : Nat) (t : F.carrier)
    (hN : iterLin T N v = V.zero) (hM : iterLin T M v = V.zero) :
    expTrunc T N t v = expTrunc T M t v := by
  let g : Nat → V.carrier := fun k =>
    V.smul (F.mul (powF F t k) (F.inv (ofNatF F (natFact k)))) (iterLin T k v)
  have h1 : finSumV V (max N M) (fun k => g k.val) = finSumV V N (fun k => g k.val) :=
    finSumV_trunc V g (fun k hk => by dsimp only [g]; rw [iterLin_zero_of_ge T hN k hk, v_smul_zero])
      (max N M) (Nat.le_max_left N M)
  have h2 : finSumV V (max N M) (fun k => g k.val) = finSumV V M (fun k => g k.val) :=
    finSumV_trunc V g (fun k hk => by dsimp only [g]; rw [iterLin_zero_of_ge T hM k hk, v_smul_zero])
      (max N M) (Nat.le_max_right N M)
  exact Eq.trans h1.symm h2

private theorem expTrunc_zero {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V)
    (v : V.carrier) (N : Nat) (hN : 1 ≤ N) :
    expTrunc T N F.zero v = v := by
  let g : Nat → V.carrier := fun k =>
    V.smul (F.mul (powF F F.zero k) (F.inv (ofNatF F (natFact k)))) (iterLin T k v)
  have hg : ∀ k, 1 ≤ k → g k = V.zero := fun k hk => by
    match k, hk with
    | 0, h => exact absurd h (by omega)
    | m + 1, _ =>
        dsimp only [g, powF]
        rw [f_mul_zero, f_zero_mul, v_zero_smul]
  have htr := finSumV_trunc V g hg N hN
  change finSumV V N (fun k => g k.val) = v
  rw [htr]
  show V.add V.zero (V.smul (F.mul F.one (F.inv (F.add F.zero F.one))) v) = v
  rw [V.zero_add, F.zero_add, f_inv_one, F.one_mul, V.one_smul]

/-- Scalar finite sum in `F`. -/
private def finSumF (F : CharZeroField) : (m : Nat) → (Fin m → F.carrier) → F.carrier
  | 0, _ => F.zero
  | m + 1, f => F.add (finSumF F m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

private theorem finSumF_congr (F : CharZeroField) :
    ∀ (m : Nat) (f g : Fin m → F.carrier), (∀ i, f i = g i) → finSumF F m f = finSumF F m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      show F.add (finSumF F m _) _ = F.add (finSumF F m _) _
      rw [finSumF_congr F m _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSumF_add (F : CharZeroField) :
    ∀ (m : Nat) (f g : Fin m → F.carrier),
      finSumF F m (fun i => F.add (f i) (g i)) = F.add (finSumF F m f) (finSumF F m g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | m + 1, f, g => by
      show F.add (finSumF F m _) (F.add _ _) = F.add (F.add (finSumF F m _) _) (F.add (finSumF F m _) _)
      let sg := finSumF F m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [finSumF_add F m]
      change F.add (F.add _ sg) (F.add _ _) = F.add (F.add _ _) (F.add sg _)
      rw [F.add_assoc, ← F.add_assoc sg, F.add_comm sg, F.add_assoc _ sg, ← F.add_assoc]

private theorem finSumF_mul_left (F : CharZeroField) (a : F.carrier) :
    ∀ (m : Nat) (f : Fin m → F.carrier),
      F.mul a (finSumF F m f) = finSumF F m (fun i => F.mul a (f i))
  | 0, _ => f_mul_zero F a
  | m + 1, f => by
      show F.mul a (F.add (finSumF F m _) _) = F.add (finSumF F m _) _
      rw [F.left_distrib, finSumF_mul_left F a m]

private theorem finSumF_split_head (F : CharZeroField) :
    ∀ (m : Nat) (f : Fin (m + 1) → F.carrier),
      finSumF F (m + 1) f =
        F.add (f ⟨0, Nat.zero_lt_succ m⟩)
              (finSumF F m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by
      show F.add F.zero (f ⟨0, Nat.zero_lt_succ 0⟩) = F.add (f ⟨0, Nat.zero_lt_succ 0⟩) F.zero
      rw [F.add_comm]
  | m + 1, f => by
      let f' : Fin (m + 1) → F.carrier := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      show F.add (finSumF F (m + 1) f') (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
        F.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
          (F.add (finSumF F m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
                 (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
      rw [finSumF_split_head F m f', F.add_assoc]

private theorem finSumF_smul_vec {F : CharZeroField} (V : VecSpace F) (u : V.carrier) :
    ∀ (m : Nat) (c : Fin m → F.carrier),
      finSumV V m (fun i => V.smul (c i) u) = V.smul (finSumF F m c) u
  | 0, _ => (v_zero_smul V u).symm
  | m + 1, c => by
      show V.add (finSumV V m _) (V.smul _ u) = V.smul (F.add (finSumF F m _) _) u
      rw [finSumF_smul_vec V u m, V.add_smul]

/-- Direct factorial-binomial identity:
`sum_{a=0}^k (s^a / a!) * (t^{k-a} / (k-a)!) = (s + t)^k / k!`. -/
private theorem exp_binomial_id (F : CharZeroField) (s t : F.carrier) :
    ∀ k : Nat,
      finSumF F (k + 1) (fun a =>
        F.mul (F.mul (powF F s a.val) (F.inv (ofNatF F (natFact a.val))))
              (F.mul (powF F t (k - a.val)) (F.inv (ofNatF F (natFact (k - a.val)))))) =
      F.mul (powF F (F.add s t) k) (F.inv (ofNatF F (natFact k)))
  | 0 => by
      show F.add F.zero (F.mul (F.mul F.one (F.inv (F.add F.zero F.one)))
                               (F.mul F.one (F.inv (F.add F.zero F.one)))) =
        F.mul F.one (F.inv (F.add F.zero F.one))
      rw [F.zero_add, F.zero_add, f_inv_one, F.one_mul, F.one_mul]
  | k + 1 => by
      let cS : Nat → F.carrier := fun a => F.mul (powF F s a) (F.inv (ofNatF F (natFact a)))
      let cT : Nat → F.carrier := fun b => F.mul (powF F t b) (F.inv (ofNatF F (natFact b)))
      have hcS_succ : ∀ a : Nat, F.mul (ofNatF F (a + 1)) (cS (a + 1)) = F.mul s (cS a) := fun a => by
        dsimp only [cS, powF, natFact]
        have ha : ofNatF F (a + 1) ≠ F.zero := ofNatF_ne_zero F (Nat.succ_ne_zero a)
        have hf : ofNatF F (natFact a) ≠ F.zero := ofNatF_ne_zero F (natFact_ne_zero a)
        rw [ofNatF_mul, f_inv_mul_eq F ha hf, ← F.mul_assoc (ofNatF F (a + 1)),
          F.mul_comm (ofNatF F (a + 1)) (F.mul (powF F s a) s), F.mul_assoc,
          ← F.mul_assoc (ofNatF F (a + 1)), F.mul_inv _ ha, F.one_mul,
          F.mul_comm (powF F s a) s, F.mul_assoc]
      have hcT_succ : ∀ b : Nat, F.mul (ofNatF F (b + 1)) (cT (b + 1)) = F.mul t (cT b) := fun b => by
        dsimp only [cT, powF, natFact]
        have hb : ofNatF F (b + 1) ≠ F.zero := ofNatF_ne_zero F (Nat.succ_ne_zero b)
        have hf : ofNatF F (natFact b) ≠ F.zero := ofNatF_ne_zero F (natFact_ne_zero b)
        rw [ofNatF_mul, f_inv_mul_eq F hb hf, ← F.mul_assoc (ofNatF F (b + 1)),
          F.mul_comm (ofNatF F (b + 1)) (F.mul (powF F t b) t), F.mul_assoc,
          ← F.mul_assoc (ofNatF F (b + 1)), F.mul_inv _ hb, F.one_mul,
          F.mul_comm (powF F t b) t, F.mul_assoc]
      have hk1 : ofNatF F (k + 1) ≠ F.zero := ofNatF_ne_zero F (Nat.succ_ne_zero k)
      have hmul :
          F.mul (ofNatF F (k + 1))
            (finSumF F (k + 2) (fun a => F.mul (cS a.val) (cT (k + 1 - a.val)))) =
          F.mul (F.add s t) (finSumF F (k + 1) (fun a => F.mul (cS a.val) (cT (k - a.val)))) := by
        rw [finSumF_mul_left]
        have hsplit : finSumF F (k + 2)
              (fun a => F.mul (ofNatF F (k + 1)) (F.mul (cS a.val) (cT (k + 1 - a.val)))) =
            F.add
              (finSumF F (k + 2) (fun a => F.mul (ofNatF F a.val) (F.mul (cS a.val) (cT (k + 1 - a.val)))))
              (finSumF F (k + 2) (fun a => F.mul (ofNatF F (k + 1 - a.val)) (F.mul (cS a.val) (cT (k + 1 - a.val))))) := by
          rw [← finSumF_add]
          apply finSumF_congr
          intro a
          have ha_le : a.val + (k + 1 - a.val) = k + 1 := by have := a.isLt; omega
          rw [← f_right_distrib, ← ofNatF_add, ha_le]
        rw [hsplit]
        have hpart1 :
            finSumF F (k + 2) (fun a => F.mul (ofNatF F a.val) (F.mul (cS a.val) (cT (k + 1 - a.val)))) =
            F.mul s (finSumF F (k + 1) (fun a => F.mul (cS a.val) (cT (k - a.val)))) := by
          rw [finSumF_split_head]
          have h0 : F.mul (ofNatF F 0) (F.mul (cS 0) (cT (k + 1 - 0))) = F.zero := f_zero_mul F _
          rw [h0, F.zero_add, finSumF_mul_left]
          apply finSumF_congr
          intro a
          have hsub : k + 1 - (a.val + 1) = k - a.val := by omega
          rw [hsub, ← F.mul_assoc, hcS_succ a.val, F.mul_assoc]
        have hpart2 :
            finSumF F (k + 2) (fun a => F.mul (ofNatF F (k + 1 - a.val)) (F.mul (cS a.val) (cT (k + 1 - a.val)))) =
            F.mul t (finSumF F (k + 1) (fun a => F.mul (cS a.val) (cT (k - a.val)))) := by
          show F.add (finSumF F (k + 1) (fun a => F.mul (ofNatF F (k + 1 - a.val)) (F.mul (cS a.val) (cT (k + 1 - a.val)))))
                (F.mul (ofNatF F (k + 1 - (k + 1))) (F.mul (cS (k + 1)) (cT (k + 1 - (k + 1))))) = _
          have hlast : k + 1 - (k + 1) = 0 := by omega
          rw [hlast]
          have h0 : F.mul (ofNatF F 0) (F.mul (cS (k + 1)) (cT 0)) = F.zero := f_zero_mul F _
          rw [h0, f_add_zero, finSumF_mul_left]
          apply finSumF_congr
          intro a
          have hsub : k + 1 - a.val = (k - a.val) + 1 := by have := a.isLt; omega
          rw [hsub, F.mul_comm (cS a.val), ← F.mul_assoc, hcT_succ (k - a.val),
            F.mul_assoc, F.mul_comm (cT (k - a.val)) (cS a.val)]
        rw [hpart1, hpart2, f_right_distrib]
      rw [exp_binomial_id F s t k] at hmul
      have hres := congrArg (F.mul (F.inv (ofNatF F (k + 1)))) hmul
      rw [← F.mul_assoc, f_inv_mul F _ hk1, F.one_mul] at hres
      change finSumF F (k + 2) (fun a => F.mul (cS a.val) (cT (k + 1 - a.val))) = _
      rw [hres]
      show F.mul (F.inv (ofNatF F (k + 1))) (F.mul (F.add s t) (F.mul (powF F (F.add s t) k) (F.inv (ofNatF F (natFact k))))) =
        F.mul (F.mul (powF F (F.add s t) k) (F.add s t)) (F.inv (ofNatF F ((k + 1) * natFact k)))
      have hf : ofNatF F (natFact k) ≠ F.zero := ofNatF_ne_zero F (natFact_ne_zero k)
      rw [ofNatF_mul, f_inv_mul_eq F hk1 hf, ← F.mul_assoc (F.add s t),
        F.mul_comm (F.add s t) (powF F (F.add s t) k),
        F.mul_comm (F.inv (ofNatF F (k + 1))), F.mul_assoc,
        F.mul_comm (F.inv (ofNatF F (natFact k))) (F.inv (ofNatF F (k + 1)))]

/-- Diagonal reindexing of a triangular double sum `sum_{a < m} sum_{b < m} G a b`
when `G a b = 0` for `a + b >= m`. -/
private theorem finSumV_diag_reindex {F : CharZeroField} (V : VecSpace F)
    (G : Nat → Nat → V.carrier) :
    ∀ m : Nat, (∀ a b, m ≤ a + b → G a b = V.zero) →
      finSumV V m (fun a => finSumV V m (fun b => G a.val b.val)) =
      finSumV V m (fun k => finSumV V (k.val + 1) (fun a => G a.val (k.val - a.val)))
  | 0, _ => rfl
  | m + 1, hvan => by
      have hvan_inner : ∀ a : Fin m,
          finSumV V (m + 1) (fun b => G a.val b.val) =
          V.add (finSumV V m (fun b => if m ≤ a.val + b.val then V.zero else G a.val b.val))
                (G a.val (m - a.val)) := by
        intro a
        have hlt : m - a.val < m + 1 := by omega
        -- Split the sum `0..m` at `b = m - a`: terms with `b > m - a` vanish!
        have htrunc : finSumV V (m + 1) (fun b => G a.val b.val) =
            finSumV V ((m - a.val) + 1) (fun b => G a.val b.val) :=
          finSumV_trunc V (fun b => G a.val b)
            (fun b hb => hvan a.val b (by omega)) (m + 1) (by omega)
        rw [htrunc]
        show V.add (finSumV V (m - a.val) (fun b => G a.val b.val)) (G a.val (m - a.val)) = _
        congr 1
        have htrunc2 : finSumV V m (fun b => if m ≤ a.val + b.val then V.zero else G a.val b.val) =
            finSumV V (m - a.val) (fun b => if m ≤ a.val + b.val then V.zero else G a.val b.val) :=
          finSumV_trunc V (fun b => if m ≤ a.val + b then V.zero else G a.val b)
            (fun b hb => by rw [if_pos (by omega)]) m (by omega)
        rw [htrunc2]
        apply finSumV_congr
        intro b
        have hnot : ¬ (m ≤ a.val + b.val) := by have := b.isLt; omega
        rw [if_neg hnot]
      let G' : Nat → Nat → V.carrier := fun a b => if m ≤ a + b then V.zero else G a b
      have hvan' : ∀ a b, m ≤ a + b → G' a b = V.zero := fun a b h => if_pos h
      have ih := finSumV_diag_reindex V G' m hvan'
      have hlast : finSumV V (m + 1) (fun b => G m b.val) = G m 0 := by
        have htr : finSumV V (m + 1) (fun b => G m b.val) = finSumV V 1 (fun b => G m b.val) :=
          finSumV_trunc V (fun b => G m b)
            (fun b hb => hvan m b (by omega)) (m + 1) (by omega)
        rw [htr]
        show V.add V.zero (G m 0) = G m 0
        rw [V.zero_add]
      show V.add (finSumV V m (fun a => finSumV V (m + 1) (fun b => G a.val b.val)))
            (finSumV V (m + 1) (fun b => G m b.val)) =
        V.add (finSumV V m (fun k => finSumV V (k.val + 1) (fun a => G a.val (k.val - a.val))))
          (V.add (finSumV V m (fun a => G a.val (m - a.val))) (G m (m - m)))
      rw [hlast]
      have hsub0 : m - m = 0 := by omega
      rw [hsub0]
      have houter : finSumV V m (fun a => finSumV V (m + 1) (fun b => G a.val b.val)) =
          V.add (finSumV V m (fun a => finSumV V m (fun b => G' a.val b.val)))
                (finSumV V m (fun a => G a.val (m - a.val))) := by
        rw [← finSumV_add]
        apply finSumV_congr
        intro a
        exact hvan_inner a
      rw [houter, ih, V.add_assoc]
      congr 1
      apply finSumV_congr
      intro k
      apply finSumV_congr
      intro a
      dsimp only [G']
      have hnot : ¬ (m ≤ a.val + (k.val - a.val)) := by have := k.isLt; have := a.isLt; omega
      rw [if_neg hnot]

private theorem expTrunc_add {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V)
    (v : V.carrier) (N : Nat) (hN : iterLin T N v = V.zero) (s t : F.carrier) :
    expTrunc T N s (expTrunc T N t v) = expTrunc T N (F.add s t) v := by
  let cS : Nat → F.carrier := fun a => F.mul (powF F s a) (F.inv (ofNatF F (natFact a)))
  let cT : Nat → F.carrier := fun b => F.mul (powF F t b) (F.inv (ofNatF F (natFact b)))
  let G : Nat → Nat → V.carrier := fun a b =>
    V.smul (F.mul (cS a) (cT b)) (iterLin T (a + b) v)
  have hLHS : expTrunc T N s (expTrunc T N t v) =
      finSumV V N (fun a => finSumV V N (fun b => G a.val b.val)) := by
    unfold expTrunc
    apply finSumV_congr
    intro a
    rw [iterLin_finSum, finSumV_smul]
    apply finSumV_congr
    intro b
    rw [iterLin_smul, iterLin_compose, ← V.mul_smul]
  rw [hLHS, finSumV_diag_reindex V G N (fun a b hab => by
    dsimp only [G]; rw [iterLin_zero_of_ge T hN (a + b) hab, v_smul_zero])]
  unfold expTrunc
  apply finSumV_congr
  intro k
  have hterm : finSumV V (k.val + 1) (fun a => G a.val (k.val - a.val)) =
      finSumV V (k.val + 1) (fun a => V.smul (F.mul (cS a.val) (cT (k.val - a.val))) (iterLin T k.val v)) := by
    apply finSumV_congr
    intro a
    dsimp only [G]
    have hsum : a.val + (k.val - a.val) = k.val := by have := a.isLt; omega
    rw [hsum]
  rw [hterm, finSumF_smul_vec, exp_binomial_id F s t k.val]

private theorem expTrunc_diff {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V)
    (v : V.carrier) (N : Nat) (hN : 2 ≤ N) :
    ∃ rem : F.carrier → V.carrier, ∀ t,
      expTrunc T N t v =
        V.add (V.add v (V.smul t (T.toFun v))) (V.smul (F.mul t t) (rem t)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine ⟨fun t => finSumV V m (fun k =>
    V.smul (F.mul (powF F t k.val) (F.inv (ofNatF F (natFact (k.val + 2)))))
           (iterLin T (k.val + 2) v)), fun t => ?_⟩
  unfold expTrunc
  rw [finSumV_split_head, finSumV_split_head]
  have h0 : V.smul (F.mul (powF F t 0) (F.inv (ofNatF F (natFact 0)))) (iterLin T 0 v) = v := by
    show V.smul (F.mul F.one (F.inv (F.add F.zero F.one))) v = v
    rw [F.zero_add, f_inv_one, F.one_mul, V.one_smul]
  have h1 : V.smul (F.mul (powF F t 1) (F.inv (ofNatF F (natFact 1)))) (iterLin T 1 v) =
      V.smul t (T.toFun v) := by
    show V.smul (F.mul (F.mul F.one t) (F.inv (F.add F.zero F.one))) (T.toFun v) = V.smul t (T.toFun v)
    rw [F.one_mul, F.zero_add, f_inv_one, f_mul_one]
  rw [h0, h1, ← V.add_assoc, finSumV_smul]
  congr 1
  apply finSumV_congr
  intro k
  rw [← V.mul_smul]
  congr 1
  show F.mul (F.mul (F.mul (powF F t k.val) t) t) (F.inv (ofNatF F (natFact (k.val + 2)))) =
    F.mul (F.mul t t) (F.mul (powF F t k.val) (F.inv (ofNatF F (natFact (k.val + 2)))))
  rw [F.mul_assoc (powF F t k.val) t t, F.mul_comm (powF F t k.val) (F.mul t t), F.mul_assoc]

/-! ## Section 3: Part 2 — Weight Integrality & Affine Level Quantization -/

private theorem sl2_h_iter_f {F : CharZeroField} {V : VecSpace F} (R : Sl2Rep F V)
    (v : V.carrier) (lam : F.carrier) (hh : R.h.toFun v = V.smul lam v) :
    ∀ k : Nat,
      R.h.toFun (iterLin R.f k v) =
        V.smul (F.add lam (F.neg (ofNatF F (2 * k)))) (iterLin R.f k v)
  | 0 => by
      show R.h.toFun v = V.smul (F.add lam (F.neg F.zero)) v
      rw [f_neg_zero, f_add_zero, hh]
  | k + 1 => by
      have ih := sl2_h_iter_f R v lam hh k
      have hbr := R.bracket_hf (iterLin R.f k v)
      have hstep : R.h.toFun (R.f.toFun (iterLin R.f k v)) =
          V.add (V.smul (F.neg (ofNatF F 2)) (R.f.toFun (iterLin R.f k v)))
                (R.f.toFun (R.h.toFun (iterLin R.f k v))) := by
        have h' := congrArg (fun z => V.add z (R.f.toFun (R.h.toFun (iterLin R.f k v)))) hbr
        rw [V.add_assoc, v_neg_add, v_add_zero] at h'
        exact h'
      show R.h.toFun (R.f.toFun (iterLin R.f k v)) =
        V.smul (F.add lam (F.neg (ofNatF F (2 * (k + 1))))) (R.f.toFun (iterLin R.f k v))
      rw [hstep, ih, R.f.map_smul, ← V.add_smul, F.add_comm (F.neg (ofNatF F 2)),
        F.add_assoc, ← f_neg_add_dist, ← ofNatF_add]
      have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h2k]

private theorem sl2_e_iter_f {F : CharZeroField} {V : VecSpace F} (R : Sl2Rep F V)
    (v : V.carrier) (lam : F.carrier)
    (he : R.e.toFun v = V.zero) (hh : R.h.toFun v = V.smul lam v) :
    ∀ k : Nat,
      R.e.toFun (iterLin R.f (k + 1) v) =
        V.smul (F.mul (ofNatF F (k + 1)) (F.add lam (F.neg (ofNatF F k)))) (iterLin R.f k v)
  | 0 => by
      have hbr := R.bracket_ef v
      have hnz : V.neg V.zero = V.zero := by rw [← V.zero_add (V.neg V.zero), V.add_neg]
      rw [he, lin_map_zero, hnz, v_add_zero] at hbr
      show R.e.toFun (R.f.toFun v) = V.smul (F.mul (F.add F.zero F.one) (F.add lam (F.neg F.zero))) v
      rw [hbr, hh, F.zero_add, f_neg_zero, f_add_zero, F.one_mul]
  | k + 1 => by
      have ih := sl2_e_iter_f R v lam he hh k
      have hbr := R.bracket_ef (iterLin R.f (k + 1) v)
      have hstep : R.e.toFun (R.f.toFun (iterLin R.f (k + 1) v)) =
          V.add (R.h.toFun (iterLin R.f (k + 1) v))
                (R.f.toFun (R.e.toFun (iterLin R.f (k + 1) v))) := by
        have h' := congrArg (fun z => V.add z (R.f.toFun (R.e.toFun (iterLin R.f (k + 1) v)))) hbr
        rw [V.add_assoc, v_neg_add, v_add_zero] at h'
        exact h'
      show R.e.toFun (R.f.toFun (iterLin R.f (k + 1) v)) =
        V.smul (F.mul (ofNatF F (k + 2)) (F.add lam (F.neg (ofNatF F (k + 1)))))
               (R.f.toFun (iterLin R.f k v))
      rw [hstep, sl2_h_iter_f R v lam hh (k + 1), ih, R.f.map_smul]
      change V.add (V.smul _ (R.f.toFun (iterLin R.f k v))) (V.smul _ (R.f.toFun (iterLin R.f k v))) = _
      rw [← V.add_smul]
      congr 1
      have hcoeff :
          F.add (F.add lam (F.neg (ofNatF F (2 * (k + 1)))))
                (F.mul (ofNatF F (k + 1)) (F.add lam (F.neg (ofNatF F k)))) =
          F.mul (ofNatF F (k + 2)) (F.add lam (F.neg (ofNatF F (k + 1)))) := by
        have h1 : ofNatF F (k + 2) = F.add F.one (ofNatF F (k + 1)) := by
          rw [F.add_comm]; rfl
        have h2 : 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1) := by
          rw [Nat.succ_mul (k + 1), Nat.mul_succ (k + 1)]; omega
        rw [F.left_distrib, f_mul_neg_r, ← ofNatF_mul,
          h1, f_right_distrib, F.one_mul, F.left_distrib, f_mul_neg_r, ← ofNatF_mul]
        rw [F.add_assoc lam (F.neg (ofNatF F (2 * (k + 1)))) _,
          ← F.add_assoc (F.neg (ofNatF F (2 * (k + 1)))) (F.mul (ofNatF F (k + 1)) lam) _,
          F.add_comm (F.neg (ofNatF F (2 * (k + 1)))) (F.mul (ofNatF F (k + 1)) lam),
          F.add_assoc (F.mul (ofNatF F (k + 1)) lam),
          ← f_neg_add_dist, ← ofNatF_add, h2,
          ← F.add_assoc lam (F.mul (ofNatF F (k + 1)) lam),
          F.add_assoc lam (F.neg (ofNatF F (k + 1))) _,
          ← F.add_assoc (F.neg (ofNatF F (k + 1))) (F.mul (ofNatF F (k + 1)) lam) _,
          F.add_comm (F.neg (ofNatF F (k + 1))) (F.mul (ofNatF F (k + 1)) lam),
          F.add_assoc (F.mul (ofNatF F (k + 1)) lam),
          ← f_neg_add_dist, ← ofNatF_add]
        have h3 : (k + 1) + (k + 1) * (k + 1) = (k + 2) * (k + 1) := by
          rw [Nat.succ_mul (k + 1)]; omega
        rw [h3, ← F.add_assoc]
      exact hcoeff

private theorem sl2_weight_integral {F : CharZeroField} {V : VecSpace F} (R : Sl2Rep F V)
    (v : V.carrier) (lam : F.carrier)
    (hv : v ≠ V.zero) (he : R.e.toFun v = V.zero) (hh : R.h.toFun v = V.smul lam v) :
    ∀ N : Nat, iterLin R.f N v = V.zero → ∃ n : Nat, lam = ofNatF F n := by
  intro N
  induction N with
  | zero => intro h; exact absurd h hv
  | succ k ih =>
      intro hk
      by_cases hprev : iterLin R.f k v = V.zero
      · exact ih hprev
      · have hek := sl2_e_iter_f R v lam he hh k
        rw [hk, lin_map_zero] at hek
        let a : F.carrier := F.mul (ofNatF F (k + 1)) (F.add lam (F.neg (ofNatF F k)))
        have ha : a = F.zero := by
          by_cases haz : a = F.zero
          · exact haz
          · exfalso
            have h0 := congrArg (V.smul (F.inv a)) hek.symm
            rw [← V.mul_smul, f_inv_mul F a haz, V.one_smul, v_smul_zero] at h0
            exact hprev h0
        have hk1 : ofNatF F (k + 1) ≠ F.zero := ofNatF_ne_zero F (Nat.succ_ne_zero k)
        have hsub : F.add lam (F.neg (ofNatF F k)) = F.zero := by
          have h' := congrArg (F.mul (F.inv (ofNatF F (k + 1)))) ha
          rw [← F.mul_assoc, f_inv_mul F _ hk1, F.one_mul, f_mul_zero] at h'
          exact h'
        have hlam : lam = ofNatF F k := by
          have h' := congrArg (fun z => F.add z (ofNatF F k)) hsub
          rw [F.add_assoc, f_neg_add, f_add_zero, F.zero_add] at h'
          exact h'
        exact ⟨k, hlam⟩

private theorem affine_level_quantization {F : CharZeroField} {V : VecSpace F}
    (A : AffineSl2Rep F V) (v : V.carrier) (lam k : F.carrier)
    (hv : v ≠ V.zero) (he0 : A.horiz.e.toFun v = V.zero) (he1 : A.affine.e.toFun v = V.zero)
    (hh0 : A.horiz.h.toFun v = V.smul lam v) (hc : A.c.toFun v = V.smul k v)
    (hf0 : ∃ N0, iterLin A.horiz.f N0 v = V.zero)
    (hf1 : ∃ N1, iterLin A.affine.f N1 v = V.zero) :
    ∃ m n : Nat, lam = ofNatF F m ∧ k = ofNatF F (m + n) := by
  rcases hf0 with ⟨N0, hN0⟩
  rcases hf1 with ⟨N1, hN1⟩
  rcases sl2_weight_integral A.horiz v lam hv he0 hh0 N0 hN0 with ⟨m, hm⟩
  have hh1 : A.affine.h.toFun v = V.smul (F.add k (F.neg lam)) v := by
    have hsum := A.cartan_sum v
    rw [hh0, hc] at hsum
    have h' := congrArg (fun z => V.add (V.neg (V.smul lam v)) z) hsum
    rw [← V.add_assoc, v_neg_add, V.zero_add, V.add_comm, ← v_neg_smul, ← V.add_smul] at h'
    exact h'
  rcases sl2_weight_integral A.affine v (F.add k (F.neg lam)) hv he1 hh1 N1 hN1 with ⟨n, hn⟩
  refine ⟨m, n, hm, ?_⟩
  rw [ofNatF_add, ← hm, ← hn, F.add_comm lam, F.add_assoc, f_neg_add, f_add_zero]

/-! ## Section 4: Part 3 — Strict Separation on Verma Module `M(-1)` -/

private theorem verma_e_iter_zero (F : CharZeroField) (u : FinSuppSeq F)
    (B : Nat) (hB : ∀ k, B ≤ k → u.coeff k = F.zero) :
    ∀ (j : Nat) (m : Nat), B ≤ m + j → (iterLin (vermaM1Sl2 F).e j u).coeff m = F.zero
  | 0, m, hm => hB m hm
  | j + 1, m, hm => by
      show F.mul (F.neg (ofNatF F ((m + 1) * (m + 1))))
            ((iterLin (vermaM1Sl2 F).e j u).coeff (m + 1)) = F.zero
      rw [verma_e_iter_zero F u B hB j (m + 1) (by omega), f_mul_zero]

private theorem verma_f_iter_base (F : CharZeroField) :
    ∀ N : Nat, iterLin (vermaM1Sl2 F).f N (vermaBase F 0) = vermaBase F N
  | 0 => rfl
  | N + 1 => by
      show (vermaM1Sl2 F).f.toFun (iterLin (vermaM1Sl2 F).f N (vermaBase F 0)) = vermaBase F (N + 1)
      rw [verma_f_iter_base F N]
      dsimp only [vermaM1Sl2, vermaBase]
      congr 1
      funext m
      match m with
      | 0 =>
          show F.zero = if 0 = N + 1 then F.one else F.zero
          rw [if_neg (by omega)]
      | k + 1 =>
          show (if k = N then F.one else F.zero) = (if k + 1 = N + 1 then F.one else F.zero)
          by_cases hk : k = N
          · rw [if_pos hk, if_pos (by omega)]
          · rw [if_neg hk, if_neg (by omega)]

private theorem part3_verma (F : CharZeroField) :
    LocallyNilpotent (vermaM1Sl2 F).e ∧
    (∀ N : Nat, iterLin (vermaM1Sl2 F).f N (vermaBase F 0) ≠ (finSuppVec F).zero) ∧
    vermaBase F 0 ≠ (finSuppVec F).zero ∧
    (vermaM1Sl2 F).e.toFun (vermaBase F 0) = (finSuppVec F).zero ∧
    (vermaM1Sl2 F).h.toFun (vermaBase F 0) = (finSuppVec F).smul (F.neg F.one) (vermaBase F 0) ∧
    (∀ n : Nat, F.neg F.one ≠ ofNatF F n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases u.hasBound with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    show iterLin (vermaM1Sl2 F).e B u = { coeff := fun _ => F.zero, hasBound := _ }
    cases h : iterLin (vermaM1Sl2 F).e B u with
    | mk coeff hb =>
        congr 1
        funext m
        have h0 := verma_e_iter_zero F u B hB B m (by omega)
        rw [h] at h0
        exact h0
  · intro N hN
    rw [verma_f_iter_base] at hN
    have h1 := congrArg (fun s => s.coeff N) hN
    change (if N = N then F.one else F.zero) = F.zero at h1
    rw [if_pos rfl] at h1
    exact F.one_ne_zero h1
  · intro h0
    have h1 := congrArg (fun s => s.coeff 0) h0
    change (if 0 = 0 then F.one else F.zero) = F.zero at h1
    rw [if_pos rfl] at h1
    exact F.one_ne_zero h1
  · dsimp only [vermaM1Sl2, finSuppVec]
    congr 1
    funext m
    show F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (if m + 1 = 0 then F.one else F.zero) = F.zero
    rw [if_neg (Nat.succ_ne_zero m), f_mul_zero]
  · dsimp only [vermaM1Sl2, finSuppVec]
    congr 1
    funext m
    match m with
    | 0 =>
        show F.mul (F.neg (F.add F.zero F.one)) (if 0 = 0 then F.one else F.zero) =
          F.mul (F.neg F.one) (if 0 = 0 then F.one else F.zero)
        rw [F.zero_add]
    | k + 1 =>
        show F.mul (F.neg (ofNatF F (2 * (k + 1) + 1))) (if k + 1 = 0 then F.one else F.zero) =
          F.mul (F.neg F.one) (if k + 1 = 0 then F.one else F.zero)
        rw [if_neg (Nat.succ_ne_zero k), f_mul_zero, f_mul_zero]
  · intro n hn
    have h0 : ofNatF F (n + 1) = F.zero := by
      show F.add (ofNatF F n) F.one = F.zero
      rw [← hn, f_neg_add]
    exact ofNatF_ne_zero F (Nat.succ_ne_zero n) h0

/-! ## Section 5: Part 4 — Concrete Witness `fundSl2 F` & `fundWeylS F` -/

private theorem fund_exp_e (F : CharZeroField) (t : F.carrier) (u : (fundVec F).carrier) :
    expTrunc (fundSl2 F).e 2 t u = (F.add u.1 (F.mul t u.2), u.2) := by
  show (F.add (F.add F.zero (F.mul (F.mul F.one (F.inv (F.add F.zero F.one))) u.1))
              (F.mul (F.mul (F.mul F.one t) (F.inv (F.add F.zero F.one))) u.2),
        F.add (F.add F.zero (F.mul (F.mul F.one (F.inv (F.add F.zero F.one))) u.2))
              (F.mul (F.mul (F.mul F.one t) (F.inv (F.add F.zero F.one))) F.zero)) = _
  rw [F.zero_add, F.zero_add, F.zero_add, f_inv_one, F.one_mul, F.one_mul, F.one_mul,
    F.one_mul, f_mul_one, f_mul_zero, f_add_zero]

private theorem fund_exp_f (F : CharZeroField) (t : F.carrier) (u : (fundVec F).carrier) :
    expTrunc (fundSl2 F).f 2 t u = (u.1, F.add u.2 (F.mul t u.1)) := by
  show (F.add (F.add F.zero (F.mul (F.mul F.one (F.inv (F.add F.zero F.one))) u.1))
              (F.mul (F.mul (F.mul F.one t) (F.inv (F.add F.zero F.one))) F.zero),
        F.add (F.add F.zero (F.mul (F.mul F.one (F.inv (F.add F.zero F.one))) u.2))
              (F.mul (F.mul (F.mul F.one t) (F.inv (F.add F.zero F.one))) u.1)) = _
  rw [F.zero_add, F.zero_add, F.zero_add, f_inv_one, F.one_mul, F.one_mul, F.one_mul,
    F.one_mul, f_mul_one, f_mul_zero, f_add_zero]

private theorem fundWeylS_formula (F : CharZeroField) (u : (fundVec F).carrier) :
    fundWeylS F u = (u.2, F.neg u.1) := by
  unfold fundWeylS
  rw [fund_exp_e, fund_exp_f, fund_exp_e]
  apply Prod.ext
  · show F.add (F.add u.1 (F.mul F.one u.2))
      (F.mul F.one (F.add u.2 (F.mul (F.neg F.one) (F.add u.1 (F.mul F.one u.2))))) = u.2
    rw [F.one_mul, F.one_mul, f_mul_neg_l, F.one_mul, f_neg_add_dist,
      F.add_comm (F.neg u.1) (F.neg u.2), ← F.add_assoc u.2 (F.neg u.2) (F.neg u.1),
      F.add_neg, F.zero_add, F.add_comm u.1 u.2, F.add_assoc, F.add_neg, f_add_zero]
  · show F.add u.2 (F.mul (F.neg F.one) (F.add u.1 (F.mul F.one u.2))) = F.neg u.1
    rw [F.one_mul, f_mul_neg_l, F.one_mul, f_neg_add_dist,
      F.add_comm (F.neg u.1) (F.neg u.2), ← F.add_assoc, F.add_neg, F.zero_add]

private theorem part4_fund (F : CharZeroField) :
    LocallyNilpotent (fundSl2 F).e ∧
    LocallyNilpotent (fundSl2 F).f ∧
    (∀ u, fundWeylS F (fundWeylS F u) = (fundVec F).neg u) ∧
    (∀ u, fundWeylS F ((fundSl2 F).e.toFun u) = (fundVec F).neg ((fundSl2 F).f.toFun (fundWeylS F u))) ∧
    (∀ u, fundWeylS F ((fundSl2 F).f.toFun u) = (fundVec F).neg ((fundSl2 F).e.toFun (fundWeylS F u))) ∧
    (∀ u, fundWeylS F ((fundSl2 F).h.toFun u) = (fundVec F).neg ((fundSl2 F).h.toFun (fundWeylS F u))) := by
  refine ⟨fun u => ⟨2, rfl⟩, fun u => ⟨2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro u; rw [fundWeylS_formula, fundWeylS_formula]; rfl
  · intro u
    rw [fundWeylS_formula, fundWeylS_formula]
    exact Prod.ext (f_neg_zero F).symm rfl
  · intro u
    rw [fundWeylS_formula, fundWeylS_formula]
    exact Prod.ext (f_neg_neg F u.1).symm rfl
  · intro u
    rw [fundWeylS_formula, fundWeylS_formula]
    exact Prod.ext rfl (f_neg_neg F (F.neg u.1)).symm

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_344383.main :=
  ⟨fun F V T v =>
     ⟨fun N M t hN hM => expTrunc_indep T v N M t hN hM,
      fun N hN1 hN =>
        ⟨expTrunc_zero T v N hN1,
         fun s t => expTrunc_add T v N hN s t,
         fun t => by rw [expTrunc_add T v N hN (F.neg t) t, f_neg_add, expTrunc_zero T v N hN1]⟩,
      fun N hN2 _ => expTrunc_diff T v N hN2⟩,
   fun _ _ R v lam hv he hh ⟨N, hN⟩ => sl2_weight_integral R v lam hv he hh N hN,
   fun _ _ A v lam k hv he0 he1 hh0 hc hf0 hf1 =>
     affine_level_quantization A v lam k hv he0 he1 hh0 hc hf0 hf1,
   fun F => part3_verma F,
   ⟨fun F => part4_fund F, ratField.one_ne_zero⟩⟩
