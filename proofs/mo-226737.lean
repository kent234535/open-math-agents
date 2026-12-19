import OMAStatements.S_mo_226737
import Mathlib.Init

/-!
# Proof of `mo-226737`: Riemann–Roch over Dedekind Domains & Base Change for Modular Forms

Constructive proof (pure `Mathlib.Init`, axioms `[propext, Quot.sound]` only — zero `Classical.choice`)
of all four parts of `OMA.S_mo_226737.main`:
1. Cohomology and base change for 2-term complexes over any commutative ring `R`.
2. Constructive Nakayama's Lemma and global vanishing over `Z[1/n]`.
3. Kodaira–Spencer degree bound and end-to-end Katz Theorem 1.7.1 over `Z[1/n]`.
4. Sharpness counterexample on `Z --(*p)--> Z` with `K = Z/pZ` (`p >= 2`).
-/

namespace OMA.P_mo_226737

open OMA.S_mo_226737

/-! ### Basic Ring and Module Lemmas -/

private theorem ring_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_add_mul (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.mul_add a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private theorem ring_mul_neg (R : CommRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h := R.mul_add a (R.neg b) b
  rw [R.add_left_neg, ring_mul_zero] at h
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h.symm
  rw [R.zero_add, R.add_assoc, ring_add_right_neg, ring_add_zero] at h2
  exact h2

private theorem ring_neg_mul (R : CommRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem ring_neg_neg (R : CommRing) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h := R.add_left_neg (R.neg a)
  have h2 := congrArg (fun z => R.add z a) h
  rw [R.zero_add, R.add_assoc, R.add_left_neg, ring_add_zero] at h2
  exact h2

private theorem ring_neg_add (R : CommRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have hsum : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    calc
      R.add (R.add a b) (R.add (R.neg a) (R.neg b))
          = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
      _ = R.add a (R.add (R.add b (R.neg a)) (R.neg b)) := congrArg (R.add a) (R.add_assoc _ _ _).symm
      _ = R.add a (R.add (R.add (R.neg a) b) (R.neg b)) := by rw [R.add_comm b (R.neg a)]
      _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by rw [R.add_assoc]
      _ = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := (R.add_assoc _ _ _).symm
      _ = R.zero := by rw [ring_add_right_neg, ring_add_right_neg, R.zero_add]
  have hc := congrArg (R.add (R.neg (R.add a b))) hsum
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, ring_add_zero] at hc
  exact hc.symm

private theorem mod_add_zero {R : CommRing} (M : RMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_neg_zero {R : CommRing} (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [mod_add_zero] at h
  exact h

private theorem mod_neg_add {R : CommRing} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have hsum : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    calc
      M.add (M.add x y) (M.add (M.neg x) (M.neg y))
          = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := M.add_assoc _ _ _
      _ = M.add x (M.add (M.add y (M.neg x)) (M.neg y)) := congrArg (M.add x) (M.add_assoc _ _ _).symm
      _ = M.add x (M.add (M.add (M.neg x) y) (M.neg y)) := by rw [M.add_comm y (M.neg x)]
      _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := by rw [M.add_assoc]
      _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := (M.add_assoc _ _ _).symm
      _ = M.zero := by rw [mod_add_right_neg, mod_add_right_neg, M.zero_add]
  have hc := congrArg (M.add (M.neg (M.add x y))) hsum
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, mod_add_zero] at hc
  exact hc.symm

private theorem mod_smul_zero {R : CommRing} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem mod_zero_smul {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h := M.add_smul R.zero R.zero x
  rw [R.zero_add] at h
  have h2 := congrArg (M.add (M.neg (M.smul R.zero x))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem mod_smul_neg {R : CommRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  have h := M.smul_add r (M.neg x) x
  rw [M.add_left_neg, mod_smul_zero] at h
  have h2 := congrArg (fun z => M.add z (M.neg (M.smul r x))) h.symm
  rw [M.zero_add, M.add_assoc, mod_add_right_neg, mod_add_zero] at h2
  exact h2

private theorem mod_neg_smul {R : CommRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  have h := M.add_smul (R.neg r) r x
  rw [R.add_left_neg, mod_zero_smul] at h
  have h2 := congrArg (fun z => M.add z (M.neg (M.smul r x))) h.symm
  rw [M.zero_add, M.add_assoc, mod_add_right_neg, mod_add_zero] at h2
  exact h2

private theorem rlin_map_zero {R : CommRing} {M N : RMod R} (f : RLin M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

private theorem rlin_map_neg {R : CommRing} {M N : RMod R} (f : RLin M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h := f.map_add (M.neg x) x
  rw [M.add_left_neg, rlin_map_zero] at h
  have h2 := congrArg (fun z => N.add z (N.neg (f.toFun x))) h.symm
  rw [N.zero_add, N.add_assoc, mod_add_right_neg, mod_add_zero] at h2
  exact h2

private theorem rlin_map_sub {R : CommRing} {M N : RMod R} (f : RLin M N) (x y : M.Carrier) :
    f.toFun (rSub M x y) = rSub N (f.toFun x) (f.toFun y) := by
  unfold rSub
  rw [f.map_add, rlin_map_neg]

private theorem mod_sub_eq_zero_iff {R : CommRing} (M : RMod R) (a b : M.Carrier) :
    rSub M a b = M.zero → a = b := by
  intro h
  unfold rSub at h
  have h2 := congrArg (fun z => M.add z b) h
  rw [M.zero_add, M.add_assoc, M.add_left_neg, mod_add_zero] at h2
  exact h2

private theorem tensor_pure_zero_right {R : CommRing} (K M : RMod R) (k : K.Carrier) :
    tensorPure K M k M.zero = (tensorMod R K M).zero := by
  have h : (tensorMod R K M).add (tensorPure K M k M.zero) (tensorPure K M k M.zero) =
      tensorPure K M k M.zero := by
    have h1 : tensorPure K M k (M.add M.zero M.zero) =
        (tensorMod R K M).add (tensorPure K M k M.zero) (tensorPure K M k M.zero) :=
      Quot.sound (.pure_add_right k M.zero M.zero)
    rw [M.zero_add] at h1
    exact h1.symm
  have h2 := congrArg ((tensorMod R K M).add ((tensorMod R K M).neg (tensorPure K M k M.zero))) h
  rw [← (tensorMod R K M).add_assoc, (tensorMod R K M).add_left_neg, (tensorMod R K M).zero_add] at h2
  exact h2

private theorem tensor_pure_neg_right {R : CommRing} (K M : RMod R) (k : K.Carrier) (m : M.Carrier) :
    tensorPure K M k (M.neg m) = (tensorMod R K M).neg (tensorPure K M k m) := by
  have hsum : (tensorMod R K M).add (tensorPure K M k (M.neg m)) (tensorPure K M k m) =
      (tensorMod R K M).zero := by
    have h1 : (tensorMod R K M).add (tensorPure K M k (M.neg m)) (tensorPure K M k m) =
        tensorPure K M k (M.add (M.neg m) m) := (Quot.sound (.pure_add_right k (M.neg m) m)).symm
    rw [h1, M.add_left_neg, tensor_pure_zero_right]
  have h2 := congrArg (fun z => (tensorMod R K M).add z ((tensorMod R K M).neg (tensorPure K M k m))) hsum
  rw [(tensorMod R K M).zero_add, (tensorMod R K M).add_assoc, mod_add_right_neg, mod_add_zero] at h2
  exact h2

private theorem tensor_pure_zero_left {R : CommRing} (K M : RMod R) (m : M.Carrier) :
    tensorPure K M K.zero m = (tensorMod R K M).zero := by
  have h : (tensorMod R K M).add (tensorPure K M K.zero m) (tensorPure K M K.zero m) =
      tensorPure K M K.zero m := by
    have h1 : tensorPure K M (K.add K.zero K.zero) m =
        (tensorMod R K M).add (tensorPure K M K.zero m) (tensorPure K M K.zero m) :=
      Quot.sound (.pure_add_left K.zero K.zero m)
    rw [K.zero_add] at h1
    exact h1.symm
  have h2 := congrArg ((tensorMod R K M).add ((tensorMod R K M).neg (tensorPure K M K.zero m))) h
  rw [← (tensorMod R K M).add_assoc, (tensorMod R K M).add_left_neg, (tensorMod R K M).zero_add] at h2
  exact h2

private theorem h1Rel_refl {R : CommRing} (C : TwoTermCpx R) (y : C.C1.Carrier) :
    H1Rel C y y :=
  ⟨C.C0.zero, by
    unfold rSub
    rw [mod_add_right_neg, rlin_map_zero]⟩

private theorem h1Rel_symm {R : CommRing} (C : TwoTermCpx R) {a b : C.C1.Carrier}
    (h : H1Rel C a b) : H1Rel C b a := by
  rcases h with ⟨x, hx⟩
  refine ⟨C.C0.neg x, ?_⟩
  rw [rlin_map_neg, ← hx]
  unfold rSub
  rw [mod_neg_add]
  have hnn : C.C1.neg (C.C1.neg b) = b := by
    have h1 := C.C1.add_left_neg (C.C1.neg b)
    have h2 := congrArg (fun z => C.C1.add z b) h1
    rw [C.C1.zero_add, C.C1.add_assoc, C.C1.add_left_neg, mod_add_zero] at h2
    exact h2
  rw [hnn, C.C1.add_comm]

private theorem h1Rel_trans {R : CommRing} (C : TwoTermCpx R) {a b c : C.C1.Carrier}
    (h1 : H1Rel C a b) (h2 : H1Rel C b c) : H1Rel C a c := by
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  refine ⟨C.C0.add x1 x2, ?_⟩
  rw [C.d.map_add, ← hx1, ← hx2]
  unfold rSub
  calc
    C.C1.add a (C.C1.neg c)
        = C.C1.add a (C.C1.add C.C1.zero (C.C1.neg c)) := by rw [C.C1.zero_add]
    _ = C.C1.add a (C.C1.add (C.C1.add (C.C1.neg b) b) (C.C1.neg c)) := by rw [C.C1.add_left_neg]
    _ = C.C1.add (C.C1.add a (C.C1.neg b)) (C.C1.add b (C.C1.neg c)) := by
          rw [C.C1.add_assoc (C.C1.neg b) b (C.C1.neg c), ← C.C1.add_assoc a (C.C1.neg b)]

private theorem h1Quot_exact {R : CommRing} (C : TwoTermCpx R) {a b : C.C1.Carrier}
    (h : Quot.mk (H1Rel C) a = Quot.mk (H1Rel C) b) : H1Rel C a b := by
  let P : Quot (H1Rel C) → Prop :=
    Quot.lift (fun z => H1Rel C a z) (fun z1 z2 hz =>
      propext ⟨fun h1 => h1Rel_trans C h1 hz, fun h2 => h1Rel_trans C h2 (h1Rel_symm C hz)⟩)
  have hp : P (Quot.mk (H1Rel C) a) := h1Rel_refl C a
  rw [h] at hp
  exact hp

/-! ### Part 1: Cohomology & Base Change for 2-Term Complexes -/

private def h1QuotMap {R : CommRing} (C : TwoTermCpx R) : RLin C.C1 (h1Mod C) where
  toFun := Quot.mk (H1Rel C)
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private theorem tensor_h1Quot_comp_d {R : CommRing} (C : TwoTermCpx R) (K : RMod R)
    (x : (tensorMod R K C.C0).Carrier) :
    (tensorMap K (h1QuotMap C)).toFun ((tensorMap K C.d).toFun x) = (tensorMod R K (h1Mod C)).zero := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | zero => rfl
  | pure k c0 =>
    change tensorPure K (h1Mod C) k (Quot.mk (H1Rel C) (C.d.toFun c0)) = (tensorMod R K (h1Mod C)).zero
    have hq : Quot.mk (H1Rel C) (C.d.toFun c0) = (h1Mod C).zero := by
      apply Quot.sound
      refine ⟨c0, ?_⟩
      unfold rSub
      rw [mod_neg_zero, mod_add_zero]
    rw [hq, tensor_pure_zero_right]
  | add t1 t2 ih1 ih2 =>
    change (tensorMod R K (h1Mod C)).add
      ((tensorMap K (h1QuotMap C)).toFun ((tensorMap K C.d).toFun (Quot.mk (TensorEq K C.C0) t1)))
      ((tensorMap K (h1QuotMap C)).toFun ((tensorMap K C.d).toFun (Quot.mk (TensorEq K C.C0) t2))) =
      (tensorMod R K (h1Mod C)).zero
    rw [ih1, ih2, (tensorMod R K (h1Mod C)).zero_add]
  | neg t ih =>
    change (tensorMod R K (h1Mod C)).neg
      ((tensorMap K (h1QuotMap C)).toFun ((tensorMap K C.d).toFun (Quot.mk (TensorEq K C.C0) t))) =
      (tensorMod R K (h1Mod C)).zero
    rw [ih, mod_neg_zero]

private def h1BaseChangeInv (R : CommRing) (C : TwoTermCpx R) (K : RMod R) :
    (h1Mod (baseChangeCpx R C K)).Carrier → (tensorMod R K (h1Mod C)).Carrier :=
  Quot.lift (tensorMap K (h1QuotMap C)).toFun (fun a b hab => by
    rcases hab with ⟨x, hx⟩
    have hdiff : rSub (tensorMod R K (h1Mod C))
        ((tensorMap K (h1QuotMap C)).toFun a) ((tensorMap K (h1QuotMap C)).toFun b) =
        (tensorMod R K (h1Mod C)).zero := by
      have hx' : rSub (tensorMod R K C.C1) a b = (tensorMap K C.d).toFun x := hx
      rw [← rlin_map_sub (tensorMap K (h1QuotMap C)) a b, hx']
      exact tensor_h1Quot_comp_d C K x
    exact mod_sub_eq_zero_iff (tensorMod R K (h1Mod C)) _ _ hdiff)

private theorem h1BaseChange_left_inv (R : CommRing) (C : TwoTermCpx R) (K : RMod R)
    (t : (tensorMod R K (h1Mod C)).Carrier) :
    h1BaseChangeInv R C K ((h1BaseChangeMap R C K).toFun t) = t := by
  induction t using Quot.ind with | _ u =>
  induction u with
  | zero => rfl
  | pure k q =>
    induction q using Quot.ind with | _ y => rfl
  | add u1 u2 ih1 ih2 =>
    have h1 : h1BaseChangeInv R C K (h1BaseChangeAux R C K u1) = Quot.mk (TensorEq K (h1Mod C)) u1 := ih1
    have h2 : h1BaseChangeInv R C K (h1BaseChangeAux R C K u2) = Quot.mk (TensorEq K (h1Mod C)) u2 := ih2
    change h1BaseChangeInv R C K
      ((h1Mod (baseChangeCpx R C K)).add (h1BaseChangeAux R C K u1) (h1BaseChangeAux R C K u2)) =
      (tensorMod R K (h1Mod C)).add (Quot.mk (TensorEq K (h1Mod C)) u1) (Quot.mk (TensorEq K (h1Mod C)) u2)
    have hadd : ∀ p q : (h1Mod (baseChangeCpx R C K)).Carrier,
        h1BaseChangeInv R C K ((h1Mod (baseChangeCpx R C K)).add p q) =
        (tensorMod R K (h1Mod C)).add (h1BaseChangeInv R C K p) (h1BaseChangeInv R C K q) := by
      intro p q
      induction p using Quot.ind with | _ a =>
      induction q using Quot.ind with | _ b =>
      exact (tensorMap K (h1QuotMap C)).map_add a b
    rw [hadd, h1, h2]
  | neg u ih =>
    have h1 : h1BaseChangeInv R C K (h1BaseChangeAux R C K u) = Quot.mk (TensorEq K (h1Mod C)) u := ih
    change h1BaseChangeInv R C K ((h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K u)) =
      (tensorMod R K (h1Mod C)).neg (Quot.mk (TensorEq K (h1Mod C)) u)
    have hneg : ∀ p : (h1Mod (baseChangeCpx R C K)).Carrier,
        h1BaseChangeInv R C K ((h1Mod (baseChangeCpx R C K)).neg p) =
        (tensorMod R K (h1Mod C)).neg (h1BaseChangeInv R C K p) := by
      intro p
      induction p using Quot.ind with | _ a =>
      exact rlin_map_neg (tensorMap K (h1QuotMap C)) a
    rw [hneg, h1]

private theorem h1BaseChange_right_inv (R : CommRing) (C : TwoTermCpx R) (K : RMod R)
    (y : (h1Mod (baseChangeCpx R C K)).Carrier) :
    (h1BaseChangeMap R C K).toFun (h1BaseChangeInv R C K y) = y := by
  induction y using Quot.ind with | _ z =>
  induction z using Quot.ind with | _ u =>
  induction u with
  | zero => rfl
  | pure k c1 => rfl
  | add u1 u2 ih1 ih2 =>
    have h1 : (h1BaseChangeMap R C K).toFun
        ((tensorMap K (h1QuotMap C)).toFun (Quot.mk (TensorEq K C.C1) u1)) =
        Quot.mk (H1Rel (baseChangeCpx R C K)) (Quot.mk (TensorEq K C.C1) u1) := ih1
    have h2 : (h1BaseChangeMap R C K).toFun
        ((tensorMap K (h1QuotMap C)).toFun (Quot.mk (TensorEq K C.C1) u2)) =
        Quot.mk (H1Rel (baseChangeCpx R C K)) (Quot.mk (TensorEq K C.C1) u2) := ih2
    change (h1Mod (baseChangeCpx R C K)).add
        ((h1BaseChangeMap R C K).toFun ((tensorMap K (h1QuotMap C)).toFun (Quot.mk (TensorEq K C.C1) u1)))
        ((h1BaseChangeMap R C K).toFun ((tensorMap K (h1QuotMap C)).toFun (Quot.mk (TensorEq K C.C1) u2))) =
        (h1Mod (baseChangeCpx R C K)).add
        (Quot.mk (H1Rel (baseChangeCpx R C K)) (Quot.mk (TensorEq K C.C1) u1))
        (Quot.mk (H1Rel (baseChangeCpx R C K)) (Quot.mk (TensorEq K C.C1) u2))
    rw [h1, h2]
  | neg u ih =>
    have h1 : (h1BaseChangeMap R C K).toFun
        ((tensorMap K (h1QuotMap C)).toFun (Quot.mk (TensorEq K C.C1) u)) =
        Quot.mk (H1Rel (baseChangeCpx R C K)) (Quot.mk (TensorEq K C.C1) u) := ih
    change (h1Mod (baseChangeCpx R C K)).neg
        ((h1BaseChangeMap R C K).toFun ((tensorMap K (h1QuotMap C)).toFun (Quot.mk (TensorEq K C.C1) u))) =
        (h1Mod (baseChangeCpx R C K)).neg
        (Quot.mk (H1Rel (baseChangeCpx R C K)) (Quot.mk (TensorEq K C.C1) u))
    rw [h1]

private theorem h1BaseChange_bijective (R : CommRing) (C : TwoTermCpx R) (K : RMod R) :
    IsBijective (h1BaseChangeMap R C K) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg (h1BaseChangeInv R C K) hxy
    rw [h1BaseChange_left_inv, h1BaseChange_left_inv] at h
    exact h
  · intro y
    exact ⟨h1BaseChangeInv R C K y, h1BaseChange_right_inv R C K y⟩

private theorem tensor_eq_zero_of_right_zero {R : CommRing} (K M : RMod R)
    (hM : ∀ m : M.Carrier, m = M.zero) (t : (tensorMod R K M).Carrier) :
    t = (tensorMod R K M).zero := by
  induction t using Quot.ind with | _ u =>
  induction u with
  | zero => rfl
  | pure k m =>
    change tensorPure K M k m = (tensorMod R K M).zero
    rw [hM m, tensor_pure_zero_right]
  | add u1 u2 ih1 ih2 =>
    change (tensorMod R K M).add (Quot.mk (TensorEq K M) u1) (Quot.mk (TensorEq K M) u2) =
      (tensorMod R K M).zero
    rw [ih1, ih2, (tensorMod R K M).zero_add]
  | neg u ih =>
    change (tensorMod R K M).neg (Quot.mk (TensorEq K M) u) = (tensorMod R K M).zero
    rw [ih, mod_neg_zero]

private def h0Retract {R : CommRing} (C : TwoTermCpx R) (s : RLin C.C1 C.C0)
    (hs : ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y) : RLin C.C0 (h0Mod C) where
  toFun := fun x =>
    ⟨rSub C.C0 x (s.toFun (C.d.toFun x)), by
      rw [rlin_map_sub, hs]
      unfold rSub
      exact mod_add_right_neg C.C1 (C.d.toFun x)⟩
  map_add := fun x y => by
    apply Subtype.ext
    change rSub C.C0 (C.C0.add x y) (s.toFun (C.d.toFun (C.C0.add x y))) =
      C.C0.add (rSub C.C0 x (s.toFun (C.d.toFun x))) (rSub C.C0 y (s.toFun (C.d.toFun y)))
    unfold rSub
    rw [C.d.map_add, s.map_add, mod_neg_add]
    calc
      C.C0.add (C.C0.add x y) (C.C0.add (C.C0.neg (s.toFun (C.d.toFun x))) (C.C0.neg (s.toFun (C.d.toFun y))))
          = C.C0.add x (C.C0.add y (C.C0.add (C.C0.neg (s.toFun (C.d.toFun x))) (C.C0.neg (s.toFun (C.d.toFun y))))) :=
            C.C0.add_assoc _ _ _
      _ = C.C0.add x (C.C0.add (C.C0.add y (C.C0.neg (s.toFun (C.d.toFun x)))) (C.C0.neg (s.toFun (C.d.toFun y)))) :=
            congrArg (C.C0.add x) (C.C0.add_assoc _ _ _).symm
      _ = C.C0.add x (C.C0.add (C.C0.add (C.C0.neg (s.toFun (C.d.toFun x))) y) (C.C0.neg (s.toFun (C.d.toFun y)))) := by
            rw [C.C0.add_comm y]
      _ = C.C0.add x (C.C0.add (C.C0.neg (s.toFun (C.d.toFun x))) (C.C0.add y (C.C0.neg (s.toFun (C.d.toFun y))))) := by
            rw [C.C0.add_assoc]
      _ = C.C0.add (C.C0.add x (C.C0.neg (s.toFun (C.d.toFun x)))) (C.C0.add y (C.C0.neg (s.toFun (C.d.toFun y)))) :=
            (C.C0.add_assoc _ _ _).symm
  map_smul := fun r x => by
    apply Subtype.ext
    change rSub C.C0 (C.C0.smul r x) (s.toFun (C.d.toFun (C.C0.smul r x))) =
      C.C0.smul r (rSub C.C0 x (s.toFun (C.d.toFun x)))
    unfold rSub
    rw [C.d.map_smul, s.map_smul, C.C0.smul_add, mod_smul_neg]

private theorem h0Retract_incl {R : CommRing} (C : TwoTermCpx R) (s : RLin C.C1 C.C0)
    (hs : ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y) (x : (h0Mod C).Carrier) :
    (h0Retract C s hs).toFun ((h0Incl C).toFun x) = x := by
  apply Subtype.ext
  change rSub C.C0 x.1 (s.toFun (C.d.toFun x.1)) = x.1
  unfold rSub
  rw [x.2, rlin_map_zero, mod_neg_zero, mod_add_zero]

private theorem tensor_incl_retract {R : CommRing} (C : TwoTermCpx R) (K : RMod R)
    (s : RLin C.C1 C.C0) (hs : ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y)
    (u : (tensorMod R K C.C0).Carrier) :
    (tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun u) =
      rSub (tensorMod R K C.C0) u ((tensorMap K s).toFun ((tensorMap K C.d).toFun u)) := by
  induction u using Quot.ind with | _ t =>
  induction t with
  | zero =>
    change (tensorMod R K C.C0).zero = rSub (tensorMod R K C.C0) (tensorMod R K C.C0).zero (tensorMod R K C.C0).zero
    unfold rSub
    rw [mod_neg_zero, (tensorMod R K C.C0).zero_add]
  | pure k x =>
    change tensorPure K C.C0 k (rSub C.C0 x (s.toFun (C.d.toFun x))) =
      rSub (tensorMod R K C.C0) (tensorPure K C.C0 k x) (tensorPure K C.C0 k (s.toFun (C.d.toFun x)))
    unfold rSub
    have h1 : tensorPure K C.C0 k (C.C0.add x (C.C0.neg (s.toFun (C.d.toFun x)))) =
        (tensorMod R K C.C0).add (tensorPure K C.C0 k x)
          (tensorPure K C.C0 k (C.C0.neg (s.toFun (C.d.toFun x)))) :=
      Quot.sound (.pure_add_right k x (C.C0.neg (s.toFun (C.d.toFun x))))
    rw [h1, tensor_pure_neg_right]
  | add t1 t2 ih1 ih2 =>
    let M := tensorMod R K C.C0
    let x1 : M.Carrier := Quot.mk (TensorEq K C.C0) t1
    let x2 : M.Carrier := Quot.mk (TensorEq K C.C0) t2
    let y1 : M.Carrier := (tensorMap K s).toFun ((tensorMap K C.d).toFun x1)
    let y2 : M.Carrier := (tensorMap K s).toFun ((tensorMap K C.d).toFun x2)
    have h1 : (tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun x1) = rSub M x1 y1 := ih1
    have h2 : (tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun x2) = rSub M x2 y2 := ih2
    change M.add
      ((tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun x1))
      ((tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun x2)) =
      rSub M (M.add x1 x2) (M.add y1 y2)
    rw [h1, h2]
    unfold rSub
    rw [mod_neg_add]
    calc
      M.add (M.add x1 (M.neg y1)) (M.add x2 (M.neg y2))
          = M.add x1 (M.add (M.neg y1) (M.add x2 (M.neg y2))) := M.add_assoc _ _ _
      _ = M.add x1 (M.add (M.add (M.neg y1) x2) (M.neg y2)) := congrArg (M.add x1) (M.add_assoc _ _ _).symm
      _ = M.add x1 (M.add (M.add x2 (M.neg y1)) (M.neg y2)) := by rw [M.add_comm (M.neg y1) x2]
      _ = M.add x1 (M.add x2 (M.add (M.neg y1) (M.neg y2))) := congrArg (M.add x1) (M.add_assoc _ _ _)
      _ = M.add (M.add x1 x2) (M.add (M.neg y1) (M.neg y2)) := (M.add_assoc _ _ _).symm
  | neg t ih =>
    let M := tensorMod R K C.C0
    let x : M.Carrier := Quot.mk (TensorEq K C.C0) t
    let y : M.Carrier := (tensorMap K s).toFun ((tensorMap K C.d).toFun x)
    have h1 : (tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun x) = rSub M x y := ih
    change M.neg ((tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun x)) =
      rSub M (M.neg x) (M.neg y)
    rw [h1]
    unfold rSub
    exact mod_neg_add M x (M.neg y)

private theorem split_base_change (R : CommRing) (C : TwoTermCpx R) (K : RMod R)
    (hh1 : ∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero)
    (hsec : ∃ s : RLin C.C1 C.C0, ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y) :
    (∀ y : (h1Mod (baseChangeCpx R C K)).Carrier, y = (h1Mod (baseChangeCpx R C K)).zero) ∧
    IsBijective (h0BaseChangeMap R C K) := by
  refine ⟨?_, ?_⟩
  · intro y
    have hbij := h1BaseChange_bijective R C K
    rcases hbij.2 y with ⟨t, ht⟩
    rw [← ht, tensor_eq_zero_of_right_zero K (h1Mod C) hh1 t]
    exact rlin_map_zero (h1BaseChangeMap R C K)
  · rcases hsec with ⟨s, hs⟩
    let inv : (h0Mod (baseChangeCpx R C K)).Carrier → (tensorMod R K (h0Mod C)).Carrier :=
      fun z => (tensorMap K (h0Retract C s hs)).toFun z.1
    have hleft : ∀ t : (tensorMod R K (h0Mod C)).Carrier,
        inv ((h0BaseChangeMap R C K).toFun t) = t := by
      intro t
      induction t using Quot.ind with | _ u =>
      induction u with
      | zero => rfl
      | pure k x =>
        change tensorPure K (h0Mod C) k ((h0Retract C s hs).toFun ((h0Incl C).toFun x)) =
          tensorPure K (h0Mod C) k x
        rw [h0Retract_incl]
      | add u1 u2 ih1 ih2 =>
        have h1 : (tensorMap K (h0Retract C s hs)).toFun
            ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u1)) =
            Quot.mk (TensorEq K (h0Mod C)) u1 := ih1
        have h2 : (tensorMap K (h0Retract C s hs)).toFun
            ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u2)) =
            Quot.mk (TensorEq K (h0Mod C)) u2 := ih2
        change (tensorMod R K (h0Mod C)).add
            ((tensorMap K (h0Retract C s hs)).toFun
              ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u1)))
            ((tensorMap K (h0Retract C s hs)).toFun
              ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u2))) =
            (tensorMod R K (h0Mod C)).add
              (Quot.mk (TensorEq K (h0Mod C)) u1) (Quot.mk (TensorEq K (h0Mod C)) u2)
        rw [h1, h2]
      | neg u ih =>
        have h1 : (tensorMap K (h0Retract C s hs)).toFun
            ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u)) =
            Quot.mk (TensorEq K (h0Mod C)) u := ih
        change (tensorMod R K (h0Mod C)).neg
            ((tensorMap K (h0Retract C s hs)).toFun
              ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u))) =
            (tensorMod R K (h0Mod C)).neg (Quot.mk (TensorEq K (h0Mod C)) u)
        rw [h1]
    have hright : ∀ z : (h0Mod (baseChangeCpx R C K)).Carrier,
        (h0BaseChangeMap R C K).toFun (inv z) = z := by
      intro z
      apply Subtype.ext
      let z1 : (tensorMod R K C.C0).Carrier := z.1
      change (tensorMap K (h0Incl C)).toFun ((tensorMap K (h0Retract C s hs)).toFun z1) = z1
      rw [tensor_incl_retract C K s hs z1]
      unfold rSub
      have hz : (tensorMap K C.d).toFun z1 = (tensorMod R K C.C1).zero := z.2
      rw [hz, rlin_map_zero, mod_neg_zero, mod_add_zero]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h := congrArg inv hxy
      rw [hleft, hleft] at h
      exact h
    · intro z
      exact ⟨inv z, hright z⟩

/-! ### Part 2: Constructive Nakayama's Lemma & Global Vanishing over $\mathbb{Z}[1/n]$ -/

private theorem linComb_append {R : CommRing} (M : RMod R)
    (l1 l2 : List (R.Carrier × M.Carrier)) :
    linComb M (l1 ++ l2) = M.add (linComb M l1) (linComb M l2) := by
  induction l1 with
  | nil =>
    dsimp only [List.nil_append, linComb]
    rw [M.zero_add]
  | cons hd tl ih =>
    dsimp only [List.cons_append, linComb]
    rw [ih, M.add_assoc]

private theorem linComb_scale {R : CommRing} (M : RMod R) (r : R.Carrier)
    (l : List (R.Carrier × M.Carrier)) :
    M.smul r (linComb M l) = linComb M (l.map (fun p => (R.mul r p.1, p.2))) := by
  induction l with
  | nil =>
    dsimp only [List.map, linComb]
    exact mod_smul_zero M r
  | cons hd tl ih =>
    dsimp only [List.map, linComb]
    rw [M.smul_add, ih, M.mul_smul]

private theorem linComb_zero_of_ann {R : CommRing} (M : RMod R) (r : R.Carrier)
    (l : List (R.Carrier × M.Carrier)) (h : ∀ p ∈ l, M.smul r p.2 = M.zero) :
    M.smul r (linComb M l) = M.zero := by
  induction l with
  | nil => exact mod_smul_zero M r
  | cons hd tl ih =>
    dsimp only [linComb]
    rw [M.smul_add]
    have hhd : M.smul r hd.2 = M.zero := h hd (by simp)
    have h1 : M.smul r (M.smul hd.1 hd.2) = M.zero := by
      rw [← M.mul_smul, R.mul_comm, M.mul_smul, hhd, mod_smul_zero]
    have h2 : M.smul r (linComb M tl) = M.zero := ih (fun p hp => h p (by simp [hp]))
    rw [h1, h2, M.zero_add]

private theorem split_head_terms {R : CommRing} (I : Ideal R) (M : RMod R)
    (g0 : M.Carrier) (rest : List M.Carrier) (terms : List (R.Carrier × M.Carrier))
    (ht : ∀ p ∈ terms, I.mem p.1 ∧ p.2 ∈ g0 :: rest) :
    ∃ c : R.Carrier, ∃ restTerms : List (R.Carrier × M.Carrier),
      I.mem c ∧ (∀ p ∈ restTerms, I.mem p.1 ∧ p.2 ∈ rest) ∧
      linComb M terms = M.add (M.smul c g0) (linComb M restTerms) := by
  induction terms with
  | nil =>
    refine ⟨R.zero, [], I.zero_mem, (fun _ hp => by cases hp), ?_⟩
    dsimp only [linComb]
    rw [mod_zero_smul, M.zero_add]
  | cons hd tl ih =>
    have hhd := ht hd (by simp)
    have htl := ih (fun p hp => ht p (by simp [hp]))
    rcases htl with ⟨c, restTerms, hc, hrest, heq⟩
    have hmem : hd.2 = g0 ∨ hd.2 ∈ rest := by
      simpa [List.mem_cons] using hhd.2
    cases hmem with
    | inl hEq =>
      refine ⟨R.add hd.1 c, restTerms, I.add_mem hhd.1 hc, hrest, ?_⟩
      dsimp only [linComb]
      rw [heq, hEq, M.add_smul, M.add_assoc]
    | inr hIn =>
      refine ⟨c, hd :: restTerms, hc, fun p hp => ?_, ?_⟩
      · have hp' : p = hd ∨ p ∈ restTerms := by simpa [List.mem_cons] using hp
        cases hp' with
        | inl hpeq => rw [hpeq]; exact ⟨hhd.1, hIn⟩
        | inr hpin => exact hrest p hpin
      · dsimp only [linComb]
        rw [heq, ← M.add_assoc, M.add_comm (M.smul hd.1 hd.2) (M.smul c g0), M.add_assoc]

private theorem nakayama_list {R : CommRing} (I : Ideal R) (M : RMod R)
    (gs : List M.Carrier)
    (hrep : ∀ g ∈ gs, ∃ terms : List (R.Carrier × M.Carrier),
      (∀ p ∈ terms, I.mem p.1 ∧ p.2 ∈ gs) ∧ linComb M terms = g) :
    ∃ a : R.Carrier, I.mem a ∧
      ∀ g ∈ gs, M.smul (R.add R.one (R.neg a)) g = M.zero := by
  induction gs with
  | nil =>
    exact ⟨R.zero, I.zero_mem, fun _ hg => by cases hg⟩
  | cons g0 rest ih =>
    rcases hrep g0 (by simp) with ⟨t0, ht0, hlin0⟩
    rcases split_head_terms I M g0 rest t0 ht0 with ⟨c0, rt0, hc0, hrt0, hsplit0⟩
    have hg0_eq : M.smul (R.add R.one (R.neg c0)) g0 = linComb M rt0 := by
      rw [M.add_smul, M.one_smul, mod_neg_smul]
      have h1 : g0 = M.add (M.smul c0 g0) (linComb M rt0) := hlin0.symm.trans hsplit0
      have h2 := congrArg (fun z => M.add z (M.neg (M.smul c0 g0))) h1
      rw [M.add_comm (M.smul c0 g0) (linComb M rt0), M.add_assoc, mod_add_right_neg, mod_add_zero] at h2
      exact h2
    have hrep_rest : ∀ g ∈ rest, ∃ terms : List (R.Carrier × M.Carrier),
        (∀ p ∈ terms, I.mem p.1 ∧ p.2 ∈ rest) ∧ linComb M terms = g := by
      intro g hg
      rcases hrep g (by simp [hg]) with ⟨tg, htg, hling⟩
      rcases split_head_terms I M g0 rest tg htg with ⟨cg, rtg, hcg, hrtg, hsplitg⟩
      let u := R.add R.one (R.neg c0)
      let terms1 := rt0.map (fun p => (R.mul cg p.1, p.2))
      let terms2 := rtg.map (fun p => (R.mul u p.1, p.2))
      refine ⟨(c0, g) :: (terms1 ++ terms2), ?_, ?_⟩
      · intro p hp
        have hp1 : p = (c0, g) ∨ p ∈ terms1 ++ terms2 := by simpa [List.mem_cons] using hp
        cases hp1 with
        | inl hpeq => rw [hpeq]; exact ⟨hc0, hg⟩
        | inr hpin =>
          have hp2 : p ∈ terms1 ∨ p ∈ terms2 := List.mem_append.mp hpin
          cases hp2 with
          | inl hp1' =>
            rcases List.mem_map.mp hp1' with ⟨q, hq, hqp⟩
            rw [← hqp]
            exact ⟨I.mul_mem cg (hrt0 q hq).1, (hrt0 q hq).2⟩
          | inr hp2' =>
            rcases List.mem_map.mp hp2' with ⟨q, hq, hqp⟩
            rw [← hqp]
            exact ⟨I.mul_mem u (hrtg q hq).1, (hrtg q hq).2⟩
      · dsimp only [linComb]
        rw [linComb_append, ← linComb_scale M cg rt0, ← linComb_scale M u rtg, ← hg0_eq]
        have hstep : M.add (M.smul cg (M.smul u g0)) (M.smul u (linComb M rtg)) = M.smul u g := by
          have hcomm : M.smul cg (M.smul u g0) = M.smul u (M.smul cg g0) := by
            rw [← M.mul_smul, R.mul_comm, M.mul_smul]
          rw [hcomm, ← M.smul_add, ← hsplitg, hling]
        rw [hstep, M.add_smul, M.one_smul, mod_neg_smul, ← M.add_assoc,
            M.add_comm (M.smul c0 g) g, M.add_assoc, mod_add_right_neg, mod_add_zero]
    rcases ih hrep_rest with ⟨b, hb, hann_rest⟩
    let a := R.add (R.add c0 b) (R.neg (R.mul c0 b))
    have ha_mem : I.mem a := by
      have h1 : I.mem (R.add c0 b) := I.add_mem hc0 hb
      have h2 : I.mem (R.neg (R.mul c0 b)) := by
        have hneg : R.neg (R.mul c0 b) = R.mul (R.neg c0) b := (ring_neg_mul R c0 b).symm
        rw [hneg]
        exact I.mul_mem (R.neg c0) hb
      exact I.add_mem h1 h2
    have hfactor : R.add R.one (R.neg a) = R.mul (R.add R.one (R.neg c0)) (R.add R.one (R.neg b)) := by
      rw [R.mul_add, ring_add_mul, ring_add_mul, R.one_mul, ring_mul_neg, R.one_mul,
          ring_neg_mul, ring_mul_one, ring_mul_neg, ring_neg_mul, ring_neg_neg]
      change R.add R.one (R.neg (R.add (R.add c0 b) (R.neg (R.mul c0 b)))) = _
      rw [ring_neg_add, ring_neg_add, ring_neg_neg]
      rw [← R.add_assoc R.one (R.add (R.neg c0) (R.neg b)) (R.mul c0 b),
          ← R.add_assoc R.one (R.neg c0) (R.neg b),
          R.add_assoc (R.add R.one (R.neg c0)) (R.neg b) (R.mul c0 b)]
    refine ⟨a, ha_mem, ?_⟩
    intro g hg
    have hg' : g = g0 ∨ g ∈ rest := by simpa [List.mem_cons] using hg
    cases hg' with
    | inl hgeq =>
      rw [hgeq, hfactor, R.mul_comm, M.mul_smul, hg0_eq]
      exact linComb_zero_of_ann M (R.add R.one (R.neg b)) rt0 (fun p hp => hann_rest p.2 (hrt0 p hp).2)
    | inr hgin =>
      rw [hfactor, M.mul_smul, hann_rest g hgin, mod_smul_zero]

private theorem nakayama_general (R : CommRing) (I : Ideal R) (M : RMod R)
    (gs : List M.Carrier) (hgen : IsGenBy M gs) (hI : ∀ m : M.Carrier, InIdealMul I M m) :
    ∃ a : R.Carrier, I.mem a ∧ ∀ m : M.Carrier, M.smul (R.add R.one (R.neg a)) m = M.zero := by
  have hexpand : ∀ terms : List (R.Carrier × M.Carrier), (∀ p ∈ terms, I.mem p.1) →
      ∃ out : List (R.Carrier × M.Carrier),
        (∀ p ∈ out, I.mem p.1 ∧ p.2 ∈ gs) ∧ linComb M out = linComb M terms := by
    intro terms hterms
    induction terms with
    | nil => exact ⟨[], (fun _ hp => by cases hp), rfl⟩
    | cons hd tl ih =>
      rcases ih (fun p hp => hterms p (by simp [hp])) with ⟨outTl, houtTl, heqTl⟩
      rcases hgen hd.2 with ⟨gTerms, hgTerms, hlinG⟩
      let scaled := gTerms.map (fun q => (R.mul hd.1 q.1, q.2))
      refine ⟨scaled ++ outTl, ?_, ?_⟩
      · intro p hp
        cases List.mem_append.mp hp with
        | inl hp1 =>
          rcases List.mem_map.mp hp1 with ⟨q, hq, hqp⟩
          rw [← hqp]
          have hhdI : I.mem hd.1 := hterms hd (by simp)
          exact ⟨by rw [R.mul_comm]; exact I.mul_mem q.1 hhdI, hgTerms q hq⟩
        | inr hp2 => exact houtTl p hp2
      · rw [linComb_append, ← linComb_scale M hd.1 gTerms, hlinG, heqTl]
        rfl
  have hrep : ∀ g ∈ gs, ∃ terms : List (R.Carrier × M.Carrier),
      (∀ p ∈ terms, I.mem p.1 ∧ p.2 ∈ gs) ∧ linComb M terms = g := by
    intro g _
    rcases hI g with ⟨t, ht, hlint⟩
    rcases hexpand t ht with ⟨out, hout, heq⟩
    exact ⟨out, hout, heq.trans hlint⟩
  rcases nakayama_list I M gs hrep with ⟨a, ha, hann⟩
  refine ⟨a, ha, ?_⟩
  intro m
  rcases hgen m with ⟨terms, hterms, hlin⟩
  rw [← hlin]
  exact linComb_zero_of_ann M (R.add R.one (R.neg a)) terms (fun p hp => hann p.2 (hterms p hp))

/-! ### Arithmetic & $\mathbb{Z}[1/n]$ Global Vanishing -/

private theorem exists_prime_dvd : ∀ k : Nat, 2 ≤ k → ∃ p : Nat, IsPrimeNat p ∧ p ∣ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let rec findDiv (d : Nat) (hd : 2 ≤ d) (hdk : d ≤ k)
        (hno : ∀ m : Nat, 2 ≤ m → m < d → ¬ (m ∣ k)) :
        ∃ p : Nat, IsPrimeNat p ∧ p ∣ k := by
      by_cases hdvd : d ∣ k
      · by_cases hlt : d < k
        · rcases ih d hlt hd with ⟨p, hp, hpd⟩
          exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩
        · have heq : d = k := by omega
          refine ⟨k, ⟨hk, ?_⟩, Nat.dvd_refl k⟩
          intro m hm
          by_cases hm0 : m = 0
          · rw [hm0] at hm
            rcases hm with ⟨t, ht⟩
            omega
          · by_cases hm1 : m = 1
            · exact Or.inl hm1
            · by_cases hmk : m = k
              · exact Or.inr hmk
              · have hle : m ≤ k := Nat.le_of_dvd (by omega) hm
                exfalso
                exact hno m (by omega) (by omega) hm
      · by_cases hlt : d < k
        · exact findDiv (d + 1) (by omega) (by omega) (fun m hm1 hm2 => by
            by_cases hmd : m = d
            · rw [hmd]; exact hdvd
            · exact hno m hm1 (by omega))
        · exfalso
          have heq : d = k := by omega
          rw [heq] at hdvd
          exact hdvd (Nat.dvd_refl k)
    exact findDiv 2 (by omega) hk (fun m hm1 hm2 => by omega)

private theorem nat_bezout : ∀ b a : Nat,
    ∃ u v : Int, ((Nat.gcd a b : Nat) : Int) = (a : Int) * u + (b : Int) * v := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      rw [Nat.gcd_zero_right, Int.mul_one, Int.mul_zero, Int.add_zero]
    · have hbpos : 0 < b := by omega
      have hmod : a % b < b := Nat.mod_lt a hbpos
      rcases ih (a % b) hmod b with ⟨u, v, huv⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        have hcast : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Int.ofNat h
        rw [Int.natCast_add, Int.natCast_mul] at hcast
        omega
      refine ⟨v, u - ((a / b : Nat) : Int) * v, ?_⟩
      rw [hgcd, huv, hdiv]
      calc
        (b : Int) * u + ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * v
            = (b : Int) * u + ((a : Int) * v - (b : Int) * ((a / b : Nat) : Int) * v) := by
              rw [Int.sub_mul]
        _ = (a : Int) * v + (b : Int) * (u - ((a / b : Nat) : Int) * v) := by
              rw [Int.mul_sub, ← Int.mul_assoc (b : Int)]
              omega

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd_eq1 : Nat.gcd p a = 1 := by
      cases hp.2 (Nat.gcd p a) hgcd_dvd_p with
      | inl h1 => exact h1
      | inr hp' =>
        exfalso
        have : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_right p a
        exact ha this
    rcases nat_bezout a p with ⟨u, v, hbez⟩
    rw [hgcd_eq1] at hbez
    rcases hdvd with ⟨k, hk⟩
    have hb_eq : (b : Int) = (p : Int) * ((b : Int) * u + (k : Int) * v) := by
      have h1 : (b : Int) = (1 : Int) * (b : Int) := (Int.one_mul _).symm
      have h2 : ((1 : Nat) : Int) = (1 : Int) := rfl
      rw [← h2, hbez] at h1
      have hkab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have hcast : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Int.ofNat hk
        simpa [Int.natCast_mul] using hcast
      calc
        (b : Int) = ((p : Int) * u + (a : Int) * v) * (b : Int) := h1
        _ = (p : Int) * u * (b : Int) + (a : Int) * v * (b : Int) := Int.add_mul _ _ _
        _ = (p : Int) * ((b : Int) * u) + ((a : Int) * (b : Int)) * v := by
              have hA : (p : Int) * u * (b : Int) = (p : Int) * ((b : Int) * u) := by
                rw [Int.mul_assoc, Int.mul_comm u (b : Int)]
              have hB : (a : Int) * v * (b : Int) = (a : Int) * (b : Int) * v := by
                rw [Int.mul_assoc, Int.mul_comm v (b : Int), ← Int.mul_assoc]
              rw [hA, hB]
        _ = (p : Int) * ((b : Int) * u) + (p : Int) * ((k : Int) * v) := by
              rw [hkab, Int.mul_assoc]
        _ = (p : Int) * ((b : Int) * u + (k : Int) * v) := (Int.mul_add _ _ _).symm
    have hdiv_int : (p : Int) ∣ (b : Int) := ⟨(b : Int) * u + (k : Int) * v, hb_eq⟩
    exact Int.ofNat_dvd.mp hdiv_int

private theorem prime_dvd_pow {p n e : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ n ^ e) : p ∣ n := by
  induction e with
  | zero =>
    have h1 : n ^ 0 = 1 := Nat.pow_zero n
    rw [h1] at hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at hdvd
    cases prime_dvd_mul hp hdvd with
    | inl h1 => exact ih h1
    | inr h2 => exact h2

private theorem zInvNCast_add (n : Nat) (hn : 1 ≤ n) (a b : Int) :
    zInvNCast n hn (a + b) = (zInvNRing n hn).add (zInvNCast n hn a) (zInvNCast n hn b) := by
  apply Quot.sound
  dsimp only [ZInvNRel]
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [Nat.pow_zero, h1, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]

private theorem zInvNCast_mul (n : Nat) (hn : 1 ≤ n) (a b : Int) :
    zInvNCast n hn (a * b) = (zInvNRing n hn).mul (zInvNCast n hn a) (zInvNCast n hn b) := rfl

private theorem zInvNCast_neg (n : Nat) (hn : 1 ≤ n) (a : Int) :
    zInvNCast n hn (-a) = (zInvNRing n hn).neg (zInvNCast n hn a) := by
  rfl

private theorem ann_not_dvd_prime (n : Nat) (hn : 1 ≤ n)
    (M : RMod (zInvNRing n hn)) (gs : List M.Carrier) (hgen : IsGenBy M gs)
    (p : Nat) (hp : IsPrimeNat p) (hpn : ¬ (p ∣ n))
    (hI : ∀ m : M.Carrier, InIdealMul (primeIdealZInvN n hn p) M m) :
    ∃ e : Nat, 1 ≤ e ∧ ¬ (p ∣ e) ∧ ∀ m : M.Carrier, M.smul (zInvNCast n hn (e : Int)) m = M.zero := by
  rcases nakayama_general (zInvNRing n hn) (primeIdealZInvN n hn p) M gs hgen hI with ⟨a, ha, hann⟩
  rcases ha with ⟨q, hq⟩
  induction q using Quot.ind with | _ qr =>
  rcases qr with ⟨b, k⟩
  let N : Int := ((n ^ k : Nat) : Int) - (p : Int) * b
  have hmul_eq : (zInvNRing n hn).mul (zInvNCast n hn ((n ^ k : Nat) : Int))
      ((zInvNRing n hn).add (zInvNRing n hn).one ((zInvNRing n hn).neg a)) = zInvNCast n hn N := by
    rw [hq]
    apply Quot.sound
    dsimp only [ZInvNRel]
    rw [Nat.pow_zero, Nat.zero_add, Nat.zero_add, Nat.zero_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul, Int.mul_one, Int.mul_one, Int.mul_comm ((n ^ k : Nat) : Int)]
    rfl
  have hN_ann : ∀ m : M.Carrier, M.smul (zInvNCast n hn N) m = M.zero := by
    intro m
    rw [← hmul_eq, M.mul_smul, hann m, mod_smul_zero]
  have hp_not_dvd_N : ¬ ((p : Int) ∣ N) := by
    intro hdvd
    rcases hdvd with ⟨t, ht⟩
    have hnk : ((n ^ k : Nat) : Int) = (p : Int) * (t + b) := by
      rw [Int.mul_add, ← ht]
      dsimp only [N]
      omega
    have hdiv_nat : p ∣ n ^ k := Int.ofNat_dvd.mp ⟨t + b, hnk⟩
    exact hpn (prime_dvd_pow hp hdiv_nat)
  have hN_ne0 : N ≠ 0 := by
    intro h0
    apply hp_not_dvd_N
    rw [h0]
    exact ⟨0, by simp⟩
  let e : Nat := N.natAbs
  have he_pos : 1 ≤ e := by
    have : 0 < N.natAbs := Int.natAbs_pos.mpr hN_ne0
    omega
  have hp_not_dvd_e : ¬ (p ∣ e) := by
    intro hdvd
    apply hp_not_dvd_N
    have h1 : (p : Int) ∣ (e : Int) := Int.ofNat_dvd.mpr hdvd
    rcases Int.natAbs_eq N with hpos | hneg
    · rw [hpos]; exact h1
    · rw [hneg]
      rcases h1 with ⟨t, ht⟩
      exact ⟨-t, by rw [Int.mul_neg, ← ht]⟩
  have he_ann : ∀ m : M.Carrier, M.smul (zInvNCast n hn (e : Int)) m = M.zero := by
    intro m
    rcases Int.natAbs_eq N with hpos | hneg
    · have : (e : Int) = N := hpos.symm
      rw [this]
      exact hN_ann m
    · have : (e : Int) = -N := by omega
      rw [this, zInvNCast_neg, mod_neg_smul, hN_ann m, mod_neg_zero]
  exact ⟨e, he_pos, hp_not_dvd_e, he_ann⟩

private theorem zInvN_global_vanishing (n : Nat) (hn : 1 ≤ n)
    (M : RMod (zInvNRing n hn)) (gs : List M.Carrier) (hgen : IsGenBy M gs)
    (hprimes : ∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
      ∀ m : M.Carrier, InIdealMul (primeIdealZInvN n hn p) M m) :
    ∀ m : M.Carrier, m = M.zero := by
  have hdesc : ∀ d : Nat, 1 ≤ d →
      (∀ m : M.Carrier, M.smul (zInvNCast n hn (d : Int)) m = M.zero) →
      ∀ m : M.Carrier, m = M.zero := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd hann
      by_cases hd1 : d = 1
      · intro m
        have h1 := hann m
        rw [hd1] at h1
        have hone : zInvNCast n hn ((1 : Nat) : Int) = (zInvNRing n hn).one := rfl
        rw [hone, M.one_smul] at h1
        exact h1
      · have hd2 : 2 ≤ d := by omega
        rcases exists_prime_dvd d hd2 with ⟨p, hp, hpd⟩
        by_cases hpn : p ∣ n
        · rcases hpd with ⟨d', hd'⟩
          rcases hpn with ⟨q, hq⟩
          have hd'_pos : 1 ≤ d' := by
            by_cases h0 : d' = 0
            · rw [h0, Nat.mul_zero] at hd'; omega
            · omega
          have hd'_lt : d' < d := by
            have := hp.1
            have : 2 * d' ≤ p * d' := Nat.mul_le_mul_right d' this
            omega
          let qElem : (zInvNRing n hn).Carrier := Quot.mk (ZInvNRel n) ((q : Int), 1)
          have hd'_eq : zInvNCast n hn (d' : Int) =
              (zInvNRing n hn).mul qElem (zInvNCast n hn (d : Int)) := by
            apply Quot.sound
            dsimp only [ZInvNRel]
            rw [Nat.pow_zero, Nat.add_zero, Nat.pow_one]
            have h1 : ((1 : Nat) : Int) = 1 := rfl
            rw [h1, Int.mul_one, hq, hd']
            have hcast : (((p * q : Nat) : Int)) = (p : Int) * (q : Int) := Int.natCast_mul p q
            have hcast2 : (((p * d' : Nat) : Int)) = (p : Int) * (d' : Int) := Int.natCast_mul p d'
            rw [hcast, hcast2]
            rw [Int.mul_comm (d' : Int), Int.mul_assoc, Int.mul_left_comm (p : Int) (q : Int) (d' : Int)]
          have hd'_ann : ∀ m : M.Carrier, M.smul (zInvNCast n hn (d' : Int)) m = M.zero := by
            intro m
            rw [hd'_eq, M.mul_smul, hann m, mod_smul_zero]
          exact ih d' hd'_lt hd'_pos hd'_ann
        · rcases ann_not_dvd_prime n hn M gs hgen p hp hpn (hprimes p hp hpn) with ⟨e, he_pos, hpne, he_ann⟩
          let g := Nat.gcd d e
          have hg_pos : 1 ≤ g := by
            have hne0 : g ≠ 0 := by
              intro h0
              have := Nat.gcd_eq_zero_iff.mp h0
              omega
            omega
          have hg_lt : g < d := by
            have hle : g ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
            have hne : g ≠ d := by
              intro heq
              have hde : d ∣ e := by rw [← heq]; exact Nat.gcd_dvd_right d e
              exact hpne (Nat.dvd_trans hpd hde)
            omega
          rcases nat_bezout e d with ⟨u, v, hbez⟩
          have hg_ann : ∀ m : M.Carrier, M.smul (zInvNCast n hn (g : Int)) m = M.zero := by
            intro m
            have hbez' : (g : Int) = (d : Int) * u + (e : Int) * v := hbez
            rw [hbez', zInvNCast_add, zInvNCast_mul, zInvNCast_mul, M.add_smul,
                (zInvNRing n hn).mul_comm (zInvNCast n hn (d : Int)),
                (zInvNRing n hn).mul_comm (zInvNCast n hn (e : Int)),
                M.mul_smul, M.mul_smul, hann m, he_ann m, mod_smul_zero, mod_smul_zero, M.zero_add]
          exact ih g hg_lt hg_pos hg_ann
  rcases exists_prime_dvd (n + 1) (by omega) with ⟨p0, hp0, hp0_dvd⟩
  have hp0_not_dvd_n : ¬ (p0 ∣ n) := by
    intro hdiv
    rcases hdiv with ⟨a, ha⟩
    rcases hp0_dvd with ⟨b, hb⟩
    have h1 : p0 * b = p0 * a + 1 := by omega
    have h2 : p0 ∣ 1 := ⟨b - a, by
      have : p0 * (b - a) = p0 * b - p0 * a := Nat.mul_sub_left_distrib p0 b a
      omega⟩
    have hle : p0 ≤ 1 := Nat.le_of_dvd (by omega) h2
    have := hp0.1
    omega
  rcases ann_not_dvd_prime n hn M gs hgen p0 hp0 hp0_not_dvd_n (hprimes p0 hp0 hp0_not_dvd_n) with
    ⟨d0, hd0_pos, _, hd0_ann⟩
  exact hdesc d0 hd0_pos hd0_ann

/-! ### Part 3: Kodaira–Spencer Degree Bound & End-to-End Katz Theorem 1.7.1 -/

private theorem kodaira_spencer_degree_bound (g c k : Nat) (hc : 2 ≤ c) (hk : 2 ≤ k) :
    (2 : Int) * (2 * (g : Int) - 2) < (k : Int) * (2 * (g : Int) - 2 + (c : Int)) := by
  by_cases hg : g = 0
  · subst hg
    have h1 : (0 : Int) ≤ (c : Int) - 2 := by omega
    have h2 : (0 : Int) ≤ (k : Int) := by omega
    have hmul : (0 : Int) ≤ (k : Int) * ((c : Int) - 2) := Int.mul_nonneg h2 h1
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    have hrew : (2 : Int) * ((0 : Nat) : Int) - 2 + (c : Int) = (c : Int) - 2 := by rw [h0]; omega
    rw [hrew, h0]
    omega
  · have hpos : (0 : Int) ≤ 2 * (g : Int) - 2 + (c : Int) := by omega
    have hkle : (2 : Int) ≤ (k : Int) := by omega
    have h1 : (2 : Int) * (2 * (g : Int) - 2 + (c : Int)) ≤ (k : Int) * (2 * (g : Int) - 2 + (c : Int)) :=
      Int.mul_le_mul_of_nonneg_right hkle hpos
    omega

private def mulByElemModCpx {R : CommRing} (M : RMod R) (a : R.Carrier) : TwoTermCpx R where
  C0 := M
  C1 := M
  d :=
    { toFun := fun m => M.smul a m
      map_add := fun x y => M.smul_add a x y
      map_smul := fun r x => by
        rw [← M.mul_smul, R.mul_comm a r, M.mul_smul] }

private def quotEvalAux {R : CommRing} (M : RMod R) (a : R.Carrier) :
    TensorTerm (quotMod R a) M → (h1Mod (mulByElemModCpx M a)).Carrier
  | .zero => (h1Mod (mulByElemModCpx M a)).zero
  | .pure q m => Quot.lift
      (fun r => Quot.mk (H1Rel (mulByElemModCpx M a)) (M.smul r m))
      (fun r1 r2 hr => by
        apply Quot.sound
        rcases hr with ⟨t, ht⟩
        let t' : R.Carrier := t
        let r1' : R.Carrier := r1
        let r2' : R.Carrier := r2
        refine ⟨M.smul t' m, ?_⟩
        change rSub M (M.smul r1' m) (M.smul r2' m) = M.smul a (M.smul t' m)
        unfold rSub
        rw [← mod_neg_smul, ← M.add_smul, ← M.mul_smul]
        have hsub : R.add r1' (R.neg r2') = R.mul a t' := ht
        rw [hsub]) q
  | .add t1 t2 => (h1Mod (mulByElemModCpx M a)).add (quotEvalAux M a t1) (quotEvalAux M a t2)
  | .neg t => (h1Mod (mulByElemModCpx M a)).neg (quotEvalAux M a t)

private def quotEval {R : CommRing} (M : RMod R) (a : R.Carrier) :
    (tensorMod R (quotMod R a) M).Carrier → (h1Mod (mulByElemModCpx M a)).Carrier :=
  Quot.lift (quotEvalAux M a) (fun _ _ h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_cong _ _ ih1 ih2 => dsimp only [quotEvalAux]; rw [ih1, ih2]
    | neg_cong _ ih => dsimp only [quotEvalAux]; rw [ih]
    | add_assoc _ _ _ => exact (h1Mod (mulByElemModCpx M a)).add_assoc _ _ _
    | add_comm _ _ => exact (h1Mod (mulByElemModCpx M a)).add_comm _ _
    | zero_add _ => exact (h1Mod (mulByElemModCpx M a)).zero_add _
    | add_left_neg _ => exact (h1Mod (mulByElemModCpx M a)).add_left_neg _
    | pure_add_left q1 q2 m =>
      induction q1 using Quot.ind with | _ r1 =>
      induction q2 using Quot.ind with | _ r2 =>
      exact congrArg (Quot.mk (H1Rel (mulByElemModCpx M a))) (M.add_smul r1 r2 m)
    | pure_add_right q m1 m2 =>
      induction q using Quot.ind with | _ r =>
      exact congrArg (Quot.mk (H1Rel (mulByElemModCpx M a))) (M.smul_add r m1 m2)
    | pure_smul s q m =>
      induction q using Quot.ind with | _ r =>
      let r' : R.Carrier := r
      exact congrArg (Quot.mk (H1Rel (mulByElemModCpx M a)))
        (show M.smul (R.mul s r') m = M.smul r' (M.smul s m) by
          rw [R.mul_comm s r', M.mul_smul]))

private theorem quot_tensor_zero_imp_dvd {R : CommRing} (M : RMod R) (a : R.Carrier)
    (h0 : ∀ t : (tensorMod R (quotMod R a) M).Carrier, t = (tensorMod R (quotMod R a) M).zero) :
    ∀ m : M.Carrier, ∃ m' : M.Carrier, m = M.smul a m' := by
  intro m
  let q1 : (quotMod R a).Carrier := Quot.mk (H1Rel (mulByElemCpx R a)) R.one
  have ht0 : tensorPure (quotMod R a) M q1 m = (tensorMod R (quotMod R a) M).zero := h0 _
  have hev := congrArg (quotEval M a) ht0
  have hlhs : quotEval M a (tensorPure (quotMod R a) M q1 m) =
      Quot.mk (H1Rel (mulByElemModCpx M a)) m := by
    change Quot.mk (H1Rel (mulByElemModCpx M a)) (M.smul R.one m) = _
    rw [M.one_smul]
  rw [hlhs] at hev
  rcases h1Quot_exact (mulByElemModCpx M a) hev with ⟨m', hm'⟩
  refine ⟨m', ?_⟩
  have hsub : rSub M m M.zero = M.smul a m' := hm'
  unfold rSub at hsub
  rw [mod_neg_zero, mod_add_zero] at hsub
  exact hsub

private theorem katz_base_change_zInvN (n : Nat) (hn : 3 ≤ n)
    (C : TwoTermCpx (zInvNRing n (by omega))) (gs : List (h1Mod C).Carrier)
    (hgen : IsGenBy (h1Mod C) gs)
    (hproj : (∀ y : C.C1.Carrier, ∃ x : C.C0.Carrier, C.d.toFun x = y) →
      ∃ s : RLin C.C1 C.C0, ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y)
    (hfibers : ∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
      ∀ y : (h1Mod (baseChangeCpx (zInvNRing n (by omega)) C
        (quotMod (zInvNRing n (by omega)) (zInvNCast n (by omega) p)))).Carrier,
        y = (h1Mod (baseChangeCpx (zInvNRing n (by omega)) C
          (quotMod (zInvNRing n (by omega)) (zInvNCast n (by omega) p)))).zero) :
    (∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero) ∧
    (∀ K : RMod (zInvNRing n (by omega)),
      IsBijective (h0BaseChangeMap (zInvNRing n (by omega)) C K)) := by
  let R := zInvNRing n (by omega)
  have hprimes : ∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
      ∀ m : (h1Mod C).Carrier, InIdealMul (primeIdealZInvN n (by omega) p) (h1Mod C) m := by
    intro p hp hpn m
    let Kp := quotMod R (zInvNCast n (by omega) p)
    have ht0 : ∀ t : (tensorMod R Kp (h1Mod C)).Carrier, t = (tensorMod R Kp (h1Mod C)).zero := by
      intro t
      have hbij := h1BaseChange_bijective R C Kp
      apply hbij.1
      rw [hfibers p hp hpn ((h1BaseChangeMap R C Kp).toFun t), rlin_map_zero]
    rcases quot_tensor_zero_imp_dvd (h1Mod C) (zInvNCast n (by omega) p) ht0 m with ⟨m', hm'⟩
    refine ⟨[(zInvNCast n (by omega) p, m')], ?_, ?_⟩
    · intro q hq
      have hq' : q = (zInvNCast n (by omega) p, m') := by simpa using hq
      rw [hq']
      exact ⟨R.one, (ring_mul_one R _).symm⟩
    · dsimp only [linComb]
      rw [mod_add_zero]
      exact hm'.symm
  have hh1 : ∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero :=
    zInvN_global_vanishing n (by omega) (h1Mod C) gs hgen hprimes
  have hsurj : ∀ y : C.C1.Carrier, ∃ x : C.C0.Carrier, C.d.toFun x = y := by
    intro y
    have hy0 : Quot.mk (H1Rel C) y = Quot.mk (H1Rel C) C.C1.zero := hh1 (Quot.mk (H1Rel C) y)
    rcases h1Quot_exact C hy0 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    unfold rSub at hx
    rw [mod_neg_zero, mod_add_zero] at hx
    exact hx.symm
  have hsec := hproj hsurj
  refine ⟨hh1, ?_⟩
  intro K
  exact (split_base_change R C K hh1 hsec).2

/-! ### Part 4: Sharpness Counterexample on $0 \to \mathbb{Z} \xrightarrow{\times p} \mathbb{Z} \to 0$ -/

private def evalModPAux (p : Nat) :
    TensorTerm (quotMod zRing (p : Int)) (selfMod zRing) → Int
  | .zero => 0
  | .pure q b =>
      let b' : Int := b
      (Quot.lift (fun a : (mulByElemCpx zRing (p : Int)).C1.Carrier =>
          let a' : Int := a
          (a' * b') % (p : Int))
        (fun a1 a2 ha => by
          rcases ha with ⟨k, hk⟩
          let a1' : Int := a1
          let a2' : Int := a2
          let k' : Int := k
          have heq : a1' = a2' + (p : Int) * k' := by
            have h : a1' + (-a2') = (p : Int) * k' := hk
            omega
          show (a1' * b') % (p : Int) = (a2' * b') % (p : Int)
          rw [heq, Int.add_mul, Int.mul_assoc, Int.add_mul_emod_self_left]) q) % (p : Int)
  | .add t1 t2 => (evalModPAux p t1 + evalModPAux p t2) % (p : Int)
  | .neg t => (-evalModPAux p t) % (p : Int)

private theorem evalModPAux_mod (p : Nat) (t : TensorTerm (quotMod zRing (p : Int)) (selfMod zRing)) :
    evalModPAux p t % (p : Int) = evalModPAux p t := by
  cases t with
  | zero => exact Int.zero_emod (p : Int)
  | pure q b => exact Int.emod_emod _ (p : Int)
  | add t1 t2 => exact Int.emod_emod _ (p : Int)
  | neg t => exact Int.emod_emod _ (p : Int)

private def evalModP (p : Nat) :
    (tensorMod zRing (quotMod zRing (p : Int)) (selfMod zRing)).Carrier → Int :=
  Quot.lift (evalModPAux p) (fun _ _ h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_cong _ _ ih1 ih2 => dsimp only [evalModPAux]; rw [ih1, ih2]
    | neg_cong _ ih => dsimp only [evalModPAux]; rw [ih]
    | add_assoc a b c =>
      dsimp only [evalModPAux]
      rw [Int.emod_add_emod, Int.add_emod_emod, Int.add_assoc]
    | add_comm a b =>
      dsimp only [evalModPAux]
      rw [Int.add_comm]
    | zero_add a =>
      dsimp only [evalModPAux]
      rw [Int.zero_add, evalModPAux_mod]
    | add_left_neg a =>
      dsimp only [evalModPAux]
      rw [Int.emod_add_emod, Int.add_left_neg, Int.zero_emod]
    | pure_add_left q1 q2 b =>
      induction q1 using Quot.ind with | _ a1 =>
      induction q2 using Quot.ind with | _ a2 =>
      let a1' : Int := a1
      let a2' : Int := a2
      let b' : Int := b
      show ((a1' + a2') * b' % (p : Int)) % (p : Int) =
        ((a1' * b' % (p : Int)) % (p : Int) + (a2' * b' % (p : Int)) % (p : Int)) % (p : Int)
      rw [Int.emod_emod, Int.emod_emod, Int.emod_emod, Int.add_mul, Int.emod_add_emod, Int.add_emod_emod]
    | pure_add_right q b1 b2 =>
      induction q using Quot.ind with | _ a =>
      let a' : Int := a
      let b1' : Int := b1
      let b2' : Int := b2
      show (a' * (b1' + b2') % (p : Int)) % (p : Int) =
        ((a' * b1' % (p : Int)) % (p : Int) + (a' * b2' % (p : Int)) % (p : Int)) % (p : Int)
      rw [Int.emod_emod, Int.emod_emod, Int.emod_emod, Int.mul_add, Int.emod_add_emod, Int.add_emod_emod]
    | pure_smul r q b =>
      induction q using Quot.ind with | _ a =>
      let r' : Int := r
      let a' : Int := a
      let b' : Int := b
      show ((r' * a') * b' % (p : Int)) % (p : Int) = (a' * (r' * b') % (p : Int)) % (p : Int)
      have h : r' * a' * b' = a' * (r' * b') := by
        rw [Int.mul_assoc, Int.mul_left_comm r' a' b']
      rw [h])

private theorem sharpness_counterexample (p : Nat) (hp : 2 ≤ p) :
    (∀ x : (h0Mod (mulByElemCpx zRing (p : Int))).Carrier,
      x = (h0Mod (mulByElemCpx zRing (p : Int))).zero) ∧
    (∃ z : (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
      (quotMod zRing (p : Int)))).Carrier,
      z ≠ (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
        (quotMod zRing (p : Int)))).zero) ∧
    ¬ IsBijective (h0BaseChangeMap zRing (mulByElemCpx zRing (p : Int))
      (quotMod zRing (p : Int))) := by
  let C := mulByElemCpx zRing (p : Int)
  let K := quotMod zRing (p : Int)
  have hh0 : ∀ x : (h0Mod C).Carrier, x = (h0Mod C).zero := by
    intro x
    apply Subtype.ext
    let x1 : Int := x.1
    have hx : (p : Int) * x1 = 0 := x.2
    have hp0 : (p : Int) ≠ 0 := by omega
    cases Int.mul_eq_zero.mp hx with
    | inl h => exact absurd h hp0
    | inr h => exact h
  let q1 : K.Carrier := Quot.mk (H1Rel C) (1 : Int)
  let oneM : (selfMod zRing).Carrier := (1 : Int)
  let z0 : (tensorMod zRing K (selfMod zRing)).Carrier := tensorPure K (selfMod zRing) q1 oneM
  have hz0_ker : (baseChangeCpx zRing C K).d.toFun z0 = (baseChangeCpx zRing C K).C1.zero := by
    change tensorPure K (selfMod zRing) q1 ((selfMod zRing).smul (p : Int) oneM) =
      (tensorMod zRing K (selfMod zRing)).zero
    have hbal : tensorPure K (selfMod zRing) (K.smul (p : Int) q1) oneM =
        tensorPure K (selfMod zRing) q1 ((selfMod zRing).smul (p : Int) oneM) :=
      Quot.sound (TensorEq.pure_smul (R := zRing) (K := K) (M := selfMod zRing) (p : Int) q1 oneM)
    rw [← hbal]
    have hq0 : K.smul (p : Int) q1 = K.zero := by
      apply Quot.sound
      refine ⟨(1 : Int), ?_⟩
      show (p : Int) * (1 : Int) + -(0 : Int) = (p : Int) * (1 : Int)
      omega
    rw [hq0, tensor_pure_zero_left K (selfMod zRing) oneM]
  let z : (h0Mod (baseChangeCpx zRing C K)).Carrier := ⟨z0, hz0_ker⟩
  have hz_ne0 : z ≠ (h0Mod (baseChangeCpx zRing C K)).zero := by
    intro heq
    have hval : z0 = (tensorMod zRing K (selfMod zRing)).zero := congrArg Subtype.val heq
    have hev := congrArg (evalModP p) hval
    have hlhs : evalModP p z0 = 1 := by
      show (((1 : Int) * (1 : Int)) % (p : Int)) % (p : Int) = 1
      have h1 : (1 : Int) * (1 : Int) = 1 := rfl
      rw [h1, Int.emod_emod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hrhs : evalModP p (tensorMod zRing K (selfMod zRing)).zero = 0 := rfl
    rw [hlhs, hrhs] at hev
    omega
  refine ⟨hh0, ⟨z, hz_ne0⟩, ?_⟩
  intro hbij
  rcases hbij.2 z with ⟨t, ht⟩
  have ht0 : t = (tensorMod zRing K (h0Mod C)).zero :=
    tensor_eq_zero_of_right_zero K (h0Mod C) hh0 t
  rw [ht0, rlin_map_zero] at ht
  exact hz_ne0 ht.symm

end OMA.P_mo_226737

theorem OMA.solution : type_of% @OMA.S_mo_226737.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R C K
    exact ⟨OMA.P_mo_226737.h1BaseChange_bijective R C K,
      fun hh1 hsec => OMA.P_mo_226737.split_base_change R C K hh1 hsec⟩
  · exact ⟨OMA.P_mo_226737.nakayama_general, OMA.P_mo_226737.zInvN_global_vanishing⟩
  · exact ⟨OMA.P_mo_226737.kodaira_spencer_degree_bound, OMA.P_mo_226737.katz_base_change_zInvN⟩
  · exact OMA.P_mo_226737.sharpness_counterexample
