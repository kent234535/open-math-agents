import OMAStatements.S_mo_201791

/-!
# Proof of MathOverflow 201791: 2-Periodic Derived Equivalence for Countable-Dimensional Modules

Purely constructive proof (zero `Classical.choice`, zero extra imports) of `OMA.S_mo_201791.main`:
1. Constructs the canonical equivalence `Per2Complex R ≃ BottDGMod R` via parity-graded
   unfolding `toBott`, degree-`0/1` extraction `ofBott`, and iterated Bott shifts `iterBeta`.
2. Proves `Per2Shift (Per2Shift M)` is `2`-periodically chain-homotopy equivalent to `M`, and
   that any `Per2ExactFunctor` preserves `Per2HomotopyEquiv` on arbitrary `2`-periodic modules.
3. Proves constructive `CountablySpanned` closure under `RMod.prod` (even/odd interleaving) and
   `RMod.pow` (induction on rank), yielding countable-dimensional closure of `tensorFreePer2`.
4. Constructs the explicit contracting homotopy witnessing `Per2HomotopyEquiv (tiltComplex M) M`
   and deduces countable-dimensional preservation for `tiltComplex`.
-/

namespace OMA.P_mo_201791

open OMA.S_mo_201791

/-! ## Section 1: Basic RMod and Transport Helpers -/

private theorem rmod_add_left_cancel {R : Type} [CommRing R] (M : RMod R)
    {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h1
  exact h1

private theorem rmod_add_neg_cancel {R : Type} [CommRing R] (M : RMod R) (a : M.carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private theorem rmod_neg_zero {R : Type} [CommRing R] (M : RMod R) :
    M.neg M.zero = M.zero := by
  have h := M.neg_add_cancel M.zero
  rw [M.add_zero] at h
  exact h

private theorem rmod_neg_neg {R : Type} [CommRing R] (M : RMod R) (a : M.carrier) :
    M.neg (M.neg a) = a := by
  apply rmod_add_left_cancel M (a := M.neg a)
  rw [rmod_add_neg_cancel, M.neg_add_cancel]

private theorem rmod_neg_add {R : Type} [CommRing R] (M : RMod R) (a b : M.carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply rmod_add_left_cancel M (a := M.add a b)
  rw [rmod_add_neg_cancel, M.add_assoc, ← M.add_assoc b (M.neg a),
      M.add_comm b (M.neg a), M.add_assoc (M.neg a) b, rmod_add_neg_cancel, M.add_zero,
      rmod_add_neg_cancel]

private theorem rmod_smul_zero {R : Type} [CommRing R] (M : RMod R) (r : R) :
    M.smul r M.zero = M.zero := by
  have h := (M.mul_smul r 0 M.zero).symm
  rw [M.zero_smul, mul_zero, M.zero_smul] at h
  exact h

private theorem rmod_smul_neg {R : Type} [CommRing R] (M : RMod R) (r : R) (a : M.carrier) :
    M.smul r (M.neg a) = M.neg (M.smul r a) := by
  apply rmod_add_left_cancel M (a := M.smul r a)
  rw [← M.smul_add, rmod_add_neg_cancel, rmod_smul_zero, rmod_add_neg_cancel]

private theorem linMap_map_zero {R : Type} [CommRing R] {M N : RMod R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_smul 0 M.zero
  rw [M.zero_smul, N.zero_smul] at h
  exact h

private theorem linMap_map_neg {R : Type} [CommRing R] {M N : RMod R}
    (f : LinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rmod_add_left_cancel N (a := f.toFun x)
  rw [← f.map_add, rmod_add_neg_cancel, linMap_map_zero, rmod_add_neg_cancel]

private def linMapZero {R : Type} [CommRing R] (M N : RMod R) : LinMap M N where
  toFun _ := N.zero
  map_add _ _ := (N.add_zero N.zero).symm
  map_smul r _ := (rmod_smul_zero N r).symm

private def linMapCast {R : Type} [CommRing R] {M N : RMod R} (h : M = N) : LinMap M N where
  toFun x := h ▸ x
  map_add x y := by subst h; rfl
  map_smul r x := by subst h; rfl

private theorem cast_rmod_trans {R : Type} [CommRing R] {A B C : RMod R}
    (h1 : A = B) (h2 : B = C) (x : A.carrier) :
    (h2 ▸ (h1 ▸ x) : C.carrier) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private theorem cast_rmod_symm_cancel {R : Type} [CommRing R] {A B : RMod R}
    (h1 : A = B) (h2 : B = A) (x : A.carrier) :
    (h2 ▸ (h1 ▸ x) : A.carrier) = x := by
  subst h1; rfl

private theorem cast_rmod_zero {R : Type} [CommRing R] {A B : RMod R} (h : A = B) :
    (h ▸ A.zero : B.carrier) = B.zero := by
  subst h; rfl

private theorem cast_int_eq_rmod {R : Type} [CommRing R] (F : Int → RMod R)
    {i j : Int} (h : i = j) (x : (F i).carrier) :
    (h ▸ x : (F j).carrier) = (congrArg F h) ▸ x := by
  subst h; rfl

private theorem bott_diff_cast {R : Type} [CommRing R] (C : BottDGMod R)
    {i j : Int} (h : i = j) (x : (C.obj i).carrier) :
    (C.diff j).toFun ((congrArg C.obj h) ▸ x) =
      (congrArg C.obj (congrArg (· - 1) h)) ▸ (C.diff i).toFun x := by
  subst h; rfl

private theorem bott_beta_cast {R : Type} [CommRing R] (C : BottDGMod R)
    {i j : Int} (h : i = j) (x : (C.obj i).carrier) :
    (C.beta j).toFun ((congrArg C.obj h) ▸ x) =
      (congrArg C.obj (congrArg (· + 2) h)) ▸ (C.beta i).toFun x := by
  subst h; rfl

private theorem bott_betaInv_cast {R : Type} [CommRing R] (C : BottDGMod R)
    {i j : Int} (h : i = j) (x : (C.obj (i + 2)).carrier) :
    (C.betaInv j).toFun ((congrArg C.obj (congrArg (· + 2) h)) ▸ x) =
      (congrArg C.obj h) ▸ (C.betaInv i).toFun x := by
  subst h; rfl

/-! ## Section 2: Equivalence `Per2Complex R ≃ BottDGMod R` -/

private abbrev toBottObj {R : Type} [CommRing R] (M : Per2Complex R) (n : Int) : RMod R :=
  if n % 2 = 0 then M.even else M.odd

private theorem toBottObj_add_two {R : Type} [CommRing R] (M : Per2Complex R) (n : Int) :
    toBottObj M n = toBottObj M (n + 2) := by
  simp only [toBottObj]
  have h : (n + 2) % 2 = n % 2 := by omega
  rw [h]

private def toBottFun {R : Type} [CommRing R] (M : Per2Complex R) : BottDGMod R where
  obj := toBottObj M
  diff n :=
    if h : n % 2 = 0 then
      have h1 : (n - 1) % 2 ≠ 0 := by omega
      have he1 : toBottObj M n = M.even := by simp [toBottObj, h]
      have he2 : M.odd = toBottObj M (n - 1) := by simp [toBottObj, h1]
      (linMapCast he2).comp (M.d0.comp (linMapCast he1))
    else
      have h1 : (n - 1) % 2 = 0 := by omega
      have he1 : toBottObj M n = M.odd := by simp [toBottObj, h]
      have he2 : M.even = toBottObj M (n - 1) := by simp [toBottObj, h1]
      (linMapCast he2).comp (M.d1.comp (linMapCast he1))
  diff_sq n x := by
    by_cases h : n % 2 = 0
    · have h1 : (n - 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_symm_cancel, M.d1_d0, cast_rmod_zero]
    · have h1 : (n - 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_symm_cancel, M.d0_d1, cast_rmod_zero]
  beta n := linMapCast (toBottObj_add_two M n)
  betaInv n := linMapCast (toBottObj_add_two M n).symm
  beta_left_inv n x := by
    simp only [linMapCast]
    exact cast_rmod_symm_cancel _ _ x
  beta_right_inv n y := by
    simp only [linMapCast]
    exact cast_rmod_symm_cancel _ _ y
  beta_comm n x := by
    by_cases h : n % 2 = 0
    · have h2 : (n + 2) % 2 = 0 := by omega
      simp only [h, h2, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_trans, cast_int_eq_rmod (toBottObj M), cast_rmod_trans, cast_rmod_trans]
    · have h2 : (n + 2) % 2 ≠ 0 := by omega
      simp only [h, h2, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_trans, cast_int_eq_rmod (toBottObj M), cast_rmod_trans, cast_rmod_trans]

private abbrev betaNegOne {R : Type} [CommRing R] (C : BottDGMod R) :
    LinMap (C.obj (-1)) (C.obj 1) := C.beta (-1)

private def ofBottFun {R : Type} [CommRing R] (C : BottDGMod R) : Per2Complex R where
  even := C.obj 0
  odd := C.obj 1
  d0 := (betaNegOne C).comp (C.diff 0)
  d1 := C.diff 1
  d1_d0 x := by
    simp only [LinMap.comp]
    have hbc := C.beta_comm (-1) ((congrArg C.obj (show (0 : Int) - 1 = -1 by rfl)) ▸ (C.diff 0).toFun x)
    change (C.diff ((-1 : Int) + 2)).toFun ((C.beta (-1)).toFun ((C.diff 0).toFun x)) = (C.obj 0).zero
    rw [hbc]
    have hsq : (C.diff (-1)).toFun ((congrArg C.obj (show (0 : Int) - 1 = -1 by rfl)) ▸ (C.diff 0).toFun x) = (C.obj (-2)).zero := C.diff_sq 0 x
    rw [hsq]
    exact linMap_map_zero (C.beta (-1 - 1))
  d0_d1 y := by
    simp only [LinMap.comp]
    have hsq : (C.diff 0).toFun ((C.diff 1).toFun y) = (C.obj (-1)).zero := C.diff_sq 1 y
    rw [hsq, linMap_map_zero]

private theorem ofBott_toBott {R : Type} [CommRing R] (M : Per2Complex R) :
    ofBottFun (toBottFun M) = M := by
  cases M with
  | mk even odd d0 d1 d1_d0 d0_d1 =>
    cases d0; cases d1
    simp only [ofBottFun, toBottFun, toBottObj, betaNegOne, LinMap.comp, linMapCast]
    rfl

/-- Iterated positive Bott shift `β^k : C.obj r → C.obj (r + 2 * k)`. -/
private def iterBetaPos {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ k : Nat, LinMap (C.obj r) (C.obj (r + 2 * (k : Int)))
  | 0 => linMapCast (congrArg C.obj (by omega))
  | k + 1 =>
    (linMapCast (congrArg C.obj (by omega))).comp
      ((C.beta (r + 2 * (k : Int))).comp (iterBetaPos C r k))

private def iterBetaPosInv {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ k : Nat, LinMap (C.obj (r + 2 * (k : Int))) (C.obj r)
  | 0 => linMapCast (congrArg C.obj (by omega))
  | k + 1 =>
    (iterBetaPosInv C r k).comp
      ((C.betaInv (r + 2 * (k : Int))).comp (linMapCast (congrArg C.obj (by omega))))

/-- Iterated negative Bott shift `β^{-k} : C.obj r → C.obj (r - 2 * k)`. -/
private def iterBetaNeg {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ k : Nat, LinMap (C.obj r) (C.obj (r - 2 * (k : Int)))
  | 0 => linMapCast (congrArg C.obj (by omega))
  | k + 1 =>
    (C.betaInv (r - 2 * ((k + 1 : Nat) : Int))).comp
      ((linMapCast (congrArg C.obj (by omega))).comp (iterBetaNeg C r k))

private def iterBetaNegInv {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ k : Nat, LinMap (C.obj (r - 2 * (k : Int))) (C.obj r)
  | 0 => linMapCast (congrArg C.obj (by omega))
  | k + 1 =>
    (iterBetaNegInv C r k).comp
      ((linMapCast (congrArg C.obj (by omega))).comp (C.beta (r - 2 * ((k + 1 : Nat) : Int))))

private theorem iterBetaPos_left_inv {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ (k : Nat) (x : (C.obj r).carrier),
      (iterBetaPosInv C r k).toFun ((iterBetaPos C r k).toFun x) = x
  | 0, x => by
    simp only [iterBetaPos, iterBetaPosInv, linMapCast]
    exact cast_rmod_symm_cancel _ _ x
  | k + 1, x => by
    simp only [iterBetaPos, iterBetaPosInv, LinMap.comp, linMapCast]
    rw [cast_rmod_symm_cancel, C.beta_left_inv, iterBetaPos_left_inv C r k x]

private theorem iterBetaPos_right_inv {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ (k : Nat) (y : (C.obj (r + 2 * (k : Int))).carrier),
      (iterBetaPos C r k).toFun ((iterBetaPosInv C r k).toFun y) = y
  | 0, y => by
    simp only [iterBetaPos, iterBetaPosInv, linMapCast]
    exact cast_rmod_symm_cancel _ _ y
  | k + 1, y => by
    simp only [iterBetaPos, iterBetaPosInv, LinMap.comp, linMapCast]
    rw [iterBetaPos_right_inv C r k, C.beta_right_inv, cast_rmod_symm_cancel]

private theorem iterBetaNeg_left_inv {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ (k : Nat) (x : (C.obj r).carrier),
      (iterBetaNegInv C r k).toFun ((iterBetaNeg C r k).toFun x) = x
  | 0, x => by
    simp only [iterBetaNeg, iterBetaNegInv, linMapCast]
    exact cast_rmod_symm_cancel _ _ x
  | k + 1, x => by
    simp only [iterBetaNeg, iterBetaNegInv, LinMap.comp, linMapCast]
    rw [C.beta_right_inv, cast_rmod_symm_cancel, iterBetaNeg_left_inv C r k x]

private theorem iterBetaNeg_right_inv {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ (k : Nat) (y : (C.obj (r - 2 * (k : Int))).carrier),
      (iterBetaNeg C r k).toFun ((iterBetaNegInv C r k).toFun y) = y
  | 0, y => by
    simp only [iterBetaNeg, iterBetaNegInv, linMapCast]
    exact cast_rmod_symm_cancel _ _ y
  | k + 1, y => by
    simp only [iterBetaNeg, iterBetaNegInv, LinMap.comp, linMapCast]
    rw [iterBetaNeg_right_inv C r k, cast_rmod_symm_cancel, C.beta_left_inv]

/-- Signed Bott shift `C.obj r → C.obj (r + 2 * q)` for any integer `q`. -/
private def iterBetaInt {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int) :
    LinMap (C.obj r) (C.obj (r + 2 * q)) :=
  match q with
  | Int.ofNat k => iterBetaPos C r k
  | Int.negSucc k =>
    (linMapCast (congrArg C.obj (by omega))).comp (iterBetaNeg C r (k + 1))

private def iterBetaIntInv {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int) :
    LinMap (C.obj (r + 2 * q)) (C.obj r) :=
  match q with
  | Int.ofNat k => iterBetaPosInv C r k
  | Int.negSucc k =>
    (iterBetaNegInv C r (k + 1)).comp (linMapCast (congrArg C.obj (by omega)))

private theorem iterBetaInt_left_inv {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int)
    (x : (C.obj r).carrier) :
    (iterBetaIntInv C r q).toFun ((iterBetaInt C r q).toFun x) = x := by
  cases q with
  | ofNat k => exact iterBetaPos_left_inv C r k x
  | negSucc k =>
    simp only [iterBetaInt, iterBetaIntInv, LinMap.comp, linMapCast]
    exact iterBetaNeg_left_inv C r (k + 1) x

private theorem iterBetaInt_right_inv {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int)
    (y : (C.obj (r + 2 * q)).carrier) :
    (iterBetaInt C r q).toFun ((iterBetaIntInv C r q).toFun y) = y := by
  cases q with
  | ofNat k => exact iterBetaPos_right_inv C r k y
  | negSucc k =>
    simp only [iterBetaInt, iterBetaIntInv, LinMap.comp, linMapCast]
    rw [iterBetaNeg_right_inv]

private theorem iterBetaInt_step_beta {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int)
    (x : (C.obj r).carrier) :
    (C.beta (r + 2 * q)).toFun ((iterBetaInt C r q).toFun x) =
      (congrArg C.obj (show r + 2 * (q + 1) = r + 2 * q + 2 by omega)) ▸
        (iterBetaInt C r (q + 1)).toFun x := by
  cases q with
  | ofNat k =>
    change (C.beta (r + 2 * (k : Int))).toFun ((iterBetaPos C r k).toFun x) =
      (congrArg C.obj (show r + 2 * ((k + 1 : Nat) : Int) = r + 2 * (k : Int) + 2 by omega)) ▸
        (iterBetaPos C r (k + 1)).toFun x
    simp only [iterBetaPos, LinMap.comp, linMapCast]
    exact (cast_rmod_symm_cancel _ _ _).symm
  | negSucc k =>
    cases k with
    | zero =>
      change (C.beta (r + 2 * (-1 : Int))).toFun
          ((linMapCast (congrArg C.obj (by omega))).toFun ((iterBetaNeg C r 1).toFun x)) =
        (congrArg C.obj (show r + 2 * (0 : Int) = r + 2 * (-1 : Int) + 2 by omega)) ▸
          (iterBetaPos C r 0).toFun x
      simp only [iterBetaNeg, iterBetaPos, LinMap.comp, linMapCast]
      rw [bott_beta_cast C (show r - 2 * ((1 : Nat) : Int) = r + 2 * (-1 : Int) by omega),
          C.beta_right_inv, cast_rmod_trans]
    | succ m =>
      have hq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      have hrhs :
          (congrArg C.obj (show r + 2 * (Int.negSucc (m + 1) + 1) = r + 2 * Int.negSucc (m + 1) + 2 by omega)) ▸
            (iterBetaInt C r (Int.negSucc (m + 1) + 1)).toFun x =
          (congrArg C.obj (show r - 2 * ((m + 1 : Nat) : Int) = r + 2 * Int.negSucc (m + 1) + 2 by omega)) ▸
            (iterBetaNeg C r (m + 1)).toFun x := by
        have aux : ∀ (q' : Int) (hq' : q' = Int.negSucc m)
            (he : r + 2 * q' = r + 2 * Int.negSucc (m + 1) + 2),
            (congrArg C.obj he) ▸ (iterBetaInt C r q').toFun x =
              (congrArg C.obj (show r - 2 * ((m + 1 : Nat) : Int) = r + 2 * Int.negSucc (m + 1) + 2 by omega)) ▸
                (iterBetaNeg C r (m + 1)).toFun x := by
          intro q' hq' he; subst hq'
          simp only [iterBetaInt, LinMap.comp, linMapCast]
        exact aux _ hq (by omega)
      rw [hrhs]
      simp only [iterBetaInt, iterBetaNeg, LinMap.comp, linMapCast]
      rw [bott_beta_cast C (show r - 2 * ((m + 1 + 1 : Nat) : Int) = r + 2 * Int.negSucc (m + 1) by omega),
          C.beta_right_inv]

private theorem betaInv_comm {R : Type} [CommRing R] (C : BottDGMod R) (n : Int)
    (y : (C.obj (n + 2)).carrier) :
    (C.diff n).toFun ((C.betaInv n).toFun y) =
      (C.betaInv (n - 1)).toFun
        ((congrArg C.obj (show n + 2 - 1 = n - 1 + 2 by omega)) ▸ (C.diff (n + 2)).toFun y) := by
  have h := C.beta_comm n ((C.betaInv n).toFun y)
  rw [C.beta_right_inv, cast_int_eq_rmod C.obj] at h
  have h2 := congrArg (fun v => (C.betaInv (n - 1)).toFun
    ((congrArg C.obj (show n + 2 - 1 = n - 1 + 2 by omega)) ▸ v)) h
  rw [cast_rmod_symm_cancel, C.beta_left_inv] at h2
  exact h2.symm

private theorem iterBetaPos_comm_diff {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ (k : Nat) (x : (C.obj r).carrier),
      (C.diff (r + 2 * (k : Int))).toFun ((iterBetaPos C r k).toFun x) =
        (congrArg C.obj (show r - 1 + 2 * (k : Int) = r + 2 * (k : Int) - 1 by omega)) ▸
          (iterBetaPos C (r - 1) k).toFun ((C.diff r).toFun x)
  | 0, x => by
    simp only [iterBetaPos, linMapCast]
    rw [bott_diff_cast C (show r = r + 2 * ((0 : Nat) : Int) by omega), cast_rmod_trans]
  | k + 1, x => by
    simp only [iterBetaPos, LinMap.comp, linMapCast]
    rw [bott_diff_cast C (show r + 2 * (k : Int) + 2 = r + 2 * ((k + 1 : Nat) : Int) by omega),
        C.beta_comm, cast_int_eq_rmod C.obj, iterBetaPos_comm_diff C r k x,
        bott_beta_cast C (show r - 1 + 2 * (k : Int) = r + 2 * (k : Int) - 1 by omega),
        cast_rmod_trans, cast_rmod_trans, cast_rmod_trans]

private theorem iterBetaNeg_comm_diff {R : Type} [CommRing R] (C : BottDGMod R) (r : Int) :
    ∀ (k : Nat) (x : (C.obj r).carrier),
      (C.diff (r - 2 * (k : Int))).toFun ((iterBetaNeg C r k).toFun x) =
        (congrArg C.obj (show r - 1 - 2 * (k : Int) = r - 2 * (k : Int) - 1 by omega)) ▸
          (iterBetaNeg C (r - 1) k).toFun ((C.diff r).toFun x)
  | 0, x => by
    simp only [iterBetaNeg, linMapCast]
    rw [bott_diff_cast C (show r = r - 2 * ((0 : Nat) : Int) by omega), cast_rmod_trans]
  | k + 1, x => by
    simp only [iterBetaNeg, LinMap.comp, linMapCast]
    rw [betaInv_comm,
        bott_diff_cast C (show r - 2 * (k : Int) = r - 2 * ((k + 1 : Nat) : Int) + 2 by omega),
        iterBetaNeg_comm_diff C r k x, cast_rmod_trans, cast_rmod_trans]
    rw [← bott_betaInv_cast C (show r - 1 - 2 * ((k + 1 : Nat) : Int) = r - 2 * ((k + 1 : Nat) : Int) - 1 by omega)]
    congr 1
    rw [cast_rmod_trans]

private theorem iterBetaInt_comm_diff {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int)
    (x : (C.obj r).carrier) :
    (C.diff (r + 2 * q)).toFun ((iterBetaInt C r q).toFun x) =
      (congrArg C.obj (show r - 1 + 2 * q = r + 2 * q - 1 by omega)) ▸
        (iterBetaInt C (r - 1) q).toFun ((C.diff r).toFun x) := by
  cases q with
  | ofNat k => exact iterBetaPos_comm_diff C r k x
  | negSucc k =>
    simp only [iterBetaInt, LinMap.comp, linMapCast]
    rw [bott_diff_cast C (show r - 2 * ((k + 1 : Nat) : Int) = r + 2 * Int.negSucc k by omega),
        iterBetaNeg_comm_diff C r (k + 1) x]

private theorem iterBetaInt_step_betaInv {R : Type} [CommRing R] (C : BottDGMod R) (r q : Int)
    (x : (C.obj r).carrier) :
    (iterBetaInt C r (q - 1)).toFun x =
      (C.betaInv (r + 2 * (q - 1))).toFun
        ((congrArg C.obj (show r + 2 * q = r + 2 * (q - 1) + 2 by omega)) ▸
          (iterBetaInt C r q).toFun x) := by
  have h1 : (iterBetaInt C r (q - 1)).toFun x =
      (C.betaInv (r + 2 * (q - 1))).toFun
        ((C.beta (r + 2 * (q - 1))).toFun ((iterBetaInt C r (q - 1)).toFun x)) :=
    (C.beta_left_inv _ _).symm
  rw [h1, iterBetaInt_step_beta]
  congr 1
  have aux : ∀ (q' : Int) (hq : q' = q)
      (hA : r + 2 * q' = r + 2 * (q - 1) + 2)
      (hB : r + 2 * q = r + 2 * (q - 1) + 2),
      (congrArg C.obj hA) ▸ (iterBetaInt C r q').toFun x =
        (congrArg C.obj hB) ▸ (iterBetaInt C r q).toFun x := by
    intro q' hq hA hB; subst hq; rfl
  exact aux (q - 1 + 1) (by omega) (by omega) (by omega)

private theorem iterBetaInt_beta_base {R : Type} [CommRing R] (C : BottDGMod R) (q : Int)
    (v : (C.obj (-1)).carrier) :
    (iterBetaInt C 1 q).toFun ((betaNegOne C).toFun v) =
      (congrArg C.obj (show (-1 : Int) + 2 * (q + 1) = 1 + 2 * q by omega)) ▸
        (iterBetaInt C (-1) (q + 1)).toFun v := by
  cases q with
  | ofNat k =>
    induction k with
    | zero =>
      show (iterBetaPos C 1 0).toFun ((betaNegOne C).toFun v) =
        (congrArg C.obj (show (-1 : Int) + 2 * ((1 : Nat) : Int) = 1 + 2 * (0 : Int) by omega)) ▸
          (iterBetaPos C (-1) 1).toFun v
      simp only [iterBetaPos, LinMap.comp, linMapCast, betaNegOne]
      rfl
    | succ m ih =>
      have ih' : (iterBetaPos C 1 m).toFun ((betaNegOne C).toFun v) =
          (congrArg C.obj (show (-1 : Int) + 2 * ((m + 1 : Nat) : Int) = 1 + 2 * (m : Int) by omega)) ▸
            (iterBetaPos C (-1) (m + 1)).toFun v := ih
      show (iterBetaPos C 1 (m + 1)).toFun ((betaNegOne C).toFun v) =
        (congrArg C.obj (show (-1 : Int) + 2 * ((m + 2 : Nat) : Int) = 1 + 2 * ((m + 1 : Nat) : Int) by omega)) ▸
          (iterBetaPos C (-1) (m + 2)).toFun v
      change (linMapCast (congrArg C.obj (show (1 : Int) + 2 * (m : Int) + 2 = 1 + 2 * ((m + 1 : Nat) : Int) by omega))).toFun
          ((C.beta (1 + 2 * (m : Int))).toFun ((iterBetaPos C 1 m).toFun ((betaNegOne C).toFun v))) =
        (congrArg C.obj (show (-1 : Int) + 2 * ((m + 2 : Nat) : Int) = 1 + 2 * ((m + 1 : Nat) : Int) by omega)) ▸
          (linMapCast (congrArg C.obj (show (-1 : Int) + 2 * ((m + 1 : Nat) : Int) + 2 = -1 + 2 * ((m + 2 : Nat) : Int) by omega))).toFun
            ((C.beta (-1 + 2 * ((m + 1 : Nat) : Int))).toFun ((iterBetaPos C (-1) (m + 1)).toFun v))
      simp only [linMapCast]
      rw [ih',
          bott_beta_cast C (show (-1 : Int) + 2 * ((m + 1 : Nat) : Int) = 1 + 2 * (m : Int) by omega),
          cast_rmod_trans]
  | negSucc k =>
    induction k with
    | zero =>
      show (linMapCast (congrArg C.obj (show (1 : Int) - 2 * ((1 : Nat) : Int) = 1 + 2 * (-1 : Int) by omega))).toFun
          ((iterBetaNeg C 1 1).toFun ((betaNegOne C).toFun v)) =
        (congrArg C.obj (show (-1 : Int) + 2 * (0 : Int) = 1 + 2 * (-1 : Int) by omega)) ▸
          (iterBetaPos C (-1) 0).toFun v
      simp only [iterBetaNeg, iterBetaPos, LinMap.comp, linMapCast, betaNegOne]
      exact C.beta_left_inv (-1) v
    | succ m ih =>
      have hL : (iterBetaInt C 1 (Int.negSucc (m + 1))).toFun ((betaNegOne C).toFun v) =
          (congrArg C.obj (show (1 : Int) + 2 * (Int.negSucc m - 1) = 1 + 2 * Int.negSucc (m + 1) by omega)) ▸
            (iterBetaInt C 1 (Int.negSucc m - 1)).toFun ((betaNegOne C).toFun v) := by
        have aux : ∀ (q' : Int) (hq : q' = Int.negSucc (m + 1))
            (he : (1 : Int) + 2 * q' = 1 + 2 * Int.negSucc (m + 1)),
            (iterBetaInt C 1 (Int.negSucc (m + 1))).toFun ((betaNegOne C).toFun v) =
              (congrArg C.obj he) ▸ (iterBetaInt C 1 q').toFun ((betaNegOne C).toFun v) := by
          intro q' hq he; subst hq; rfl
        exact aux (Int.negSucc m - 1) (by omega) (by omega)
      have hR : (congrArg C.obj (show (-1 : Int) + 2 * (Int.negSucc (m + 1) + 1) = 1 + 2 * Int.negSucc (m + 1) by omega)) ▸
            (iterBetaInt C (-1) (Int.negSucc (m + 1) + 1)).toFun v =
          (congrArg C.obj (show (-1 : Int) + 2 * ((Int.negSucc m + 1) - 1) = 1 + 2 * Int.negSucc (m + 1) by omega)) ▸
            (iterBetaInt C (-1) ((Int.negSucc m + 1) - 1)).toFun v := by
        have aux : ∀ (q' : Int) (hq : q' = Int.negSucc (m + 1) + 1)
            (he : (-1 : Int) + 2 * q' = 1 + 2 * Int.negSucc (m + 1)),
            (congrArg C.obj (show (-1 : Int) + 2 * (Int.negSucc (m + 1) + 1) = 1 + 2 * Int.negSucc (m + 1) by omega)) ▸
              (iterBetaInt C (-1) (Int.negSucc (m + 1) + 1)).toFun v =
            (congrArg C.obj he) ▸ (iterBetaInt C (-1) q').toFun v := by
          intro q' hq he; subst hq; rfl
        exact aux ((Int.negSucc m + 1) - 1) (by omega) (by omega)
      rw [hL, hR, iterBetaInt_step_betaInv C 1 (Int.negSucc m),
          iterBetaInt_step_betaInv C (-1) (Int.negSucc m + 1), ih]
      rw [← bott_betaInv_cast C (show (1 : Int) + 2 * (Int.negSucc m - 1) = 1 + 2 * Int.negSucc (m + 1) by omega),
          ← bott_betaInv_cast C (show (-1 : Int) + 2 * ((Int.negSucc m + 1) - 1) = 1 + 2 * Int.negSucc (m + 1) by omega)]
      congr 1
      simp only [cast_rmod_trans]


private theorem toBottObj_ofBott_even {R : Type} [CommRing R] (C : BottDGMod R) {n : Int} (h : n % 2 = 0) :
    toBottObj (ofBottFun C) n = C.obj 0 := if_pos h

private theorem toBottObj_ofBott_odd {R : Type} [CommRing R] (C : BottDGMod R) {n : Int} (h : n % 2 ≠ 0) :
    toBottObj (ofBottFun C) n = C.obj 1 := if_neg h

private theorem toBottFun_diff_ofBott_even {R : Type} [CommRing R] (C : BottDGMod R) {n : Int}
    (h : n % 2 = 0) (h1 : (n - 1) % 2 ≠ 0) (x : (toBottObj (ofBottFun C) n).carrier) :
    ((toBottFun (ofBottFun C)).diff n).toFun x =
      (linMapCast (toBottObj_ofBott_odd C h1).symm).toFun
        ((betaNegOne C).toFun ((C.diff 0).toFun ((toBottObj_ofBott_even C h) ▸ x))) := by
  simp only [toBottFun, h, ↓reduceDIte, LinMap.comp, linMapCast]
  rfl

private theorem toBottFun_diff_ofBott_odd {R : Type} [CommRing R] (C : BottDGMod R) {n : Int}
    (h : n % 2 ≠ 0) (h1 : (n - 1) % 2 = 0) (x : (toBottObj (ofBottFun C) n).carrier) :
    ((toBottFun (ofBottFun C)).diff n).toFun x =
      (linMapCast (toBottObj_ofBott_even C h1).symm).toFun
        ((C.diff 1).toFun ((toBottObj_ofBott_odd C h) ▸ x)) := by
  simp only [toBottFun, h, ↓reduceDIte, LinMap.comp, linMapCast]
  rfl

private def toBott_ofBott_iso {R : Type} [CommRing R] (C : BottDGMod R) :
    BottDGIso (toBottFun (ofBottFun C)) C where
  toFun n :=
    if h : n % 2 = 0 then
      have h0 : toBottObj (ofBottFun C) n = C.obj 0 := toBottObj_ofBott_even C h
      have hn : 0 + 2 * (n / 2) = n := by omega
      (linMapCast (congrArg C.obj hn)).comp ((iterBetaInt C 0 (n / 2)).comp (linMapCast h0))
    else
      have h1 : toBottObj (ofBottFun C) n = C.obj 1 := toBottObj_ofBott_odd C h
      have hn : 1 + 2 * (n / 2) = n := by omega
      (linMapCast (congrArg C.obj hn)).comp ((iterBetaInt C 1 (n / 2)).comp (linMapCast h1))
  invFun n :=
    if h : n % 2 = 0 then
      have h0 : C.obj 0 = toBottObj (ofBottFun C) n := (toBottObj_ofBott_even C h).symm
      have hn : n = 0 + 2 * (n / 2) := by omega
      (linMapCast h0).comp ((iterBetaIntInv C 0 (n / 2)).comp (linMapCast (congrArg C.obj hn)))
    else
      have h1 : C.obj 1 = toBottObj (ofBottFun C) n := (toBottObj_ofBott_odd C h).symm
      have hn : n = 1 + 2 * (n / 2) := by omega
      (linMapCast h1).comp ((iterBetaIntInv C 1 (n / 2)).comp (linMapCast (congrArg C.obj hn)))
  left_inv n x := by
    dsimp only [toBottFun] at x ⊢
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_symm_cancel, iterBetaInt_left_inv, cast_rmod_symm_cancel]
    · simp only [h, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_symm_cancel, iterBetaInt_left_inv, cast_rmod_symm_cancel]
  right_inv n y := by
    dsimp only [toBottFun]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_symm_cancel, iterBetaInt_right_inv, cast_rmod_symm_cancel]
    · simp only [h, ↓reduceDIte, LinMap.comp, linMapCast]
      rw [cast_rmod_symm_cancel, iterBetaInt_right_inv, cast_rmod_symm_cancel]
  comm_diff n x := by
    dsimp only [toBottFun] at x
    by_cases h : n % 2 = 0
    · have h1 : (n - 1) % 2 ≠ 0 := by omega
      rw [toBottFun_diff_ofBott_even C h h1]
      simp only [h, h1, ↓reduceDIte, toBottFun, LinMap.comp, linMapCast]
      rw [bott_diff_cast C (show (0 : Int) + 2 * (n / 2) = n by omega),
          iterBetaInt_comm_diff C 0 (n / 2), cast_rmod_symm_cancel (R := R),
          iterBetaInt_beta_base C, cast_rmod_trans, cast_rmod_trans]
      have hq : (n - 1) / 2 + 1 = n / 2 := by omega
      have hfin : ∀ (q₁ q₂ : Int) (hq' : q₁ = q₂) (v : (C.obj (-1)).carrier)
          (hA : (-1 : Int) + 2 * q₁ = n - 1) (hB : (-1 : Int) + 2 * q₂ = n - 1),
          (congrArg C.obj hA) ▸ (iterBetaInt C (-1) q₁).toFun v =
            (congrArg C.obj hB) ▸ (iterBetaInt C (-1) q₂).toFun v := by
        intro q₁ q₂ hq' v hA hB; subst hq'; rfl
      exact hfin (n / 2) ((n - 1) / 2 + 1) hq.symm _ (by omega) (by omega)
    · have h1 : (n - 1) % 2 = 0 := by omega
      rw [toBottFun_diff_ofBott_odd C h h1]
      simp only [h, h1, ↓reduceDIte, toBottFun, LinMap.comp, linMapCast]
      rw [bott_diff_cast C (show (1 : Int) + 2 * (n / 2) = n by omega),
          iterBetaInt_comm_diff C 1 (n / 2), cast_rmod_symm_cancel (R := R), cast_rmod_trans]
      have hq : (n - 1) / 2 = n / 2 := by omega
      have hfin : ∀ (q₁ q₂ : Int) (hq' : q₁ = q₂) (v : (C.obj 0).carrier)
          (hA : (0 : Int) + 2 * q₁ = n - 1) (hB : (0 : Int) + 2 * q₂ = n - 1),
          (congrArg C.obj hA) ▸ (iterBetaInt C 0 q₁).toFun v =
            (congrArg C.obj hB) ▸ (iterBetaInt C 0 q₂).toFun v := by
        intro q₁ q₂ hq' v hA hB; subst hq'; rfl
      exact hfin (n / 2) ((n - 1) / 2) hq.symm _ (by omega) (by omega)
  comm_beta n x := by
    dsimp only [toBottFun] at x
    by_cases h : n % 2 = 0
    · have h2 : (n + 2) % 2 = 0 := by omega
      simp only [h, h2, ↓reduceDIte, toBottFun, LinMap.comp, linMapCast]
      rw [bott_beta_cast C (show (0 : Int) + 2 * (n / 2) = n by omega),
          iterBetaInt_step_beta, cast_rmod_trans, cast_rmod_trans]
      have hq : (n + 2) / 2 = n / 2 + 1 := by omega
      have hfin : ∀ (q₁ q₂ : Int) (hq' : q₁ = q₂) (v : (C.obj 0).carrier)
          (hA : (0 : Int) + 2 * q₁ = n + 2) (hB : (0 : Int) + 2 * q₂ = n + 2),
          (congrArg C.obj hA) ▸ (iterBetaInt C 0 q₁).toFun v =
            (congrArg C.obj hB) ▸ (iterBetaInt C 0 q₂).toFun v := by
        intro q₁ q₂ hq' v hA hB; subst hq'; rfl
      exact hfin (n / 2 + 1) ((n + 2) / 2) hq.symm _ (by omega) (by omega)
    · have h2 : (n + 2) % 2 ≠ 0 := by omega
      simp only [h, h2, ↓reduceDIte, toBottFun, LinMap.comp, linMapCast]
      rw [bott_beta_cast C (show (1 : Int) + 2 * (n / 2) = n by omega),
          iterBetaInt_step_beta, cast_rmod_trans, cast_rmod_trans]
      have hq : (n + 2) / 2 = n / 2 + 1 := by omega
      have hfin : ∀ (q₁ q₂ : Int) (hq' : q₁ = q₂) (v : (C.obj 1).carrier)
          (hA : (1 : Int) + 2 * q₁ = n + 2) (hB : (1 : Int) + 2 * q₂ = n + 2),
          (congrArg C.obj hA) ▸ (iterBetaInt C 1 q₁).toFun v =
            (congrArg C.obj hB) ▸ (iterBetaInt C 1 q₂).toFun v := by
        intro q₁ q₂ hq' v hA hB; subst hq'; rfl
      exact hfin (n / 2 + 1) ((n + 2) / 2) hq.symm _ (by omega) (by omega)

private theorem per2_equiv_bott (R : Type) [CommRing R] :
    ∃ (toBott : Per2Complex R → BottDGMod R) (ofBott : BottDGMod R → Per2Complex R),
      (∀ M, ofBott (toBott M) = M) ∧
      (∀ C, Nonempty (BottDGIso (toBott (ofBott C)) C)) :=
  ⟨toBottFun, ofBottFun, ofBott_toBott, fun C => ⟨toBott_ofBott_iso C⟩⟩

/-! ## Section 3: Shift Involution and Homotopy-Equivalence Preservation -/

private def zeroHomotopy {R : Type} [CommRing R] {M N : Per2Complex R} (f : Per2Hom M N) :
    Per2Homotopy f f where
  s0 := linMapZero M.even N.odd
  s1 := linMapZero M.odd N.even
  htpy0 x := by
    simp only [linMapZero, linMap_map_zero, N.even.add_zero, rmod_add_neg_cancel]
  htpy1 y := by
    simp only [linMapZero, linMap_map_zero, N.odd.add_zero, rmod_add_neg_cancel]

private theorem shift_shift_equiv (R : Type) [CommRing R] (M : Per2Complex R) :
    Nonempty (Per2HomotopyEquiv (Per2Shift (Per2Shift M)) M) := by
  let toF : Per2Hom (Per2Shift (Per2Shift M)) M :=
    { f0 := LinMap.id M.even
      f1 := LinMap.id M.odd
      comm0 := fun x => by
        simp only [Per2Shift, LinMap.id]
        exact (rmod_neg_neg M.odd (M.d0.toFun x)).symm
      comm1 := fun y => by
        simp only [Per2Shift, LinMap.id]
        exact (rmod_neg_neg M.even (M.d1.toFun y)).symm }
  let invF : Per2Hom M (Per2Shift (Per2Shift M)) :=
    { f0 := LinMap.id M.even
      f1 := LinMap.id M.odd
      comm0 := fun x => by
        simp only [Per2Shift, LinMap.id]
        exact rmod_neg_neg M.odd (M.d0.toFun x)
      comm1 := fun y => by
        simp only [Per2Shift, LinMap.id]
        exact rmod_neg_neg M.even (M.d1.toFun y) }
  exact ⟨⟨toF, invF, zeroHomotopy (Per2Hom.id (Per2Shift (Per2Shift M))),
    zeroHomotopy (Per2Hom.id M)⟩⟩

private theorem exact_functor_preserves_equiv (R : Type) [CommRing R]
    (F : Per2ExactFunctor R) (M N : Per2Complex R)
    (he : Nonempty (Per2HomotopyEquiv M N)) :
    Nonempty (Per2HomotopyEquiv (F.mapObj M) (F.mapObj N)) := by
  rcases he with ⟨e⟩
  have hL : Per2Homotopy ((F.mapHom e.invFun).comp (F.mapHom e.toFun)) (Per2Hom.id (F.mapObj M)) := by
    rw [← F.map_comp, ← F.map_id]
    exact F.map_htpy e.leftHtpy
  have hR : Per2Homotopy ((F.mapHom e.toFun).comp (F.mapHom e.invFun)) (Per2Hom.id (F.mapObj N)) := by
    rw [← F.map_comp, ← F.map_id]
    exact F.map_htpy e.rightHtpy
  exact ⟨⟨F.mapHom e.toFun, F.mapHom e.invFun, hL, hR⟩⟩

/-! ## Section 4: Countable-Dimensional Closure -/

private theorem linComb_append {R : Type} [CommRing R] (M : RMod R) (gen : Nat → M.carrier)
    (c₁ c₂ : List (R × Nat)) :
    linComb M gen (c₁ ++ c₂) = M.add (linComb M gen c₁) (linComb M gen c₂) := by
  induction c₁ with
  | nil =>
    simp only [List.nil_append, linComb, List.foldr_nil]
    exact (M.zero_add _).symm
  | cons t ts ih =>
    simp only [List.cons_append, linComb, List.foldr_cons]
    change M.add (M.smul t.1 (gen t.2)) (linComb M gen (ts ++ c₂)) =
      M.add (M.add (M.smul t.1 (gen t.2)) (linComb M gen ts)) (linComb M gen c₂)
    rw [ih, M.add_assoc]

private theorem linComb_map_left {R : Type} [CommRing R] (M N : RMod R)
    (genM : Nat → M.carrier) (genN : Nat → N.carrier) (c : List (R × Nat)) :
    linComb (RMod.prod M N)
      (fun k => if k % 2 = 0 then (genM (k / 2), N.zero) else (M.zero, genN (k / 2)))
      (c.map (fun t => (t.1, 2 * t.2))) =
    (linComb M genM c, N.zero) := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, linComb, List.foldr_cons]
    have hev : (2 * t.2) % 2 = 0 := by omega
    have hdiv : (2 * t.2) / 2 = t.2 := by omega
    simp only [hev, ↓reduceIte, hdiv]
    change ((RMod.prod M N).add ((RMod.prod M N).smul t.1 (genM t.2, N.zero))
        (linComb (RMod.prod M N)
          (fun k => if k % 2 = 0 then (genM (k / 2), N.zero) else (M.zero, genN (k / 2)))
          (ts.map (fun t => (t.1, 2 * t.2))))) =
      (M.add (M.smul t.1 (genM t.2)) (linComb M genM ts), N.zero)
    rw [ih]
    exact Prod.ext rfl (by dsimp only; rw [rmod_smul_zero, N.add_zero])

private theorem linComb_map_right {R : Type} [CommRing R] (M N : RMod R)
    (genM : Nat → M.carrier) (genN : Nat → N.carrier) (c : List (R × Nat)) :
    linComb (RMod.prod M N)
      (fun k => if k % 2 = 0 then (genM (k / 2), N.zero) else (M.zero, genN (k / 2)))
      (c.map (fun t => (t.1, 2 * t.2 + 1))) =
    (M.zero, linComb N genN c) := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, linComb, List.foldr_cons]
    have hodd : (2 * t.2 + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * t.2 + 1) / 2 = t.2 := by omega
    simp only [hodd, ↓reduceIte, hdiv]
    change ((RMod.prod M N).add ((RMod.prod M N).smul t.1 (M.zero, genN t.2))
        (linComb (RMod.prod M N)
          (fun k => if k % 2 = 0 then (genM (k / 2), N.zero) else (M.zero, genN (k / 2)))
          (ts.map (fun t => (t.1, 2 * t.2 + 1))))) =
      (M.zero, N.add (N.smul t.1 (genN t.2)) (linComb N genN ts))
    rw [ih]
    exact Prod.ext (by dsimp only; rw [rmod_smul_zero, M.add_zero]) rfl

private theorem countablySpanned_prod {R : Type} [CommRing R] {M N : RMod R}
    (hM : CountablySpanned M) (hN : CountablySpanned N) :
    CountablySpanned (RMod.prod M N) := by
  rcases hM with ⟨genM, hgenM⟩
  rcases hN with ⟨genN, hgenN⟩
  refine ⟨fun k => if k % 2 = 0 then (genM (k / 2), N.zero) else (M.zero, genN (k / 2)), ?_⟩
  rintro ⟨x, y⟩
  rcases hgenM x with ⟨cM, hcM⟩
  rcases hgenN y with ⟨cN, hcN⟩
  refine ⟨cM.map (fun t => (t.1, 2 * t.2)) ++ cN.map (fun t => (t.1, 2 * t.2 + 1)), ?_⟩
  rw [linComb_append, linComb_map_left, linComb_map_right, hcM, hcN]
  exact Prod.ext (M.add_zero x) (N.zero_add y)

private theorem linComb_map_linMap {R : Type} [CommRing R] {M N : RMod R}
    (f : LinMap M N) (gen : Nat → M.carrier) (c : List (R × Nat)) :
    f.toFun (linComb M gen c) = linComb N (fun k => f.toFun (gen k)) c := by
  induction c with
  | nil =>
    simp only [linComb, List.foldr_nil]
    exact linMap_map_zero f
  | cons t ts ih =>
    simp only [linComb, List.foldr_cons]
    change f.toFun (M.add (M.smul t.1 (gen t.2)) (linComb M gen ts)) =
      N.add (N.smul t.1 (f.toFun (gen t.2))) (linComb N (fun k => f.toFun (gen k)) ts)
    rw [f.map_add, f.map_smul, ih]

private theorem countablySpanned_of_surj {R : Type} [CommRing R] {M N : RMod R}
    (f : LinMap M N) (hsurj : ∀ y : N.carrier, ∃ x : M.carrier, f.toFun x = y)
    (hM : CountablySpanned M) : CountablySpanned N := by
  rcases hM with ⟨genM, hgenM⟩
  refine ⟨fun k => f.toFun (genM k), fun y => ?_⟩
  rcases hsurj y with ⟨x, rfl⟩
  rcases hgenM x with ⟨c, hc⟩
  exact ⟨c, by rw [← linComb_map_linMap, hc]⟩

private theorem countablySpanned_pow {R : Type} [CommRing R] {M : RMod R}
    (hM : CountablySpanned M) : ∀ n : Nat, CountablySpanned (M.pow n)
  | 0 => ⟨fun _ => fun i => Fin.elim0 i, fun f => ⟨[], funext fun i => Fin.elim0 i⟩⟩
  | n + 1 => by
    have hprod : CountablySpanned (RMod.prod M (M.pow n)) :=
      countablySpanned_prod hM (countablySpanned_pow hM n)
    let consMap : LinMap (RMod.prod M (M.pow n)) (M.pow (n + 1)) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        map_add := fun p q => funext fun i => by
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        map_smul := fun r p => funext fun i => by
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl }
    refine countablySpanned_of_surj consMap (fun f => ?_) hprod
    refine ⟨(f 0, fun j => f j.succ), funext fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

private theorem tensorFreePer2_countable (R : Type) [CommRing R] (r0 r1 : Nat)
    (M : Per2Complex R) (he : CountablySpanned M.even) (ho : CountablySpanned M.odd) :
    CountablySpanned (tensorFreePer2 r0 r1 M).even ∧
    CountablySpanned (tensorFreePer2 r0 r1 M).odd :=
  ⟨countablySpanned_prod (countablySpanned_pow he r0) (countablySpanned_pow ho r1),
   countablySpanned_prod (countablySpanned_pow ho r0) (countablySpanned_pow he r1)⟩

/-! ## Section 5: Explicit Non-Trivial Tilting Complex Witness -/

private theorem tiltComplex_equiv_and_countable (R : Type) [CommRing R] (M : Per2Complex R) :
    Nonempty (Per2HomotopyEquiv (tiltComplex M) M) ∧
    (CountablySpanned M.even → CountablySpanned M.odd →
      CountablySpanned (tiltComplex M).even ∧ CountablySpanned (tiltComplex M).odd) := by
  constructor
  · let projF : Per2Hom (tiltComplex M) M :=
      { f0 :=
          { toFun := fun p => p.1
            map_add := fun _ _ => rfl
            map_smul := fun _ _ => rfl }
        f1 :=
          { toFun := fun q => q.1
            map_add := fun _ _ => rfl
            map_smul := fun _ _ => rfl }
        comm0 := fun _ => rfl
        comm1 := fun _ => rfl }
    let inclF : Per2Hom M (tiltComplex M) :=
      { f0 :=
          { toFun := fun x => (x, (M.even.zero, M.odd.zero))
            map_add := fun _ _ =>
              Prod.ext rfl (Prod.ext (M.even.add_zero M.even.zero).symm (M.odd.add_zero M.odd.zero).symm)
            map_smul := fun r _ =>
              Prod.ext rfl (Prod.ext (rmod_smul_zero M.even r).symm (rmod_smul_zero M.odd r).symm) }
        f1 :=
          { toFun := fun y => (y, (M.odd.zero, M.even.zero))
            map_add := fun _ _ =>
              Prod.ext rfl (Prod.ext (M.odd.add_zero M.odd.zero).symm (M.even.add_zero M.even.zero).symm)
            map_smul := fun r _ =>
              Prod.ext rfl (Prod.ext (rmod_smul_zero M.odd r).symm (rmod_smul_zero M.even r).symm) }
        comm0 := fun _ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · dsimp only [tiltComplex]
            rw [linMap_map_zero, M.odd.add_zero]
          · dsimp only [tiltComplex]
            rw [linMap_map_zero, rmod_neg_zero]
        comm1 := fun _ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · dsimp only [tiltComplex]
            rw [linMap_map_zero, M.even.add_zero]
          · dsimp only [tiltComplex]
            rw [linMap_map_zero, rmod_neg_zero] }
    let leftH : Per2Homotopy (inclF.comp projF) (Per2Hom.id (tiltComplex M)) :=
      { s0 :=
          { toFun := fun p => (M.odd.zero, (M.odd.zero, M.even.neg p.2.1))
            map_add := fun p q =>
              Prod.ext (M.odd.add_zero M.odd.zero).symm
                (Prod.ext (M.odd.add_zero M.odd.zero).symm (rmod_neg_add M.even p.2.1 q.2.1))
            map_smul := fun r p =>
              Prod.ext (rmod_smul_zero M.odd r).symm
                (Prod.ext (rmod_smul_zero M.odd r).symm (rmod_smul_neg M.even r p.2.1).symm) }
        s1 :=
          { toFun := fun q => (M.even.zero, (M.even.zero, M.odd.neg q.2.1))
            map_add := fun p q =>
              Prod.ext (M.even.add_zero M.even.zero).symm
                (Prod.ext (M.even.add_zero M.even.zero).symm (rmod_neg_add M.odd p.2.1 q.2.1))
            map_smul := fun r p =>
              Prod.ext (rmod_smul_zero M.even r).symm
                (Prod.ext (rmod_smul_zero M.even r).symm (rmod_smul_neg M.odd r p.2.1).symm) }
        htpy0 := fun p => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only [tiltComplex, Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id]
            rw [rmod_add_neg_cancel, linMap_map_zero, M.even.add_zero]
          · dsimp only [tiltComplex, Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id]
            rw [M.even.zero_add, linMap_map_zero, M.even.zero_add, M.even.add_zero]
          · dsimp only [tiltComplex, Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id]
            rw [M.odd.zero_add, linMap_map_neg, rmod_neg_neg, rmod_neg_add,
                ← M.odd.add_assoc, rmod_add_neg_cancel, M.odd.zero_add]
        htpy1 := fun q => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only [tiltComplex, Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id]
            rw [rmod_add_neg_cancel, linMap_map_zero, M.odd.add_zero]
          · dsimp only [tiltComplex, Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id]
            rw [M.odd.zero_add, linMap_map_zero, M.odd.zero_add, M.odd.add_zero]
          · dsimp only [tiltComplex, Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id]
            rw [M.even.zero_add, linMap_map_neg, rmod_neg_neg, rmod_neg_add,
                ← M.even.add_assoc, rmod_add_neg_cancel, M.even.zero_add] }
    exact ⟨⟨projF, inclF, leftH, zeroHomotopy (Per2Hom.id M)⟩⟩
  · intro he ho
    exact ⟨countablySpanned_prod he (countablySpanned_prod he ho),
           countablySpanned_prod ho (countablySpanned_prod ho he)⟩

end OMA.P_mo_201791

theorem OMA.solution : type_of% @OMA.S_mo_201791.main :=
  ⟨OMA.P_mo_201791.per2_equiv_bott,
   OMA.P_mo_201791.shift_shift_equiv,
   OMA.P_mo_201791.exact_functor_preserves_equiv,
   OMA.P_mo_201791.tensorFreePer2_countable,
   OMA.P_mo_201791.tiltComplex_equiv_and_countable⟩
