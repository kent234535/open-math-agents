import OMAStatements.S_mo_500242

/-!
# Complete First-Principles Proof for `mo-500242`

Proves `OMA.S_mo_500242.main` without `Classical.choice`:
1. `TotPi` is a cochain complex (`D ∘ D = 0`) and `augMap` is a chain map.
2. Unified finite-support descent theorem yielding both bounded-below descent
   ([BS15, Prop. 3.3.6] / Stacks 0DC1) and finite-horizontal-dimension descent ([LO08, 2.2]).
3. Explicit unbounded counterexample `staircaseDC`: row-exact, column-acyclic, `TotPi`-acyclic,
   yet `H^0(K) ≅ Z`, so `¬ IsQuasiIsoOnH staircaseDC`.
4. Every bounded-below row truncation `truncRow m` satisfies descent, while `doubleTower`
   exhibits `lim = 0` and `lim^1 ≠ 0` (the non-left-completeness obstruction).
-/

namespace OMA.P_mo_500242

open OMA.S_mo_500242

/-! ## Section 1: Abelian Group Helpers, Transport, and `TotPi` Differential -/

private theorem ab_add_right_neg (A : AbGroup) (a : A.G) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.G) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.neg (A.neg a) := by
    rw [A.add_left_neg, A.add_zero]
  have h2 : A.add (A.add (A.neg (A.neg a)) (A.neg a)) a = a := by
    rw [A.add_left_neg, A.zero_add]
  rw [A.add_assoc] at h2
  exact h1.symm.trans h2

private theorem ab_neg_add (A : AbGroup) (a b : A.G) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    calc A.add (A.add (A.neg a) (A.neg b)) (A.add a b)
        = A.add (A.neg a) (A.add (A.neg b) (A.add a b)) := A.add_assoc _ _ _
      _ = A.add (A.neg a) (A.add (A.neg b) (A.add b a)) := by rw [A.add_comm a b]
      _ = A.add (A.neg a) (A.add (A.add (A.neg b) b) a) := by rw [← A.add_assoc (A.neg b) b a]
      _ = A.add (A.neg a) a := by rw [A.add_left_neg, A.zero_add]
      _ = A.zero := A.add_left_neg a
  have h2 : A.add (A.neg (A.add a b)) (A.add a b) = A.zero := A.add_left_neg (A.add a b)
  have h3 : A.add (A.add (A.neg (A.add a b)) (A.add a b)) (A.add (A.neg a) (A.neg b)) =
      A.add (A.neg a) (A.neg b) := by
    rw [h2, A.zero_add]
  have h4 : A.add (A.neg (A.add a b)) (A.add (A.add a b) (A.add (A.neg a) (A.neg b))) =
      A.neg (A.add a b) := by
    rw [A.add_comm (A.add a b), h1, A.add_zero]
  rw [A.add_assoc] at h3
  exact h4.symm.trans h3

private theorem ab_add_neg_cancel_right (A : AbGroup) (a b : A.G) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, A.add_zero]

private theorem castAb_rfl {F : Int → AbGroup} {q : Int} (h : q = q) (x : (F q).G) :
    castAb h x = x := rfl

private theorem castAb_trans {F : Int → AbGroup} {q1 q2 q3 : Int}
    (h1 : q1 = q2) (h2 : q2 = q3) (x : (F q1).G) :
    castAb h2 (castAb h1 x) = castAb (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem castAb_zero {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) :
    castAb (F := F) h (F q1).zero = (F q2).zero := by
  subst h; rfl

private theorem castAb_add {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) (x y : (F q1).G) :
    castAb (F := F) h ((F q1).add x y) = (F q2).add (castAb h x) (castAb h y) := by
  subst h; rfl

private theorem castAb_neg {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) (x : (F q1).G) :
    castAb (F := F) h ((F q1).neg x) = (F q2).neg (castAb h x) := by
  subst h; rfl

private theorem castAb_altSign {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2)
    (p : Nat) (x : (F q1).G) :
    castAb (F := F) h (altSign (F q1) p x) = altSign (F q2) p (castAb h x) := by
  subst h; rfl

private theorem castAb_eq_iff {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2)
    (x : (F q1).G) (y : (F q2).G) :
    castAb (F := F) h x = y ↔ x = castAb h.symm y := by
  subst h; rfl

private theorem altSign_zero (A : AbGroup) (p : Nat) : altSign A p A.zero = A.zero := by
  simp only [altSign]
  split
  · rfl
  · exact ab_neg_zero A

private theorem altSign_add (A : AbGroup) (p : Nat) (x y : A.G) :
    altSign A p (A.add x y) = A.add (altSign A p x) (altSign A p y) := by
  simp only [altSign]
  split
  · rfl
  · exact ab_neg_add A x y

private theorem altSign_neg (A : AbGroup) (p : Nat) (x : A.G) :
    altSign A p (A.neg x) = A.neg (altSign A p x) := by
  simp only [altSign]
  split
  · rfl
  · rfl

private theorem altSign_succ (A : AbGroup) (p : Nat) (x : A.G) :
    altSign A (p + 1) x = A.neg (altSign A p x) := by
  simp only [altSign]
  have h : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases h with hp | hp
  · have hp1 : (p + 1) % 2 ≠ 0 := by omega
    simp only [hp, hp1, ↓reduceIte]
  · have hp0 : p % 2 ≠ 0 := by omega
    have hp1 : (p + 1) % 2 = 0 := by omega
    simp only [hp0, hp1, ↓reduceIte]
    exact (ab_neg_neg A x).symm

private theorem altSign_hom {A B : AbGroup} (f : AbHom A B) (p : Nat) (x : A.G) :
    f.toFun (altSign A p x) = altSign B p (f.toFun x) := by
  simp only [altSign]
  split
  · rfl
  · exact f.map_neg x

private theorem dvTot_zero (DC : AugDoubleComplex) (n : Int) (p : Nat) :
    dvTot DC n p (DC.C p (n - p)).zero = (DC.C p ((n + 1) - p)).zero := by
  simp only [dvTot, (DC.dv p (n - p)).map_zero, castAb_zero]

private theorem dvTot_add (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x y : (DC.C p (n - p)).G) :
    dvTot DC n p ((DC.C p (n - p)).add x y) =
      (DC.C p ((n + 1) - p)).add (dvTot DC n p x) (dvTot DC n p y) := by
  simp only [dvTot, (DC.dv p (n - p)).map_add, castAb_add]

private theorem dvTot_neg (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) :
    dvTot DC n p ((DC.C p (n - p)).neg x) =
      (DC.C p ((n + 1) - p)).neg (dvTot DC n p x) := by
  simp only [dvTot, (DC.dv p (n - p)).map_neg, castAb_neg]

private theorem dvTot_altSign (DC : AugDoubleComplex) (n : Int) (p k : Nat)
    (x : (DC.C p (n - p)).G) :
    dvTot DC n p (altSign (DC.C p (n - p)) k x) =
      altSign (DC.C p ((n + 1) - p)) k (dvTot DC n p x) := by
  simp only [dvTot, altSign_hom, castAb_altSign]

private theorem dhTot_zero (DC : AugDoubleComplex) (n : Int) (p : Nat) :
    dhTot DC n p (DC.C p (n - p)).zero = (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).zero := by
  simp only [dhTot, (DC.dh p (n - p)).map_zero, castAb_zero]; rfl

private theorem dhTot_add (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x y : (DC.C p (n - p)).G) :
    dhTot DC n p ((DC.C p (n - p)).add x y) =
      (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).add (dhTot DC n p x) (dhTot DC n p y) := by
  simp only [dhTot, (DC.dh p (n - p)).map_add, castAb_add]; rfl

private theorem dhTot_neg (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) :
    dhTot DC n p ((DC.C p (n - p)).neg x) =
      (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).neg (dhTot DC n p x) := by
  simp only [dhTot, (DC.dh p (n - p)).map_neg, castAb_neg]; rfl

private theorem dhTot_altSign (DC : AugDoubleComplex) (n : Int) (p k : Nat)
    (x : (DC.C p (n - p)).G) :
    dhTot DC n p (altSign (DC.C p (n - p)) k x) =
      altSign (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))) k (dhTot DC n p x) := by
  simp only [dhTot, altSign_hom, castAb_altSign]; rfl

private theorem dv_castAb (DC : AugDoubleComplex) (p : Nat) {q1 q2 : Int} (h : q1 = q2)
    (x : (DC.C p q1).G) :
    (DC.dv p q2).toFun (castAb (F := DC.C p) h x) =
      castAb (F := DC.C p) (by omega : q1 + 1 = q2 + 1) ((DC.dv p q1).toFun x) := by
  subst h; rfl

private theorem dh_castAb (DC : AugDoubleComplex) (p : Nat) {q1 q2 : Int} (h : q1 = q2)
    (x : (DC.C p q1).G) :
    (DC.dh p q2).toFun (castAb (F := DC.C p) h x) =
      castAb (F := DC.C (p + 1)) h ((DC.dh p q1).toFun x) := by
  subst h; rfl

private theorem dvTot_dvTot (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) :
    dvTot DC (n + 1) p (dvTot DC n p x) = (DC.C p ((n + 1 + 1) - p)).zero := by
  simp only [dvTot]
  rw [dv_castAb DC p (by omega : (n - p) + 1 = (n + 1) - p), castAb_trans, DC.dv_sq, castAb_zero]

private theorem dhTot_dhTot (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) :
    dhTot DC (n + 1) (p + 1) (dhTot DC n p x) =
      (DC.C (p + 2) ((n + 1 + 1) - (p + 2 : Nat))).zero := by
  simp only [dhTot]
  rw [dh_castAb DC (p + 1) (by omega : n - p = (n + 1) - (p + 1 : Nat)), castAb_trans,
      DC.dh_sq, castAb_zero]; rfl

private theorem dhTot_dvTot (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x : (DC.C p (n - p)).G) :
    dhTot DC (n + 1) p (dvTot DC n p x) = dvTot DC (n + 1) (p + 1) (dhTot DC n p x) := by
  simp only [dhTot, dvTot]
  rw [dh_castAb DC p (by omega : (n - p) + 1 = (n + 1) - p),
      dv_castAb DC (p + 1) (by omega : n - p = (n + 1) - (p + 1 : Nat)),
      castAb_trans, castAb_trans, DC.dh_dv]

private theorem totPiDiff_sq (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) (p : Nat) :
    totPiDiff DC (n + 1) (totPiDiff DC n a) p = (DC.C p ((n + 1 + 1) - p)).zero := by
  match p with
  | 0 =>
    simp only [totPiDiff]
    exact dvTot_dvTot DC n 0 (a 0)
  | 1 =>
    simp only [totPiDiff]
    rw [dvTot_add, dvTot_altSign, dvTot_dvTot, altSign_zero,
        (DC.C 1 ((n + 1 + 1) - (1 : Nat))).add_zero, dhTot_dvTot]
    have h1 : altSign (DC.C 1 ((n + 1 + 1) - (1 : Nat))) 1
        (dvTot DC (n + 1) 1 (dhTot DC n 0 (a 0))) =
        (DC.C 1 ((n + 1 + 1) - (1 : Nat))).neg (dvTot DC (n + 1) 1 (dhTot DC n 0 (a 0))) := by
      simp only [altSign]; rfl
    rw [h1]
    exact ab_add_right_neg _ _
  | p + 2 =>
    simp only [totPiDiff]
    rw [dhTot_add, dhTot_dhTot, (DC.C (p + 2) ((n + 1 + 1) - (p + 2 : Nat))).zero_add,
        dhTot_altSign, dhTot_dvTot]
    rw [dvTot_add, dvTot_altSign, dvTot_dvTot, altSign_zero,
        (DC.C (p + 2) ((n + 1 + 1) - (p + 2 : Nat))).add_zero]
    rw [altSign_succ _ (p + 1)]
    exact ab_add_right_neg _ _

private theorem totPiDiff_augMap (DC : AugDoubleComplex) (n : Int) (x : (DC.K n).G) (p : Nat) :
    totPiDiff DC n (augMap DC n x) p = augMap DC (n + 1) ((DC.dK n).toFun x) p := by
  match p with
  | 0 =>
    simp only [totPiDiff, augMap, dvTot]
    rw [dv_castAb DC 0 (by omega : n = n - (0 : Nat)), castAb_trans, DC.dv_eps]
  | 1 =>
    simp only [totPiDiff, augMap, dhTot]
    rw [dvTot_zero, altSign_zero, (DC.C 1 ((n + 1) - (1 : Nat))).add_zero]
    rw [dh_castAb DC 0 (by omega : n = n - (0 : Nat)), castAb_trans, DC.dh_eps, castAb_zero]; rfl
  | p + 2 =>
    simp only [totPiDiff, augMap]
    rw [dhTot_zero, dvTot_zero, altSign_zero, (DC.C (p + 2) ((n + 1) - (p + 2 : Nat))).add_zero]

private theorem totPiDiff_add (DC : AugDoubleComplex) (n : Int) (a b : TotPiObj DC n) (p : Nat) :
    totPiDiff DC n (fun k => (DC.C k (n - k)).add (a k) (b k)) p =
      (DC.C p ((n + 1) - p)).add (totPiDiff DC n a p) (totPiDiff DC n b p) := by
  match p with
  | 0 =>
    simp only [totPiDiff]
    exact dvTot_add DC n 0 (a 0) (b 0)
  | p + 1 =>
    simp only [totPiDiff]
    rw [dhTot_add, dvTot_add, altSign_add]
    let G := DC.C (p + 1) ((n + 1) - (p + 1 : Nat))
    change G.add (G.add _ _) (G.add _ _) = G.add (G.add _ _) (G.add _ _)
    rw [G.add_assoc, ← G.add_assoc (dhTot DC n p (b p)),
        G.add_comm (dhTot DC n p (b p)), G.add_assoc (altSign G (p + 1) _), ← G.add_assoc]

private theorem totPiDiff_neg (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) (p : Nat) :
    totPiDiff DC n (fun k => (DC.C k (n - k)).neg (a k)) p =
      (DC.C p ((n + 1) - p)).neg (totPiDiff DC n a p) := by
  match p with
  | 0 =>
    simp only [totPiDiff]
    exact dvTot_neg DC n 0 (a 0)
  | p + 1 =>
    simp only [totPiDiff]
    rw [dhTot_neg, dvTot_neg, altSign_neg, ab_neg_add]

private theorem totPiDiff_zero (DC : AugDoubleComplex) (n : Int) (p : Nat) :
    totPiDiff DC n (fun k => (DC.C k (n - k)).zero) p = (DC.C p ((n + 1) - p)).zero := by
  match p with
  | 0 => exact dvTot_zero DC n 0
  | p + 1 =>
    simp only [totPiDiff, dhTot_zero, dvTot_zero, altSign_zero,
      (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).add_zero]

/-! ## Section 2: Unified Finite-Support Descent Theorem (Pillars 2 & 3) -/

/-- A cochain in `TotPiObj DC n` concentrated at a single horizontal degree `m`. -/
private def singleTot (DC : AugDoubleComplex) (n : Int) (m : Nat)
    (u : (DC.C m (n - m)).G) : TotPiObj DC n :=
  fun p =>
    if h : p = m then
      h ▸ u
    else
      (DC.C p (n - p)).zero

private theorem singleTot_self (DC : AugDoubleComplex) (n : Int) (m : Nat)
    (u : (DC.C m (n - m)).G) : singleTot DC n m u m = u := by
  simp only [singleTot, ↓reduceDIte]

private theorem singleTot_ne (DC : AugDoubleComplex) (n : Int) (m p : Nat)
    (u : (DC.C m (n - m)).G) (h : p ≠ m) :
    singleTot DC n m u p = (DC.C p (n - p)).zero := by
  simp only [singleTot, h, ↓reduceDIte]

private theorem totPiDiff_singleTot_succ (DC : AugDoubleComplex) (n : Int) (m : Nat)
    (u : (DC.C m (n - m)).G) :
    totPiDiff DC n (singleTot DC n m u) (m + 1) = dhTot DC n m u := by
  simp only [totPiDiff, singleTot_self, singleTot_ne DC n m (m + 1) u (by omega),
    dvTot_zero, altSign_zero, (DC.C (m + 1) ((n + 1) - (m + 1 : Nat))).add_zero]

private theorem totPiDiff_singleTot_gt (DC : AugDoubleComplex) (n : Int) (m p : Nat)
    (u : (DC.C m (n - m)).G) (hp : m + 1 < p) :
    totPiDiff DC n (singleTot DC n m u) p = (DC.C p ((n + 1) - p)).zero := by
  match p with
  | 0 => omega
  | p' + 1 =>
    simp only [totPiDiff,
      singleTot_ne DC n m p' u (by omega),
      singleTot_ne DC n m (p' + 1) u (by omega),
      dhTot_zero, dvTot_zero, altSign_zero,
      (DC.C (p' + 1) ((n + 1) - (p' + 1 : Nat))).add_zero]

private theorem totPiDiff_castStep (DC : AugDoubleComplex) {n1 n2 : Int} (h : n1 = n2)
    (a : TotPiObj DC n1) (p : Nat) :
    castAb (F := DC.C p) (by omega : (n1 + 1) - p = (n2 + 1) - p) (totPiDiff DC n1 a p) =
      totPiDiff DC n2 (fun k => castAb (F := DC.C k) (by omega : n1 - k = n2 - k) (a k)) p := by
  subst h
  rfl

private theorem surj_of_vanish (DC : AugDoubleComplex) (hEx : IsRowExact DC) (n : Int) :
    ∀ (m : Nat) (a : TotPiObj DC n),
      (∀ p : Nat, totPiDiff DC n a p = (DC.C p ((n + 1) - p)).zero) →
      (∀ p : Nat, m < p → a p = (DC.C p (n - p)).zero) →
      ∃ (x : (DC.K n).G) (b : TotPiObj DC (n - 1)),
        (DC.dK n).toFun x = (DC.K (n + 1)).zero ∧
        ∀ p : Nat,
          a p = (DC.C p (n - p)).add (augMap DC n x p)
            (castAb (by omega : (n - 1) + 1 - p = n - p) (totPiDiff DC (n - 1) b p)) := by
  intro m
  induction m with
  | zero =>
    intro a haD haV
    have hD1 := haD 1
    simp only [totPiDiff, haV 1 (by omega), dvTot_zero, altSign_zero,
      (DC.C 1 ((n + 1) - (1 : Nat))).add_zero, dhTot] at hD1
    have hdh0 : (DC.dh 0 (n - (0 : Nat))).toFun (a 0) = (DC.C 1 (n - (0 : Nat))).zero := by
      rw [castAb_eq_iff] at hD1
      exact hD1.trans (castAb_zero _)
    rcases (hEx (n - (0 : Nat))).2.1 (a 0) hdh0 with ⟨x0, hx0⟩
    let x : (DC.K n).G := castAb (F := DC.K) (by omega : n - (0 : Nat) = n) x0
    have hx_eps : augMap DC n x 0 = a 0 := by
      simp only [augMap, x]
      have hsub : ∀ {q1 q2 : Int} (hq : q1 = q2) (v : (DC.K q1).G),
          castAb (F := DC.C 0) hq ((DC.eps q1).toFun v) =
            (DC.eps q2).toFun (castAb (F := DC.K) hq v) := by
        intro q1 q2 hq v; subst hq; rfl
      rw [← hsub (by omega : n - (0 : Nat) = n) x0, castAb_trans, castAb_rfl]
      exact hx0
    have hdKx : (DC.dK n).toFun x = (DC.K (n + 1)).zero := by
      have hD0 := haD 0
      simp only [totPiDiff] at hD0
      have h0eq : totPiDiff DC n (augMap DC n x) 0 = (DC.C 0 ((n + 1) - (0 : Nat))).zero := by
        simp only [totPiDiff, hx_eps]
        exact hD0
      rw [totPiDiff_augMap] at h0eq
      simp only [augMap] at h0eq
      rw [castAb_eq_iff, castAb_zero] at h0eq
      exact (hEx (n + 1)).1 ((DC.dK n).toFun x) (DC.K (n + 1)).zero
        (h0eq.trans (DC.eps (n + 1)).map_zero.symm)
    refine ⟨x, fun p => (DC.C p ((n - 1) - p)).zero, hdKx, ?_⟩
    intro p
    rw [totPiDiff_zero, castAb_zero, (DC.C p (n - p)).add_zero]
    match p with
    | 0 => exact hx_eps.symm
    | p' + 1 => simp only [augMap]; exact haV (p' + 1) (by omega)
  | succ m ih =>
    intro a haD haV
    have hDm2 := haD (m + 2)
    simp only [totPiDiff, haV (m + 2) (by omega), dvTot_zero, altSign_zero,
      (DC.C (m + 2) ((n + 1) - (m + 2 : Nat))).add_zero, dhTot] at hDm2
    rw [castAb_eq_iff] at hDm2
    have hDm2' : (DC.dh (m + 1) (n - (m + 1 : Nat))).toFun (a (m + 1)) =
        (DC.C (m + 2) (n - (m + 1 : Nat))).zero := hDm2.trans (castAb_zero _)
    rcases (hEx (n - (m + 1 : Nat))).2.2 m (a (m + 1)) hDm2' with ⟨u0, hu0⟩
    let u : (DC.C m ((n - 1) - m)).G :=
      castAb (F := DC.C m) (by omega : n - (m + 1 : Nat) = (n - 1) - m) u0
    let bStep : TotPiObj DC (n - 1) := singleTot DC (n - 1) m u
    let db : TotPiObj DC n := fun p =>
      castAb (F := DC.C p) (by omega : (n - 1) + 1 - p = n - p) (totPiDiff DC (n - 1) bStep p)
    let a' : TotPiObj DC n := fun p => (DC.C p (n - p)).add (a p) ((DC.C p (n - p)).neg (db p))
    have hdbD : ∀ p : Nat, totPiDiff DC n db p = (DC.C p ((n + 1) - p)).zero := by
      intro p
      have h1 := totPiDiff_castStep DC (by omega : (n - 1) + 1 = n) (totPiDiff DC (n - 1) bStep) p
      have h2 := totPiDiff_sq DC (n - 1) bStep p
      rw [h2, castAb_zero] at h1
      exact h1.symm
    have ha'D : ∀ p : Nat, totPiDiff DC n a' p = (DC.C p ((n + 1) - p)).zero := by
      intro p
      have hadd := totPiDiff_add DC n a (fun k => (DC.C k (n - k)).neg (db k)) p
      have hneg := totPiDiff_neg DC n db p
      change totPiDiff DC n (fun k => (DC.C k (n - k)).add (a k) ((DC.C k (n - k)).neg (db k))) p = _
      rw [hadd, hneg, haD p, hdbD p, ab_neg_zero,
          (DC.C p ((n + 1) - p)).add_zero]
    have hdb_m1 : db (m + 1) = a (m + 1) := by
      simp only [db, bStep, totPiDiff_singleTot_succ, dhTot, u]
      rw [dh_castAb DC m (by omega : n - (m + 1 : Nat) = (n - 1) - m),
          castAb_trans, castAb_trans, castAb_rfl]
      exact hu0
    have ha'V : ∀ p : Nat, m < p → a' p = (DC.C p (n - p)).zero := by
      intro p hp
      by_cases hpm : p = m + 1
      · subst hpm
        simp only [a', hdb_m1]
        exact ab_add_right_neg _ _
      · have hgt : m + 1 < p := by omega
        simp only [a', db, bStep, totPiDiff_singleTot_gt DC (n - 1) m p u hgt,
          castAb_zero, ab_neg_zero, (DC.C p (n - p)).add_zero]
        exact haV p hgt
    rcases ih a' ha'D ha'V with ⟨x, b', hxD, ha'Eq⟩
    refine ⟨x, fun p => (DC.C p ((n - 1) - p)).add (b' p) (bStep p), hxD, ?_⟩
    intro p
    rw [totPiDiff_add, castAb_add]
    have hp := ha'Eq p
    have hcomb := congrArg (fun v => (DC.C p (n - p)).add v (db p)) hp
    dsimp only [a'] at hcomb
    rw [ab_add_neg_cancel_right] at hcomb
    rw [hcomb, (DC.C p (n - p)).add_assoc]

private theorem inj_of_vanish (DC : AugDoubleComplex) (hEx : IsRowExact DC) (n : Int)
    (x : (DC.K n).G) :
    ∀ (m : Nat) (b : TotPiObj DC (n - 1)),
      (∀ p : Nat,
        castAb (F := DC.C p) (by omega : (n - 1) + 1 - p = n - p)
          (totPiDiff DC (n - 1) b p) = augMap DC n x p) →
      (∀ p : Nat, m < p → b p = (DC.C p ((n - 1) - p)).zero) →
      ∃ y : (DC.K (n - 1)).G,
        castAb (F := DC.K) (by omega : (n - 1) + 1 = n) ((DC.dK (n - 1)).toFun y) = x := by
  intro m
  induction m with
  | zero =>
    intro b hbEq hbV
    have h1 := hbEq 1
    simp only [augMap, totPiDiff, hbV 1 (by omega), dvTot_zero, altSign_zero,
      (DC.C 1 (((n - 1) + 1) - (1 : Nat))).add_zero, dhTot] at h1
    rw [castAb_trans, castAb_eq_iff, castAb_zero] at h1
    rcases (hEx ((n - 1) - (0 : Nat))).2.1 (b 0) h1 with ⟨y0, hy0⟩
    let y : (DC.K (n - 1)).G := castAb (F := DC.K) (by omega : (n - 1) - (0 : Nat) = n - 1) y0
    have hy_eps : augMap DC (n - 1) y 0 = b 0 := by
      simp only [augMap, y]
      have hsub : ∀ {q1 q2 : Int} (hq : q1 = q2) (v : (DC.K q1).G),
          castAb (F := DC.C 0) hq ((DC.eps q1).toFun v) =
            (DC.eps q2).toFun (castAb (F := DC.K) hq v) := by
        intro q1 q2 hq v; subst hq; rfl
      rw [← hsub (by omega : (n - 1) - (0 : Nat) = n - 1) y0, castAb_trans, castAb_rfl]
      exact hy0
    have h0 := hbEq 0
    have h0' : castAb (F := DC.C 0) (by omega : (n - 1) + 1 - (0 : Nat) = n - (0 : Nat))
        (totPiDiff DC (n - 1) (augMap DC (n - 1) y) 0) = augMap DC n x 0 := by
      simpa only [totPiDiff, hy_eps] using h0
    rw [totPiDiff_augMap] at h0'
    simp only [augMap] at h0'
    rw [castAb_trans] at h0'
    have hsub2 : ∀ {q1 q2 : Int} (hq : q1 = q2) (v : (DC.K q1).G),
        castAb (F := DC.C 0) hq ((DC.eps q1).toFun v) =
          (DC.eps q2).toFun (castAb (F := DC.K) hq v) := by
      intro q1 q2 hq v; subst hq; rfl
    have heps_eq : (DC.eps n).toFun
        (castAb (F := DC.K) (by omega : (n - 1) + 1 = n) ((DC.dK (n - 1)).toFun y)) =
        (DC.eps n).toFun x := by
      rw [← hsub2 (by omega : (n - 1) + 1 = n)]
      have h1' : castAb (F := DC.C 0) (by omega : n = n - (0 : Nat))
          (castAb (F := DC.C 0) (by omega : (n - 1) + 1 = n) ((DC.eps ((n - 1) + 1)).toFun ((DC.dK (n - 1)).toFun y))) =
          castAb (F := DC.C 0) (by omega : n = n - (0 : Nat)) ((DC.eps n).toFun x) := by
        rw [castAb_trans]; exact h0'
      have h2' := congrArg (castAb (F := DC.C 0) (by omega : n - (0 : Nat) = n)) h1'
      rw [castAb_trans, castAb_trans, castAb_trans, castAb_rfl] at h2'
      exact h2'
    exact ⟨y, (hEx n).1 _ _ heps_eq⟩
  | succ m ih =>
    intro b hbEq hbV
    have h2 := hbEq (m + 2)
    simp only [augMap, totPiDiff, hbV (m + 2) (by omega), dvTot_zero, altSign_zero,
      (DC.C (m + 2) (((n - 1) + 1) - (m + 2 : Nat))).add_zero, dhTot] at h2
    rw [castAb_trans, castAb_eq_iff, castAb_zero] at h2
    rcases (hEx ((n - 1) - (m + 1 : Nat))).2.2 m (b (m + 1)) h2 with ⟨u0, hu0⟩
    let u : (DC.C m ((n - 2) - m)).G :=
      castAb (F := DC.C m) (by omega : (n - 1) - (m + 1 : Nat) = (n - 2) - m) u0
    let cStep : TotPiObj DC (n - 2) := singleTot DC (n - 2) m u
    let dc : TotPiObj DC (n - 1) := fun p =>
      castAb (F := DC.C p) (by omega : (n - 2) + 1 - p = (n - 1) - p)
        (totPiDiff DC (n - 2) cStep p)
    let b' : TotPiObj DC (n - 1) := fun p =>
      (DC.C p ((n - 1) - p)).add (b p) ((DC.C p ((n - 1) - p)).neg (dc p))
    have hdcD : ∀ p : Nat, totPiDiff DC (n - 1) dc p = (DC.C p (((n - 1) + 1) - p)).zero := by
      intro p
      have h1 := totPiDiff_castStep DC (by omega : (n - 2) + 1 = n - 1)
        (totPiDiff DC (n - 2) cStep) p
      have h2 := totPiDiff_sq DC (n - 2) cStep p
      rw [h2, castAb_zero] at h1
      exact h1.symm
    have hb'Eq : ∀ p : Nat,
        castAb (F := DC.C p) (by omega : (n - 1) + 1 - p = n - p)
          (totPiDiff DC (n - 1) b' p) = augMap DC n x p := by
      intro p
      have hadd := totPiDiff_add DC (n - 1) b (fun k => (DC.C k ((n - 1) - k)).neg (dc k)) p
      have hneg := totPiDiff_neg DC (n - 1) dc p
      change castAb _ (totPiDiff DC (n - 1)
        (fun k => (DC.C k ((n - 1) - k)).add (b k) ((DC.C k ((n - 1) - k)).neg (dc k))) p) = _
      rw [hadd, hneg, hdcD p, ab_neg_zero,
          (DC.C p (((n - 1) + 1) - p)).add_zero]
      exact hbEq p
    have hdc_m1 : dc (m + 1) = b (m + 1) := by
      simp only [dc, cStep, totPiDiff_singleTot_succ, dhTot, u]
      rw [dh_castAb DC m (by omega : (n - 1) - (m + 1 : Nat) = (n - 2) - m),
          castAb_trans, castAb_trans, castAb_rfl]
      exact hu0
    have hb'V : ∀ p : Nat, m < p → b' p = (DC.C p ((n - 1) - p)).zero := by
      intro p hp
      by_cases hpm : p = m + 1
      · subst hpm
        simp only [b', hdc_m1]
        exact ab_add_right_neg _ _
      · have hgt : m + 1 < p := by omega
        simp only [b', dc, cStep, totPiDiff_singleTot_gt DC (n - 2) m p u hgt,
          castAb_zero, ab_neg_zero, (DC.C p ((n - 1) - p)).add_zero]
        exact hbV p hgt
    exact ih b' hb'Eq hb'V

private theorem descent_of_boundedBelow (DC : AugDoubleComplex)
    (hEx : IsRowExact DC) (hBB : IsBoundedBelow DC) : IsQuasiIsoOnH DC := by
  rcases hBB with ⟨q0, hq0⟩
  intro n
  let N : Nat := Int.toNat (n - q0)
  refine ⟨?_, ?_⟩
  · intro x _ ⟨b, hb⟩
    exact inj_of_vanish DC hEx n x N b hb (fun p hp => hq0 p ((n - 1) - p) (by omega) (b p))
  · intro a ha
    exact surj_of_vanish DC hEx n N a ha (fun p hp => hq0 p (n - p) (by omega) (a p))

private theorem descent_of_finiteHorizDim (DC : AugDoubleComplex)
    (hEx : IsRowExact DC) (hFH : HasFiniteHorizDim DC) : IsQuasiIsoOnH DC := by
  rcases hFH with ⟨N, hN⟩
  intro n
  refine ⟨?_, ?_⟩
  · intro x _ ⟨b, hb⟩
    exact inj_of_vanish DC hEx n x N b hb (fun p hp => hN p ((n - 1) - p) hp (b p))
  · intro a ha
    exact surj_of_vanish DC hEx n N a ha (fun p hp => hN p (n - p) hp (a p))

/-! ## Section 3: Explicit Unbounded Counterexample (`staircaseDC`) and Truncations -/

private def abCast {A B : AbGroup} (h : A = B) (x : A.G) : B.G := h ▸ x

private theorem idIntHom_transport_toFun {A B : AbGroup} (h1 : A = intAb) (h2 : B = intAb)
    (x : A.G) :
    ((h1 ▸ h2 ▸ idIntHom : AbHom A B)).toFun x = abCast h2.symm (abCast h1 x) := by
  subst h1; subst h2; rfl

private theorem abCast_symm {A B : AbGroup} (h : A = B) (x : A.G) :
    abCast h.symm (abCast h x) = x := by
  subst h; rfl

private theorem abCast_symm' {A B : AbGroup} (h : A = B) (v : B.G) :
    abCast h (abCast h.symm v) = v := by
  subst h; rfl

private theorem abCast_zero {A B : AbGroup} (h : A = B) :
    abCast h A.zero = B.zero := by
  subst h; rfl

private theorem abCast_add {A B : AbGroup} (h : A = B) (x y : A.G) :
    abCast h (A.add x y) = B.add (abCast h x) (abCast h y) := by
  subst h; rfl

private theorem abCast_altSign {A B : AbGroup} (h : A = B) (p : Nat) (x : A.G) :
    abCast h (altSign A p x) = altSign B p (abCast h x) := by
  subst h; rfl

private theorem eq_of_eq_zeroAb {A : AbGroup} (h : A = zeroAb) (x y : A.G) : x = y := by
  subst h; rfl

private theorem castAb_abCast_symm {F : Int → AbGroup} {q1 q2 : Int} (hq : q1 = q2)
    {B : AbGroup} (h1 : F q1 = B) (h2 : F q2 = B) (v : B.G) :
    castAb (F := F) hq (abCast h1.symm v) = abCast h2.symm v := by
  subst hq; rfl

private theorem abCast_castAb_symm {F : Int → AbGroup} {q1 q2 : Int} (hq : q1 = q2)
    {B : AbGroup} (h1 : F q1 = B) (h2 : F q2 = B) (v : B.G) :
    abCast h2 (castAb (F := F) hq (abCast h1.symm v)) = v := by
  subst hq; exact abCast_symm' h1 v

private theorem isRowExact_mkStaircaseDC (bound : Option Nat) :
    IsRowExact (mkStaircaseDC bound) := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of eps
    intro x y hxy
    by_cases hq : q = 0
    · have h1 : (mkStaircaseDC bound).K q = intAb := by
        simp only [mkStaircaseDC, stairK, if_pos hq]
      have hb : inBound bound q = true := by
        cases bound with
        | none => rfl
        | some m => simp only [inBound, decide_eq_true_eq]; omega
      have h2 : (mkStaircaseDC bound).C 0 q = intAb := by
        simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), hb⟩]
      have heq : (mkStaircaseDC bound).eps q = h1 ▸ h2 ▸ idIntHom := by
        simp only [mkStaircaseDC, stairEps, dif_pos hq]
      rw [heq, idIntHom_transport_toFun, idIntHom_transport_toFun] at hxy
      have hxy' : abCast h1 x = abCast h1 y := by
        have := congrArg (abCast h2) hxy
        rw [abCast_symm', abCast_symm'] at this
        exact this
      have := congrArg (abCast h1.symm) hxy'
      rw [abCast_symm, abCast_symm] at this
      exact this
    · have h1 : (mkStaircaseDC bound).K q = zeroAb := by
        simp only [mkStaircaseDC, stairK, if_neg hq]
      exact eq_of_eq_zeroAb h1 x y
  · -- Exactness at p = 0
    intro z hz
    by_cases hq : q = 0
    · have h1 : (mkStaircaseDC bound).K q = intAb := by
        simp only [mkStaircaseDC, stairK, if_pos hq]
      have hb : inBound bound q = true := by
        cases bound with
        | none => rfl
        | some m => simp only [inBound, decide_eq_true_eq]; omega
      have h2 : (mkStaircaseDC bound).C 0 q = intAb := by
        simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), hb⟩]
      refine ⟨abCast h1.symm (abCast h2 z), ?_⟩
      have heq : (mkStaircaseDC bound).eps q = h1 ▸ h2 ▸ idIntHom := by
        simp only [mkStaircaseDC, stairEps, dif_pos hq]
      rw [heq, idIntHom_transport_toFun h1 h2, abCast_symm', abCast_symm]
    · by_cases hq1 : q = -(0 : Nat) - 1 ∧ inBound bound q = true
      · have h1 : (mkStaircaseDC bound).C 0 q = intAb := by
          simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inr hq1.1, hq1.2⟩]
        have h2 : (mkStaircaseDC bound).C 1 q = intAb := by
          simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), hq1.2⟩]
        have heq : (mkStaircaseDC bound).dh 0 q = h1 ▸ h2 ▸ idIntHom := by
          simp only [mkStaircaseDC, stairDh, dif_pos hq1]
        rw [heq, idIntHom_transport_toFun] at hz
        have hz0 : abCast h1 z = intAb.zero := by
          have := congrArg (abCast h2) hz
          rw [abCast_symm', abCast_zero] at this
          exact this
        have hz_eq : z = ((mkStaircaseDC bound).C 0 q).zero := by
          have := congrArg (abCast h1.symm) hz0
          rw [abCast_symm, abCast_zero] at this
          exact this
        refine ⟨((mkStaircaseDC bound).K q).zero, ?_⟩
        rw [((mkStaircaseDC bound).eps q).map_zero, hz_eq]
      · have h0 : (mkStaircaseDC bound).C 0 q = zeroAb := by
          simp only [mkStaircaseDC, stairCObj]
          rw [if_neg]
          rintro ⟨h1 | h2, hb⟩
          · exact hq (by omega)
          · exact hq1 ⟨h2, hb⟩
        refine ⟨((mkStaircaseDC bound).K q).zero, eq_of_eq_zeroAb h0 _ _⟩
  · -- Exactness at p + 1
    intro p z hz
    by_cases hprev : q = -(p : Int) - 1 ∧ inBound bound q = true
    · have h1 : (mkStaircaseDC bound).C p q = intAb := by
        simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inr hprev.1, hprev.2⟩]
      have h2 : (mkStaircaseDC bound).C (p + 1) q = intAb := by
        simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), hprev.2⟩]
      refine ⟨abCast h1.symm (abCast h2 z), ?_⟩
      have heq : (mkStaircaseDC bound).dh p q = h1 ▸ h2 ▸ idIntHom := by
        simp only [mkStaircaseDC, stairDh, dif_pos hprev]
      rw [heq, idIntHom_transport_toFun h1 h2, abCast_symm', abCast_symm]
    · by_cases hcurr : q = -((p + 1 : Nat) : Int) - 1 ∧ inBound bound q = true
      · have h1 : (mkStaircaseDC bound).C (p + 1) q = intAb := by
          simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inr hcurr.1, hcurr.2⟩]
        have h2 : (mkStaircaseDC bound).C (p + 2) q = intAb := by
          simp only [mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), hcurr.2⟩]
        have heq : (mkStaircaseDC bound).dh (p + 1) q = h1 ▸ h2 ▸ idIntHom := by
          simp only [mkStaircaseDC, stairDh, dif_pos hcurr]
        rw [heq, idIntHom_transport_toFun] at hz
        have hz0 : abCast h1 z = intAb.zero := by
          have := congrArg (abCast h2) hz
          rw [abCast_symm', abCast_zero] at this
          exact this
        have hz_eq : z = ((mkStaircaseDC bound).C (p + 1) q).zero := by
          have := congrArg (abCast h1.symm) hz0
          rw [abCast_symm, abCast_zero] at this
          exact this
        refine ⟨((mkStaircaseDC bound).C p q).zero, ?_⟩
        rw [((mkStaircaseDC bound).dh p q).map_zero, hz_eq]
      · have h0 : (mkStaircaseDC bound).C (p + 1) q = zeroAb := by
          simp only [mkStaircaseDC, stairCObj]
          rw [if_neg]
          rintro ⟨h1 | h2, hb⟩
          · exact hprev ⟨by omega, hb⟩
          · exact hcurr ⟨h2, hb⟩
        refine ⟨((mkStaircaseDC bound).C p q).zero, eq_of_eq_zeroAb h0 _ _⟩

private theorem isBoundedBelow_truncRow (m : Nat) : IsBoundedBelow (truncRow m) := by
  refine ⟨-(m : Int), ?_⟩
  intro p q hq x
  have h0 : (truncRow m).C p q = zeroAb := by
    simp only [truncRow, mkStaircaseDC, stairCObj]
    rw [if_neg]
    rintro ⟨_, hb⟩
    simp only [inBound, decide_eq_true_eq] at hb
    omega
  exact eq_of_eq_zeroAb h0 _ _

private theorem staircase_col_acyclic (p : Nat) (q : Int) (z : (staircaseDC.C p q).G)
    (hz : (staircaseDC.dv p q).toFun z = (staircaseDC.C p (q + 1)).zero) :
    ∃ w : (staircaseDC.C p (q - 1)).G,
      castAb (F := staircaseDC.C p) (by omega : (q - 1) + 1 = q)
        ((staircaseDC.dv p (q - 1)).toFun w) = z := by
  by_cases hq : q = -(p : Int)
  · have h1 : staircaseDC.C p (q - 1) = intAb := by
      simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inr (by omega), rfl⟩]
    have h2 : staircaseDC.C p ((q - 1) + 1) = intAb := by
      simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), rfl⟩]
    have h3 : staircaseDC.C p q = intAb := by
      simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl hq, rfl⟩]
    let w : (staircaseDC.C p (q - 1)).G := abCast h1.symm (abCast h3 z)
    refine ⟨w, ?_⟩
    have heq : staircaseDC.dv p (q - 1) = h1 ▸ h2 ▸ idIntHom := by
      simp only [staircaseDC, mkStaircaseDC, stairDv,
        dif_pos (⟨by omega, rfl⟩ : q - 1 = -(p : Int) - 1 ∧ inBound none (q - 1) = true)]
    rw [heq, idIntHom_transport_toFun h1 h2]
    rw [castAb_abCast_symm (by omega : (q - 1) + 1 = q) h2 h3]
    simp only [w]
    rw [abCast_symm', abCast_symm]
  · by_cases hq1 : q = -(p : Int) - 1
    · have h1 : staircaseDC.C p q = intAb := by
        simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inr hq1, rfl⟩]
      have h2 : staircaseDC.C p (q + 1) = intAb := by
        simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), rfl⟩]
      have heq : staircaseDC.dv p q = h1 ▸ h2 ▸ idIntHom := by
        simp only [staircaseDC, mkStaircaseDC, stairDv,
          dif_pos (⟨hq1, rfl⟩ : q = -(p : Int) - 1 ∧ inBound none q = true)]
      rw [heq, idIntHom_transport_toFun] at hz
      have hz0 : abCast h1 z = intAb.zero := by
        have := congrArg (abCast h2) hz
        rw [abCast_symm', abCast_zero] at this
        exact this
      have hz_eq : z = (staircaseDC.C p q).zero := by
        have := congrArg (abCast h1.symm) hz0
        rw [abCast_symm, abCast_zero] at this
        exact this
      refine ⟨(staircaseDC.C p (q - 1)).zero, ?_⟩
      rw [(staircaseDC.dv p (q - 1)).map_zero, castAb_zero, hz_eq]
    · have h0 : staircaseDC.C p q = zeroAb := by
        simp only [staircaseDC, mkStaircaseDC, stairCObj]
        rw [if_neg]
        rintro ⟨h1 | h2, _⟩
        · exact hq h1
        · exact hq1 h2
      refine ⟨(staircaseDC.C p (q - 1)).zero, eq_of_eq_zeroAb h0 _ _⟩

private theorem stair_deg0_eq (p : Nat) :
    staircaseDC.C p ((0 : Int) - p) = intAb := by
  simp only [staircaseDC, mkStaircaseDC, stairCObj]
  rw [if_pos ⟨Or.inl (by omega), rfl⟩]

private theorem stair_degM1_eq (p : Nat) :
    staircaseDC.C p ((-1 : Int) - p) = intAb := by
  simp only [staircaseDC, mkStaircaseDC, stairCObj]
  rw [if_pos ⟨Or.inr (by omega), rfl⟩]

private def stairToInt0 (p : Nat) (x : (staircaseDC.C p ((0 : Int) - p)).G) : Int :=
  abCast (stair_deg0_eq p) x

private def stairFromInt0 (p : Nat) (v : Int) : (staircaseDC.C p ((0 : Int) - p)).G :=
  abCast (stair_deg0_eq p).symm v

private def stairToIntM1 (p : Nat) (x : (staircaseDC.C p ((-1 : Int) - p)).G) : Int :=
  abCast (stair_degM1_eq p) x

private def stairFromIntM1 (p : Nat) (v : Int) : (staircaseDC.C p ((-1 : Int) - p)).G :=
  abCast (stair_degM1_eq p).symm v

private theorem stairFromInt0_toInt0 (p : Nat) (x : (staircaseDC.C p ((0 : Int) - p)).G) :
    stairFromInt0 p (stairToInt0 p x) = x :=
  abCast_symm (stair_deg0_eq p) x

private theorem stairFromIntM1_toIntM1 (p : Nat) (x : (staircaseDC.C p ((-1 : Int) - p)).G) :
    stairFromIntM1 p (stairToIntM1 p x) = x :=
  abCast_symm (stair_degM1_eq p) x

private theorem stairToIntM1_fromIntM1 (p : Nat) (v : Int) :
    stairToIntM1 p (stairFromIntM1 p v) = v :=
  abCast_symm' (stair_degM1_eq p) v

private theorem stair_cast_diff_deg0 (b : TotPiObj staircaseDC (-1 : Int)) (p : Nat) :
    stairToInt0 p
      (castAb (F := staircaseDC.C p) (by omega : (-1 : Int) + 1 - p = (0 : Int) - p)
        (totPiDiff staircaseDC (-1 : Int) b p)) =
      match p with
      | 0 => stairToIntM1 0 (b 0)
      | p' + 1 =>
        stairToIntM1 p' (b p') +
          if (p' + 1) % 2 = 0 then stairToIntM1 (p' + 1) (b (p' + 1))
          else -(stairToIntM1 (p' + 1) (b (p' + 1))) := by
  have hdv : ∀ (k : Nat) (v : (staircaseDC.C k ((-1 : Int) - k)).G),
      stairToInt0 k
        (castAb (F := staircaseDC.C k) (by omega : (-1 : Int) + 1 - k = (0 : Int) - k)
          (dvTot staircaseDC (-1 : Int) k v)) = stairToIntM1 k v := by
    intro k v
    dsimp only [dvTot, stairToInt0, stairToIntM1]
    rw [castAb_trans]
    have h1 : staircaseDC.C k ((-1 : Int) - k) = intAb := stair_degM1_eq k
    have h2 : staircaseDC.C k (((-1 : Int) - k) + 1) = intAb := by
      simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), rfl⟩]
    have heq : staircaseDC.dv k ((-1 : Int) - k) = h1 ▸ h2 ▸ idIntHom := by
      simp only [staircaseDC, mkStaircaseDC, stairDv,
        dif_pos (⟨by omega, rfl⟩ : (-1 : Int) - k = -(k : Int) - 1 ∧ inBound none _ = true)]
    rw [heq, idIntHom_transport_toFun]
    exact abCast_castAb_symm (by omega : ((-1 : Int) - k) + 1 = (0 : Int) - k)
      h2 (stair_deg0_eq k) (abCast h1 v)
  have hdh : ∀ (k : Nat) (v : (staircaseDC.C k ((-1 : Int) - k)).G),
      stairToInt0 (k + 1)
        (castAb (F := staircaseDC.C (k + 1))
          (by omega : (-1 : Int) + 1 - (k + 1 : Nat) = (0 : Int) - (k + 1 : Nat))
          (dhTot staircaseDC (-1 : Int) k v)) = stairToIntM1 k v := by
    intro k v
    dsimp only [dhTot, stairToInt0, stairToIntM1]
    rw [castAb_trans]
    have h1 : staircaseDC.C k ((-1 : Int) - k) = intAb := stair_degM1_eq k
    have h2 : staircaseDC.C (k + 1) ((-1 : Int) - k) = intAb := by
      simp only [staircaseDC, mkStaircaseDC, stairCObj]; rw [if_pos ⟨Or.inl (by omega), rfl⟩]
    have heq : staircaseDC.dh k ((-1 : Int) - k) = h1 ▸ h2 ▸ idIntHom := by
      simp only [staircaseDC, mkStaircaseDC, stairDh,
        dif_pos (⟨by omega, rfl⟩ : (-1 : Int) - k = -(k : Int) - 1 ∧ inBound none _ = true)]
    rw [heq, idIntHom_transport_toFun]
    exact abCast_castAb_symm (by omega : (-1 : Int) - k = (0 : Int) - (k + 1 : Nat))
      h2 (stair_deg0_eq (k + 1)) (abCast h1 v)
  match p with
  | 0 =>
    simp only [totPiDiff]
    exact hdv 0 (b 0)
  | p' + 1 =>
    simp only [totPiDiff]
    rw [castAb_add, castAb_altSign]
    have hadd : ∀ (x y : (staircaseDC.C (p' + 1) ((0 : Int) - (p' + 1 : Nat))).G),
        stairToInt0 (p' + 1) ((staircaseDC.C (p' + 1) ((0 : Int) - (p' + 1 : Nat))).add x y) =
          stairToInt0 (p' + 1) x + stairToInt0 (p' + 1) y := fun x y =>
      abCast_add (stair_deg0_eq (p' + 1)) x y
    have hsig : ∀ (x : (staircaseDC.C (p' + 1) ((0 : Int) - (p' + 1 : Nat))).G),
        stairToInt0 (p' + 1)
          (altSign (staircaseDC.C (p' + 1) ((0 : Int) - (p' + 1 : Nat))) (p' + 1) x) =
          if (p' + 1) % 2 = 0 then stairToInt0 (p' + 1) x else -(stairToInt0 (p' + 1) x) :=
      fun x => abCast_altSign (stair_deg0_eq (p' + 1)) (p' + 1) x
    rw [hadd, hsig, hdh p' (b p'), hdv (p' + 1) (b (p' + 1))]

/-- Recursive solver for the product totalization differential on `staircaseDC` in degree `0`. -/
private def solveStair (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | p + 1 =>
    if (p + 1) % 2 = 0 then f (p + 1) - solveStair f p
    else solveStair f p - f (p + 1)

private theorem staircase_totPi_acyclic (n : Int) (a : TotPiObj staircaseDC n)
    (ha : ∀ p : Nat, totPiDiff staircaseDC n a p = (staircaseDC.C p ((n + 1) - p)).zero) :
    ∃ b : TotPiObj staircaseDC (n - 1),
      ∀ p : Nat,
        castAb (F := staircaseDC.C p) (by omega : (n - 1) + 1 - p = n - p)
          (totPiDiff staircaseDC (n - 1) b p) = a p := by
  by_cases hn0 : n = 0
  · subst hn0
    let f : Nat → Int := fun p => stairToInt0 p (a p)
    let b : TotPiObj staircaseDC ((0 : Int) - 1) := fun p =>
      castAb (F := staircaseDC.C p) (by omega : (-1 : Int) - p = ((0 : Int) - 1) - p)
        (stairFromIntM1 p (solveStair f p))
    refine ⟨b, ?_⟩
    intro p
    have hdiff := stair_cast_diff_deg0 (fun k => stairFromIntM1 k (solveStair f k)) p
    have heq : stairToInt0 p
        (castAb (F := staircaseDC.C p) (by omega : ((0 : Int) - 1) + 1 - p = (0 : Int) - p)
          (totPiDiff staircaseDC ((0 : Int) - 1) b p)) = f p := by
      have hsame : castAb (F := staircaseDC.C p)
          (by omega : ((0 : Int) - 1) + 1 - p = (0 : Int) - p)
          (totPiDiff staircaseDC ((0 : Int) - 1) b p) =
          castAb (F := staircaseDC.C p) (by omega : (-1 : Int) + 1 - p = (0 : Int) - p)
            (totPiDiff staircaseDC (-1 : Int) (fun k => stairFromIntM1 k (solveStair f k)) p) :=
        rfl
      rw [hsame, hdiff]
      cases p with
      | zero =>
        dsimp only
        rw [stairToIntM1_fromIntM1]
        rfl
      | succ p' =>
        dsimp only
        rw [stairToIntM1_fromIntM1, stairToIntM1_fromIntM1]
        simp only [solveStair]
        split <;> omega
    have hfin := congrArg (stairFromInt0 p) heq
    rw [stairFromInt0_toInt0, stairFromInt0_toInt0] at hfin
    exact hfin
  · by_cases hn1 : n = -1
    · subst hn1
      have ha_zero : ∀ p : Nat, stairToIntM1 p (a p) = 0 := by
        intro p
        induction p with
        | zero =>
          have h0 := stair_cast_diff_deg0 a 0
          dsimp only at h0
          rw [ha 0, castAb_zero] at h0
          have hz : stairToInt0 0 (staircaseDC.C 0 ((0 : Int) - (0 : Nat))).zero = 0 :=
            abCast_zero (stair_deg0_eq 0)
          rw [hz] at h0
          exact h0.symm
        | succ p' ih =>
          have hp := stair_cast_diff_deg0 a (p' + 1)
          dsimp only at hp
          rw [ha (p' + 1), castAb_zero] at hp
          have hz : stairToInt0 (p' + 1)
              (staircaseDC.C (p' + 1) ((0 : Int) - (p' + 1 : Nat))).zero = 0 :=
            abCast_zero (stair_deg0_eq (p' + 1))
          rw [hz, ih] at hp
          split at hp <;> omega
      refine ⟨fun p => (staircaseDC.C p (((-1 : Int) - 1) - p)).zero, ?_⟩
      intro p
      rw [totPiDiff_zero, castAb_zero]
      have h1 := congrArg (stairFromIntM1 p) (ha_zero p)
      rw [stairFromIntM1_toIntM1] at h1
      have hz : stairFromIntM1 p 0 = (staircaseDC.C p ((-1 : Int) - p)).zero :=
        abCast_zero (stair_degM1_eq p).symm
      rw [hz] at h1
      exact h1.symm
    · refine ⟨fun p => (staircaseDC.C p ((n - 1) - p)).zero, ?_⟩
      intro p
      have h0 : staircaseDC.C p (n - p) = zeroAb := by
        simp only [staircaseDC, mkStaircaseDC, stairCObj]
        rw [if_neg]
        rintro ⟨h1 | h2, _⟩
        · exact hn0 (by omega)
        · exact hn1 (by omega)
      exact eq_of_eq_zeroAb h0 _ _

private theorem not_isQuasiIsoOnH_staircase : ¬ IsQuasiIsoOnH staircaseDC := by
  intro hQ
  have hK0 : staircaseDC.K 0 = intAb := by
    simp only [staircaseDC, mkStaircaseDC, stairK, ↓reduceIte]
  let x1 : (staircaseDC.K 0).G := abCast hK0.symm (1 : Int)
  have hx1_cocycle : (staircaseDC.dK 0).toFun x1 = (staircaseDC.K ((0 : Int) + 1)).zero := rfl
  have haug_cocycle : ∀ p : Nat,
      totPiDiff staircaseDC 0 (augMap staircaseDC 0 x1) p =
        (staircaseDC.C p (((0 : Int) + 1) - p)).zero := by
    intro p
    rw [totPiDiff_augMap, hx1_cocycle]
    match p with
    | 0 =>
      simp only [augMap]
      rw [(staircaseDC.eps ((0 : Int) + 1)).map_zero, castAb_zero]
    | p' + 1 => rfl
  have hcob := staircase_totPi_acyclic 0 (augMap staircaseDC 0 x1) haug_cocycle
  rcases (hQ 0).1 x1 hx1_cocycle hcob with ⟨y, hy⟩
  have hzero : castAb (F := staircaseDC.K) (by omega : ((0 : Int) - 1) + 1 = 0)
      ((staircaseDC.dK ((0 : Int) - 1)).toFun y) = (staircaseDC.K 0).zero := by
    change castAb _ (staircaseDC.K (((0 : Int) - 1) + 1)).zero = _
    exact castAb_zero _
  rw [hzero] at hy
  have h10 := congrArg (abCast hK0) hy
  have hz_eq : abCast hK0 (staircaseDC.K 0).zero = (0 : Int) := abCast_zero hK0
  have h1_eq : abCast hK0 x1 = (1 : Int) := abCast_symm' hK0 (1 : Int)
  rw [hz_eq, h1_eq] at h10
  change (0 : Int) = (1 : Int) at h10
  omega

/-! ## Section 4: `doubleTower` (`lim = 0` and `lim^1 ≠ 0`) -/

private theorem int_pow_gt_nat (b : Nat) (hb : 2 ≤ b) (k : Nat) :
    k < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : b ^ (k + 1) = b ^ k * b := Nat.pow_succ b k
    have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    have h2 : b ^ k + b ^ k ≤ b ^ k * b := by
      have : b ^ k * 2 ≤ b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
      omega
    omega

private theorem mul_pow_eq_zero_of_forall {b : Nat} (hb : 2 ≤ b) (z : Int)
    (h : ∀ k : Nat, ∃ q : Int, z = ((b ^ k : Nat) : Int) * q) : z = 0 := by
  rcases h (z.natAbs + 1) with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · rw [hq, hq0]; omega
  · exfalso
    have hq_pos : 1 ≤ q.natAbs := by omega
    have hlt := int_pow_gt_nat b hb (z.natAbs + 1)
    have habs : z.natAbs = b ^ (z.natAbs + 1) * q.natAbs := by
      have := congrArg Int.natAbs hq
      simpa [Int.natAbs_mul] using this
    have hge : b ^ (z.natAbs + 1) ≤ b ^ (z.natAbs + 1) * q.natAbs :=
      Nat.le_mul_of_pos_right _ hq_pos
    omega

private theorem doubleTower_lim_zero (a : ∀ n : Nat, (doubleTower.A n).G)
    (ha : ∀ n : Nat, milnorDelta doubleTower a n = (doubleTower.A n).zero) :
    ∀ n : Nat, a n = (doubleTower.A n).zero := by
  let a' : Nat → Int := a
  have hstep : ∀ m : Nat, a' m = (2 : Int) * a' (m + 1) := by
    intro m
    have hm : a' m + -((2 : Int) * a' (m + 1)) = 0 := ha m
    omega
  intro n
  have hdvd : ∀ k : Nat, ∃ q : Int, a' n = ((2 ^ k : Nat) : Int) * q := by
    intro k
    refine ⟨a' (n + k), ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep (n + k)
      have hpow : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * (2 : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]
        rfl
      have hidx : n + (k + 1) = (n + k) + 1 := by omega
      rw [ih, hk, hidx, hpow, Int.mul_assoc]
  exact mul_pow_eq_zero_of_forall (by omega : 2 ≤ 2) (a' n) hdvd

private theorem doubleTower_lim1_ne_zero :
    ∃ b : ∀ n : Nat, (doubleTower.A n).G,
      ∀ a : ∀ n : Nat, (doubleTower.A n).G,
        ∃ n : Nat, milnorDelta doubleTower a n ≠ b n := by
  let b' : Nat → Int := fun n => if n % 2 = 0 then (1 : Int) else (0 : Int)
  refine ⟨b', ?_⟩
  intro a
  let a' : Nat → Int := a
  have hcheck : ∀ (k : Nat),
      (∃ n : Nat, milnorDelta doubleTower a n ≠ b' n) ∨
      ((3 : Int) * a' 0 + 1 = ((4 ^ k : Nat) : Int) * ((3 : Int) * a' (2 * k) + 1)) := by
    intro k
    induction k with
    | zero =>
      right
      simp
    | succ k ih =>
      rcases ih with hfound | hEq
      · exact Or.inl hfound
      · by_cases h1 : a' (2 * k) + -((2 : Int) * a' (2 * k + 1)) = b' (2 * k)
        · by_cases h2 : a' (2 * k + 1) + -((2 : Int) * a' (2 * k + 2)) = b' (2 * k + 1)
          · right
            have hb1 : b' (2 * k) = 1 := by simp [b']
            have hb2 : b' (2 * k + 1) = 0 := by simp [b']
            rw [hb1] at h1
            rw [hb2] at h2
            have hstep : (3 : Int) * a' (2 * k) + 1 =
                (4 : Int) * ((3 : Int) * a' (2 * (k + 1)) + 1) := by
              have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
              rw [hidx]
              omega
            have hpow : ((4 ^ (k + 1) : Nat) : Int) = ((4 ^ k : Nat) : Int) * (4 : Int) := by
              rw [Nat.pow_succ, Int.natCast_mul]
              rfl
            rw [hEq, hstep, hpow, Int.mul_assoc]
          · exact Or.inl ⟨2 * k + 1, h2⟩
        · exact Or.inl ⟨2 * k, h1⟩
  let z : Int := (3 : Int) * a' 0 + 1
  let K : Nat := z.natAbs + 1
  rcases hcheck K with hfound | hEq
  · exact hfound
  · exfalso
    let q : Int := (3 : Int) * a' (2 * K) + 1
    have hq_ne : q ≠ 0 := by
      intro hq0
      have : (3 : Int) * a' (2 * K) + 1 = 0 := hq0
      omega
    have hq_pos : 1 ≤ q.natAbs := by omega
    have hlt := int_pow_gt_nat 4 (by omega) K
    have habs : z.natAbs = 4 ^ K * q.natAbs := by
      have := congrArg Int.natAbs hEq
      simpa [z, q, Int.natAbs_mul] using this
    have hge : 4 ^ K ≤ 4 ^ K * q.natAbs := Nat.le_mul_of_pos_right _ hq_pos
    omega

/-! ## Section 5: Final Assembly of `OMA.solution` -/

end OMA.P_mo_500242

theorem OMA.solution : type_of% @OMA.S_mo_500242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_500242.totPiDiff_sq
  · exact OMA.P_mo_500242.totPiDiff_augMap
  · exact OMA.P_mo_500242.descent_of_boundedBelow
  · exact OMA.P_mo_500242.descent_of_finiteHorizDim
  · exact OMA.P_mo_500242.isRowExact_mkStaircaseDC none
  · exact OMA.P_mo_500242.staircase_col_acyclic
  · exact OMA.P_mo_500242.staircase_totPi_acyclic
  · exact OMA.P_mo_500242.not_isQuasiIsoOnH_staircase
  · intro m
    have hEx := OMA.P_mo_500242.isRowExact_mkStaircaseDC (some m)
    exact ⟨hEx, OMA.P_mo_500242.descent_of_boundedBelow _ hEx
      (OMA.P_mo_500242.isBoundedBelow_truncRow m)⟩
  · exact ⟨OMA.P_mo_500242.doubleTower_lim_zero, OMA.P_mo_500242.doubleTower_lim1_ne_zero⟩
