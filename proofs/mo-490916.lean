import OMAStatements.S_mo_490916
import Mathlib.Init

/-!
# Formal Proof for mo-490916:
# What is the cohomology of the space of matrices avoiding specific eigenvalues?

Zero-`Classical.choice`, first-principles proof of `OMA.S_mo_490916.main`.
-/

open OMA.S_mo_490916

namespace OMA.P_mo_490916

/-! ## Section 0: Basic `Int`, `tri`, and Equation Helpers -/

private theorem ofNat_zero : Int.ofNat 0 = 0 := rfl
private theorem ofNat_one : Int.ofNat 1 = 1 := rfl
private theorem ofNat_two : Int.ofNat 2 = 2 := rfl
private theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
private theorem ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem ofNat_sub {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  have h1 : (a - b) + b = a := Nat.sub_add_cancel h
  have h2 := congrArg Int.ofNat h1
  rw [ofNat_add] at h2
  omega

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

private theorem prodInt_succ (n : Nat) (f : Nat → Int) :
    prodInt (n + 1) f = prodInt n f * f n := rfl

private theorem qBinom_succ (q : Int) (n k : Nat) :
    qBinom q (n + 1) (k + 1) = q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := rfl

private theorem matAvoidPoly_succ (q : Int) (k n : Nat) :
    matAvoidPoly q (k + 1) n =
      sumInt (n + 1) (fun m =>
        (-1 : Int) ^ m * q ^ (tri n - tri (n - m)) * qBinom q n m * matAvoidPoly q k (n - m)) := rfl

private theorem two_mul_tri (a : Nat) : 2 * tri a = a * (a - 1) := by
  dsimp only [tri]
  have heven : ∀ n : Nat, 2 ∣ n * (n - 1) := by
    intro n
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + k, ?_⟩
      cases k with
      | zero => simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.add_zero] at ht ⊢; omega
      | succ m =>
        simp only [Nat.add_sub_cancel] at ht ⊢
        have hstep : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          have : m + 1 + 1 = m + 2 := by omega
          rw [this, Nat.add_mul, Nat.mul_comm m (m + 1)]
        rw [hstep, ht, Nat.mul_add]
        omega
  exact Nat.mul_div_cancel' (heven a)

private theorem tri_succ (m : Nat) : tri (m + 1) = tri m + m := by
  have h1 := two_mul_tri (m + 1)
  have h2 := two_mul_tri m
  have h3 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : k + 1 + 1 = k + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_comm k (k + 1)]
  omega

/-! ## Section 1: Concrete Finite Fields `F_2`, `F_3` and Field Algebra -/

private def ff2 : ConcreteFinField 2 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg a := a
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  zero_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  add_zero := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv := by decide

private def ff3 : ConcreteFinField 3 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := a
  zero_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  add_zero := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv := by decide

private theorem ff_zero_add {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

private theorem ff_neg_add {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem ff_sub_self {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    ffSub F a a = F.zero :=
  F.add_neg a

private theorem ff_add_left_cancel {q : Nat} (F : ConcreteFinField q) {a b c : Fin q}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, ff_neg_add, ff_zero_add, ff_zero_add] at h1
  exact h1

private theorem ff_mul_zero {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.add_zero, F.add_zero]
  exact ff_add_left_cancel F h

private theorem ff_zero_mul {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, ff_mul_zero]

private theorem ff_right_distrib {q : Nat} (F : ConcreteFinField q) (a b c : Fin q) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem ff_mul_neg {q : Nat} (F : ConcreteFinField q) (a b : Fin q) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_neg, ff_mul_zero, F.add_neg]
  exact ff_add_left_cancel F h

private theorem ff_neg_mul {q : Nat} (F : ConcreteFinField q) (a b : Fin q) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, ff_mul_neg, F.mul_comm]

private theorem ff_one_mul {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

private theorem ff_inv_mul {q : Nat} (F : ConcreteFinField q) {a : Fin q} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

private theorem ff_neg_neg {q : Nat} (F : ConcreteFinField q) (a : Fin q) :
    F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg, ff_neg_add]
  exact ff_add_left_cancel F h

private theorem ff_neg_add_distrib {q : Nat} (F : ConcreteFinField q) (a b : Fin q) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.neg (F.add a b)) =
      F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
    rw [F.add_neg]
    calc
      F.zero = F.add F.zero F.zero := (F.add_zero F.zero).symm
      _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by rw [F.add_neg, F.add_neg]
      _ = F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
        rw [F.add_assoc, ← F.add_assoc (F.neg a) b (F.neg b), F.add_comm (F.neg a) b,
            F.add_assoc b (F.neg a) (F.neg b), ← F.add_assoc]
  exact ff_add_left_cancel F h

private theorem ff_eq_of_sub_eq_zero {q : Nat} (F : ConcreteFinField q) {a b : Fin q}
    (h : ffSub F a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  dsimp only [ffSub] at h1
  rw [F.add_assoc, ff_neg_add, F.add_zero, ff_zero_add] at h1
  exact h1

private theorem ff_sub_eq_zero_iff {q : Nat} (F : ConcreteFinField q) (a b : Fin q) :
    ffSub F a b = F.zero ↔ a = b := by
  constructor
  · exact ff_eq_of_sub_eq_zero F
  · intro h; subst h; exact ff_sub_self F a

private theorem ff_mul_eq_zero {q : Nat} (F : ConcreteFinField q) {a b : Fin q}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, ff_inv_mul F ha, ff_one_mul, ff_mul_zero] at h1
    exact h1

private theorem ff_sub_sub_cancel {q : Nat} (F : ConcreteFinField q) (x y z : Fin q) :
    ffSub F (ffSub F x y) (ffSub F x z) = ffSub F z y := by
  dsimp only [ffSub]
  rw [ff_neg_add_distrib, ff_neg_neg, F.add_comm (F.neg x) z, ← F.add_assoc,
      F.add_assoc x (F.neg y) z, F.add_comm (F.neg y) z, ← F.add_assoc x z (F.neg y),
      F.add_assoc (F.add x z) (F.neg y) (F.neg x), F.add_comm (F.neg y) (F.neg x),
      ← F.add_assoc (F.add x z) (F.neg x) (F.neg y),
      F.add_comm x z, F.add_assoc z x (F.neg x), F.add_neg, F.add_zero]

private theorem ff_add_sub_add {q : Nat} (F : ConcreteFinField q) (a d lam mu : Fin q) :
    F.add (ffSub F a lam) (ffSub F d mu) = ffSub F (F.add a d) (F.add lam mu) := by
  dsimp only [ffSub]
  rw [ff_neg_add_distrib, F.add_assoc, ← F.add_assoc (F.neg lam) d (F.neg mu),
      F.add_comm (F.neg lam) d, F.add_assoc d (F.neg lam) (F.neg mu), ← F.add_assoc]

private theorem ff_sub_split {q : Nat} (F : ConcreteFinField q) (x y z : Fin q) :
    ffSub F x z = F.add (ffSub F x y) (ffSub F y z) := by
  dsimp only [ffSub]
  rw [F.add_assoc, ← F.add_assoc (F.neg y) y (F.neg z), ff_neg_add, ff_zero_add]

private theorem ff_mul_sub_left {q : Nat} (F : ConcreteFinField q) (a b c : Fin q) :
    F.mul a (ffSub F b c) = ffSub F (F.mul a b) (F.mul a c) := by
  dsimp only [ffSub]
  rw [F.left_distrib, ff_mul_neg]

private theorem ff_mul_sub_right {q : Nat} (F : ConcreteFinField q) (a b c : Fin q) :
    F.mul (ffSub F a b) c = ffSub F (F.mul a c) (F.mul b c) := by
  dsimp only [ffSub]
  rw [ff_right_distrib, ff_neg_mul]

private theorem ff_sub_cancel_diff {q : Nat} (F : ConcreteFinField q) (a d lam mu : Fin q) :
    ffSub F (F.mul (ffSub F a lam) (ffSub F d lam)) (F.mul (ffSub F a mu) (ffSub F d mu)) =
    F.mul (ffSub F mu lam) (ffSub F (F.add a d) (F.add lam mu)) := by
  calc
    ffSub F (F.mul (ffSub F a lam) (ffSub F d lam)) (F.mul (ffSub F a mu) (ffSub F d mu))
      = F.add (ffSub F (F.mul (ffSub F a lam) (ffSub F d lam)) (F.mul (ffSub F a lam) (ffSub F d mu)))
          (ffSub F (F.mul (ffSub F a lam) (ffSub F d mu)) (F.mul (ffSub F a mu) (ffSub F d mu))) :=
        ff_sub_split F _ _ _
    _ = F.add (F.mul (ffSub F a lam) (ffSub F (ffSub F d lam) (ffSub F d mu)))
          (F.mul (ffSub F (ffSub F a lam) (ffSub F a mu)) (ffSub F d mu)) := by
        rw [← ff_mul_sub_left, ← ff_mul_sub_right]
    _ = F.add (F.mul (ffSub F a lam) (ffSub F mu lam))
          (F.mul (ffSub F mu lam) (ffSub F d mu)) := by
        rw [ff_sub_sub_cancel, ff_sub_sub_cancel]
    _ = F.mul (ffSub F mu lam) (F.add (ffSub F a lam) (ffSub F d mu)) := by
        rw [F.mul_comm (ffSub F a lam) (ffSub F mu lam), ← F.left_distrib]
    _ = F.mul (ffSub F mu lam) (ffSub F (F.add a d) (F.add lam mu)) := by
        rw [ff_add_sub_add]

private theorem isEigenvalue2_iff {q : Nat} (F : ConcreteFinField q) (a b c d lam : Fin q) :
    isEigenvalue2 F (a, b, c, d) lam = true ↔
    F.mul (ffSub F a lam) (ffSub F d lam) = F.mul b c := by
  dsimp only [isEigenvalue2]
  rw [beq_iff_eq, ff_sub_eq_zero_iff]

private theorem eig_pair_iff {q : Nat} (F : ConcreteFinField q) (a b c d lam mu : Fin q)
    (hne : lam ≠ mu) :
    (isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu) = true ↔
    d = ffSub F (F.add lam mu) a ∧ F.mul b c = F.mul (ffSub F a lam) (ffSub F mu a) := by
  rw [Bool.and_eq_true, isEigenvalue2_iff, isEigenvalue2_iff]
  constructor
  · intro ⟨h1, h2⟩
    have hdiff : ffSub F (F.mul (ffSub F a lam) (ffSub F d lam))
        (F.mul (ffSub F a mu) (ffSub F d mu)) = F.zero := by
      rw [h1, h2, ff_sub_self]
    rw [ff_sub_cancel_diff] at hdiff
    have hmu_ne : ffSub F mu lam ≠ F.zero := by
      intro hz; exact hne ((ff_sub_eq_zero_iff F mu lam).mp hz).symm
    have htr : F.add a d = F.add lam mu := by
      rcases ff_mul_eq_zero F hdiff with h0 | h0
      · exact False.elim (hmu_ne h0)
      · exact (ff_sub_eq_zero_iff F _ _).mp h0
    have hd : d = ffSub F (F.add lam mu) a := by
      dsimp only [ffSub]
      have h3 := congrArg (fun x => F.add x (F.neg a)) htr
      rw [F.add_comm a d, F.add_assoc, F.add_neg, F.add_zero] at h3
      exact h3
    refine ⟨hd, ?_⟩
    have hdl : ffSub F d lam = ffSub F mu a := by
      rw [hd]
      dsimp only [ffSub]
      rw [F.add_assoc, F.add_comm (F.neg a) (F.neg lam), ← F.add_assoc,
          F.add_comm lam mu, F.add_assoc mu lam (F.neg lam), F.add_neg, F.add_zero]
    rw [← h1, hdl]
  · intro ⟨hd, hbc⟩
    have hdl : ffSub F d lam = ffSub F mu a := by
      rw [hd]
      dsimp only [ffSub]
      rw [F.add_assoc, F.add_comm (F.neg a) (F.neg lam), ← F.add_assoc,
          F.add_comm lam mu, F.add_assoc mu lam (F.neg lam), F.add_neg, F.add_zero]
    have hdm : ffSub F d mu = ffSub F lam a := by
      rw [hd]
      dsimp only [ffSub]
      rw [F.add_assoc, F.add_comm (F.neg a) (F.neg mu), ← F.add_assoc,
          F.add_assoc lam mu (F.neg mu), F.add_neg, F.add_zero]
    refine ⟨?_, ?_⟩
    · rw [hdl, hbc]
    · rw [hdm, hbc]
      have hneg1 : ffSub F a mu = F.neg (ffSub F mu a) := by
        dsimp only [ffSub]
        rw [ff_neg_add_distrib, ff_neg_neg, F.add_comm]
      have hneg2 : ffSub F lam a = F.neg (ffSub F a lam) := by
        dsimp only [ffSub]
        rw [ff_neg_add_distrib, ff_neg_neg, F.add_comm]
      rw [hneg1, hneg2, ff_mul_neg, ff_neg_mul, ff_neg_neg, F.mul_comm]

private theorem quad_at_most_two_roots {q : Nat} (F : ConcreteFinField q) (A : Mat2 q)
    (lam mu nu : Fin q) (hne : lam ≠ mu)
    (h1 : isEigenvalue2 F A lam = true)
    (h2 : isEigenvalue2 F A mu = true)
    (h3 : isEigenvalue2 F A nu = true) :
    nu = lam ∨ nu = mu := by
  rcases A with ⟨a, b, c, d⟩
  have h12 : (isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu) = true := by
    rw [h1, h2]; rfl
  have ⟨hd, _⟩ := (eig_pair_iff F a b c d lam mu hne).mp h12
  have htr : F.add a d = F.add lam mu := by
    rw [hd]; dsimp only [ffSub]
    rw [F.add_comm a, F.add_assoc, ff_neg_add, F.add_zero]
  have h1' := (isEigenvalue2_iff F a b c d lam).mp h1
  have h3' := (isEigenvalue2_iff F a b c d nu).mp h3
  have hdiff : ffSub F (F.mul (ffSub F a lam) (ffSub F d lam))
      (F.mul (ffSub F a nu) (ffSub F d nu)) = F.zero := by
    rw [h1', h3', ff_sub_self]
  rw [ff_sub_cancel_diff, htr] at hdiff
  rcases ff_mul_eq_zero F hdiff with hz | hz
  · left; exact (ff_sub_eq_zero_iff F nu lam).mp hz
  · right
    have heq := (ff_sub_eq_zero_iff F (F.add lam mu) (F.add lam nu)).mp hz
    exact (ff_add_left_cancel F heq).symm

/-! ## Section 2: Exact Finite-Field Counting for `n = 1` and `n = 2` -/

private theorem finList_length (q : Nat) : (finList q).length = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    dsimp only [finList]
    rw [List.length_cons, List.length_map, ih]

private theorem mem_finList {q : Nat} (x : Fin q) : x ∈ finList q := by
  induction q with
  | zero => exact Fin.elim0 x
  | succ q ih =>
    cases x using Fin.cases with
    | zero => exact List.Mem.head _
    | succ y =>
      exact List.Mem.tail _ (List.mem_map.mpr ⟨y, ih y, rfl⟩)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {xs : List α} (h : NoDup xs) : NoDup (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    rcases h with ⟨hx, hrest⟩
    refine ⟨?_, ih hrest⟩
    intro y hy heq
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact hx z hz (hf x z heq)

private theorem finList_nodup (q : Nat) : NoDup (finList q) := by
  induction q with
  | zero => trivial
  | succ q ih =>
    dsimp only [finList]
    refine ⟨?_, nodup_map_inj (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) ih⟩
    intro y hy heq
    rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
    exact Fin.succ_ne_zero z heq.symm

private theorem countBool_congr {α : Type} {p r : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = r x) : countBool p xs = countBool r xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [countBool]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem countBool_const_true {α : Type} (xs : List α) :
    countBool (fun _ => true) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [countBool, ↓reduceIte, ih, List.length_cons]
    omega

private theorem countBool_const_false {α : Type} (xs : List α) :
    countBool (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [countBool, Bool.false_eq_true, ↓reduceIte, ih]

private theorem countBool_not {α : Type} (p : α → Bool) (xs : List α) :
    countBool (fun x => !p x) xs + countBool p xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [countBool]
    rcases Bool.eq_false_or_eq_true (p x) with hp | hp
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem countBool_eq_zero_of_not_mem {q : Nat} {x : Fin q} {xs : List (Fin q)}
    (h : ∀ y ∈ xs, x ≠ y) : countBool (fun y => y == x) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    dsimp only [countBool]
    have hne : (y == x) = false := by
      cases hb : (y == x)
      · rfl
      · exact False.elim (h y (List.Mem.head _) (beq_iff_eq.mp hb).symm)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun z hz => h z (List.Mem.tail _ hz))

private theorem countBool_eq_one_of_mem {q : Nat} {x : Fin q} {xs : List (Fin q)}
    (hnd : NoDup xs) (hmem : x ∈ xs) : countBool (fun y => y == x) xs = 1 := by
  induction xs with
  | nil => cases hmem
  | cons y rest ih =>
    rcases hnd with ⟨hy, hrest⟩
    dsimp only [countBool]
    cases hmem with
    | head =>
      have hbeq : (x == x) = true := beq_iff_eq.mpr rfl
      simp only [hbeq, ↓reduceIte, countBool_eq_zero_of_not_mem hy]
    | tail _ hmem' =>
      have hne : (y == x) = false := by
        cases hb : (y == x)
        · rfl
        · exact False.elim (hy x hmem' (beq_iff_eq.mp hb))
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hrest hmem'

private theorem countBool_eq_one_finList {q : Nat} (x : Fin q) :
    countBool (fun y => y == x) (finList q) = 1 :=
  countBool_eq_one_of_mem (finList_nodup q) (mem_finList x)

private theorem countBool_any_eq {q : Nat} (S : List (Fin q)) (hnd : NoDup S) :
    countBool (fun a => S.any (fun lam => a == lam)) (finList q) = S.length := by
  induction S with
  | nil =>
    simp only [List.any_nil, List.length_nil]
    exact countBool_const_false (finList q)
  | cons lam rest ih =>
    rcases hnd with ⟨hlam, hrest⟩
    have hsplit : ∀ xs : List (Fin q),
        countBool (fun a => (lam :: rest).any (fun x => a == x)) xs =
        countBool (fun a => a == lam) xs + countBool (fun a => rest.any (fun x => a == x)) xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as iha =>
        dsimp only [countBool, List.any_cons]
        rcases Bool.eq_false_or_eq_true (a == lam) with h1 | h1
        · have heq : a = lam := beq_iff_eq.mp h1
          have h2 : rest.any (fun x => a == x) = false := by
            cases hb : rest.any (fun x => a == x)
            · rfl
            · rcases List.any_eq_true.mp hb with ⟨y, hymem, hyeq⟩
              exact False.elim (hlam y hymem (heq.symm.trans (beq_iff_eq.mp hyeq)))
          simp only [h1, h2, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
          dsimp only [List.any_cons] at iha
          omega
        · simp only [h1, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          dsimp only [List.any_cons] at iha
          omega
    rw [hsplit (finList q), countBool_eq_one_finList lam, ih hrest, List.length_cons, Nat.add_comm]

private theorem foldl_add_acc (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, Nat.add_zero]
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x), ih x, Nat.add_assoc]

private theorem foldl_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).foldl (· + ·) 0 = xs.length * c := by
  induction xs with
  | nil => simp only [List.map_nil, List.foldl_nil, List.length_nil, Nat.zero_mul]
  | cons _ rest ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add_acc, ih, Nat.succ_mul, Nat.add_comm]

private theorem foldl_map_congr {α : Type} {f g : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).foldl (· + ·) 0 = (xs.map g).foldl (· + ·) 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_acc (rest.map f) (f x), foldl_add_acc (rest.map g) (g x),
        h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem foldl_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).foldl (· + ·) 0 =
    (xs.map f).foldl (· + ·) 0 + (xs.map g).foldl (· + ·) 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_acc (rest.map (fun x => f x + g x)) (f x + g x),
        foldl_add_acc (rest.map f) (f x),
        foldl_add_acc (rest.map g) (g x), ih]
    omega

private theorem foldl_map_ite_eq {q : Nat} (x0 : Fin q) (c1 c2 : Nat) :
    ((finList q).map (fun x => if x == x0 then c1 else c2)).foldl (· + ·) 0 =
    c1 + (q - 1) * c2 := by
  have hgen : ∀ xs : List (Fin q),
      (xs.map (fun x => if x == x0 then c1 else c2)).foldl (· + ·) 0 =
      countBool (fun x => x == x0) xs * c1 +
      countBool (fun x => !(x == x0)) xs * c2 := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, List.foldl_nil, countBool, Nat.zero_mul, Nat.add_zero]
    | cons x rest ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, countBool]
      rw [foldl_add_acc, ih]
      rcases Bool.eq_false_or_eq_true (x == x0) with hx | hx
      · simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Nat.add_mul, Nat.one_mul, Nat.zero_add]
        omega
      · simp only [hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_mul, Nat.one_mul, Nat.zero_add]
        omega
  rw [hgen (finList q), countBool_eq_one_finList x0]
  have hnot := countBool_not (fun x => x == x0) (finList q)
  rw [countBool_eq_one_finList x0, finList_length] at hnot
  have hnot' : countBool (fun x => !(x == x0)) (finList q) = q - 1 := by omega
  rw [hnot', Nat.one_mul]

private theorem foldl_map_ite_pair {q : Nat} (x1 x2 : Fin q) (hne : x1 ≠ x2) (c1 c2 : Nat) :
    ((finList q).map (fun x => if (x == x1) || (x == x2) then c1 else c2)).foldl (· + ·) 0 =
    2 * c1 + (q - 2) * c2 := by
  have hgen : ∀ xs : List (Fin q),
      (xs.map (fun x => if (x == x1) || (x == x2) then c1 else c2)).foldl (· + ·) 0 =
      countBool (fun x => (x == x1) || (x == x2)) xs * c1 +
      countBool (fun x => !((x == x1) || (x == x2))) xs * c2 := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, List.foldl_nil, countBool, Nat.zero_mul, Nat.add_zero]
    | cons x rest ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, countBool]
      rw [foldl_add_acc, ih]
      rcases Bool.eq_false_or_eq_true ((x == x1) || (x == x2)) with hx | hx
      · simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Nat.add_mul, Nat.one_mul, Nat.zero_add]
        omega
      · simp only [hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_mul, Nat.one_mul, Nat.zero_add]
        omega
  have hcnt : countBool (fun x => (x == x1) || (x == x2)) (finList q) = 2 := by
    have hnd : NoDup [x1, x2] := by
      refine ⟨?_, ?_, trivial⟩
      · intro y hy
        cases hy with
        | head => exact hne
        | tail _ h => cases h
      · intro _ h; cases h
    have h1 := countBool_any_eq [x1, x2] hnd
    have hcongr : countBool (fun x => (x == x1) || (x == x2)) (finList q) =
        countBool (fun x => [x1, x2].any (fun y => x == y)) (finList q) := by
      apply countBool_congr
      intro x _
      simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hcongr, h1]
    rfl
  rw [hgen (finList q), hcnt]
  have hnot := countBool_not (fun x => (x == x1) || (x == x2)) (finList q)
  rw [hcnt, finList_length] at hnot
  have hnot' : countBool (fun x => !((x == x1) || (x == x2))) (finList q) = q - 2 := by omega
  rw [hnot']

private theorem q_ge_two {q : Nat} (F : ConcreteFinField q) : 2 ≤ q := by
  have h0 := F.zero.isLt
  have h1 := F.one.isLt
  have hne : F.zero.val ≠ F.one.val := fun h => F.zero_ne_one (Fin.ext h)
  omega

private theorem count_bc_eq_zero {q : Nat} (F : ConcreteFinField q) :
    ((finList q).map (fun b =>
      countBool (fun c => F.mul b c == F.zero) (finList q))).foldl (· + ·) 0 =
    2 * q - 1 := by
  have hstep : ∀ b ∈ finList q,
      countBool (fun c => F.mul b c == F.zero) (finList q) =
      if b == F.zero then q else 1 := by
    intro b _
    cases hb : (b == F.zero)
    · have hne : b ≠ F.zero := fun h => by rw [beq_iff_eq.mpr h] at hb; cases hb
      have hcongr : countBool (fun c => F.mul b c == F.zero) (finList q) =
          countBool (fun c => c == F.zero) (finList q) := by
        apply countBool_congr
        intro c _
        cases hc : (c == F.zero)
        · have hcne : c ≠ F.zero := fun h => by rw [beq_iff_eq.mpr h] at hc; cases hc
          cases hbc : (F.mul b c == F.zero)
          · rfl
          · rcases ff_mul_eq_zero F (beq_iff_eq.mp hbc) with h0 | h0
            · exact False.elim (hne h0)
            · exact False.elim (hcne h0)
        · rw [beq_iff_eq.mp hc, ff_mul_zero, beq_iff_eq.mpr rfl]
      rw [hcongr, countBool_eq_one_finList F.zero]
      rfl
    · rw [beq_iff_eq.mp hb]
      have hcongr : countBool (fun c => F.mul F.zero c == F.zero) (finList q) =
          countBool (fun _ => true) (finList q) := by
        apply countBool_congr
        intro c _
        rw [ff_zero_mul, beq_iff_eq.mpr rfl]
      rw [hcongr, countBool_const_true, finList_length]
      rfl
  rw [foldl_map_congr hstep, foldl_map_ite_eq F.zero q 1]
  have hq := q_ge_two F
  omega

private theorem count_bc_eq_nonzero {q : Nat} (F : ConcreteFinField q) (r : Fin q)
    (hr : r ≠ F.zero) :
    ((finList q).map (fun b =>
      countBool (fun c => F.mul b c == r) (finList q))).foldl (· + ·) 0 =
    q - 1 := by
  have hstep : ∀ b ∈ finList q,
      countBool (fun c => F.mul b c == r) (finList q) =
      if b == F.zero then 0 else 1 := by
    intro b _
    cases hb : (b == F.zero)
    · have hne : b ≠ F.zero := fun h => by rw [beq_iff_eq.mpr h] at hb; cases hb
      have hcongr : countBool (fun c => F.mul b c == r) (finList q) =
          countBool (fun c => c == F.mul (F.inv b) r) (finList q) := by
        apply countBool_congr
        intro c _
        cases h1 : (c == F.mul (F.inv b) r)
        · cases h2 : (F.mul b c == r)
          · rfl
          · have heq := beq_iff_eq.mp h2
            have hc : c = F.mul (F.inv b) r := by
              have h3 := congrArg (F.mul (F.inv b)) heq
              rw [← F.mul_assoc, ff_inv_mul F hne, ff_one_mul] at h3
              exact h3
            rw [beq_iff_eq.mpr hc] at h1
            cases h1
        · rw [beq_iff_eq.mp h1, ← F.mul_assoc, F.mul_inv b hne, ff_one_mul, beq_iff_eq.mpr rfl]
      rw [hcongr, countBool_eq_one_finList _]
      rfl
    · rw [beq_iff_eq.mp hb]
      have hcongr : countBool (fun c => F.mul F.zero c == r) (finList q) =
          countBool (fun _ => false) (finList q) := by
        apply countBool_congr
        intro c _
        rw [ff_zero_mul]
        cases h2 : (F.zero == r)
        · rfl
        · exact False.elim (hr (beq_iff_eq.mp h2).symm)
      rw [hcongr, countBool_const_false]
      rfl
  rw [foldl_map_congr hstep, foldl_map_ite_eq F.zero 0 1]
  omega

private theorem countEig2_eq {q : Nat} (F : ConcreteFinField q) (lam : Fin q) :
    Int.ofNat (countEig2 F lam) = (Int.ofNat q) ^ 3 + (Int.ofNat q) ^ 2 - Int.ofNat q := by
  have hinner : ∀ a ∈ finList q,
      ((finList q).map (fun b =>
        ((finList q).map (fun c =>
          countBool (fun d => isEigenvalue2 F (a, b, c, d) lam) (finList q))).foldl (· + ·) 0)).foldl
        (· + ·) 0 =
      if a == lam then (2 * q - 1) * q else q * q := by
    intro a _
    cases ha : (a == lam)
    · have hne : a ≠ lam := fun h => by rw [beq_iff_eq.mpr h] at ha; cases ha
      have hal : ffSub F a lam ≠ F.zero := fun h => hne ((ff_sub_eq_zero_iff F a lam).mp h)
      have hbstep : ∀ b ∈ finList q,
          ((finList q).map (fun c =>
            countBool (fun d => isEigenvalue2 F (a, b, c, d) lam) (finList q))).foldl (· + ·) 0 = q := by
        intro b _
        have hcstep : ∀ c ∈ finList q,
            countBool (fun d => isEigenvalue2 F (a, b, c, d) lam) (finList q) = 1 := by
          intro c _
          let d0 := F.add lam (F.mul (F.inv (ffSub F a lam)) (F.mul b c))
          have hcongr : countBool (fun d => isEigenvalue2 F (a, b, c, d) lam) (finList q) =
              countBool (fun d => d == d0) (finList q) := by
            apply countBool_congr
            intro d _
            have hiff : isEigenvalue2 F (a, b, c, d) lam = true ↔ d = d0 := by
              rw [isEigenvalue2_iff]
              constructor
              · intro hm
                have h1 := congrArg (F.mul (F.inv (ffSub F a lam))) hm
                rw [← F.mul_assoc, ff_inv_mul F hal, ff_one_mul] at h1
                have h2 := congrArg (F.add lam) h1
                dsimp only [ffSub] at h2
                rw [F.add_comm lam (F.add d (F.neg lam)), F.add_assoc, ff_neg_add, F.add_zero] at h2
                exact h2
              · intro hd
                rw [hd]
                have hdsub : ffSub F d0 lam = F.mul (F.inv (ffSub F a lam)) (F.mul b c) := by
                  dsimp only [d0, ffSub]
                  rw [F.add_comm lam, F.add_assoc, F.add_neg, F.add_zero]
                rw [hdsub, ← F.mul_assoc, F.mul_inv _ hal, ff_one_mul]
            cases hL : isEigenvalue2 F (a, b, c, d) lam <;> cases hR : (d == d0)
            · rfl
            · exact False.elim (by rw [hiff.mpr (beq_iff_eq.mp hR)] at hL; cases hL)
            · exact False.elim (by rw [beq_iff_eq.mpr (hiff.mp hL)] at hR; cases hR)
            · rfl
          rw [hcongr, countBool_eq_one_finList d0]
        rw [foldl_map_congr hcstep, foldl_map_const, finList_length, Nat.mul_one]
      rw [foldl_map_congr hbstep, foldl_map_const, finList_length]
      rfl
    · rw [beq_iff_eq.mp ha]
      have hbstep : ∀ b ∈ finList q,
          ((finList q).map (fun c =>
            countBool (fun d => isEigenvalue2 F (lam, b, c, d) lam) (finList q))).foldl (· + ·) 0 =
          countBool (fun c => F.mul b c == F.zero) (finList q) * q := by
        intro b _
        have hcstep : ∀ c ∈ finList q,
            countBool (fun d => isEigenvalue2 F (lam, b, c, d) lam) (finList q) =
            if F.mul b c == F.zero then q else 0 := by
          intro c _
          have hiff : ∀ d : Fin q,
              isEigenvalue2 F (lam, b, c, d) lam = (F.mul b c == F.zero) := by
            intro d
            have h1 : isEigenvalue2 F (lam, b, c, d) lam = true ↔ F.mul b c = F.zero := by
              rw [isEigenvalue2_iff, ff_sub_self, ff_zero_mul]
              exact ⟨Eq.symm, Eq.symm⟩
            cases hL : isEigenvalue2 F (lam, b, c, d) lam <;> cases hR : (F.mul b c == F.zero)
            · rfl
            · exact False.elim (by rw [h1.mpr (beq_iff_eq.mp hR)] at hL; cases hL)
            · exact False.elim (by rw [beq_iff_eq.mpr (h1.mp hL)] at hR; cases hR)
            · rfl
          cases hbc : (F.mul b c == F.zero)
          · have hcongr : countBool (fun d => isEigenvalue2 F (lam, b, c, d) lam) (finList q) =
                countBool (fun _ => false) (finList q) := by
              apply countBool_congr; intro d _; rw [hiff d, hbc]
            rw [hcongr, countBool_const_false]; rfl
          · have hcongr : countBool (fun d => isEigenvalue2 F (lam, b, c, d) lam) (finList q) =
                countBool (fun _ => true) (finList q) := by
              apply countBool_congr; intro d _; rw [hiff d, hbc]
            rw [hcongr, countBool_const_true, finList_length]; rfl
        rw [foldl_map_congr hcstep]
        have hmul : ∀ xs : List (Fin q),
            (xs.map (fun c => if F.mul b c == F.zero then q else 0)).foldl (· + ·) 0 =
            countBool (fun c => F.mul b c == F.zero) xs * q := by
          intro xs
          induction xs with
          | nil =>
            simp only [List.map_nil, List.foldl_nil, countBool, Nat.zero_mul]
          | cons c rest ih =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add, countBool]
            rw [foldl_add_acc, ih]
            rcases Bool.eq_false_or_eq_true (F.mul b c == F.zero) with hbc | hbc
            · simp only [hbc, ↓reduceIte, Nat.add_mul, Nat.one_mul]
            · simp only [hbc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hmul (finList q)
      rw [foldl_map_congr hbstep]
      have hpull : ∀ (f : Fin q → Nat) (xs : List (Fin q)),
          (xs.map (fun x => f x * q)).foldl (· + ·) 0 = (xs.map f).foldl (· + ·) 0 * q := by
        intro f xs
        induction xs with
        | nil => simp only [List.map_nil, List.foldl_nil, Nat.zero_mul]
        | cons x rest ih =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_acc (rest.map (fun x => f x * q)) (f x * q),
              foldl_add_acc (rest.map f) (f x), ih, Nat.add_mul]
      rw [hpull, count_bc_eq_zero F]
      rfl
  have htot : countEig2 F lam = (2 * q - 1) * q + (q - 1) * (q * q) := by
    dsimp only [countEig2, countMat2]
    rw [foldl_map_congr hinner, foldl_map_ite_eq lam ((2 * q - 1) * q) (q * q)]
  rw [htot]
  have hq := q_ge_two F
  have hnat : (2 * q - 1) * q + (q - 1) * (q * q) + q = q * q * q + q * q := by
    have h1 : (2 * q - 1) * q + q = 2 * (q * q) := by
      have : 2 * q = (2 * q - 1) + 1 := by omega
      calc
        (2 * q - 1) * q + q = (2 * q - 1) * q + 1 * q := by rw [Nat.one_mul]
        _ = ((2 * q - 1) + 1) * q := (Nat.add_mul _ _ _).symm
        _ = (2 * q) * q := by rw [← this]
        _ = 2 * (q * q) := Nat.mul_assoc 2 q q
    have h2 : (q - 1) * (q * q) + q * q = q * q * q := by
      have : q = (q - 1) + 1 := by omega
      calc
        (q - 1) * (q * q) + q * q = (q - 1) * (q * q) + 1 * (q * q) := by rw [Nat.one_mul]
        _ = ((q - 1) + 1) * (q * q) := (Nat.add_mul _ _ _).symm
        _ = q * (q * q) := by rw [← this]
        _ = q * q * q := (Nat.mul_assoc q q q).symm
    omega
  have hint : Int.ofNat ((2 * q - 1) * q + (q - 1) * (q * q)) + Int.ofNat q =
      (Int.ofNat q) ^ 3 + (Int.ofNat q) ^ 2 := by
    have hcast := congrArg Int.ofNat hnat
    simpa only [ofNat_add, ofNat_mul, Int.pow_succ, Int.pow_zero, Int.one_mul] using hcast
  omega

private theorem countEigPair2_eq {q : Nat} (F : ConcreteFinField q) (lam mu : Fin q)
    (hne : lam ≠ mu) :
    Int.ofNat (countEigPair2 F lam mu) = (Int.ofNat q) ^ 2 + Int.ofNat q := by
  have hinner : ∀ a ∈ finList q,
      ((finList q).map (fun b =>
        ((finList q).map (fun c =>
          countBool (fun d => isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu)
            (finList q))).foldl (· + ·) 0)).foldl (· + ·) 0 =
      if (a == lam) || (a == mu) then 2 * q - 1 else q - 1 := by
    intro a _
    let r := F.mul (ffSub F a lam) (ffSub F mu a)
    have hbc_eq : ∀ b ∈ finList q,
        ((finList q).map (fun c =>
          countBool (fun d => isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu)
            (finList q))).foldl (· + ·) 0 =
        countBool (fun c => F.mul b c == r) (finList q) := by
      intro b _
      have hcstep : ∀ c ∈ finList q,
          countBool (fun d => isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu)
            (finList q) =
          if F.mul b c == r then 1 else 0 := by
        intro c _
        cases hbc : (F.mul b c == r)
        · have hcongr :
              countBool (fun d => isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu)
                (finList q) =
              countBool (fun _ => false) (finList q) := by
            apply countBool_congr
            intro d _
            cases hL : (isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu)
            · rfl
            · have ⟨_, h2⟩ := (eig_pair_iff F a b c d lam mu hne).mp hL
              rw [beq_iff_eq.mpr h2] at hbc
              cases hbc
          rw [hcongr, countBool_const_false]; rfl
        · have hbc' := beq_iff_eq.mp hbc
          let d0 := ffSub F (F.add lam mu) a
          have hcongr :
              countBool (fun d => isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu)
                (finList q) =
              countBool (fun d => d == d0) (finList q) := by
            apply countBool_congr
            intro d _
            cases hL : (isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu) <;>
              cases hR : (d == d0)
            · rfl
            · exact False.elim (by
                have hT := (eig_pair_iff F a b c d lam mu hne).mpr ⟨beq_iff_eq.mp hR, hbc'⟩
                rw [hT] at hL; cases hL)
            · exact False.elim (by
                have ⟨hd, _⟩ := (eig_pair_iff F a b c d lam mu hne).mp hL
                rw [beq_iff_eq.mpr hd] at hR; cases hR)
            · rfl
          rw [hcongr, countBool_eq_one_finList d0]; rfl
      rw [foldl_map_congr hcstep]
      have hcnt : ∀ xs : List (Fin q),
          (xs.map (fun c => if F.mul b c == r then 1 else 0)).foldl (· + ·) 0 =
          countBool (fun c => F.mul b c == r) xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons c rest ih =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, countBool]
          rw [foldl_add_acc, ih]
      exact hcnt (finList q)
    rw [foldl_map_congr hbc_eq]
    cases hor : ((a == lam) || (a == mu))
    · have hne1 : a ≠ lam := fun h => by
        rw [beq_iff_eq.mpr h, Bool.true_or] at hor; cases hor
      have hne2 : a ≠ mu := fun h => by
        rw [beq_iff_eq.mpr h, Bool.or_true] at hor; cases hor
      have hr : r ≠ F.zero := by
        intro hz
        rcases ff_mul_eq_zero F hz with h0 | h0
        · exact hne1 ((ff_sub_eq_zero_iff F a lam).mp h0)
        · exact hne2 ((ff_sub_eq_zero_iff F mu a).mp h0).symm
      exact count_bc_eq_nonzero F r hr
    · have hr0 : r = F.zero := by
        rcases Bool.or_eq_true_iff.mp hor with h1 | h2
        · dsimp only [r]; rw [beq_iff_eq.mp h1, ff_sub_self, ff_zero_mul]
        · dsimp only [r]; rw [beq_iff_eq.mp h2, ff_sub_self, ff_mul_zero]
      rw [hr0]
      exact count_bc_eq_zero F
  have htot : countEigPair2 F lam mu = 2 * (2 * q - 1) + (q - 2) * (q - 1) := by
    dsimp only [countEigPair2, countMat2]
    rw [foldl_map_congr hinner, foldl_map_ite_pair lam mu hne (2 * q - 1) (q - 1)]
  rw [htot]
  have hq := q_ge_two F
  have hnat : 2 * (2 * q - 1) + (q - 2) * (q - 1) = q * q + q := by
    have h1 : (q - 2) * (q - 1) + 2 * (q - 1) = q * (q - 1) := by
      have : q = (q - 2) + 2 := by omega
      calc
        (q - 2) * (q - 1) + 2 * (q - 1) = ((q - 2) + 2) * (q - 1) := (Nat.add_mul _ _ _).symm
        _ = q * (q - 1) := by rw [← this]
    have h2 : q * (q - 1) + q = q * q := by
      have : q = (q - 1) + 1 := by omega
      calc
        q * (q - 1) + q = q * (q - 1) + q * 1 := by rw [Nat.mul_one]
        _ = q * ((q - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = q * q := by rw [← this]
    omega
  have hcast := congrArg Int.ofNat hnat
  simpa only [ofNat_add, ofNat_mul, Int.pow_succ, Int.pow_zero, Int.one_mul] using hcast

private def countPairsBool {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then countBool p xs else 0) + countPairsBool p xs

private theorem countPairsBool_eq_choose2 {α : Type} (p : α → Bool) (xs : List α) :
    2 * countPairsBool p xs = countBool p xs * (countBool p xs - 1) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [countPairsBool, countBool]
    rcases Bool.eq_false_or_eq_true (p x) with hx | hx
    · simp only [hx, ↓reduceIte]
      rw [Nat.mul_add, ih]
      generalize countBool p rest = c
      cases c with
      | zero => rfl
      | succ k =>
        have hsub1 : 1 + (k + 1) - 1 = k + 1 := by omega
        have hsub2 : k + 1 - 1 = k := by omega
        have hadd : 1 + (k + 1) = 2 + k := by omega
        rw [hsub1, hsub2, hadd, Nat.mul_comm (k + 1) k, ← Nat.add_mul]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih

private theorem countBool_le_two_eig {q : Nat} (F : ConcreteFinField q) (A : Mat2 q)
    (S : List (Fin q)) (hnd : NoDup S) :
    countBool (fun lam => isEigenvalue2 F A lam) S ≤ 2 := by
  have haux : ∀ (xs : List (Fin q)), NoDup xs →
      (∀ x ∈ xs, isEigenvalue2 F A x = true) → xs.length ≤ 2 := by
    intro xs hnd' hall
    cases xs with
    | nil => exact Nat.zero_le 2
    | cons x1 r1 =>
      cases r1 with
      | nil => exact Nat.succ_le_succ (Nat.zero_le 1)
      | cons x2 r2 =>
        cases r2 with
        | nil => exact Nat.le_refl 2
        | cons x3 r3 =>
          rcases hnd' with ⟨hx1, hx2, _⟩
          have h12 : x1 ≠ x2 := hx1 x2 (List.Mem.head _)
          have h13 : x1 ≠ x3 := hx1 x3 (List.Mem.tail _ (List.Mem.head _))
          have h23 : x2 ≠ x3 := hx2 x3 (List.Mem.head _)
          have he1 := hall x1 (List.Mem.head _)
          have he2 := hall x2 (List.Mem.tail _ (List.Mem.head _))
          have he3 := hall x3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          rcases quad_at_most_two_roots F A x1 x2 x3 h12 he1 he2 he3 with h | h
          · exact False.elim (h13 h.symm)
          · exact False.elim (h23 h.symm)
  have hfilt : ∀ (xs : List (Fin q)),
      countBool (fun lam => isEigenvalue2 F A lam) xs =
      (xs.filter (fun lam => isEigenvalue2 F A lam)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      dsimp only [countBool, List.filter]
      rcases Bool.eq_false_or_eq_true (isEigenvalue2 F A x) with hx | hx
      · simp only [hx, ↓reduceIte, List.length_cons, ih]; omega
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
  have hfilt_nd : ∀ (xs : List (Fin q)), NoDup xs →
      NoDup (xs.filter (fun lam => isEigenvalue2 F A lam)) := by
    intro xs hnd'
    induction xs with
    | nil => trivial
    | cons x rest ih =>
      rcases hnd' with ⟨hx, hrest⟩
      dsimp only [List.filter]
      cases isEigenvalue2 F A x
      · exact ih hrest
      · refine ⟨?_, ih hrest⟩
        intro y hy
        exact hx y (List.mem_filter.mp hy).1
  rw [hfilt S]
  exact haux _ (hfilt_nd S hnd) (fun x hx => (List.mem_filter.mp hx).2)

private def sumMat2 {q : Nat} (f : Mat2 q → Nat) : Nat :=
  ((finList q).map (fun a =>
    ((finList q).map (fun b =>
      ((finList q).map (fun c =>
        ((finList q).map (fun d => f (a, b, c, d))).foldl (· + ·) 0)).foldl
        (· + ·) 0)).foldl (· + ·) 0)).foldl (· + ·) 0

private theorem sumMat2_add {q : Nat} (f g : Mat2 q → Nat) :
    sumMat2 (fun A => f A + g A) = sumMat2 f + sumMat2 g := by
  dsimp only [sumMat2]
  have h1 : ∀ a ∈ finList q,
      ((finList q).map (fun b =>
        ((finList q).map (fun c =>
          ((finList q).map (fun d => f (a, b, c, d) + g (a, b, c, d))).foldl (· + ·) 0)).foldl
          (· + ·) 0)).foldl (· + ·) 0 =
      ((finList q).map (fun b =>
        ((finList q).map (fun c =>
          ((finList q).map (fun d => f (a, b, c, d))).foldl (· + ·) 0)).foldl
          (· + ·) 0)).foldl (· + ·) 0 +
      ((finList q).map (fun b =>
        ((finList q).map (fun c =>
          ((finList q).map (fun d => g (a, b, c, d))).foldl (· + ·) 0)).foldl
          (· + ·) 0)).foldl (· + ·) 0 := by
    intro a _
    have h2 : ∀ b ∈ finList q,
        ((finList q).map (fun c =>
          ((finList q).map (fun d => f (a, b, c, d) + g (a, b, c, d))).foldl (· + ·) 0)).foldl
          (· + ·) 0 =
        ((finList q).map (fun c =>
          ((finList q).map (fun d => f (a, b, c, d))).foldl (· + ·) 0)).foldl (· + ·) 0 +
        ((finList q).map (fun c =>
          ((finList q).map (fun d => g (a, b, c, d))).foldl (· + ·) 0)).foldl (· + ·) 0 := by
      intro b _
      have h3 : ∀ c ∈ finList q,
          ((finList q).map (fun d => f (a, b, c, d) + g (a, b, c, d))).foldl (· + ·) 0 =
          ((finList q).map (fun d => f (a, b, c, d))).foldl (· + ·) 0 +
          ((finList q).map (fun d => g (a, b, c, d))).foldl (· + ·) 0 := by
        intro c _; exact foldl_map_add _ _ _
      rw [foldl_map_congr h3, foldl_map_add]
    rw [foldl_map_congr h2, foldl_map_add]
  rw [foldl_map_congr h1, foldl_map_add]

private theorem countBool_eq_foldl {α : Type} (p : α → Bool) (xs : List α) :
    countBool p xs = (xs.map (fun x => if p x then 1 else 0)).foldl (· + ·) 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [countBool, List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_acc, ih]

private theorem sumMat2_congr {q : Nat} {f g : Mat2 q → Nat} (h : ∀ A : Mat2 q, f A = g A) :
    sumMat2 f = sumMat2 g := by
  dsimp only [sumMat2]
  apply foldl_map_congr; intro a _
  apply foldl_map_congr; intro b _
  apply foldl_map_congr; intro c _
  apply foldl_map_congr; intro d _
  exact h (a, b, c, d)

private theorem sumMat2_const {q : Nat} (c : Nat) :
    sumMat2 (q := q) (fun _ => c) = q * q * q * q * c := by
  dsimp only [sumMat2]
  have h1 : ∀ a ∈ finList q,
      ((finList q).map (fun b =>
        ((finList q).map (fun c' =>
          ((finList q).map (fun _ => c)).foldl (· + ·) 0)).foldl (· + ·) 0)).foldl (· + ·) 0 =
      q * (q * (q * c)) := by
    intro a _
    have h2 : ∀ b ∈ finList q,
        ((finList q).map (fun c' =>
          ((finList q).map (fun _ => c)).foldl (· + ·) 0)).foldl (· + ·) 0 =
        q * (q * c) := by
      intro b _
      have h3 : ∀ c' ∈ finList q,
          ((finList q).map (fun _ => c)).foldl (· + ·) 0 = q * c := by
        intro c' _; rw [foldl_map_const, finList_length]
      rw [foldl_map_congr h3, foldl_map_const, finList_length]
    rw [foldl_map_congr h2, foldl_map_const, finList_length]
  rw [foldl_map_congr h1, foldl_map_const, finList_length]
  simp only [Nat.mul_assoc]

private theorem countMat2_eq_sumMat2 {q : Nat} (p : Mat2 q → Bool) :
    countMat2 p = sumMat2 (fun A => if p A then 1 else 0) := by
  dsimp only [countMat2, sumMat2]
  apply foldl_map_congr; intro a _
  apply foldl_map_congr; intro b _
  apply foldl_map_congr; intro c _
  exact countBool_eq_foldl _ _

private theorem sumMat2_countBool_eig {q : Nat} (F : ConcreteFinField q) (S : List (Fin q)) :
    Int.ofNat (sumMat2 (fun A => countBool (fun lam => isEigenvalue2 F A lam) S)) =
    Int.ofNat S.length * ((Int.ofNat q) ^ 3 + (Int.ofNat q) ^ 2 - Int.ofNat q) := by
  induction S with
  | nil =>
    have h0 : sumMat2 (q := q) (fun _ => 0) = 0 := by
      rw [sumMat2_const, Nat.mul_zero]
    dsimp only [countBool]
    rw [h0, List.length_nil, ofNat_zero, Int.zero_mul]
  | cons lam rest ih =>
    have hstep : sumMat2 (fun A => countBool (fun x => isEigenvalue2 F A x) (lam :: rest)) =
        countEig2 F lam + sumMat2 (fun A => countBool (fun x => isEigenvalue2 F A x) rest) := by
      rw [countEig2, countMat2_eq_sumMat2, ← sumMat2_add]
      rfl
    rw [hstep, ofNat_add, countEig2_eq F lam, ih, List.length_cons, ofNat_add, ofNat_one,
        Int.add_mul, Int.one_mul, Int.add_comm]

private theorem sumMat2_countPairs_eig {q : Nat} (F : ConcreteFinField q) (S : List (Fin q))
    (hnd : NoDup S) :
    2 * Int.ofNat (sumMat2 (fun A => countPairsBool (fun lam => isEigenvalue2 F A lam) S)) =
    Int.ofNat S.length * (Int.ofNat S.length - 1) * ((Int.ofNat q) ^ 2 + Int.ofNat q) := by
  induction S with
  | nil =>
    have h0 : sumMat2 (q := q) (fun _ => 0) = 0 := by
      rw [sumMat2_const, Nat.mul_zero]
    dsimp only [countPairsBool]
    rw [h0, List.length_nil, ofNat_zero, Int.mul_zero, Int.zero_mul, Int.zero_mul]
  | cons lam rest ih =>
    rcases hnd with ⟨hlam, hrest⟩
    have hfirst : ∀ (xs : List (Fin q)), (∀ y ∈ xs, lam ≠ y) →
        Int.ofNat (sumMat2 (fun A =>
          if isEigenvalue2 F A lam then countBool (fun x => isEigenvalue2 F A x) xs else 0)) =
        Int.ofNat xs.length * ((Int.ofNat q) ^ 2 + Int.ofNat q) := by
      intro xs hxs
      induction xs with
      | nil =>
        have h0 : sumMat2 (fun A => if isEigenvalue2 F A lam then 0 else 0) = 0 := by
          have hEq : ∀ A : Mat2 q, (if isEigenvalue2 F A lam = true then 0 else 0) = 0 := by
            intro A; rcases Bool.eq_false_or_eq_true (isEigenvalue2 F A lam) with h | h <;> simp [h]
          rw [sumMat2_congr hEq, sumMat2_const, Nat.mul_zero]
        dsimp only [countBool]
        rw [h0, List.length_nil, ofNat_zero, Int.zero_mul]
      | cons mu tail iht =>
        have hne : lam ≠ mu := hxs mu (List.Mem.head _)
        have hadd : sumMat2 (fun A =>
              if isEigenvalue2 F A lam then countBool (fun x => isEigenvalue2 F A x) (mu :: tail)
              else 0) =
            countEigPair2 F lam mu +
            sumMat2 (fun A =>
              if isEigenvalue2 F A lam then countBool (fun x => isEigenvalue2 F A x) tail else 0) := by
          rw [countEigPair2, countMat2_eq_sumMat2, ← sumMat2_add]
          apply sumMat2_congr
          intro A
          dsimp only [countBool]
          rcases Bool.eq_false_or_eq_true (isEigenvalue2 F A lam) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (isEigenvalue2 F A mu) with h2 | h2 <;>
            simp [h1, h2]
        rw [hadd, ofNat_add, countEigPair2_eq F lam mu hne,
            iht (fun y hy => hxs y (List.Mem.tail _ hy)),
            List.length_cons, ofNat_add, ofNat_one, Int.add_mul, Int.one_mul, Int.add_comm]
    have hstep : sumMat2 (fun A => countPairsBool (fun x => isEigenvalue2 F A x) (lam :: rest)) =
        sumMat2 (fun A =>
          if isEigenvalue2 F A lam then countBool (fun x => isEigenvalue2 F A x) rest else 0) +
        sumMat2 (fun A => countPairsBool (fun x => isEigenvalue2 F A x) rest) := by
      rw [← sumMat2_add]
      rfl
    rw [hstep, ofNat_add, Int.mul_add, hfirst rest hlam, ih hrest, List.length_cons, ofNat_add,
        ofNat_one]
    generalize Int.ofNat rest.length = k
    generalize ((Int.ofNat q) ^ 2 + Int.ofNat q) = M
    calc
      2 * (k * M) + k * (k - 1) * M = (2 * k + k * (k - 1)) * M := by
        rw [Int.add_mul, Int.mul_assoc 2 k M]
      _ = (k + 1) * (k + 1 - 1) * M := by
        have hpoly : 2 * k + k * (k - 1) = (k + 1) * (k + 1 - 1) := by
          have : k + 1 - 1 = k := by omega
          rw [this, Int.mul_sub, Int.mul_one, Int.add_mul, Int.one_mul]
          omega
        rw [hpoly]

private theorem countAvoid2_formula {q : Nat} (F : ConcreteFinField q) (S : List (Fin q))
    (hnd : NoDup S) :
    2 * Int.ofNat (countAvoid2 F S) =
    2 * (Int.ofNat q) ^ 4 - 2 * Int.ofNat S.length * (Int.ofNat q) ^ 3 +
    (Int.ofNat S.length ^ 2 - 3 * Int.ofNat S.length) * (Int.ofNat q) ^ 2 +
    (Int.ofNat S.length ^ 2 + Int.ofNat S.length) * Int.ofNat q := by
  have hpoint : ∀ A : Mat2 q,
      (if !(S.any (fun lam => isEigenvalue2 F A lam)) then 1 else 0) +
      countBool (fun lam => isEigenvalue2 F A lam) S =
      1 + countPairsBool (fun lam => isEigenvalue2 F A lam) S := by
    intro A
    have hle := countBool_le_two_eig F A S hnd
    have hp := countPairsBool_eq_choose2 (fun lam => isEigenvalue2 F A lam) S
    have hzero_gen : ∀ xs : List (Fin q),
        xs.any (fun lam => isEigenvalue2 F A lam) = false ↔
        countBool (fun lam => isEigenvalue2 F A lam) xs = 0 := by
      intro xs
      induction xs with
      | nil => simp only [List.any_nil, countBool]
      | cons x rest ih =>
        dsimp only [List.any_cons, countBool]
        rcases Bool.eq_false_or_eq_true (isEigenvalue2 F A x) with hx | hx
        · simp only [hx, Bool.true_or, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro h; omega
        · simp only [hx, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    have hzero := hzero_gen S
    rcases Bool.eq_false_or_eq_true (S.any (fun lam => isEigenvalue2 F A lam)) with h | h
    · have hcne : countBool (fun lam => isEigenvalue2 F A lam) S ≠ 0 :=
        fun hc0 => by rw [hzero.mpr hc0] at h; cases h
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hcase : countBool (fun lam => isEigenvalue2 F A lam) S = 1 ∨
          countBool (fun lam => isEigenvalue2 F A lam) S = 2 := by omega
      rcases hcase with hc1 | hc2
      · rw [hc1] at hp ⊢; omega
      · rw [hc2] at hp ⊢; omega
    · have hc0 : countBool (fun lam => isEigenvalue2 F A lam) S = 0 := hzero.mp h
      rw [hc0] at hp
      have hpr0 : countPairsBool (fun lam => isEigenvalue2 F A lam) S = 0 := by omega
      simp only [h, Bool.not_false, ↓reduceIte, hc0, hpr0]
  have hsum : countAvoid2 F S + sumMat2 (fun A => countBool (fun lam => isEigenvalue2 F A lam) S) =
      q * q * q * q + sumMat2 (fun A => countPairsBool (fun lam => isEigenvalue2 F A lam) S) := by
    have hq4 : q * q * q * q = sumMat2 (q := q) (fun _ => 1) := by
      rw [sumMat2_const 1, Nat.mul_one]
    rw [hq4, countAvoid2, countMat2_eq_sumMat2, ← sumMat2_add, ← sumMat2_add]
    exact sumMat2_congr hpoint
  have hcast : 2 * Int.ofNat (countAvoid2 F S) +
      2 * Int.ofNat (sumMat2 (fun A => countBool (fun lam => isEigenvalue2 F A lam) S)) =
      2 * Int.ofNat (q * q * q * q) +
      2 * Int.ofNat (sumMat2 (fun A => countPairsBool (fun lam => isEigenvalue2 F A lam) S)) := by
    have := congrArg (fun n => 2 * Int.ofNat n) hsum
    simpa only [ofNat_add, Int.mul_add] using this
  rw [sumMat2_countBool_eig F S, sumMat2_countPairs_eig F S hnd] at hcast
  have hq4 : Int.ofNat (q * q * q * q) = (Int.ofNat q) ^ 4 := by
    simp only [ofNat_mul, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hq4] at hcast
  generalize Int.ofNat S.length = k at hcast ⊢
  generalize Int.ofNat q = Q at hcast ⊢
  have h1 : k * (k - 1) * (Q ^ 2 + Q) =
      (k ^ 2 - k) * Q ^ 2 + (k ^ 2 - k) * Q := by
    have hkk : k * (k - 1) = k ^ 2 - k := by
      rw [Int.mul_sub, Int.mul_one, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hkk, Int.mul_add]
  have h2 : 2 * (k * (Q ^ 3 + Q ^ 2 - Q)) =
      2 * k * Q ^ 3 + 2 * k * Q ^ 2 - 2 * k * Q := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  rw [h1, h2] at hcast
  have h3 : (k ^ 2 - k) * Q ^ 2 - 2 * k * Q ^ 2 = (k ^ 2 - 3 * k) * Q ^ 2 := by
    rw [← Int.sub_mul]
    congr 1; omega
  have h4 : (k ^ 2 - k) * Q + 2 * k * Q = (k ^ 2 + k) * Q := by
    rw [← Int.add_mul]
    congr 1; omega
  omega

private theorem countAvoid1_eq {q : Nat} (S : List (Fin q)) (hnd : NoDup S) :
    Int.ofNat (countAvoid1 S) = Int.ofNat q - Int.ofNat S.length := by
  have h := countBool_not (fun a => S.any (fun lam => a == lam)) (finList q)
  rw [countBool_any_eq S hnd, finList_length] at h
  dsimp only [countAvoid1]
  have hcast := congrArg Int.ofNat h
  rw [ofNat_add] at hcast
  omega

/-! ## Section 3: `sumInt`, `prodInt`, and `q`-Binomial Algebra -/

private theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ, sumInt_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt_succ, ih, Int.add_zero]

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]; omega

private theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp only [sumInt, Int.mul_zero]
  | succ n ih => rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

private theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp only [sumInt, Int.zero_mul]
  | succ n ih => rw [sumInt_succ, sumInt_succ, ih, Int.add_mul]

private theorem sumInt_succ_left (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [sumInt, Int.zero_add, Int.add_zero]
  | succ n ih =>
    rw [sumInt_succ (n + 1) f, sumInt_succ n (fun i => f (i + 1)), ih, Int.add_assoc]

private theorem sumInt_reverse (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ_left, sumInt_succ]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hcongr : sumInt n (fun i => f (n + 1 - 1 - (i + 1))) = sumInt n (fun i => f (n - 1 - i)) := by
      apply sumInt_congr
      intro i _
      have : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [this]
    rw [hcongr, ih, Int.add_comm]

private theorem sumInt_swap_triangle (n : Nat) (F : Nat → Nat → Int) :
    sumInt (n + 1) (fun m => sumInt (n - m + 1) (fun j => F m j)) =
    sumInt (n + 1) (fun r => sumInt (r + 1) (fun m => F m (r - m))) := by
  induction n with
  | zero => simp only [sumInt, Nat.sub_zero, Int.zero_add]
  | succ n ih =>
    rw [sumInt_succ (n + 1) (fun m => sumInt (n + 1 - m + 1) (fun j => F m j)),
        sumInt_succ (n + 1) (fun r => sumInt (r + 1) (fun m => F m (r - m)))]
    have hlast : n + 1 - (n + 1) = 0 := Nat.sub_self _
    rw [hlast]
    have h1 : sumInt 1 (fun j => F (n + 1) j) = F (n + 1) 0 := by
      simp only [sumInt, Int.zero_add]
    rw [h1]
    have hL : sumInt (n + 1) (fun m => sumInt (n + 1 - m + 1) (fun j => F m j)) =
        sumInt (n + 1) (fun m => sumInt (n - m + 1) (fun j => F m j)) +
        sumInt (n + 1) (fun m => F m (n + 1 - m)) := by
      rw [← sumInt_add]
      apply sumInt_congr
      intro m hm
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub, sumInt_succ]
    rw [hL, ih]
    have hR : sumInt (n + 1) (fun m => F m (n + 1 - m)) + F (n + 1) 0 =
        sumInt (n + 1 + 1) (fun m => F m (n + 1 - m)) := by
      rw [sumInt_succ (n + 1) (fun m => F m (n + 1 - m)), Nat.sub_self]
    rw [Int.add_assoc, hR]

private theorem qBinom_gt (q : Int) : ∀ n k : Nat, n < k → qBinom q n k = 0
  | 0, _ + 1, _ => rfl
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k + 1, h => by
    rw [qBinom_succ]
    have h1 : n < k + 1 := Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k)
    have h2 : n < k := Nat.lt_of_succ_lt_succ h
    rw [qBinom_gt q n (k + 1) h1, qBinom_gt q n k h2, Int.mul_zero, Int.add_zero]

private theorem qBinom_self (q : Int) : ∀ n : Nat, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom_succ, qBinom_gt q n (n + 1) (Nat.lt_succ_self n), qBinom_self q n,
        Int.mul_zero, Int.zero_add]

private theorem qBinom_pascal_alt (q : Int) :
    ∀ n k : Nat, k ≤ n →
      qBinom q (n + 1) (k + 1) = qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k
  | 0, 0, _ => by
    rw [qBinom_succ]
    change q ^ 1 * 0 + 1 = 0 + q ^ 0 * 1
    rw [Int.mul_zero, Int.zero_add, Int.pow_zero, Int.one_mul, Int.zero_add]
  | 0, k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | n + 1, 0, _ => by
    have ih := qBinom_pascal_alt q n 0 (Nat.zero_le n)
    have h0 : qBinom q n 0 = 1 := by cases n <;> rfl
    have h0' : qBinom q (n + 1) 0 = 1 := rfl
    have hp : q ^ 1 * q ^ n = q ^ (n + 1) := by rw [← Int.pow_add, Nat.add_comm]
    calc
      qBinom q (n + 1 + 1) 1
        = q ^ 1 * qBinom q (n + 1) 1 + qBinom q (n + 1) 0 := qBinom_succ q (n + 1) 0
      _ = q ^ 1 * (qBinom q n 1 + q ^ (n - 0) * qBinom q n 0) + 1 := by rw [ih, h0']
      _ = (q ^ 1 * qBinom q n 1 + 1) + q ^ (n + 1) := by
            rw [h0, Nat.sub_zero, Int.mul_one, Int.mul_add, hp]; omega
      _ = qBinom q (n + 1) 1 + q ^ (n + 1 - 0) * qBinom q (n + 1) 0 := by
            rw [qBinom_succ q n 0, h0, h0', Nat.sub_zero, Int.mul_one]
  | n + 1, k + 1, h => by
    have hkn : k ≤ n := Nat.le_of_succ_le_succ h
    by_cases hkn' : k + 1 ≤ n
    · have hexp1 : q ^ (k + 2) * (q ^ (n - (k + 1)) * qBinom q n (k + 1)) =
          q ^ (n - k) * (q ^ (k + 1) * qBinom q n (k + 1)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_add, ← Int.pow_add]
        have he : (k + 2) + (n - (k + 1)) = (n - k) + (k + 1) := by omega
        rw [he]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      calc
        qBinom q (n + 1 + 1) (k + 1 + 1)
          = q ^ (k + 2) * qBinom q (n + 1) (k + 2) + qBinom q (n + 1) (k + 1) :=
              qBinom_succ q (n + 1) (k + 1)
        _ = q ^ (k + 2) * (qBinom q n (k + 2) + q ^ (n - (k + 1)) * qBinom q n (k + 1)) +
              (qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k) := by
              rw [qBinom_pascal_alt q n (k + 1) hkn', qBinom_pascal_alt q n k hkn]
        _ = (q ^ (k + 2) * qBinom q n (k + 2) + qBinom q n (k + 1)) +
              q ^ (n - k) * (q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k) := by
              rw [Int.mul_add, hexp1, Int.mul_add]; omega
        _ = qBinom q (n + 1) (k + 2) + q ^ (n + 1 - (k + 1)) * qBinom q (n + 1) (k + 1) := by
              rw [hsub]; rfl
    · have heq : k = n := by omega
      rw [heq]
      have hsub : n + 1 - (n + 1) = 0 := Nat.sub_self _
      rw [hsub, Int.pow_zero, Int.one_mul, qBinom_self, qBinom_self,
          qBinom_gt q (n + 1) (n + 2) (Nat.lt_succ_self _), Int.zero_add]

private theorem qBinom_symm (q : Int) :
    ∀ n k : Nat, k ≤ n → qBinom q n (n - k) = qBinom q n k
  | 0, 0, _ => rfl
  | 0, k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | n + 1, 0, _ => by rw [Nat.sub_zero, qBinom_self]; rfl
  | n + 1, k + 1, h => by
    have hkn : k ≤ n := Nat.le_of_succ_le_succ h
    by_cases hkn' : k + 1 ≤ n
    · have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - (n - (k + 1)) = k + 1 := by omega
      rw [hsub1, qBinom_pascal_alt q n (n - (k + 1)) (by omega), hsub2]
      have hsym1 := qBinom_symm q n (k + 1) hkn'
      have hsym2 := qBinom_symm q n k hkn
      have hsub4 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub4] at hsym2
      rw [hsym2, hsym1, Int.add_comm]
      rfl
    · have heq : k = n := by omega
      subst heq
      rw [Nat.sub_self, qBinom_self]; rfl

private theorem qBinom_mul_assoc (q : Int) :
    ∀ n m j : Nat, m + j ≤ n →
      qBinom q n m * qBinom q (n - m) j = qBinom q n (m + j) * qBinom q (m + j) m
  | 0, 0, 0, _ => rfl
  | 0, m + 1, _, h => False.elim (by omega)
  | 0, 0, j + 1, h => False.elim (by omega)
  | n + 1, 0, j, _ => by
    have h0 : qBinom q (n + 1) 0 = 1 := rfl
    have h0' : qBinom q j 0 = 1 := by cases j <;> rfl
    rw [h0, Nat.sub_zero, Nat.zero_add, h0', Int.one_mul, Int.mul_one]
  | n + 1, m + 1, 0, _ => by
    have h0 : qBinom q (n + 1 - (m + 1)) 0 = 1 := by cases (n + 1 - (m + 1)) <;> rfl
    rw [h0, Nat.add_zero, qBinom_self, Int.mul_one]
  | n + 1, m + 1, j + 1, h => by
    have hsum1 : m + 1 + (j + 1) = (m + j + 1) + 1 := by omega
    have hsum2 : m + (j + 1) = m + j + 1 := by omega
    have hsub1 : n + 1 - (m + 1) = n - m := by omega
    have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsum1]
    change qBinom q (n + 1) (m + 1) * qBinom q (n + 1 - (m + 1)) (j + 1) =
      (q ^ (m + j + 2) * qBinom q n (m + j + 2) + qBinom q n (m + j + 1)) *
      qBinom q (m + j + 2) (m + 1)
    rw [Int.add_mul]
    have hT1 : q ^ (m + j + 2) * qBinom q n (m + j + 2) * qBinom q (m + j + 2) (m + 1) =
        q ^ (m + 1) * qBinom q n (m + 1) * (q ^ (j + 1) * qBinom q (n - (m + 1)) (j + 1)) := by
      by_cases hle2 : (m + 1) + (j + 1) ≤ n
      · have ih1 := qBinom_mul_assoc q n (m + 1) (j + 1) hle2
        rw [hsum1] at ih1
        rw [Int.mul_assoc (q ^ (m + j + 2)), ← ih1]
        have hp : q ^ (m + j + 2) = q ^ (m + 1) * q ^ (j + 1) := by
          rw [← Int.pow_add]; congr 1; omega
        rw [hp]
        calc
          q ^ (m + 1) * q ^ (j + 1) * (qBinom q n (m + 1) * qBinom q (n - (m + 1)) (j + 1))
            = q ^ (m + 1) * (q ^ (j + 1) * (qBinom q n (m + 1) * qBinom q (n - (m + 1)) (j + 1))) := by
              rw [Int.mul_assoc]
          _ = q ^ (m + 1) * (qBinom q n (m + 1) * (q ^ (j + 1) * qBinom q (n - (m + 1)) (j + 1))) := by
              rw [int_mul_left_comm (q ^ (j + 1))]
          _ = q ^ (m + 1) * qBinom q n (m + 1) * (q ^ (j + 1) * qBinom q (n - (m + 1)) (j + 1)) := by
              rw [← Int.mul_assoc]
      · have hgt1 : n < m + j + 2 := by omega
        have hgt2 : n - (m + 1) < j + 1 := by omega
        rw [qBinom_gt q n (m + j + 2) hgt1, qBinom_gt q (n - (m + 1)) (j + 1) hgt2,
            Int.mul_zero, Int.zero_mul, Int.mul_zero, Int.mul_zero]
    have hT2 : qBinom q n (m + j + 1) * qBinom q (m + j + 2) (m + 1) =
        q ^ (m + 1) * qBinom q n (m + 1) * qBinom q (n - (m + 1)) j +
        qBinom q n m * qBinom q (n - m) (j + 1) := by
      change qBinom q n (m + j + 1) *
          (q ^ (m + 1) * qBinom q (m + j + 1) (m + 1) + qBinom q (m + j + 1) m) = _
      rw [Int.mul_add]
      have ih2 := qBinom_mul_assoc q n (m + 1) j (by omega)
      have hmj : m + 1 + j = m + j + 1 := by omega
      rw [hmj] at ih2
      have ih3 := qBinom_mul_assoc q n m (j + 1) (by omega)
      rw [hsum2] at ih3
      rw [← ih3]
      have hmid : qBinom q n (m + j + 1) * (q ^ (m + 1) * qBinom q (m + j + 1) (m + 1)) =
          q ^ (m + 1) * qBinom q n (m + 1) * qBinom q (n - (m + 1)) j := by
        rw [int_mul_left_comm, ← ih2, Int.mul_assoc]
      rw [hmid]
    rw [hT1, hT2, ← Int.add_assoc, ← Int.mul_add]
    have hcomb : q ^ (j + 1) * qBinom q (n - (m + 1)) (j + 1) + qBinom q (n - (m + 1)) j =
        qBinom q (n - m) (j + 1) := by
      rw [hsub2]; rfl
    rw [hcomb, ← Int.add_mul, hsub1]
    rfl

private theorem part_qBinom_cancel (q : Int) (r : Nat) (hr : 1 ≤ r) :
    sumInt (r + 1) (fun m => (-1 : Int) ^ m * q ^ (tri m) * qBinom q r m) = 0 := by
  cases r with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hr)
  | succ n =>
    have hsplit : sumInt (n + 2) (fun m => (-1 : Int) ^ m * q ^ (tri m) * qBinom q (n + 1) m) =
        sumInt (n + 1) (fun m => (-1 : Int) ^ m * q ^ (tri m) * (q ^ m * qBinom q n m)) +
        sumInt (n + 1) (fun m => (-1 : Int) ^ (m + 1) * q ^ (tri (m + 1)) * qBinom q n m) := by
      rw [sumInt_succ_left (n + 1)]
      have h1 : sumInt (n + 1) (fun i =>
            (-1 : Int) ^ (i + 1) * q ^ (tri (i + 1)) * qBinom q (n + 1) (i + 1)) =
          sumInt (n + 1) (fun i =>
            (-1 : Int) ^ (i + 1) * q ^ (tri (i + 1)) * (q ^ (i + 1) * qBinom q n (i + 1))) +
          sumInt (n + 1) (fun i =>
            (-1 : Int) ^ (i + 1) * q ^ (tri (i + 1)) * qBinom q n i) := by
        rw [← sumInt_add]
        apply sumInt_congr
        intro i _
        rw [qBinom_succ, Int.mul_add]
      rw [h1, ← Int.add_assoc]
      congr 1
      have h0 : (-1 : Int) ^ 0 * q ^ (tri 0) * qBinom q (n + 1) 0 =
          (-1 : Int) ^ 0 * q ^ (tri 0) * (q ^ 0 * qBinom q n 0) := by
        have hq0 : qBinom q n 0 = 1 := by cases n <;> rfl
        have hq1 : qBinom q (n + 1) 0 = 1 := rfl
        simp only [hq0, hq1, Int.pow_zero, Int.one_mul]
      have hR := sumInt_succ_left n (fun m => (-1 : Int) ^ m * q ^ (tri m) * (q ^ m * qBinom q n m))
      rw [hR, h0]
      congr 1
      rw [sumInt_succ n, qBinom_gt q n (n + 1) (Nat.lt_succ_self n), Int.mul_zero, Int.mul_zero,
          Int.add_zero]
    rw [hsplit, ← sumInt_add]
    have hz : sumInt (n + 1) (fun m =>
        (-1 : Int) ^ m * q ^ (tri m) * (q ^ m * qBinom q n m) +
        (-1 : Int) ^ (m + 1) * q ^ (tri (m + 1)) * qBinom q n m) =
      sumInt (n + 1) (fun _ => 0) := by
      apply sumInt_congr
      intro m _
      rw [tri_succ, Int.pow_add q, Int.pow_succ (-1 : Int)]
      have h1 : (-1 : Int) ^ m * q ^ (tri m) * (q ^ m * qBinom q n m) =
          (-1 : Int) ^ m * (q ^ (tri m) * q ^ m) * qBinom q n m := by
        simp only [Int.mul_assoc]
      have h2 : (-1 : Int) ^ m * (-1 : Int) * (q ^ (tri m) * q ^ m) * qBinom q n m =
          -((-1 : Int) ^ m * (q ^ (tri m) * q ^ m) * qBinom q n m) := by
        have hneg : ∀ x : Int, x * (-1 : Int) = -x := fun x => by omega
        rw [hneg, Int.neg_mul, Int.neg_mul]
      rw [h1, h2]
      omega
    rw [hz, sumInt_zero]

/-! ## Section 4: Primary-Decomposition Convolution & Uniqueness -/

private theorem tri_identity (n m r : Nat) (hmn : m ≤ r) (hrn : r ≤ n) :
    m * (n - 1) + (tri (n - m) - tri (n - r)) =
    (r * (n - 1) - tri r) + tri m := by
  have hle1 : tri (n - r) ≤ tri (n - m) := by
    have : 2 * tri (n - r) ≤ 2 * tri (n - m) := by
      rw [two_mul_tri, two_mul_tri]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hle2 : tri r ≤ r * (n - 1) := by
    have : 2 * tri r ≤ 2 * (r * (n - 1)) := by
      rw [two_mul_tri]
      have h1 : r - 1 ≤ 2 * (n - 1) := by omega
      have h2 := Nat.mul_le_mul_left r h1
      have h3 : r * (2 * (n - 1)) = 2 * (r * (n - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
      rw [h3] at h2
      exact h2
    omega
  have hInt : Int.ofNat (2 * (m * (n - 1) + (tri (n - m) - tri (n - r)))) =
      Int.ofNat (2 * ((r * (n - 1) - tri r) + tri m)) := by
    have hL : 2 * (m * (n - 1) + (tri (n - m) - tri (n - r))) + 2 * tri (n - r) =
        2 * (m * (n - 1)) + 2 * tri (n - m) := by omega
    have hR : 2 * ((r * (n - 1) - tri r) + tri m) + 2 * tri r =
        2 * (r * (n - 1)) + 2 * tri m := by omega
    have hLI : Int.ofNat (2 * (m * (n - 1) + (tri (n - m) - tri (n - r)))) =
        Int.ofNat (2 * (m * (n - 1))) + Int.ofNat ((n - m) * (n - m - 1)) -
        Int.ofNat ((n - r) * (n - r - 1)) := by
      have := congrArg Int.ofNat hL
      rw [two_mul_tri, two_mul_tri, ofNat_add, ofNat_add] at this
      omega
    have hRI : Int.ofNat (2 * ((r * (n - 1) - tri r) + tri m)) =
        Int.ofNat (2 * (r * (n - 1))) + Int.ofNat (m * (m - 1)) -
        Int.ofNat (r * (r - 1)) := by
      have := congrArg Int.ofNat hR
      rw [two_mul_tri, two_mul_tri, ofNat_add, ofNat_add] at this
      omega
    rw [hLI, hRI]
    cases n with
    | zero =>
      have hm0 : m = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hm0; subst hr0; rfl
    | succ n' =>
      have hnm : Int.ofNat ((n' + 1 - m) * (n' + 1 - m - 1)) =
          (Int.ofNat (n' + 1) - Int.ofNat m) * (Int.ofNat (n' + 1) - Int.ofNat m - 1) := by
        by_cases h1 : m ≤ n'
        · have : n' + 1 - m - 1 = n' - m := by omega
          rw [this, ofNat_mul, ofNat_sub (by omega), ofNat_sub h1]
          congr 1; rw [ofNat_add, ofNat_one]; omega
        · have hm : m = n' + 1 := by omega
          subst hm; simp only [Nat.sub_self, Nat.zero_mul, Int.sub_self, Int.zero_mul]; rfl
      have hnr : Int.ofNat ((n' + 1 - r) * (n' + 1 - r - 1)) =
          (Int.ofNat (n' + 1) - Int.ofNat r) * (Int.ofNat (n' + 1) - Int.ofNat r - 1) := by
        by_cases h1 : r ≤ n'
        · have : n' + 1 - r - 1 = n' - r := by omega
          rw [this, ofNat_mul, ofNat_sub (by omega), ofNat_sub h1]
          congr 1; rw [ofNat_add, ofNat_one]; omega
        · have hr' : r = n' + 1 := by omega
          subst hr'; simp only [Nat.sub_self, Nat.zero_mul, Int.sub_self, Int.zero_mul]; rfl
      have hmm : Int.ofNat (m * (m - 1)) = Int.ofNat m * (Int.ofNat m - 1) := by
        cases m with
        | zero => rfl
        | succ m' => rw [Nat.add_sub_cancel, ofNat_mul]; congr 1; rw [ofNat_add, ofNat_one]; omega
      have hrr : Int.ofNat (r * (r - 1)) = Int.ofNat r * (Int.ofNat r - 1) := by
        cases r with
        | zero => rfl
        | succ r' => rw [Nat.add_sub_cancel, ofNat_mul]; congr 1; rw [ofNat_add, ofNat_one]; omega
      rw [hnm, hnr, hmm, hrr, Nat.add_sub_cancel]
      simp only [ofNat_mul, ofNat_two]
      have hN1 : Int.ofNat n' = Int.ofNat (n' + 1) - 1 := by rw [ofNat_add, ofNat_one]; omega
      rw [hN1]
      generalize Int.ofNat (n' + 1) = N
      generalize Int.ofNat m = M
      generalize Int.ofNat r = R
      have hexp : ∀ x : Int, (N - x) * (N - x - 1) =
          N * N - N - 2 * N * x + x * x + x := by
        intro x
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
        have h1 : N * x = x * N := Int.mul_comm N x
        have h2 : 2 * N * x = N * x + x * N := by
          rw [Int.mul_assoc, Int.two_mul, h1]
        omega
      rw [hexp M, hexp R, Int.mul_sub M M 1, Int.mul_sub R R 1, Int.mul_one, Int.mul_one,
          Int.mul_sub M N 1, Int.mul_sub R N 1, Int.mul_one, Int.mul_one,
          Int.mul_sub 2 (M * N) M, Int.mul_sub 2 (R * N) R]
      have hMN : 2 * (M * N) = 2 * N * M := by
        rw [Int.mul_comm M N, ← Int.mul_assoc]
      have hRN : 2 * (R * N) = 2 * N * R := by
        rw [Int.mul_comm R N, ← Int.mul_assoc]
      rw [hMN, hRN]
      omega
  have hNat := Int.ofNat.inj hInt
  omega

private theorem part_primary_decomp (q : Int) (k n : Nat) :
    sumInt (n + 1) (fun m =>
      q ^ (m * (n - 1)) * qBinom q n m * matAvoidPoly q (k + 1) (n - m)) =
    matAvoidPoly q k n := by
  have h1 : sumInt (n + 1) (fun m =>
        q ^ (m * (n - 1)) * qBinom q n m * matAvoidPoly q (k + 1) (n - m)) =
      sumInt (n + 1) (fun m =>
        sumInt (n - m + 1) (fun j =>
          q ^ (m * (n - 1)) * qBinom q n m *
          ((-1 : Int) ^ j * q ^ (tri (n - m) - tri (n - m - j)) *
            qBinom q (n - m) j * matAvoidPoly q k (n - m - j)))) := by
    apply sumInt_congr
    intro m _
    rw [matAvoidPoly_succ, ← sumInt_mul_left]
  rw [h1, sumInt_swap_triangle]
  rw [sumInt_succ_left n]
  have hr0 : sumInt 1 (fun m =>
      q ^ (m * (n - 1)) * qBinom q n m *
      ((-1 : Int) ^ (0 - m) * q ^ (tri (n - m) - tri (n - m - (0 - m))) *
        qBinom q (n - m) (0 - m) * matAvoidPoly q k (n - m - (0 - m)))) =
      matAvoidPoly q k n := by
    rw [sumInt_succ 0]
    have h0 : sumInt 0 (fun m =>
        q ^ (m * (n - 1)) * qBinom q n m *
        ((-1 : Int) ^ (0 - m) * q ^ (tri (n - m) - tri (n - m - (0 - m))) *
          qBinom q (n - m) (0 - m) * matAvoidPoly q k (n - m - (0 - m)))) = 0 := rfl
    have hq0 : qBinom q n 0 = 1 := by cases n <;> rfl
    simp only [h0, hq0, Nat.zero_mul, Nat.sub_zero, Nat.sub_self,
        Int.pow_zero, Int.one_mul, Int.mul_one, Int.zero_add]
  rw [hr0]
  have hrest : sumInt n (fun r' =>
      sumInt (r' + 1 + 1) (fun m =>
        q ^ (m * (n - 1)) * qBinom q n m *
        ((-1 : Int) ^ (r' + 1 - m) * q ^ (tri (n - m) - tri (n - m - (r' + 1 - m))) *
          qBinom q (n - m) (r' + 1 - m) * matAvoidPoly q k (n - m - (r' + 1 - m))))) = 0 := by
    have hz : sumInt n (fun r' =>
        sumInt (r' + 1 + 1) (fun m =>
          q ^ (m * (n - 1)) * qBinom q n m *
          ((-1 : Int) ^ (r' + 1 - m) * q ^ (tri (n - m) - tri (n - m - (r' + 1 - m))) *
            qBinom q (n - m) (r' + 1 - m) * matAvoidPoly q k (n - m - (r' + 1 - m))))) =
      sumInt n (fun _ => 0) := by
      apply sumInt_congr
      intro r' hr'
      let r := r' + 1
      have hrn : r ≤ n := hr'
      let C : Int := (-1 : Int) ^ r * q ^ (r * (n - 1) - tri r) * qBinom q n r *
          matAvoidPoly q k (n - r)
      have hterm : ∀ m, m < r + 1 →
          q ^ (m * (n - 1)) * qBinom q n m *
          ((-1 : Int) ^ (r - m) * q ^ (tri (n - m) - tri (n - m - (r - m))) *
            qBinom q (n - m) (r - m) * matAvoidPoly q k (n - m - (r - m))) =
          C * ((-1 : Int) ^ m * q ^ (tri m) * qBinom q r m) := by
        intro m hm
        have hmr : m ≤ r := Nat.le_of_lt_succ hm
        have hsub : n - m - (r - m) = n - r := by omega
        rw [hsub]
        have hqb := qBinom_mul_assoc q n m (r - m) (by omega)
        have hmr' : m + (r - m) = r := by omega
        rw [hmr'] at hqb
        have hsign : (-1 : Int) ^ (r - m) = (-1 : Int) ^ r * (-1 : Int) ^ m := by
          have h1 : (-1 : Int) ^ r = (-1 : Int) ^ (r - m) * (-1 : Int) ^ m := by
            rw [← Int.pow_add, Nat.sub_add_cancel hmr]
          have h2 : (-1 : Int) ^ m * (-1 : Int) ^ m = 1 := by
            rw [← Int.pow_add, ← Nat.two_mul]
            have hneg2 : ∀ t : Nat, (-1 : Int) ^ (2 * t) = 1 := by
              intro t
              induction t with
              | zero => rfl
              | succ t iht =>
                have : 2 * (t + 1) = 2 * t + 2 := by omega
                rw [this, Int.pow_add, iht]; rfl
            exact hneg2 m
          rw [h1, Int.mul_assoc, h2, Int.mul_one]
        have hqexp : q ^ (m * (n - 1)) * q ^ (tri (n - m) - tri (n - r)) =
            q ^ (r * (n - 1) - tri r) * q ^ (tri m) := by
          rw [← Int.pow_add, ← Int.pow_add, tri_identity n m r hmr hrn]
        dsimp only [C]
        have hA : q ^ (m * (n - 1)) * qBinom q n m *
              ((-1 : Int) ^ (r - m) * q ^ (tri (n - m) - tri (n - r)) *
                qBinom q (n - m) (r - m) * matAvoidPoly q k (n - r)) =
            (-1 : Int) ^ (r - m) *
              (q ^ (m * (n - 1)) * q ^ (tri (n - m) - tri (n - r))) *
              (qBinom q n m * qBinom q (n - m) (r - m)) * matAvoidPoly q k (n - r) := by
          simp only [Int.mul_assoc]
          rw [int_mul_left_comm (qBinom q n m) ((-1 : Int) ^ (r - m)),
              int_mul_left_comm (q ^ (m * (n - 1))) ((-1 : Int) ^ (r - m)),
              int_mul_left_comm (qBinom q n m) (q ^ (tri (n - m) - tri (n - r)))]
        have hB : ((-1 : Int) ^ r * (-1 : Int) ^ m) *
              (q ^ (r * (n - 1) - tri r) * q ^ (tri m)) *
              (qBinom q n r * qBinom q r m) * matAvoidPoly q k (n - r) =
            (-1 : Int) ^ r * q ^ (r * (n - 1) - tri r) * qBinom q n r *
              matAvoidPoly q k (n - r) * ((-1 : Int) ^ m * q ^ (tri m) * qBinom q r m) := by
          simp only [Int.mul_assoc]
          apply congrArg ((-1 : Int) ^ r * ·)
          rw [int_mul_left_comm ((-1 : Int) ^ m) (q ^ (r * (n - 1) - tri r))]
          apply congrArg (q ^ (r * (n - 1) - tri r) * ·)
          rw [int_mul_left_comm (q ^ (tri m)) (qBinom q n r),
              int_mul_left_comm ((-1 : Int) ^ m) (qBinom q n r)]
          apply congrArg (qBinom q n r * ·)
          rw [Int.mul_comm (qBinom q r m) (matAvoidPoly q k (n - r)),
              int_mul_left_comm (q ^ (tri m)) (matAvoidPoly q k (n - r)),
              int_mul_left_comm ((-1 : Int) ^ m) (matAvoidPoly q k (n - r))]
        rw [hA, hsign, hqexp, hqb, hB]
      change sumInt (r + 1) _ = 0
      rw [sumInt_congr hterm, sumInt_mul_left,
          part_qBinom_cancel q r (Nat.succ_le_succ (Nat.zero_le _)), Int.mul_zero]
    rw [hz, sumInt_zero]
  rw [hrest, Int.add_zero]

private theorem part_uniqueness (q : Int) (F : Nat → Nat → Int)
    (h0 : ∀ n : Nat, F 0 n = q ^ (n * n))
    (hrec : ∀ k n : Nat,
      sumInt (n + 1) (fun m =>
        q ^ (m * (n - 1)) * qBinom q n m * F (k + 1) (n - m)) = F k n) :
    ∀ k n : Nat, F k n = matAvoidPoly q k n := by
  intro k
  induction k with
  | zero =>
    intro n; exact h0 n
  | succ k ihk =>
    intro n
    have hstrong : ∀ N : Nat, ∀ m : Nat, m ≤ N → F (k + 1) m = matAvoidPoly q (k + 1) m := by
      intro N
      induction N with
      | zero =>
        intro m hm
        have hm0 : m = 0 := Nat.le_zero.mp hm
        subst hm0
        have hL := hrec k 0
        have hR := part_primary_decomp q k 0
        rw [sumInt_succ 0] at hL hR
        have hq0 : qBinom q 0 0 = 1 := rfl
        simp only [sumInt, hq0, Nat.zero_mul, Nat.sub_zero, Int.pow_zero, Int.one_mul,
            Int.zero_add] at hL hR
        rw [hL, ihk 0, ← hR]
      | succ N ihN =>
        intro m hm
        by_cases hle : m ≤ N
        · exact ihN m hle
        · have heq : m = N + 1 := by omega
          subst heq
          have hL := hrec k (N + 1)
          have hR := part_primary_decomp q k (N + 1)
          rw [sumInt_succ_left (N + 1)] at hL hR
          have hq0 : qBinom q (N + 1) 0 = 1 := rfl
          have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
          rw [hq0, Nat.zero_mul, Nat.sub_zero, Int.pow_zero, Int.one_mul, hsub] at hL hR
          have htail : sumInt (N + 1) (fun i =>
                q ^ ((i + 1) * N) * qBinom q (N + 1) (i + 1) * F (k + 1) (N + 1 - (i + 1))) =
              sumInt (N + 1) (fun i =>
                q ^ ((i + 1) * N) * qBinom q (N + 1) (i + 1) *
                  matAvoidPoly q (k + 1) (N + 1 - (i + 1))) := by
            apply sumInt_congr
            intro i _
            rw [ihN (N + 1 - (i + 1)) (by omega)]
          rw [htail, ihk (N + 1)] at hL
          omega
    exact hstrong n n (Nat.le_refl n)

/-! ## Section 5: Cauchy `q`-Binomial Theorem, `GL_n`, `S = {0, 1}`, and Euler Characteristic -/

private theorem cauchy_qBinom (q : Int) :
    ∀ n : Nat,
      sumInt (n + 1) (fun r => (-1 : Int) ^ (n - r) * q ^ (tri (r + 1)) * qBinom q n r) =
      prodInt n (fun i => q ^ (i + 1) - 1)
  | 0 => by
    rw [sumInt_succ 0]
    change 0 + 1 * q ^ 0 * 1 = 1
    rw [Int.pow_zero, Int.one_mul, Int.mul_one, Int.zero_add]
  | n + 1 => by
    rw [prodInt_succ, ← cauchy_qBinom q n]
    have hsplit :
        sumInt (n + 2) (fun r => (-1 : Int) ^ (n + 1 - r) * q ^ (tri (r + 1)) * qBinom q (n + 1) r) =
        (-1 : Int) * sumInt (n + 1) (fun r => (-1 : Int) ^ (n - r) * q ^ (tri (r + 1)) * qBinom q n r) +
        q ^ (n + 1) * sumInt (n + 1) (fun s => (-1 : Int) ^ (n - s) * q ^ (tri (s + 1)) * qBinom q n s) := by
      rw [sumInt_succ_left (n + 1)]
      have h1 : sumInt (n + 1) (fun s =>
            (-1 : Int) ^ (n + 1 - (s + 1)) * q ^ (tri (s + 2)) * qBinom q (n + 1) (s + 1)) =
          sumInt (n + 1) (fun s =>
            (-1 : Int) ^ (n - s) * q ^ (tri (s + 2)) * qBinom q n (s + 1)) +
          sumInt (n + 1) (fun s =>
            (-1 : Int) ^ (n - s) * q ^ (tri (s + 2)) * (q ^ (n - s) * qBinom q n s)) := by
        rw [← sumInt_add]
        apply sumInt_congr
        intro s hs
        have hsn : s ≤ n := Nat.le_of_lt_succ hs
        have hsub : n + 1 - (s + 1) = n - s := by omega
        rw [hsub, qBinom_pascal_alt q n s hsn, Int.mul_add]
      rw [h1, ← Int.add_assoc]
      congr 1
      · rw [← sumInt_mul_left]
        have hR := sumInt_succ_left n (fun i => (-1 : Int) * ((-1 : Int) ^ (n - i) * q ^ (tri (i + 1)) * qBinom q n i))
        have h0 : (-1 : Int) ^ (n + 1 - 0) * q ^ (tri (0 + 1)) * qBinom q (n + 1) 0 =
            (-1 : Int) * ((-1 : Int) ^ (n - 0) * q ^ (tri (0 + 1)) * qBinom q n 0) := by
          have ht1 : tri 1 = 0 := rfl
          have hq1 : qBinom q (n + 1) 0 = 1 := rfl
          have hq2 : qBinom q n 0 = 1 := by cases n <;> rfl
          simp only [Nat.sub_zero, ht1, hq1, hq2, Int.pow_zero, Int.mul_one, Int.pow_succ]
          rw [Int.mul_comm]
        rw [hR, h0]
        congr 1
        rw [sumInt_succ n, qBinom_gt q n (n + 1) (Nat.lt_succ_self n), Int.mul_zero, Int.add_zero]
        apply sumInt_congr
        intro s hs
        have hsub : n - s = (n - (s + 1)) + 1 := by omega
        rw [hsub, Int.pow_succ]
        simp only [Int.mul_assoc]
        rw [int_mul_left_comm ((-1 : Int) ^ (n - (s + 1))) (-1 : Int)]
      · rw [← sumInt_mul_left]
        apply sumInt_congr
        intro s hs
        have hsn : s ≤ n := Nat.le_of_lt_succ hs
        have hexp : tri (s + 2) + (n - s) = (n + 1) + tri (s + 1) := by
          rw [tri_succ (s + 1)]; omega
        have hp : q ^ (tri (s + 2)) * q ^ (n - s) = q ^ (n + 1) * q ^ (tri (s + 1)) := by
          rw [← Int.pow_add, ← Int.pow_add, hexp]
        calc
          (-1 : Int) ^ (n - s) * q ^ (tri (s + 2)) * (q ^ (n - s) * qBinom q n s)
            = (-1 : Int) ^ (n - s) * ((q ^ (tri (s + 2)) * q ^ (n - s)) * qBinom q n s) := by
              simp only [Int.mul_assoc]
          _ = (-1 : Int) ^ (n - s) * (q ^ (n + 1) * (q ^ (tri (s + 1)) * qBinom q n s)) := by
              rw [hp, Int.mul_assoc]
          _ = q ^ (n + 1) * ((-1 : Int) ^ (n - s) * q ^ (tri (s + 1)) * qBinom q n s) := by
              rw [int_mul_left_comm, Int.mul_assoc]
    rw [hsplit, Int.mul_sub, Int.mul_one, Int.mul_comm (q ^ (n + 1))]
    omega

private theorem glOrder_eq_factor (q : Int) (n : Nat) :
    glOrder q n = q ^ (tri n) * prodInt n (fun i => q ^ (i + 1) - 1) := by
  dsimp only [glOrder]
  have h1 : ∀ k : Nat, k ≤ n →
      prodInt k (fun j => q ^ n - q ^ j) =
      q ^ (tri k) * prodInt k (fun j => q ^ (n - j) - 1) := by
    intro k
    induction k with
    | zero =>
      intro _; change 1 = q ^ 0 * 1; rw [Int.pow_zero, Int.one_mul]
    | succ k ih =>
      intro hk
      rw [prodInt_succ, prodInt_succ, ih (Nat.le_of_succ_le hk), tri_succ, Int.pow_add]
      have hfac : q ^ n - q ^ k = q ^ k * (q ^ (n - k) - 1) := by
        rw [Int.mul_sub, Int.mul_one, ← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_succ_le hk)]
      rw [hfac, Int.mul_assoc (q ^ (tri k)), Int.mul_assoc (q ^ (tri k)),
          int_mul_left_comm (prodInt k (fun j => q ^ (n - j) - 1)) (q ^ k)]
  rw [h1 n (Nat.le_refl n)]
  congr 1
  have hpc : ∀ (k : Nat) (g1 g2 : Nat → Int),
      (∀ i, i < k → g1 i = g2 i) → prodInt k g1 = prodInt k g2 := by
    intro k g1 g2 hc
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [prodInt_succ, prodInt_succ, ihk (fun i hi => hc i (Nat.lt_succ_of_lt hi)),
          hc k (Nat.lt_succ_self k)]
  have hrev : ∀ (m : Nat) (f : Nat → Int), prodInt m (fun i => f (m - 1 - i)) = prodInt m f := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ih =>
      have hsucc : ∀ (t : Nat) (g : Nat → Int),
          prodInt (t + 1) g = g 0 * prodInt t (fun i => g (i + 1)) := by
        intro t g
        induction t with
        | zero => simp only [prodInt, Int.one_mul, Int.mul_one]
        | succ t iht =>
          rw [prodInt_succ (t + 1) g, prodInt_succ t (fun i => g (i + 1)), iht, Int.mul_assoc]
      rw [hsucc m, prodInt_succ]
      have h0 : m + 1 - 1 - 0 = m := by omega
      rw [h0]
      have hcongr : prodInt m (fun i => f (m + 1 - 1 - (i + 1))) = prodInt m (fun i => f (m - 1 - i)) := by
        apply hpc
        intro i _
        have : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
        rw [this]
      rw [hcongr, ih, Int.mul_comm]
  rw [← hrev n (fun i => q ^ (i + 1) - 1)]
  apply hpc
  intro i hi
  have : n - 1 - i + 1 = n - i := by omega
  rw [this]

private theorem part_k1_eq_glOrder (q : Int) (n : Nat) :
    matAvoidPoly q 1 n = glOrder q n := by
  rw [matAvoidPoly_succ, glOrder_eq_factor, ← cauchy_qBinom q n, ← sumInt_mul_left,
      ← sumInt_reverse (n + 1)]
  apply sumInt_congr
  intro m hm
  have hmn : m ≤ n := Nat.le_of_lt_succ hm
  have hsub : n + 1 - 1 - m = n - m := by omega
  have hsub2 : n - (n - m) = m := by omega
  have h0 : matAvoidPoly q 0 m = q ^ (m * m) := rfl
  rw [hsub, hsub2, h0, qBinom_symm q n m hmn]
  have hexp : (tri n - tri m) + m * m = tri n + tri (m + 1) := by
    have htri_le : tri m ≤ tri n := by
      have : 2 * tri m ≤ 2 * tri n := by
        rw [two_mul_tri, two_mul_tri]
        exact Nat.mul_le_mul hmn (by omega)
      omega
    have h2t := two_mul_tri m
    have ha : m * (m - 1) + m = m * m := by
      cases m with
      | zero => rfl
      | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ]
    rw [tri_succ]
    omega
  calc
    (-1 : Int) ^ (n - m) * q ^ (tri n - tri m) * qBinom q n m * q ^ (m * m)
      = (-1 : Int) ^ (n - m) * ((q ^ (tri n - tri m) * q ^ (m * m)) * qBinom q n m) := by
        simp only [Int.mul_assoc]
        apply congrArg ((-1 : Int) ^ (n - m) * ·)
        rw [Int.mul_comm (qBinom q n m) (q ^ (m * m))]
    _ = (-1 : Int) ^ (n - m) * (q ^ (tri n) * (q ^ (tri (m + 1)) * qBinom q n m)) := by
        rw [← Int.pow_add, hexp, Int.pow_add, Int.mul_assoc]
    _ = q ^ (tri n) * ((-1 : Int) ^ (n - m) * q ^ (tri (m + 1)) * qBinom q n m) := by
        rw [int_mul_left_comm, Int.mul_assoc]

private theorem part_k1_k2 (q : Int) (n : Nat) :
    matAvoidPoly q 1 n = glOrder q n ∧
    matAvoidPoly q 2 n =
      sumInt (n + 1) (fun m =>
        (-1 : Int) ^ m * q ^ (tri n - tri (n - m)) * qBinom q n m * glOrder q (n - m)) := by
  refine ⟨part_k1_eq_glOrder q n, ?_⟩
  rw [matAvoidPoly_succ]
  apply sumInt_congr
  intro m _
  rw [part_k1_eq_glOrder q (n - m)]

private theorem matAvoidPoly_n0 (q : Int) (k : Nat) : matAvoidPoly q k 0 = 1 := by
  induction k with
  | zero => change q ^ 0 = 1; exact Int.pow_zero q
  | succ k ih =>
    rw [matAvoidPoly_succ, sumInt_succ 0]
    have h0 : sumInt 0 (fun m =>
        (-1 : Int) ^ m * q ^ (tri 0 - tri (0 - m)) * qBinom q 0 m * matAvoidPoly q k (0 - m)) = 0 := rfl
    have hq0 : qBinom q 0 0 = 1 := rfl
    have ht0 : tri 0 = 0 := rfl
    rw [h0, hq0, ih, Nat.sub_zero, ht0, Nat.sub_self]
    simp only [Int.pow_zero, Int.mul_one, Int.zero_add]

private theorem part_n1_n2 (q : Int) (k : Nat) :
    matAvoidPoly q k 1 = q - Int.ofNat k ∧
    2 * matAvoidPoly q k 2 =
      2 * q ^ 4 - 2 * Int.ofNat k * q ^ 3 +
      (Int.ofNat k ^ 2 - 3 * Int.ofNat k) * q ^ 2 +
      (Int.ofNat k ^ 2 + Int.ofNat k) * q := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · change q ^ 1 = q - 0
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_zero]
    · change 2 * q ^ 4 = 2 * q ^ 4 - 2 * 0 * q ^ 3 + (0 ^ 2 - 3 * 0) * q ^ 2 + (0 ^ 2 + 0) * q
      simp only [Int.zero_mul, Int.mul_zero, Int.pow_succ, Int.pow_zero, Int.one_mul,
        Int.sub_zero, Int.add_zero]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have h1 : matAvoidPoly q (k + 1) 1 = q - Int.ofNat (k + 1) := by
      rw [matAvoidPoly_succ, sumInt_succ 1, sumInt_succ 0]
      have hs0 : sumInt 0 (fun m =>
          (-1 : Int) ^ m * q ^ (tri 1 - tri (1 - m)) * qBinom q 1 m * matAvoidPoly q k (1 - m)) = 0 := rfl
      have hq0 : qBinom q 1 0 = 1 := rfl
      have hq1 : qBinom q 1 1 = 1 := qBinom_self q 1
      have ht0 : tri 1 - tri (1 - 0) = 0 := rfl
      have ht1 : tri 1 - tri (1 - 1) = 0 := rfl
      rw [hs0, hq0, hq1, ht0, ht1, Nat.sub_zero, Nat.sub_self, ih1, matAvoidPoly_n0,
          ofNat_add, ofNat_one]
      simp only [Int.pow_zero, Int.pow_succ, Int.one_mul, Int.mul_one, Int.zero_add]
      omega
    refine ⟨h1, ?_⟩
    have h2 : matAvoidPoly q (k + 1) 2 =
        matAvoidPoly q k 2 - q * (q + 1) * matAvoidPoly q k 1 + q := by
      rw [matAvoidPoly_succ, sumInt_succ 2, sumInt_succ 1, sumInt_succ 0]
      have hs0 : sumInt 0 (fun m =>
          (-1 : Int) ^ m * q ^ (tri 2 - tri (2 - m)) * qBinom q 2 m * matAvoidPoly q k (2 - m)) = 0 := rfl
      have hq0 : qBinom q 2 0 = 1 := rfl
      have hq1 : qBinom q 2 1 = q + 1 := by
        rw [qBinom_succ, qBinom_self]
        change q ^ 1 * 1 + 1 = q + 1
        rw [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
      have hq2 : qBinom q 2 2 = 1 := qBinom_self q 2
      have ht0 : tri 2 - tri (2 - 0) = 0 := rfl
      have ht1 : tri 2 - tri (2 - 1) = 1 := rfl
      have ht2 : tri 2 - tri (2 - 2) = 1 := rfl
      rw [hs0, hq0, hq1, hq2, ht0, ht1, ht2, Nat.sub_zero, Nat.sub_self, matAvoidPoly_n0]
      have h21 : 2 - 1 = 1 := rfl
      rw [h21]
      simp only [Int.pow_zero, Int.pow_succ, Int.one_mul, Int.mul_one, Int.zero_add]
      have hneg : ∀ x : Int, (-1 : Int) * x = -x := fun x => by omega
      have hsq : (-1 : Int) * -1 = 1 := rfl
      rw [hsq, Int.one_mul, hneg, Int.neg_mul, Int.neg_mul]
      omega
    rw [h2, ih1]
    have hmul : 2 * (matAvoidPoly q k 2 - q * (q + 1) * (q - Int.ofNat k) + q) =
        2 * matAvoidPoly q k 2 - 2 * (q * (q + 1) * (q - Int.ofNat k)) + 2 * q := by omega
    rw [hmul, ih2]
    have hK1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := by rw [ofNat_add, ofNat_one]
    rw [hK1]
    generalize Int.ofNat k = K
    have hq2 : q ^ 2 = q * q := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have hq3 : q ^ 3 = q * q * q := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have hmid : 2 * (q * (q + 1) * (q - K)) =
        2 * q ^ 3 + (2 - 2 * K) * q ^ 2 - 2 * K * q := by
      rw [hq2, hq3, Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_sub, Int.mul_sub,
          Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have h1 : 2 * (q * q * K) = 2 * K * (q * q) := by
        rw [Int.mul_comm (q * q) K, ← Int.mul_assoc]
      have h2 : 2 * (q * K) = 2 * K * q := by
        rw [Int.mul_comm q K, ← Int.mul_assoc]
      rw [h1, h2]
      omega
    rw [hmid]
    have hsq1 : (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_one]
      omega
    rw [hsq1]
    have ha : (K ^ 2 + 2 * K + 1 - 3 * (K + 1)) * q ^ 2 =
        (K ^ 2 - 3 * K) * q ^ 2 - (2 - 2 * K) * q ^ 2 := by
      rw [← Int.sub_mul]; congr 1; omega
    have hb : (K ^ 2 + 2 * K + 1 + (K + 1)) * q =
        (K ^ 2 + K) * q + 2 * K * q + 2 * q := by
      rw [← Int.add_mul, ← Int.add_mul]; congr 1; omega
    have hc : 2 * (K + 1) * q ^ 3 = 2 * K * q ^ 3 + 2 * q ^ 3 := by
      rw [← Int.add_mul]; congr 1; omega
    rw [ha, hb, hc]
    omega

private theorem part_k2_small (q : Int) :
    matAvoidPoly q 2 1 = q - 2 ∧
    matAvoidPoly q 2 2 = q ^ 4 - 2 * q ^ 3 - q ^ 2 + 3 * q := by
  have ⟨h1, h2⟩ := part_n1_n2 q 2
  refine ⟨h1, ?_⟩
  have h2' : 2 * matAvoidPoly q 2 2 = 2 * (q ^ 4 - 2 * q ^ 3 - q ^ 2 + 3 * q) := by
    rw [h2]
    have hA : (Int.ofNat 2 ^ 2 - 3 * Int.ofNat 2) = (-2 : Int) := rfl
    have hB : (Int.ofNat 2 ^ 2 + Int.ofNat 2) = (6 : Int) := rfl
    rw [hA, hB, ofNat_two]
    omega
  omega

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

private theorem binom_gt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k + 1, h => by
    dsimp only [binom]
    rw [binom_gt n (k + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k)),
        binom_gt n k (Nat.lt_of_succ_lt_succ h)]

private theorem one_pow_int (m : Nat) : (1 : Int) ^ m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Int.pow_succ, ih]; rfl

private theorem qBinom_one_eq_binom : ∀ n k : Nat, qBinom 1 n k = Int.ofNat (binom n k)
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    rw [qBinom_succ, one_pow_int, Int.one_mul, qBinom_one_eq_binom n (k + 1),
        qBinom_one_eq_binom n k, ← ofNat_add]
    rfl

private theorem binomial_sub_one (x : Int) :
    ∀ n : Nat,
      sumInt (n + 1) (fun m => (-1 : Int) ^ m * Int.ofNat (binom n m) * x ^ (n - m)) =
      (x - 1) ^ n
  | 0 => by
    rw [sumInt_succ 0]
    simp only [sumInt, binom, ofNat_one, Nat.sub_zero, Int.pow_zero, Int.one_mul, Int.zero_add]
  | n + 1 => by
    rw [Int.pow_succ, ← binomial_sub_one x n, Int.mul_sub, Int.mul_one, ← sumInt_mul_right]
    rw [sumInt_succ_left (n + 1)]
    have h1 : sumInt (n + 1) (fun m =>
          (-1 : Int) ^ (m + 1) * Int.ofNat (binom (n + 1) (m + 1)) * x ^ (n + 1 - (m + 1))) =
        sumInt (n + 1) (fun m =>
          (-1 : Int) ^ (m + 1) * Int.ofNat (binom n (m + 1)) * x ^ (n - m)) +
        sumInt (n + 1) (fun m =>
          (-1 : Int) ^ (m + 1) * Int.ofNat (binom n m) * x ^ (n - m)) := by
      rw [← sumInt_add]
      apply sumInt_congr
      intro m _
      have hsub : n + 1 - (m + 1) = n - m := by omega
      rw [hsub]
      dsimp only [binom]
      rw [ofNat_add, Int.mul_add, Int.add_mul]
    rw [h1, ← Int.add_assoc]
    have hA : (-1 : Int) ^ 0 * Int.ofNat (binom (n + 1) 0) * x ^ (n + 1 - 0) +
        sumInt (n + 1) (fun m => (-1 : Int) ^ (m + 1) * Int.ofNat (binom n (m + 1)) * x ^ (n - m)) =
        sumInt (n + 1) (fun m => (-1 : Int) ^ m * Int.ofNat (binom n m) * x ^ (n - m) * x) := by
      have hR := sumInt_succ_left n (fun m => (-1 : Int) ^ m * Int.ofNat (binom n m) * x ^ (n - m) * x)
      rw [hR]
      have hb0 : binom (n + 1) 0 = 1 := rfl
      have hb0' : binom n 0 = 1 := by cases n <;> rfl
      simp only [hb0, hb0', ofNat_one, Nat.sub_zero, Int.pow_zero, Int.one_mul]
      congr 1
      · rw [Int.pow_succ]
      · rw [sumInt_succ n, binom_gt n (n + 1) (Nat.lt_succ_self n), ofNat_zero,
            Int.mul_zero, Int.zero_mul, Int.add_zero]
        apply sumInt_congr
        intro m hm
        have hsub : n - m = (n - (m + 1)) + 1 := by omega
        rw [hsub, Int.pow_succ x, ← Int.mul_assoc]
    have hB : sumInt (n + 1) (fun m => (-1 : Int) ^ (m + 1) * Int.ofNat (binom n m) * x ^ (n - m)) =
        -(sumInt (n + 1) (fun m => (-1 : Int) ^ m * Int.ofNat (binom n m) * x ^ (n - m))) := by
      have hneg : ∀ (t : Nat) (f : Nat → Int), sumInt t (fun i => -(f i)) = -(sumInt t f) := by
        intro t f
        induction t with
        | zero => rfl
        | succ t iht => rw [sumInt_succ, sumInt_succ, iht]; omega
      rw [← hneg]
      apply sumInt_congr
      intro m _
      rw [Int.pow_succ]
      have hneg1 : ∀ a : Int, a * (-1 : Int) = -a := fun a => by omega
      rw [hneg1, Int.neg_mul, Int.neg_mul]
    rw [hA, hB]
    omega

private theorem part_euler_char (k n : Nat) :
    matAvoidPoly 1 k n = (1 - Int.ofNat k) ^ n ∧
    (1 ≤ n → matAvoidPoly 1 1 n = 0) ∧
    matAvoidPoly 1 2 n = (-1 : Int) ^ n := by
  have hmain : ∀ k n : Nat, matAvoidPoly 1 k n = (1 - Int.ofNat k) ^ n := by
    intro k
    induction k with
    | zero =>
      intro n
      change (1 : Int) ^ (n * n) = (1 - 0) ^ n
      rw [one_pow_int, Int.sub_zero, one_pow_int]
    | succ k ih =>
      intro n
      rw [matAvoidPoly_succ]
      have hcongr : sumInt (n + 1) (fun m =>
            (-1 : Int) ^ m * (1 : Int) ^ (tri n - tri (n - m)) * qBinom 1 n m *
              matAvoidPoly 1 k (n - m)) =
          sumInt (n + 1) (fun m =>
            (-1 : Int) ^ m * Int.ofNat (binom n m) * (1 - Int.ofNat k) ^ (n - m)) := by
        apply sumInt_congr
        intro m _
        rw [one_pow_int, Int.mul_one, qBinom_one_eq_binom, ih]
      rw [hcongr, binomial_sub_one (1 - Int.ofNat k) n]
      congr 1
      rw [ofNat_add, ofNat_one]
      omega
  refine ⟨hmain k n, ?_, ?_⟩
  · intro hn
    rw [hmain 1 n]
    have : (1 - Int.ofNat 1) = (0 : Int) := rfl
    rw [this]
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ m => rw [Int.pow_succ, Int.mul_zero]
  · rw [hmain 2 n]
    have : (1 - Int.ofNat 2) = (-1 : Int) := rfl
    rw [this]

private theorem part_avoid1_avoid2 (q : Nat) (F : ConcreteFinField q) (S : List (Fin q))
    (hnd : NoDup S) :
    (Int.ofNat (countAvoid1 S) = matAvoidPoly (Int.ofNat q) S.length 1) ∧
    (Int.ofNat (countAvoid2 F S) = matAvoidPoly (Int.ofNat q) S.length 2) := by
  have ⟨hn1, hn2⟩ := part_n1_n2 (Int.ofNat q) S.length
  refine ⟨?_, ?_⟩
  · rw [countAvoid1_eq S hnd, hn1]
  · have hc2 := countAvoid2_formula F S hnd
    omega

end OMA.P_mo_490916

theorem OMA.solution : type_of% @OMA.S_mo_490916.main :=
  ⟨⟨⟨OMA.P_mo_490916.ff2⟩, ⟨OMA.P_mo_490916.ff3⟩⟩,
   OMA.P_mo_490916.part_avoid1_avoid2,
   fun _ F lam mu => ⟨OMA.P_mo_490916.countEig2_eq F lam, OMA.P_mo_490916.countEigPair2_eq F lam mu⟩,
   OMA.P_mo_490916.part_qBinom_cancel,
   OMA.P_mo_490916.part_primary_decomp,
   OMA.P_mo_490916.part_uniqueness,
   OMA.P_mo_490916.part_k1_k2,
   OMA.P_mo_490916.part_n1_n2,
   OMA.P_mo_490916.part_k2_small,
   OMA.P_mo_490916.part_euler_char⟩
