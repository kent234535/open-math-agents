import OMAStatements.S_mo_368758

namespace OMA.S_mo_368758.Proof

open OMA.S_mo_368758

/-! ### Part 1: Eckmann-Hilton Commutativity and Associativity -/

private lemma part1_eckmann_hilton {α : Type} (E : EckmannHiltonData α) :
    (∀ x y, E.op1 x y = E.op2 x y) ∧
    (∀ x y, E.op1 x y = E.op1 y x) ∧
    (∀ x y z, E.op1 (E.op1 x y) z = E.op1 x (E.op1 y z)) := by
  have hop : ∀ x y, E.op1 x y = E.op2 x y := by
    intro x y
    calc
      E.op1 x y = E.op1 (E.op2 x E.e) (E.op2 E.e y) := by
        rw [E.op2_right_id, E.op2_left_id]
      _ = E.op2 (E.op1 x E.e) (E.op1 E.e y) := E.interchange x E.e E.e y
      _ = E.op2 x y := by rw [E.op1_right_id, E.op1_left_id]
  have hcomm : ∀ x y, E.op1 x y = E.op1 y x := by
    intro x y
    calc
      E.op1 x y = E.op1 (E.op2 E.e x) (E.op2 y E.e) := by
        rw [E.op2_left_id, E.op2_right_id]
      _ = E.op2 (E.op1 E.e y) (E.op1 x E.e) := E.interchange E.e x y E.e
      _ = E.op2 y x := by rw [E.op1_left_id, E.op1_right_id]
      _ = E.op1 y x := (hop y x).symm
  have hassoc : ∀ x y z, E.op1 (E.op1 x y) z = E.op1 x (E.op1 y z) := by
    intro x y z
    calc
      E.op1 (E.op1 x y) z = E.op1 (E.op2 x y) (E.op2 E.e z) := by
        rw [hop x y, E.op2_left_id]
      _ = E.op2 (E.op1 x E.e) (E.op1 y z) := E.interchange x y E.e z
      _ = E.op2 x (E.op1 y z) := by rw [E.op1_right_id]
      _ = E.op1 x (E.op1 y z) := (hop x (E.op1 y z)).symm
  exact ⟨hop, hcomm, hassoc⟩

/-! ### Part 2: Universal 1-Periodic Omega-Spectrum and Cyclic d-Periodic Constructions -/

private def intShiftBij : Bijection Int Int where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := by omega
  right_inv n := by omega

private lemma part2_omega_spectrum_periodic (C : LoopCategory) (Y : OmegaSpectrum C) :
    Nonempty (C.Equiv (C.loop (C.prodObj Int Y.space)) (C.prodObj Int Y.space)) := by
  have e1 := C.loop_prod Int Y.space
  have e2 := C.equiv_symm (C.prod_reindex intShiftBij (fun n => C.loop (Y.space n)))
  have e3 := C.prod_map (fun n => Y.bond n)
  exact ⟨C.equiv_trans e1 (C.equiv_trans e2 e3)⟩

private def cyclicShiftBij (d : Nat) (hd : 0 < d) : Bijection (Fin d) (Fin d) where
  toFun i := if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else ⟨0, hd⟩
  invFun i := if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨d - 1, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val + 1 < d
    · simp only [h, ↓reduceDIte]
      have hpos : 0 < i.val + 1 := Nat.zero_lt_succ i.val
      simp only [hpos, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ (0 < (0 : Nat)) := Nat.not_lt_zero 0
      simp only [hnot, ↓reduceDIte]
      have hi : i.val < d := i.isLt
      omega
  right_inv i := by
    apply Fin.ext
    by_cases h : 0 < i.val
    · simp only [h, ↓reduceDIte]
      have hlt : i.val - 1 + 1 < d := by
        have hi : i.val < d := i.isLt
        omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ (d - 1 + 1 < d) := by omega
      simp only [hnot, ↓reduceDIte]
      omega

private lemma part3_cyclic_d_periodic (C : LoopCategory) (d : Nat) (Y : PeriodicLoopObj C d) :
    Nonempty (C.Equiv
      (C.loop (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)))
      (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base))) := by
  let F : Fin d → C.Obj := fun i => iterLoop C i.val Y.base
  let cyc := cyclicShiftBij d Y.hd
  have e1 : C.Equiv (C.loop (C.prodObj (Fin d) F)) (C.prodObj (Fin d) (fun i => C.loop (F i))) :=
    C.loop_prod (Fin d) F
  have e2 : C.Equiv (C.prodObj (Fin d) (fun i => C.loop (F i)))
      (C.prodObj (Fin d) (fun i => F (cyc.toFun i))) := by
    apply C.prod_map
    intro i
    dsimp only [F, cyc, cyclicShiftBij]
    by_cases h : i.val + 1 < d
    · simp only [h, ↓reduceDIte]
      exact C.equiv_refl (iterLoop C (i.val + 1) Y.base)
    · simp only [h, ↓reduceDIte]
      have hi : i.val < d := i.isLt
      have heq : i.val + 1 = d := by omega
      change C.Equiv (iterLoop C (i.val + 1) Y.base) Y.base
      rw [heq]
      exact Y.period
  have e3 : C.Equiv (C.prodObj (Fin d) (fun i => F (cyc.toFun i))) (C.prodObj (Fin d) F) :=
    C.prod_reindex cyc F
  exact ⟨C.equiv_trans e1 (C.equiv_trans e2 e3)⟩

/-! ### Part 3: Classification of 1-Periodic Graded-Commutative Rings -/

private lemma g_add_zero (G : GradedCommRing) {k : Int} (a : G.R k) :
    G.add a (G.zero k) = a := by
  rw [G.add_comm, G.zero_add]

private lemma g_add_right_neg (G : GradedCommRing) {k : Int} (a : G.R k) :
    G.add a (G.neg a) = G.zero k := by
  rw [G.add_comm, G.add_left_neg]

private lemma g_add_right_cancel (G : GradedCommRing) {k : Int} {a b c : G.R k}
    (h : G.add a c = G.add b c) : a = b := by
  have h1 := congrArg (fun x => G.add x (G.neg c)) h
  rw [G.add_assoc, G.add_assoc, g_add_right_neg, g_add_zero, g_add_zero] at h1
  exact h1

private lemma g_mul_zero (G : GradedCommRing) {p q : Int} (a : G.R p) :
    G.mul a (G.zero q) = G.zero (p + q) := by
  apply g_add_right_cancel G (c := G.mul a (G.zero q))
  rw [← G.left_distrib, G.zero_add, G.zero_add]

private lemma g_neg_add (G : GradedCommRing) {k : Int} (a b : G.R k) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply g_add_right_cancel G (c := G.add a b)
  rw [G.add_left_neg]
  symm
  calc
    G.add (G.add (G.neg a) (G.neg b)) (G.add a b)
        = G.add (G.add (G.neg a) a) (G.add (G.neg b) b) := by
          rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
            G.add_assoc a (G.neg b) b, ← G.add_assoc]
    _ = G.zero k := by rw [G.add_left_neg, G.add_left_neg, G.zero_add]

private lemma g_cast_add (G : GradedCommRing) {p q : Int} (h : p = q) (a b : G.R p) :
    cast (congrArg G.R h) (G.add a b) =
      G.add (cast (congrArg G.R h) a) (cast (congrArg G.R h) b) := by
  subst h
  rfl

private lemma g_cast_zero (G : GradedCommRing) {p q : Int} (h : p = q) :
    cast (congrArg G.R h) (G.zero p) = G.zero q := by
  subst h
  rfl

private lemma g_right_distrib (G : GradedCommRing) {p q : Int} (a b : G.R p) (c : G.R q) :
    G.mul (G.add a b) c = G.add (G.mul a c) (G.mul b c) := by
  have hc : ∀ x : G.R p,
      cast (congrArg G.R (Int.add_comm p q)) (G.mul x c) =
        if koszulOdd p q then G.neg (G.mul c x) else G.mul c x :=
    fun x => G.mul_comm x c
  have h1 : cast (congrArg G.R (Int.add_comm p q)) (G.mul (G.add a b) c) =
      cast (congrArg G.R (Int.add_comm p q)) (G.add (G.mul a c) (G.mul b c)) := by
    rw [g_cast_add G (Int.add_comm p q), hc (G.add a b), hc a, hc b, G.left_distrib]
    cases koszulOdd p q
    · rfl
    · exact g_neg_add G (G.mul c a) (G.mul c b)
  have h2 := congrArg (cast (congrArg G.R (Int.add_comm p q).symm)) h1
  simpa using h2

private lemma g_zero_mul (G : GradedCommRing) {p q : Int} (a : G.R q) :
    G.mul (G.zero p) a = G.zero (p + q) := by
  apply g_add_right_cancel G (c := G.mul (G.zero p) a)
  rw [← g_right_distrib, G.zero_add, G.zero_add]

private lemma g_mul_heq_congr (G : GradedCommRing) {p₁ p₂ q₁ q₂ : Int}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    {a₁ : G.R p₁} {a₂ : G.R p₂} {b₁ : G.R q₁} {b₂ : G.R q₂}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (G.mul a₁ b₁) (G.mul a₂ b₂) := by
  subst hp
  subst hq
  cases ha
  cases hb
  rfl

private lemma g_mul_heq_left (G : GradedCommRing) {p₁ p₂ q : Int}
    (hp : p₁ = p₂) {a₁ : G.R p₁} {a₂ : G.R p₂} (ha : HEq a₁ a₂) (b : G.R q) :
    HEq (G.mul a₁ b) (G.mul a₂ b) :=
  g_mul_heq_congr G hp rfl ha HEq.rfl

private lemma g_mul_heq_right (G : GradedCommRing) {p q₁ q₂ : Int}
    (hq : q₁ = q₂) (a : G.R p) {b₁ : G.R q₁} {b₂ : G.R q₂} (hb : HEq b₁ b₂) :
    HEq (G.mul a b₁) (G.mul a b₂) :=
  g_mul_heq_congr G rfl hq HEq.rfl hb

private lemma g_one_mul_heq (G : GradedCommRing) {q : Int} (a : G.R q) :
    HEq (G.mul G.one a) a := by
  have h := G.one_mul a
  exact (cast_heq (congrArg G.R (Int.zero_add q)) (G.mul G.one a)).symm.trans (heq_of_eq h)

private lemma g_mul_assoc_heq (G : GradedCommRing) {p q r : Int}
    (a : G.R p) (b : G.R q) (c : G.R r) :
    HEq (G.mul (G.mul a b) c) (G.mul a (G.mul b c)) := by
  have h := G.mul_assoc a b c
  exact (cast_heq (congrArg G.R (Int.add_assoc p q r)) (G.mul (G.mul a b) c)).symm.trans
    (heq_of_eq h)

private lemma one_periodic_char2 (A : OnePeriodicGradedCommRing) :
    ∀ (k : Int) (x : A.R k), A.add x x = A.zero k := by
  have hu2 : A.add (A.mul A.u A.u) (A.mul A.u A.u) = A.zero 2 := by
    have hcomm := A.mul_comm A.u A.u
    have hk : koszulOdd 1 1 = true := by decide
    rw [hk] at hcomm
    have hneg : A.mul A.u A.u = A.neg (A.mul A.u A.u) := hcomm
    have hln := A.add_left_neg (A.mul A.u A.u)
    rw [← hneg] at hln
    exact hln
  have hu1 : A.add A.u A.u = A.zero 1 := by
    have hstep := congrArg (A.mul A.uInv) hu2
    rw [A.left_distrib, g_mul_zero A.toGradedCommRing (q := 2) A.uInv] at hstep
    have hsimp : HEq (A.mul A.uInv (A.mul A.u A.u)) A.u := by
      have h1 := (g_mul_assoc_heq A.toGradedCommRing A.uInv A.u A.u).symm
      have h2 := g_mul_heq_left A.toGradedCommRing rfl (heq_of_eq A.uInv_mul_u) A.u
      exact h1.trans (h2.trans (g_one_mul_heq A.toGradedCommRing A.u))
    have hsimp_eq : A.mul A.uInv (A.mul A.u A.u) = A.u := eq_of_heq hsimp
    rw [hsimp_eq] at hstep
    exact hstep
  have h1 : A.add A.one A.one = A.zero 0 := by
    have hstep := congrArg (A.mul A.uInv) hu1
    rw [A.left_distrib, A.uInv_mul_u, g_mul_zero A.toGradedCommRing (q := 1) A.uInv] at hstep
    exact hstep
  intro k x
  have hmul : A.mul (A.add A.one A.one) x = A.zero (0 + k) := by
    rw [h1, g_zero_mul]
  rw [g_right_distrib] at hmul
  have hcast := congrArg (cast (congrArg A.R (Int.zero_add k))) hmul
  rw [g_cast_add A.toGradedCommRing (Int.zero_add k), g_cast_zero A.toGradedCommRing (Int.zero_add k), A.one_mul] at hcast
  exact hcast

private lemma one_periodic_neg_eq (A : OnePeriodicGradedCommRing) {k : Int} (x : A.R k) :
    A.neg x = x := by
  apply g_add_right_cancel A.toGradedCommRing (c := x)
  rw [A.add_left_neg, one_periodic_char2 A k x]

private lemma one_periodic_mul_comm_heq (A : OnePeriodicGradedCommRing) {p q : Int}
    (a : A.R p) (b : A.R q) :
    HEq (A.mul a b) (A.mul b a) := by
  have h := A.mul_comm a b
  have h' : cast (congrArg A.R (Int.add_comm p q)) (A.mul a b) = A.mul b a := by
    rw [h]
    cases koszulOdd p q
    · rfl
    · exact one_periodic_neg_eq A (A.mul b a)
  exact (cast_heq (congrArg A.R (Int.add_comm p q)) (A.mul a b)).symm.trans (heq_of_eq h')

private lemma one_periodic_mul_one_heq (A : OnePeriodicGradedCommRing) {p : Int} (a : A.R p) :
    HEq (A.mul a A.one) a :=
  (one_periodic_mul_comm_heq A a A.one).trans (g_one_mul_heq A.toGradedCommRing a)

private lemma unitPowPos_add_heq (A : OnePeriodicGradedCommRing) (m n : Nat) :
    HEq (A.mul (unitPowPos A m) (unitPowPos A n)) (unitPowPos A (m + n)) := by
  induction n with
  | zero =>
    exact one_periodic_mul_one_heq A (unitPowPos A m)
  | succ k ih =>
    dsimp only [unitPowPos]
    have h1 := (g_mul_assoc_heq A.toGradedCommRing (unitPowPos A m) (unitPowPos A k) A.u).symm
    have h2 := g_mul_heq_left A.toGradedCommRing
      (by omega : (m : Int) + (k : Int) = ((m + k : Nat) : Int)) ih A.u
    exact h1.trans h2

private lemma unitPowNeg_add_heq (A : OnePeriodicGradedCommRing) (m n : Nat) :
    HEq (A.mul (unitPowNeg A m) (unitPowNeg A n)) (unitPowNeg A (m + n)) := by
  induction n with
  | zero =>
    exact one_periodic_mul_one_heq A (unitPowNeg A m)
  | succ k ih =>
    have hcast1 : HEq (unitPowNeg A (k + 1)) (A.mul (unitPowNeg A k) A.uInv) := by
      dsimp only [unitPowNeg]
      exact cast_heq _ _
    have hstep1 := g_mul_heq_right A.toGradedCommRing (by omega) (unitPowNeg A m) hcast1
    have hstep2 := (g_mul_assoc_heq A.toGradedCommRing (unitPowNeg A m) (unitPowNeg A k) A.uInv).symm
    have hstep3 := g_mul_heq_left A.toGradedCommRing (by omega) ih A.uInv
    have hcast2 : HEq (A.mul (unitPowNeg A (m + k)) A.uInv) (unitPowNeg A (m + k + 1)) := by
      dsimp only [unitPowNeg]
      exact (cast_heq _ _).symm
    exact hstep1.trans (hstep2.trans (hstep3.trans hcast2))

private lemma unitPowPos_mul_uInv_heq (A : OnePeriodicGradedCommRing) (n : Nat) :
    HEq (A.mul (unitPowPos A (n + 1)) A.uInv) (unitPowPos A n) := by
  dsimp only [unitPowPos]
  have h1 := g_mul_assoc_heq A.toGradedCommRing (unitPowPos A n) A.u A.uInv
  have h2 := g_mul_heq_right A.toGradedCommRing rfl (unitPowPos A n) (heq_of_eq A.u_mul_uInv)
  exact h1.trans (h2.trans (one_periodic_mul_one_heq A (unitPowPos A n)))

private lemma unitPow_negSucc_heq (A : OnePeriodicGradedCommRing) (k : Nat) :
    HEq (unitPow A (Int.negSucc k)) (unitPowNeg A (k + 1)) := by
  dsimp only [unitPow]
  exact cast_heq _ _

private lemma unitPowPos_mul_unitPowNeg_heq (A : OnePeriodicGradedCommRing) :
    ∀ (m n : Nat),
      HEq (A.mul (unitPowPos A m) (unitPowNeg A n)) (unitPow A ((m : Int) + (-(n : Int))))
  | 0, n => by
      have h1 := g_one_mul_heq A.toGradedCommRing (unitPowNeg A n)
      cases n with
      | zero => exact h1
      | succ k =>
        have h2 := (unitPow_negSucc_heq A k).symm
        have heq_idx : ((0 : Nat) : Int) + (-((k + 1 : Nat) : Int)) = Int.negSucc k := by omega
        have h3 : HEq (unitPow A (Int.negSucc k))
            (unitPow A (((0 : Nat) : Int) + (-((k + 1 : Nat) : Int)))) := by
          rw [heq_idx]
        exact h1.trans (h2.trans h3)
  | m + 1, 0 => by
      have h1 := one_periodic_mul_one_heq A (unitPowPos A (m + 1))
      have heq_idx : ((m + 1 : Nat) : Int) + (-((0 : Nat) : Int)) = ((m + 1 : Nat) : Int) := by
        omega
      have h2 : HEq (unitPowPos A (m + 1))
          (unitPow A (((m + 1 : Nat) : Int) + (-((0 : Nat) : Int)))) := by
        rw [heq_idx]
        rfl
      exact h1.trans h2
  | m + 1, n + 1 => by
      have ih := unitPowPos_mul_unitPowNeg_heq A m n
      have hcast : HEq (unitPowNeg A (n + 1)) (A.mul (unitPowNeg A n) A.uInv) := by
        dsimp only [unitPowNeg]
        exact cast_heq _ _
      have h1 := g_mul_heq_right A.toGradedCommRing (by omega) (unitPowPos A (m + 1)) hcast
      have h2 := (g_mul_assoc_heq A.toGradedCommRing (unitPowPos A (m + 1)) (unitPowNeg A n) A.uInv).symm
      have h3 := g_mul_heq_left A.toGradedCommRing (by omega)
        (one_periodic_mul_comm_heq A (unitPowPos A (m + 1)) (unitPowNeg A n)) A.uInv
      have h4 := g_mul_assoc_heq A.toGradedCommRing (unitPowNeg A n) (unitPowPos A (m + 1)) A.uInv
      have h5 := g_mul_heq_right A.toGradedCommRing (by omega) (unitPowNeg A n) (unitPowPos_mul_uInv_heq A m)
      have h6 := one_periodic_mul_comm_heq A (unitPowNeg A n) (unitPowPos A m)
      have heq_idx : ((m + 1 : Nat) : Int) + (-((n + 1 : Nat) : Int)) =
          (m : Int) + (-(n : Int)) := by omega
      have h7 : HEq (unitPow A ((m : Int) + (-(n : Int))))
          (unitPow A (((m + 1 : Nat) : Int) + (-((n + 1 : Nat) : Int)))) := by
        rw [heq_idx]
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (ih.trans h7))))))

private lemma unitPow_add_heq (A : OnePeriodicGradedCommRing) (p q : Int) :
    HEq (A.mul (unitPow A p) (unitPow A q)) (unitPow A (p + q)) := by
  cases p with
  | ofNat m =>
    cases q with
    | ofNat n =>
      have h := unitPowPos_add_heq A m n
      have heq_idx : ((m : Nat) : Int) + ((n : Nat) : Int) = ((m + n : Nat) : Int) := by omega
      have h2 : HEq (unitPowPos A (m + n)) (unitPow A (((m : Nat) : Int) + ((n : Nat) : Int))) := by
        rw [heq_idx]
        rfl
      exact h.trans h2
    | negSucc n =>
      have hcast := unitPow_negSucc_heq A n
      have h1 := g_mul_heq_right A.toGradedCommRing (by omega) (unitPowPos A m) hcast
      have h2 := unitPowPos_mul_unitPowNeg_heq A m (n + 1)
      have heq_idx : (m : Int) + (-((n + 1 : Nat) : Int)) = (m : Int) + Int.negSucc n := by omega
      have h3 : HEq (unitPow A ((m : Int) + (-((n + 1 : Nat) : Int))))
          (unitPow A ((m : Int) + Int.negSucc n)) := by
        rw [heq_idx]
      exact h1.trans (h2.trans h3)
  | negSucc m =>
    cases q with
    | ofNat n =>
      have hcomm := one_periodic_mul_comm_heq A (unitPow A (Int.negSucc m)) (unitPow A (Int.ofNat n))
      have hcast := unitPow_negSucc_heq A m
      have h1 := g_mul_heq_right A.toGradedCommRing (by omega) (unitPowPos A n) hcast
      have h2 := unitPowPos_mul_unitPowNeg_heq A n (m + 1)
      have heq_idx : (n : Int) + (-((m + 1 : Nat) : Int)) = Int.negSucc m + (n : Int) := by omega
      have h3 : HEq (unitPow A ((n : Int) + (-((m + 1 : Nat) : Int))))
          (unitPow A (Int.negSucc m + (n : Int))) := by
        rw [heq_idx]
      exact hcomm.trans (h1.trans (h2.trans h3))
    | negSucc n =>
      have hcast1 := unitPow_negSucc_heq A m
      have hcast2 := unitPow_negSucc_heq A n
      have h1 := g_mul_heq_congr A.toGradedCommRing (by omega) (by omega) hcast1 hcast2
      have h2 := unitPowNeg_add_heq A (m + 1) (n + 1)
      have heq_idx : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      have h3 : HEq (unitPowNeg A (m + 1 + (n + 1))) (unitPow A (Int.negSucc (m + n + 1))) := by
        have hmn : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
        rw [hmn]
        exact (unitPow_negSucc_heq A (m + n + 1)).symm
      have h4 : HEq (unitPow A (Int.negSucc (m + n + 1)))
          (unitPow A (Int.negSucc m + Int.negSucc n)) := by
        rw [heq_idx]
      exact h1.trans (h2.trans (h3.trans h4))

private lemma part4_classification (A : OnePeriodicGradedCommRing) :
    (∀ (k : Int) (x : A.R k), A.add x x = A.zero k) ∧
    (∀ (k : Int),
      ∃ inv : A.R k → A.R 0,
        (∀ r, inv (laurentMap A k r) = r) ∧
        (∀ x, laurentMap A k (inv x) = x)) ∧
    (∀ (k : Int) (r s : A.R 0),
      laurentMap A k (A.add r s) = A.add (laurentMap A k r) (laurentMap A k s)) ∧
    (∀ (p q : Int) (r s : A.R 0),
      laurentMap A (p + q) (A.mul r s) = A.mul (laurentMap A p r) (laurentMap A q s)) := by
  refine ⟨one_periodic_char2 A, ?_, ?_, ?_⟩
  · intro k
    let inv : A.R k → A.R 0 := fun x =>
      cast (congrArg A.R (Int.add_right_neg k)) (A.mul x (unitPow A (-k)))
    refine ⟨inv, ?_, ?_⟩
    · intro r
      apply eq_of_heq
      have h1 : HEq (inv (laurentMap A k r)) (A.mul (laurentMap A k r) (unitPow A (-k))) :=
        cast_heq _ _
      have h2 : HEq (laurentMap A k r) (A.mul r (unitPow A k)) := cast_heq _ _
      have h3 := g_mul_heq_left A.toGradedCommRing (Int.zero_add k).symm h2 (unitPow A (-k))
      have h4 := g_mul_assoc_heq A.toGradedCommRing r (unitPow A k) (unitPow A (-k))
      have h5 : HEq (A.mul (unitPow A k) (unitPow A (-k))) A.one := by
        have hp := unitPow_add_heq A k (-k)
        have hz : k + (-k) = 0 := Int.add_right_neg k
        have hp0 : HEq (unitPow A (k + (-k))) A.one := by
          rw [hz]
          rfl
        exact hp.trans hp0
      have h6 := g_mul_heq_right A.toGradedCommRing (Int.add_right_neg k) r h5
      exact h1.trans (h3.trans (h4.trans (h6.trans (one_periodic_mul_one_heq A r))))
    · intro x
      apply eq_of_heq
      have h1 : HEq (laurentMap A k (inv x)) (A.mul (inv x) (unitPow A k)) := cast_heq _ _
      have h2 : HEq (inv x) (A.mul x (unitPow A (-k))) := cast_heq _ _
      have h3 := g_mul_heq_left A.toGradedCommRing (Int.add_right_neg k).symm h2 (unitPow A k)
      have h4 := g_mul_assoc_heq A.toGradedCommRing x (unitPow A (-k)) (unitPow A k)
      have h5 : HEq (A.mul (unitPow A (-k)) (unitPow A k)) A.one := by
        have hp := unitPow_add_heq A (-k) k
        have hz : -k + k = 0 := Int.add_left_neg k
        have hp0 : HEq (unitPow A (-k + k)) A.one := by
          rw [hz]
          rfl
        exact hp.trans hp0
      have h6 := g_mul_heq_right A.toGradedCommRing (Int.add_left_neg k) x h5
      exact h1.trans (h3.trans (h4.trans (h6.trans (one_periodic_mul_one_heq A x))))
  · intro k r s
    dsimp only [laurentMap]
    rw [g_right_distrib, g_cast_add A.toGradedCommRing (Int.zero_add k)]
  · intro p q r s
    apply eq_of_heq
    have hL1 : HEq (laurentMap A (p + q) (A.mul r s)) (A.mul (A.mul r s) (unitPow A (p + q))) :=
      cast_heq _ _
    have hL2 := g_mul_heq_right A.toGradedCommRing rfl (A.mul r s) (unitPow_add_heq A p q).symm
    have hL3 := g_mul_assoc_heq A.toGradedCommRing r s (A.mul (unitPow A p) (unitPow A q))
    have hL4 : HEq (A.mul s (A.mul (unitPow A p) (unitPow A q)))
        (A.mul (unitPow A p) (A.mul s (unitPow A q))) := by
      have a1 := (g_mul_assoc_heq A.toGradedCommRing s (unitPow A p) (unitPow A q)).symm
      have a2 := g_mul_heq_left A.toGradedCommRing (Int.add_comm 0 p)
        (one_periodic_mul_comm_heq A s (unitPow A p)) (unitPow A q)
      have a3 := g_mul_assoc_heq A.toGradedCommRing (unitPow A p) s (unitPow A q)
      exact a1.trans (a2.trans a3)
    have hL5 := g_mul_heq_right A.toGradedCommRing (by omega) r hL4
    have hL6 := (g_mul_assoc_heq A.toGradedCommRing r (unitPow A p) (A.mul s (unitPow A q))).symm
    have hR1 : HEq (A.mul r (unitPow A p)) (laurentMap A p r) := (cast_heq _ _).symm
    have hR2 : HEq (A.mul s (unitPow A q)) (laurentMap A q s) := (cast_heq _ _).symm
    have hR3 := g_mul_heq_congr A.toGradedCommRing (Int.zero_add p) (Int.zero_add q) hR1 hR2
    exact hL1.trans (hL2.trans (hL3.trans (hL5.trans (hL6.trans hR3))))

/-! ### Part 4: Concrete Non-Vacuity (`F_2[u, u^{-1}]`) -/

private def f2LaurentRing : OnePeriodicGradedCommRing where
  R _ := Bool
  zero _ := false
  one := true
  add a b := xor a b
  neg a := a
  mul a b := and a b
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  zero_add a := by cases a <;> decide
  add_comm a b := by cases a <;> cases b <;> decide
  add_left_neg a := by cases a <;> decide
  one_mul a := by simp only [cast_eq]; cases a <;> decide
  mul_assoc a b c := by simp only [cast_eq]; cases a <;> cases b <;> cases c <;> decide
  mul_comm {p q} a b := by
    simp only [cast_eq]
    cases koszulOdd p q <;> cases a <;> cases b <;> decide
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> decide
  u := true
  uInv := true
  u_mul_uInv := rfl
  uInv_mul_u := rfl

private lemma part5_non_vacuous :
    ∃ A : OnePeriodicGradedCommRing, A.one ≠ A.zero 0 :=
  ⟨f2LaurentRing, Bool.noConfusion⟩

end OMA.S_mo_368758.Proof

theorem OMA.solution : type_of% @OMA.S_mo_368758.main := by
  exact ⟨OMA.S_mo_368758.Proof.part1_eckmann_hilton,
    OMA.S_mo_368758.Proof.part2_omega_spectrum_periodic,
    OMA.S_mo_368758.Proof.part3_cyclic_d_periodic,
    OMA.S_mo_368758.Proof.part4_classification,
    OMA.S_mo_368758.Proof.part5_non_vacuous⟩
