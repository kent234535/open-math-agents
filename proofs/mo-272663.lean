import OMAStatements.S_mo_272663

/-!
# Proof of `mo-272663`: Self-Dual Equations Elliptic Complex

Constructive proof (pure `Mathlib.Init`, zero `Classical.choice`, axioms `[propext, Quot.sound]`)
of all four pillars of `OMA.S_mo_272663.main`.
-/

open OMA.S_mo_272663

/-! ### Section 1: Basic `CRingInv6` and `intR` Lemmas -/

private theorem cr_add_zero {R : Type} (rR : CRingInv6 R) (a : R) :
    rR.add a rR.zero = a := by
  rw [rR.add_comm, rR.zero_add]

private theorem cr_add_neg {R : Type} (rR : CRingInv6 R) (a : R) :
    rR.add a (rR.neg a) = rR.zero := by
  rw [rR.add_comm, rR.neg_add]

private theorem cr_add_cancel_left {R : Type} (rR : CRingInv6 R) {a b c : R}
    (h : rR.add a b = rR.add a c) : b = c := by
  have h1 := congrArg (rR.add (rR.neg a)) h
  rw [← rR.add_assoc, ← rR.add_assoc, rR.neg_add, rR.zero_add, rR.zero_add] at h1
  exact h1

private theorem cr_neg_unique {R : Type} (rR : CRingInv6 R) {a b : R}
    (h : rR.add a b = rR.zero) : b = rR.neg a := by
  apply cr_add_cancel_left rR (a := a)
  rw [h, cr_add_neg]

private theorem cr_neg_zero {R : Type} (rR : CRingInv6 R) :
    rR.neg rR.zero = rR.zero :=
  (cr_neg_unique rR (rR.zero_add rR.zero)).symm

private theorem cr_neg_neg {R : Type} (rR : CRingInv6 R) (a : R) :
    rR.neg (rR.neg a) = a :=
  (cr_neg_unique rR (rR.neg_add a)).symm

private theorem cr_neg_add {R : Type} (rR : CRingInv6 R) (a b : R) :
    rR.neg (rR.add a b) = rR.add (rR.neg a) (rR.neg b) := by
  symm
  apply cr_neg_unique rR
  rw [rR.add_assoc, ← rR.add_assoc b, rR.add_comm b (rR.neg a),
      rR.add_assoc, cr_add_neg, cr_add_zero, cr_add_neg]

private theorem cr_mul_one {R : Type} (rR : CRingInv6 R) (a : R) :
    rR.mul a rR.one = a := by
  rw [rR.mul_comm, rR.one_mul]

private theorem cr_right_distrib {R : Type} (rR : CRingInv6 R) (a b c : R) :
    rR.mul (rR.add a b) c = rR.add (rR.mul a c) (rR.mul b c) := by
  rw [rR.mul_comm, rR.left_distrib, rR.mul_comm c a, rR.mul_comm c b]

private theorem cr_zero_mul {R : Type} (rR : CRingInv6 R) (a : R) :
    rR.mul rR.zero a = rR.zero := by
  have h1 : rR.add (rR.mul rR.zero a) (rR.mul rR.zero a) = rR.mul rR.zero a := by
    rw [← cr_right_distrib, rR.zero_add]
  have h2 := congrArg (rR.add (rR.neg (rR.mul rR.zero a))) h1
  rw [← rR.add_assoc, rR.neg_add, rR.zero_add] at h2
  exact h2

private theorem cr_mul_zero {R : Type} (rR : CRingInv6 R) (a : R) :
    rR.mul a rR.zero = rR.zero := by
  rw [rR.mul_comm, cr_zero_mul]

private theorem cr_mul_neg {R : Type} (rR : CRingInv6 R) (a b : R) :
    rR.mul a (rR.neg b) = rR.neg (rR.mul a b) := by
  apply cr_neg_unique rR
  rw [← rR.left_distrib, cr_add_neg, cr_mul_zero]

private theorem cr_neg_mul {R : Type} (rR : CRingInv6 R) (a b : R) :
    rR.mul (rR.neg a) b = rR.neg (rR.mul a b) := by
  rw [rR.mul_comm, cr_mul_neg, rR.mul_comm]

private theorem cr_mul_two_cancel {R : Type} (rR : CRingInv6 R) {a b : R}
    (h : rR.mul (rR.add rR.one rR.one) a = rR.mul (rR.add rR.one rR.one) b) : a = b := by
  have h1 := congrArg (rR.mul rR.inv2) h
  rw [← rR.mul_assoc, ← rR.mul_assoc, rR.mul_comm rR.inv2, rR.two_mul_inv2,
      rR.one_mul, rR.one_mul] at h1
  exact h1

private theorem cr_mul_three_cancel {R : Type} (rR : CRingInv6 R) {a b : R}
    (h : rR.mul (rR.add (rR.add rR.one rR.one) rR.one) a =
         rR.mul (rR.add (rR.add rR.one rR.one) rR.one) b) : a = b := by
  have h1 := congrArg (rR.mul rR.inv3) h
  rw [← rR.mul_assoc, ← rR.mul_assoc, rR.mul_comm rR.inv3, rR.three_mul_inv3,
      rR.one_mul, rR.one_mul] at h1
  exact h1

private theorem natR_add {R : Type} (rR : CRingInv6 R) (m n : Nat) :
    natR rR (m + n) = rR.add (natR rR m) (natR rR n) := by
  induction n with
  | zero => exact (cr_add_zero rR _).symm
  | succ n ih =>
    change rR.add (natR rR (m + n)) rR.one = rR.add (natR rR m) (rR.add (natR rR n) rR.one)
    rw [ih, rR.add_assoc]

private theorem natR_mul {R : Type} (rR : CRingInv6 R) (m n : Nat) :
    natR rR (m * n) = rR.mul (natR rR m) (natR rR n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact (cr_mul_zero rR _).symm
  | succ n ih =>
    rw [Nat.mul_succ, natR_add, ih]
    change rR.add (rR.mul (natR rR m) (natR rR n)) (natR rR m) =
      rR.mul (natR rR m) (rR.add (natR rR n) rR.one)
    rw [rR.left_distrib, cr_mul_one]

private theorem intR_neg {R : Type} (rR : CRingInv6 R) (z : Int) :
    intR rR (-z) = rR.neg (intR rR z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (cr_neg_zero rR).symm
    | succ m => rfl
  | negSucc n =>
    change natR rR (n + 1) = rR.neg (rR.neg (natR rR (n + 1)))
    exact (cr_neg_neg rR _).symm

private theorem intR_sub_nat {R : Type} (rR : CRingInv6 R) (m n : Nat) :
    intR rR (Int.subNatNat m n) = rR.add (natR rR m) (rR.neg (natR rR n)) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hsum : (m - n) + n = m := by omega
    have hm : natR rR m = rR.add (natR rR (m - n)) (natR rR n) := by
      rw [← natR_add, hsum]
    rw [hm, rR.add_assoc, cr_add_neg, cr_add_zero]
    rfl
  | succ k =>
    have hsum : m + (k + 1) = n := by omega
    have hn : natR rR n = rR.add (natR rR m) (natR rR (k + 1)) := by
      rw [← natR_add, hsum]
    rw [hn, cr_neg_add, ← rR.add_assoc, cr_add_neg, rR.zero_add]
    rfl

private theorem intR_add {R : Type} (rR : CRingInv6 R) (x y : Int) :
    intR rR (x + y) = rR.add (intR rR x) (intR rR y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change natR rR (m + n) = rR.add (natR rR m) (natR rR n)
      exact natR_add rR m n
    | negSucc n =>
      change intR rR (Int.subNatNat m (n + 1)) = rR.add (natR rR m) (rR.neg (natR rR (n + 1)))
      exact intR_sub_nat rR m (n + 1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      change intR rR (Int.subNatNat n (m + 1)) = rR.add (rR.neg (natR rR (m + 1))) (natR rR n)
      rw [intR_sub_nat rR n (m + 1), rR.add_comm]
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      change rR.neg (natR rR (m + n + 1 + 1)) =
        rR.add (rR.neg (natR rR (m + 1))) (rR.neg (natR rR (n + 1)))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, natR_add, cr_neg_add]

private theorem intR_mul {R : Type} (rR : CRingInv6 R) (x y : Int) :
    intR rR (x * y) = rR.mul (intR rR x) (intR rR y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change natR rR (m * n) = rR.mul (natR rR m) (natR rR n)
      exact natR_mul rR m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h1, intR_neg]
      change rR.neg (natR rR (m * (n + 1))) = rR.mul (natR rR m) (rR.neg (natR rR (n + 1)))
      rw [natR_mul, cr_mul_neg]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h1, intR_neg]
      change rR.neg (natR rR ((m + 1) * n)) = rR.mul (rR.neg (natR rR (m + 1))) (natR rR n)
      rw [natR_mul, cr_neg_mul]
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
      rw [h1]
      change natR rR ((m + 1) * (n + 1)) =
        rR.mul (rR.neg (natR rR (m + 1))) (rR.neg (natR rR (n + 1)))
      rw [natR_mul, cr_neg_mul, cr_mul_neg, cr_neg_neg]

/-! ### Section 3: Pillar 1 — 4D Hodge Star, SD/ASD Projectors & 3D ASD Isomorphism -/

private theorem cr_half_add_half {R : Type} (rR : CRingInv6 R) (x : R) :
    rR.add (rR.mul rR.inv2 x) (rR.mul rR.inv2 x) = x := by
  rw [← rR.left_distrib]
  have h : rR.add x x = rR.mul (rR.add rR.one rR.one) x := by
    rw [cr_right_distrib, rR.one_mul]
  rw [h, ← rR.mul_assoc, rR.mul_comm rR.inv2, rR.two_mul_inv2, rR.one_mul]

private theorem cr_inv2_two_mul {R : Type} (rR : CRingInv6 R) (x : R) :
    rR.mul rR.inv2 (rR.add x x) = x := by
  rw [rR.left_distrib, cr_half_add_half]

private theorem cr_half_sub_half {R : Type} (rR : CRingInv6 R) (a b : R) :
    rR.add (rR.mul rR.inv2 (rR.add a b)) (rR.mul rR.inv2 (rR.add a (rR.neg b))) = a := by
  rw [← rR.left_distrib]
  have h : rR.add (rR.add a b) (rR.add a (rR.neg b)) = rR.add a a := by
    rw [rR.add_assoc, ← rR.add_assoc b a, rR.add_comm b a, rR.add_assoc a b,
        cr_add_neg, cr_add_zero]
  rw [h, cr_inv2_two_mul]

private theorem cr_half_add_sub {R : Type} (rR : CRingInv6 R) (a b : R) :
    rR.add (rR.mul rR.inv2 (rR.add a (rR.neg b))) (rR.mul rR.inv2 (rR.add a b)) = a := by
  rw [rR.add_comm, cr_half_sub_half]

private theorem pillar1_hodge {R : Type} (rR : CRingInv6 R) (w : Form2 R) (b : Vec3 R) :
    hodgeStar2 rR (hodgeStar2 rR w) = w ∧
    projSD rR (projSD rR w) = projSD rR w ∧
    projASD rR (projASD rR w) = projASD rR w ∧
    hodgeStar2 rR (projSD rR w) = projSD rR w ∧
    hodgeStar2 rR (projASD rR w) = form2Neg rR (projASD rR w) ∧
    form2Add rR (projSD rR w) (projASD rR w) = w ∧
    piASD rR (iotaASD rR b) = b ∧
    iotaASD rR (piASD rR w) = projASD rR w := by
  have hstar_sq : ∀ x : Form2 R, hodgeStar2 rR (hodgeStar2 rR x) = x := by
    intro ⟨w01, w02, w03, w12, w13, w23⟩
    unfold hodgeStar2
    simp only [cr_neg_neg]
  have hstar_add : ∀ x y : Form2 R,
      hodgeStar2 rR (form2Add rR x y) = form2Add rR (hodgeStar2 rR x) (hodgeStar2 rR y) := by
    intro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩
    unfold hodgeStar2 form2Add
    simp only [cr_neg_add]
  have hstar_neg : ∀ x : Form2 R,
      hodgeStar2 rR (form2Neg rR x) = form2Neg rR (hodgeStar2 rR x) := by
    intro ⟨a0, a1, a2, a3, a4, a5⟩
    unfold hodgeStar2 form2Neg
    simp only [cr_neg_neg]
  have hstar_smul : ∀ c (x : Form2 R),
      hodgeStar2 rR (form2Smul rR c x) = form2Smul rR c (hodgeStar2 rR x) := by
    intro c ⟨a0, a1, a2, a3, a4, a5⟩
    unfold hodgeStar2 form2Smul
    simp only [cr_mul_neg]
  have hsd_star : hodgeStar2 rR (projSD rR w) = projSD rR w := by
    unfold projSD
    rw [hstar_smul, hstar_add, hstar_sq]
    cases w; unfold form2Add; simp only [rR.add_comm]
  have hasd_star : hodgeStar2 rR (projASD rR w) = form2Neg rR (projASD rR w) := by
    unfold projASD
    rw [hstar_smul, hstar_add, hstar_neg, hstar_sq]
    cases w; unfold form2Add form2Neg form2Smul
    simp only [← cr_mul_neg, cr_neg_add, cr_neg_neg]
    congr 1 <;> exact congrArg (rR.mul rR.inv2) (rR.add_comm _ _)
  have hsd_idem : projSD rR (projSD rR w) = projSD rR w := by
    have h1 : projSD rR (projSD rR w) =
        form2Smul rR rR.inv2 (form2Add rR (projSD rR w) (hodgeStar2 rR (projSD rR w))) := rfl
    rw [h1, hsd_star]
    cases projSD rR w
    unfold form2Smul form2Add
    simp only [cr_inv2_two_mul]
  have hasd_idem : projASD rR (projASD rR w) = projASD rR w := by
    have h1 : projASD rR (projASD rR w) =
        form2Smul rR rR.inv2 (form2Add rR (projASD rR w) (form2Neg rR (hodgeStar2 rR (projASD rR w)))) := rfl
    rw [h1, hasd_star]
    cases projASD rR w
    unfold form2Smul form2Add form2Neg
    simp only [cr_neg_neg, cr_inv2_two_mul]
  have hsplit : form2Add rR (projSD rR w) (projASD rR w) = w := by
    cases w with
    | mk w01 w02 w03 w12 w13 w23 =>
      unfold projSD projASD hodgeStar2 form2Smul form2Add form2Neg
      simp only [cr_neg_neg, cr_half_sub_half, cr_half_add_sub]
  have hpi_iota : piASD rR (iotaASD rR b) = b := by
    cases b with
    | mk b0 b1 b2 =>
      unfold piASD iotaASD subR
      simp only [cr_neg_neg, cr_inv2_two_mul]
  have hiota_pi : iotaASD rR (piASD rR w) = projASD rR w := by
    cases w with
    | mk w01 w02 w03 w12 w13 w23 =>
      unfold iotaASD piASD projASD hodgeStar2 form2Smul form2Add form2Neg subR
      simp only [cr_neg_neg, ← cr_mul_neg, cr_neg_add, rR.add_comm]
  exact ⟨hstar_sq w, hsd_idem, hasd_idem, hsd_star, hasd_star, hsplit, hpi_iota, hiota_pi⟩

/-! ### Section 4: Pillar 2 — Principal Symbol Complex Exactness (Ellipticity) -/

private theorem cr_add4_cancel {R : Type} (rR : CRingInv6 R) (a b c d : R) :
    rR.add (rR.add a b) (rR.add c d) = rR.add (rR.add a c) (rR.add b d) := by
  rw [rR.add_assoc a b, ← rR.add_assoc b c d, rR.add_comm b c, rR.add_assoc c b d, ← rR.add_assoc]

private theorem cr_cancel_opp {R : Type} (rR : CRingInv6 R) (x : R) :
    rR.add (rR.neg x) x = rR.zero := by
  rw [rR.add_comm, cr_add_neg]

private theorem cr_hom1_cancel {R : Type} (rR : CRingInv6 R)
    (t0 t1 t2 t3 a b c d e f : R) :
    rR.add (rR.add (rR.add t0 a) (rR.add b c))
      (rR.add (rR.add (rR.add (rR.add (rR.neg a) t1) (rR.add d (rR.neg e)))
                      (rR.add (rR.add (rR.neg b) t2) (rR.add (rR.neg d) f)))
              (rR.add (rR.add (rR.neg c) t3) (rR.add e (rR.neg f)))) =
      rR.add (rR.add t0 t1) (rR.add t2 t3) := by
  have hde : rR.add (rR.add (rR.add d (rR.neg e)) (rR.add (rR.neg d) f)) (rR.add e (rR.neg f)) = rR.zero := by
    rw [cr_add4_cancel rR d (rR.neg e) (rR.neg d) f, cr_add_neg, rR.zero_add,
        cr_add4_cancel rR (rR.neg e) f e (rR.neg f), cr_cancel_opp, cr_add_neg, rR.zero_add]
  have h12 : rR.add (rR.add (rR.add (rR.neg a) t1) (rR.add d (rR.neg e)))
                    (rR.add (rR.add (rR.neg b) t2) (rR.add (rR.neg d) f)) =
      rR.add (rR.add (rR.add (rR.neg a) t1) (rR.add (rR.neg b) t2))
             (rR.add (rR.add d (rR.neg e)) (rR.add (rR.neg d) f)) :=
    cr_add4_cancel rR _ _ _ _
  rw [h12, cr_add4_cancel rR _ _ (rR.add (rR.neg c) t3) (rR.add e (rR.neg f)), hde, cr_add_zero]
  rw [cr_add4_cancel rR (rR.neg a) t1 (rR.neg b) t2,
      cr_add4_cancel rR (rR.add (rR.neg a) (rR.neg b)) (rR.add t1 t2) (rR.neg c) t3]
  rw [cr_add4_cancel rR (rR.add t0 a) (rR.add b c)
        (rR.add (rR.add (rR.neg a) (rR.neg b)) (rR.neg c)) (rR.add (rR.add t1 t2) t3)]
  have habc : rR.add (rR.add (rR.add t0 a) (rR.add (rR.neg a) (rR.neg b))) (rR.add (rR.add b c) (rR.neg c)) = t0 := by
    rw [rR.add_assoc t0 a, ← rR.add_assoc a (rR.neg a), cr_add_neg, rR.zero_add,
        rR.add_assoc b c (rR.neg c), cr_add_neg, cr_add_zero,
        rR.add_assoc t0 (rR.neg b) b, cr_cancel_opp, cr_add_zero]
  rw [cr_add4_cancel rR (rR.add t0 a) (rR.add (rR.add (rR.neg a) (rR.neg b)) (rR.neg c))
        (rR.add b c) (rR.add (rR.add t1 t2) t3)]
  rw [rR.add_assoc (rR.add (rR.neg a) (rR.neg b)) (rR.neg c) (rR.add (rR.add t1 t2) t3),
      cr_add4_cancel rR (rR.add t0 a) (rR.add b c) (rR.add (rR.neg a) (rR.neg b))
        (rR.add (rR.neg c) (rR.add (rR.add t1 t2) t3)),
      ← rR.add_assoc (rR.add b c) (rR.neg c) (rR.add (rR.add t1 t2) t3),
      ← rR.add_assoc (rR.add (rR.add t0 a) (rR.add (rR.neg a) (rR.neg b))) (rR.add (rR.add b c) (rR.neg c)),
      habc, rR.add_assoc t1 t2 t3, ← rR.add_assoc t0 t1 (rR.add t2 t3)]

private theorem cr_hom2_cancel {R : Type} (rR : CRingInv6 R)
    (t0 t1 t2 t3 a b c d : R) :
    rR.add (rR.add (rR.add t0 (rR.add a (rR.neg b))) (rR.add (rR.add t1 c) d))
           (rR.add (rR.add (rR.add (rR.neg a) (rR.neg c)) t2) (rR.add (rR.add b (rR.neg d)) t3)) =
      rR.add (rR.add t0 t1) (rR.add t2 t3) := by
  have h1 : rR.add (rR.add t0 (rR.add a (rR.neg b))) (rR.add (rR.add t1 c) d) =
      rR.add (rR.add t0 t1) (rR.add (rR.add a (rR.neg b)) (rR.add c d)) := by
    rw [rR.add_assoc t1 c d, cr_add4_cancel rR t0 (rR.add a (rR.neg b)) t1 (rR.add c d)]
  have h2 : rR.add (rR.add (rR.add (rR.neg a) (rR.neg c)) t2) (rR.add (rR.add b (rR.neg d)) t3) =
      rR.add (rR.add (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))) (rR.add t2 t3) :=
    cr_add4_cancel rR _ t2 _ t3
  have hzero : rR.add (rR.add (rR.add a (rR.neg b)) (rR.add c d))
                      (rR.add (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))) = rR.zero := by
    rw [cr_add4_cancel rR (rR.add a (rR.neg b)) (rR.add c d) (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))]
    rw [cr_add4_cancel rR a (rR.neg b) (rR.neg a) (rR.neg c), cr_add_neg, rR.zero_add]
    rw [cr_add4_cancel rR c d b (rR.neg d), rR.add_comm c b, cr_add_neg, cr_add_zero]
    rw [rR.add_comm (rR.neg b) (rR.neg c), rR.add_assoc (rR.neg c) (rR.neg b),
        ← rR.add_assoc (rR.neg b) b c, cr_cancel_opp, rR.zero_add, cr_cancel_opp]
  rw [h1, h2, rR.add_comm (rR.add (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))) (rR.add t2 t3),
      cr_add4_cancel rR (rR.add t0 t1) _ (rR.add t2 t3) _, hzero, cr_add_zero]

private theorem cr_hom2_cancel_v1 {R : Type} (rR : CRingInv6 R)
    (t0 t1 t2 t3 a b c d : R) :
    rR.add
      (rR.add (rR.add (rR.add t0 (rR.neg a)) b) (rR.add (rR.add c t2) d))
      (rR.add (rR.add (rR.add a t1) (rR.neg c)) (rR.add (rR.neg b) (rR.add (rR.neg d) t3))) =
      rR.add (rR.add t0 t1) (rR.add t2 t3) := by
  have hL : rR.add (rR.add (rR.add t0 (rR.neg a)) b) (rR.add (rR.add c t2) d) =
      rR.add (rR.add t0 t2) (rR.add (rR.add (rR.neg a) b) (rR.add c d)) := by
    rw [rR.add_assoc t0 (rR.neg a) b, rR.add_comm c t2, rR.add_assoc t2 c d,
        cr_add4_cancel rR t0 (rR.add (rR.neg a) b) t2 (rR.add c d)]
  have hR : rR.add (rR.add (rR.add a t1) (rR.neg c)) (rR.add (rR.neg b) (rR.add (rR.neg d) t3)) =
      rR.add (rR.add t1 t3) (rR.add (rR.add a (rR.neg c)) (rR.add (rR.neg b) (rR.neg d))) := by
    rw [rR.add_comm a t1, rR.add_assoc t1 a (rR.neg c), rR.add_comm (rR.neg d) t3,
        ← rR.add_assoc (rR.neg b) t3 (rR.neg d), rR.add_comm (rR.neg b) t3,
        rR.add_assoc t3 (rR.neg b) (rR.neg d),
        cr_add4_cancel rR t1 (rR.add a (rR.neg c)) t3 (rR.add (rR.neg b) (rR.neg d))]
  have hZ : rR.add (rR.add (rR.add (rR.neg a) b) (rR.add c d))
                   (rR.add (rR.add a (rR.neg c)) (rR.add (rR.neg b) (rR.neg d))) = rR.zero := by
    rw [cr_add4_cancel rR (rR.add (rR.neg a) b) (rR.add c d) (rR.add a (rR.neg c)) (rR.add (rR.neg b) (rR.neg d))]
    rw [cr_add4_cancel rR (rR.neg a) b a (rR.neg c), cr_cancel_opp, rR.zero_add]
    rw [cr_add4_cancel rR c d (rR.neg b) (rR.neg d), cr_add_neg, cr_add_zero]
    rw [cr_add4_cancel rR b (rR.neg c) c (rR.neg b), rR.add_comm b c, rR.add_assoc c b,
        ← rR.add_assoc b (rR.neg c) (rR.neg b), rR.add_comm b (rR.neg c),
        rR.add_assoc (rR.neg c) b (rR.neg b), cr_add_neg, cr_add_zero, cr_add_neg]
  rw [hL, hR, cr_add4_cancel rR (rR.add t0 t2) _ (rR.add t1 t3) _, hZ, cr_add_zero,
      cr_add4_cancel rR t0 t2 t1 t3]

private theorem cr_hom2_cancel_v2 {R : Type} (rR : CRingInv6 R)
    (t0 t1 t2 t3 a b c d : R) :
    rR.add
      (rR.add (rR.add (rR.add t0 a) (rR.neg b)) (rR.add (rR.add c d) t3))
      (rR.add (rR.add (rR.add (rR.neg a) t1) (rR.neg c)) (rR.add b (rR.add t2 (rR.neg d)))) =
      rR.add (rR.add t0 t1) (rR.add t2 t3) := by
  have hL : rR.add (rR.add (rR.add t0 a) (rR.neg b)) (rR.add (rR.add c d) t3) =
      rR.add (rR.add t0 t3) (rR.add (rR.add a (rR.neg b)) (rR.add c d)) := by
    rw [rR.add_assoc t0 a (rR.neg b), rR.add_comm (rR.add c d) t3,
        cr_add4_cancel rR t0 (rR.add a (rR.neg b)) t3 (rR.add c d)]
  have hR : rR.add (rR.add (rR.add (rR.neg a) t1) (rR.neg c)) (rR.add b (rR.add t2 (rR.neg d))) =
      rR.add (rR.add t1 t2) (rR.add (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))) := by
    rw [rR.add_comm (rR.neg a) t1, rR.add_assoc t1 (rR.neg a) (rR.neg c),
        ← rR.add_assoc b t2 (rR.neg d), rR.add_comm b t2, rR.add_assoc t2 b (rR.neg d),
        cr_add4_cancel rR t1 (rR.add (rR.neg a) (rR.neg c)) t2 (rR.add b (rR.neg d))]
  have hZ : rR.add (rR.add (rR.add a (rR.neg b)) (rR.add c d))
                   (rR.add (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))) = rR.zero := by
    rw [cr_add4_cancel rR (rR.add a (rR.neg b)) (rR.add c d) (rR.add (rR.neg a) (rR.neg c)) (rR.add b (rR.neg d))]
    rw [cr_add4_cancel rR a (rR.neg b) (rR.neg a) (rR.neg c), cr_add_neg, rR.zero_add]
    rw [cr_add4_cancel rR c d b (rR.neg d), rR.add_comm c b, cr_add_neg, cr_add_zero]
    rw [rR.add_comm (rR.neg b) (rR.neg c), rR.add_assoc (rR.neg c) (rR.neg b),
        ← rR.add_assoc (rR.neg b) b c, cr_cancel_opp, rR.zero_add, cr_cancel_opp]
  rw [hL, hR, cr_add4_cancel rR (rR.add t0 t3) _ (rR.add t1 t2) _, hZ, cr_add_zero,
      cr_add4_cancel rR t0 t3 t1 t2, rR.add_comm t3 t2]

private theorem cr_mul3_sw {R : Type} (rR : CRingInv6 R) (a b c : R) :
    rR.mul a (rR.mul b c) = rR.mul b (rR.mul a c) := by
  rw [← rR.mul_assoc, rR.mul_comm a b, rR.mul_assoc]

private theorem pillar2_symbol_exact {R : Type} (rR : CRingInv6 R)
    (xi : Form1 R) (normSqInv : R)
    (hnorm : rR.mul (form1Dot rR xi xi) normSqInv = rR.one) :
    (∀ f : R, sym1 rR xi (sym0 rR xi f) = ⟨rR.zero, rR.zero, rR.zero⟩) ∧
    (∀ f : R, symHomotopy1 rR xi normSqInv (sym0 rR xi f) = f) ∧
    (∀ alpha : Form1 R,
      form1Add rR
        (sym0 rR xi (symHomotopy1 rR xi normSqInv alpha))
        (symHomotopy2 rR xi normSqInv (sym1 rR xi alpha)) = alpha) ∧
    (∀ beta : Vec3 R,
      sym1 rR xi (symHomotopy2 rR xi normSqInv beta) = beta) := by
  have hdot_cancel : ∀ {x y : R},
      rR.mul (form1Dot rR xi xi) x = rR.mul (form1Dot rR xi xi) y → x = y := by
    intro x y h
    have h1 := congrArg (rR.mul normSqInv) h
    rw [← rR.mul_assoc, ← rR.mul_assoc, rR.mul_comm normSqInv, hnorm, rR.one_mul, rR.one_mul] at h1
    exact h1
  have hzero_comp : ∀ f : R, sym1 rR xi (sym0 rR xi f) = ⟨rR.zero, rR.zero, rR.zero⟩ := by
    intro f
    unfold sym1 sym0 piASD wedge11 form1Smul subR
    have hskew : ∀ a b : R, rR.add (rR.mul a (rR.mul f b)) (rR.neg (rR.mul b (rR.mul f a))) = rR.zero := by
      intro a b
      have : rR.mul b (rR.mul f a) = rR.mul a (rR.mul f b) := by
        rw [← rR.mul_assoc, rR.mul_comm b f, rR.mul_assoc, rR.mul_comm b a, ← rR.mul_assoc, rR.mul_comm f a, rR.mul_assoc]
      rw [this, cr_add_neg]
    simp only [hskew, cr_neg_zero, rR.zero_add, cr_mul_zero]
  have hleft_inv : ∀ f : R, symHomotopy1 rR xi normSqInv (sym0 rR xi f) = f := by
    intro f
    unfold symHomotopy1 sym0 form1Dot form1Smul
    have hm : ∀ a : R, rR.mul a (rR.mul f a) = rR.mul (rR.mul a a) f := by
      intro a; rw [← rR.mul_assoc, rR.mul_comm a f, rR.mul_assoc, rR.mul_comm f (rR.mul a a)]
    simp only [hm, ← cr_right_distrib]
    rw [← rR.mul_assoc, rR.mul_comm normSqInv]
    change rR.mul (rR.mul (form1Dot rR xi xi) normSqInv) f = f
    rw [hnorm, rR.one_mul]
  have hhom1 : ∀ alpha : Form1 R,
      form1Add rR
        (sym0 rR xi (symHomotopy1 rR xi normSqInv alpha))
        (symHomotopy2 rR xi normSqInv (sym1 rR xi alpha)) = alpha := by
    intro ⟨a0, a1, a2, a3⟩
    have hreduce : ∀ (xk ak ivVal : R),
        rR.add (rR.mul (form1Dot rR xi ⟨a0, a1, a2, a3⟩) xk) ivVal =
          rR.mul (form1Dot rR xi xi) ak →
        rR.add (rR.mul (rR.mul normSqInv (form1Dot rR xi ⟨a0, a1, a2, a3⟩)) xk)
               (rR.mul rR.inv2 (rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) ivVal)) = ak := by
      intro xk ak ivVal h
      apply hdot_cancel
      have h2 : rR.mul rR.inv2 (rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) ivVal) =
          rR.mul normSqInv ivVal := by
        rw [← rR.mul_assoc rR.inv2, ← rR.mul_assoc rR.inv2, rR.mul_comm rR.inv2,
            rR.two_mul_inv2, rR.one_mul]
      rw [h2, rR.mul_assoc normSqInv, ← rR.left_distrib normSqInv,
          ← rR.mul_assoc, hnorm, rR.one_mul, h]
    have hfac_add : ∀ u v : R, rR.add (rR.mul rR.inv2 u) (rR.mul rR.inv2 v) = rR.mul rR.inv2 (rR.add u v) :=
      fun u v => (rR.left_distrib rR.inv2 u v).symm
    have hfac_neg : ∀ u : R, rR.neg (rR.mul rR.inv2 u) = rR.mul rR.inv2 (rR.neg u) :=
      fun u => (cr_mul_neg rR rR.inv2 u).symm
    have hfac_mul : ∀ x u : R, rR.mul x (rR.mul rR.inv2 u) = rR.mul rR.inv2 (rR.mul x u) := by
      intro x u; rw [← rR.mul_assoc, rR.mul_comm x rR.inv2, rR.mul_assoc]
    have hcom : ∀ x y z : R, rR.mul (rR.mul x y) z = rR.mul x (rR.mul z y) := by
      intro x y z; rw [rR.mul_assoc, rR.mul_comm y z]
    have hsq : ∀ x y : R, rR.mul x (rR.mul x y) = rR.mul (rR.mul x x) y :=
      fun x y => (rR.mul_assoc x x y).symm
    have hsq2 : ∀ x y : R, rR.mul (rR.mul x y) x = rR.mul (rR.mul x x) y := by
      intro x y; rw [rR.mul_assoc, rR.mul_comm y x, ← rR.mul_assoc]
    unfold form1Add sym0 symHomotopy1 symHomotopy2 sym1 interior12 iotaASD piASD wedge11 form1Smul subR
    simp only [hfac_mul, hfac_neg, hfac_add]
    congr 1
    · apply hreduce xi.f0 a0
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [hsq2 xi.f0 a0, hcom xi.f1 a1 xi.f0, hcom xi.f2 a2 xi.f0, hcom xi.f3 a3 xi.f0,
          cr_mul3_sw rR xi.f2 xi.f1 a3, cr_mul3_sw rR xi.f3 xi.f1 a2, cr_mul3_sw rR xi.f3 xi.f2 a1]
      exact cr_hom1_cancel rR _ _ _ _ _ _ _ _ _ _
    · apply hreduce xi.f1 a1
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [hsq2 xi.f1 a1, hcom xi.f0 a0 xi.f1, hcom xi.f2 a2 xi.f1, hcom xi.f3 a3 xi.f1,
          cr_mul3_sw rR xi.f2 xi.f0 a3, cr_mul3_sw rR xi.f3 xi.f0 a2, cr_mul3_sw rR xi.f3 xi.f2 a0]
      rw [rR.add_comm (rR.mul xi.f0 (rR.mul xi.f1 a0)) (rR.mul (rR.mul xi.f1 xi.f1) a1)]
      rw [rR.add_comm (rR.mul xi.f2 (rR.mul xi.f1 a2)) (rR.mul xi.f3 (rR.mul xi.f1 a3))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f0 xi.f0) a1) (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a0)))]
      rw [rR.add_comm (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a3))) (rR.mul xi.f0 (rR.mul xi.f3 a2))]
      rw [rR.add_comm (rR.add (rR.mul xi.f0 (rR.mul xi.f2 a3)) (rR.neg (rR.mul xi.f2 (rR.mul xi.f3 a0))))
                      (rR.add (rR.neg (rR.mul xi.f2 (rR.mul xi.f1 a2))) (rR.mul (rR.mul xi.f2 xi.f2) a1))]
      rw [rR.add_comm (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a2))) (rR.mul xi.f2 (rR.mul xi.f3 a0)))
                      (rR.add (rR.neg (rR.mul xi.f3 (rR.mul xi.f1 a3))) (rR.mul (rR.mul xi.f3 xi.f3) a1))]
      rw [rR.add_comm
            (rR.add (rR.add (rR.neg (rR.mul xi.f2 (rR.mul xi.f1 a2))) (rR.mul (rR.mul xi.f2 xi.f2) a1))
                    (rR.add (rR.mul xi.f0 (rR.mul xi.f2 a3)) (rR.neg (rR.mul xi.f2 (rR.mul xi.f3 a0)))))
            (rR.add (rR.add (rR.neg (rR.mul xi.f3 (rR.mul xi.f1 a3))) (rR.mul (rR.mul xi.f3 xi.f3) a1))
                    (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a2))) (rR.mul xi.f2 (rR.mul xi.f3 a0))))]
      rw [← rR.add_assoc
            (rR.add (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a0))) (rR.mul (rR.mul xi.f0 xi.f0) a1))
                    (rR.add (rR.mul xi.f0 (rR.mul xi.f3 a2)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a3)))))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f0 xi.f0) a1) (rR.mul (rR.mul xi.f1 xi.f1) a1)]
      rw [rR.add_comm (rR.mul (rR.mul xi.f2 xi.f2) a1) (rR.mul (rR.mul xi.f3 xi.f3) a1)]
      exact cr_hom1_cancel rR _ _ _ _ _ _ _ _ _ _
    · apply hreduce xi.f2 a2
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [hsq2 xi.f2 a2, hcom xi.f0 a0 xi.f2, hcom xi.f1 a1 xi.f2, hcom xi.f3 a3 xi.f2,
          cr_mul3_sw rR xi.f1 xi.f0 a3, cr_mul3_sw rR xi.f3 xi.f0 a1, cr_mul3_sw rR xi.f3 xi.f1 a0]
      rw [rR.add_comm (rR.add (rR.mul xi.f0 (rR.mul xi.f2 a0)) (rR.mul xi.f1 (rR.mul xi.f2 a1)))
                      (rR.add (rR.mul (rR.mul xi.f2 xi.f2) a2) (rR.mul xi.f3 (rR.mul xi.f2 a3)))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f0 xi.f0) a2) (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a0)))]
      rw [rR.add_comm (rR.mul xi.f0 (rR.mul xi.f1 a3)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a1)))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f1 xi.f1) a2) (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a1)))]
      rw [rR.add_comm (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a3))) (rR.mul xi.f1 (rR.mul xi.f3 a0))]
      rw [rR.add_comm (rR.add (rR.mul xi.f1 (rR.mul xi.f3 a0)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a3))))
                      (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a1))) (rR.mul (rR.mul xi.f1 xi.f1) a2))]
      rw [rR.add_comm (rR.add (rR.mul xi.f0 (rR.mul xi.f3 a1)) (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a0))))
                      (rR.add (rR.neg (rR.mul xi.f3 (rR.mul xi.f2 a3))) (rR.mul (rR.mul xi.f3 xi.f3) a2))]
      rw [rR.add_comm
            (rR.add
              (rR.add (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a0))) (rR.mul (rR.mul xi.f0 xi.f0) a2))
                      (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a1))) (rR.mul xi.f0 (rR.mul xi.f1 a3))))
              (rR.add (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a1))) (rR.mul (rR.mul xi.f1 xi.f1) a2))
                      (rR.add (rR.mul xi.f1 (rR.mul xi.f3 a0)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a3))))))
            (rR.add (rR.add (rR.neg (rR.mul xi.f3 (rR.mul xi.f2 a3))) (rR.mul (rR.mul xi.f3 xi.f3) a2))
                    (rR.add (rR.mul xi.f0 (rR.mul xi.f3 a1)) (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a0)))))]
      rw [← rR.add_assoc
            (rR.add (rR.add (rR.neg (rR.mul xi.f3 (rR.mul xi.f2 a3))) (rR.mul (rR.mul xi.f3 xi.f3) a2))
                    (rR.add (rR.mul xi.f0 (rR.mul xi.f3 a1)) (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a0)))))]
      rw [rR.add_comm (rR.add (rR.mul (rR.mul xi.f0 xi.f0) a2) (rR.mul (rR.mul xi.f1 xi.f1) a2))
                      (rR.add (rR.mul (rR.mul xi.f2 xi.f2) a2) (rR.mul (rR.mul xi.f3 xi.f3) a2))]
      exact cr_hom1_cancel rR _ _ _ _ _ _ _ _ _ _
    · apply hreduce xi.f3 a3
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [hsq2 xi.f3 a3, hcom xi.f0 a0 xi.f3, hcom xi.f1 a1 xi.f3, hcom xi.f2 a2 xi.f3,
          cr_mul3_sw rR xi.f1 xi.f0 a2, cr_mul3_sw rR xi.f2 xi.f0 a1, cr_mul3_sw rR xi.f2 xi.f1 a0]
      rw [rR.add_comm (rR.add (rR.mul xi.f0 (rR.mul xi.f3 a0)) (rR.mul xi.f1 (rR.mul xi.f3 a1)))
                      (rR.add (rR.mul xi.f2 (rR.mul xi.f3 a2)) (rR.mul (rR.mul xi.f3 xi.f3) a3))]
      rw [rR.add_comm (rR.mul xi.f2 (rR.mul xi.f3 a2)) (rR.mul (rR.mul xi.f3 xi.f3) a3)]
      rw [rR.add_comm (rR.mul xi.f0 (rR.mul xi.f3 a0)) (rR.mul xi.f1 (rR.mul xi.f3 a1))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f0 xi.f0) a3) (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a0)))]
      rw [rR.add_comm (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a2))) (rR.mul xi.f0 (rR.mul xi.f2 a1))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f1 xi.f1) a3) (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a1)))]
      rw [rR.add_comm (rR.mul xi.f0 (rR.mul xi.f1 a2)) (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a0)))]
      rw [rR.add_comm (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a0))) (rR.mul xi.f0 (rR.mul xi.f1 a2)))
                      (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a1))) (rR.mul (rR.mul xi.f1 xi.f1) a3))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f2 xi.f2) a3) (rR.neg (rR.mul xi.f2 (rR.mul xi.f3 a2)))]
      rw [rR.add_comm (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a1))) (rR.mul xi.f1 (rR.mul xi.f2 a0))]
      rw [rR.add_comm (rR.add (rR.mul xi.f1 (rR.mul xi.f2 a0)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a1))))
                      (rR.add (rR.neg (rR.mul xi.f2 (rR.mul xi.f3 a2))) (rR.mul (rR.mul xi.f2 xi.f2) a3))]
      rw [rR.add_comm
            (rR.add (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a0))) (rR.mul (rR.mul xi.f0 xi.f0) a3))
                    (rR.add (rR.mul xi.f0 (rR.mul xi.f2 a1)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a2)))))
            (rR.add (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a1))) (rR.mul (rR.mul xi.f1 xi.f1) a3))
                    (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a0))) (rR.mul xi.f0 (rR.mul xi.f1 a2))))]
      rw [rR.add_comm
            (rR.add
              (rR.add (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f3 a1))) (rR.mul (rR.mul xi.f1 xi.f1) a3))
                      (rR.add (rR.neg (rR.mul xi.f1 (rR.mul xi.f2 a0))) (rR.mul xi.f0 (rR.mul xi.f1 a2))))
              (rR.add (rR.add (rR.neg (rR.mul xi.f0 (rR.mul xi.f3 a0))) (rR.mul (rR.mul xi.f0 xi.f0) a3))
                      (rR.add (rR.mul xi.f0 (rR.mul xi.f2 a1)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f1 a2))))))
            (rR.add (rR.add (rR.neg (rR.mul xi.f2 (rR.mul xi.f3 a2))) (rR.mul (rR.mul xi.f2 xi.f2) a3))
                    (rR.add (rR.mul xi.f1 (rR.mul xi.f2 a0)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a1)))))]
      rw [← rR.add_assoc
            (rR.add (rR.add (rR.neg (rR.mul xi.f2 (rR.mul xi.f3 a2))) (rR.mul (rR.mul xi.f2 xi.f2) a3))
                    (rR.add (rR.mul xi.f1 (rR.mul xi.f2 a0)) (rR.neg (rR.mul xi.f0 (rR.mul xi.f2 a1)))))]
      rw [rR.add_comm (rR.add (rR.mul (rR.mul xi.f0 xi.f0) a3) (rR.mul (rR.mul xi.f1 xi.f1) a3))
                      (rR.add (rR.mul (rR.mul xi.f2 xi.f2) a3) (rR.mul (rR.mul xi.f3 xi.f3) a3))]
      rw [rR.add_comm (rR.mul (rR.mul xi.f2 xi.f2) a3) (rR.mul (rR.mul xi.f3 xi.f3) a3)]
      rw [rR.add_comm (rR.mul (rR.mul xi.f0 xi.f0) a3) (rR.mul (rR.mul xi.f1 xi.f1) a3)]
      exact cr_hom1_cancel rR _ _ _ _ _ _ _ _ _ _
  have hhom2 : ∀ beta : Vec3 R,
      sym1 rR xi (symHomotopy2 rR xi normSqInv beta) = beta := by
    intro ⟨b0, b1, b2⟩
    have hfac_add : ∀ u v : R,
        rR.add (rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) u)
               (rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) v) =
          rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) (rR.add u v) :=
      fun u v => (rR.left_distrib (rR.mul (rR.add rR.one rR.one) normSqInv) u v).symm
    have hfac_neg : ∀ u : R,
        rR.neg (rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) u) =
          rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) (rR.neg u) :=
      fun u => (cr_mul_neg rR (rR.mul (rR.add rR.one rR.one) normSqInv) u).symm
    have hfac_mul : ∀ x u : R,
        rR.mul x (rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) u) =
          rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) (rR.mul x u) := by
      intro x u
      rw [← rR.mul_assoc, rR.mul_comm x (rR.mul (rR.add rR.one rR.one) normSqInv), rR.mul_assoc]
    have hfinish : ∀ (val bk : R), val = rR.mul (form1Dot rR xi xi) bk →
        rR.mul (rR.mul (rR.add rR.one rR.one) normSqInv) (rR.mul rR.inv2 val) = bk := by
      intro val bk hv
      rw [hv, rR.mul_assoc (rR.add rR.one rR.one) normSqInv,
          ← rR.mul_assoc normSqInv rR.inv2, rR.mul_comm normSqInv rR.inv2,
          rR.mul_assoc rR.inv2 normSqInv, ← rR.mul_assoc (rR.add rR.one rR.one) rR.inv2,
          rR.two_mul_inv2, rR.one_mul, ← rR.mul_assoc, rR.mul_comm normSqInv, hnorm, rR.one_mul]
    have hsq : ∀ x y : R, rR.mul x (rR.mul x y) = rR.mul (rR.mul x x) y :=
      fun x y => (rR.mul_assoc x x y).symm
    unfold sym1 symHomotopy2 piASD wedge11 form1Smul interior12 iotaASD subR
    simp only [hfac_mul, hfac_neg, hfac_add]
    congr 1
    · apply hfinish _ b0
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [cr_mul3_sw rR xi.f2 xi.f0 b2, cr_mul3_sw rR xi.f2 xi.f1 b1,
          cr_mul3_sw rR xi.f3 xi.f0 b1, cr_mul3_sw rR xi.f3 xi.f1 b2]
      exact cr_hom2_cancel rR _ _ _ _ _ _ _ _
    · apply hfinish _ b1
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [cr_mul3_sw rR xi.f1 xi.f0 b2, cr_mul3_sw rR xi.f2 xi.f1 b0,
          cr_mul3_sw rR xi.f3 xi.f0 b0, cr_mul3_sw rR xi.f3 xi.f2 b2]
      exact cr_hom2_cancel_v1 rR _ _ _ _ _ _ _ _
    · apply hfinish _ b2
      unfold form1Dot
      simp only [cr_right_distrib, rR.left_distrib, cr_neg_add, cr_mul_neg, cr_neg_neg, hsq]
      rw [cr_mul3_sw rR xi.f1 xi.f0 b1, cr_mul3_sw rR xi.f2 xi.f0 b0,
          cr_mul3_sw rR xi.f3 xi.f1 b0, cr_mul3_sw rR xi.f3 xi.f2 b1]
      exact cr_hom2_cancel_v2 rR _ _ _ _ _ _ _ _
  exact ⟨hzero_comp, hleft_inv, hhom1, hhom2⟩

/-! ### Section 5: Pillar 3 — Curvature Obstruction, $\mathfrak{su}(2)$ Center & Linearization -/

private theorem pillar3_curvature_and_su2 {R : Type} (rR : CRingInv6 R) :
    (∀ (G : GaugeConnection rR) (s : G.O0), G.Pminus (G.dA1 (G.dA0 s)) = G.adFminus s) ∧
    (∀ w : Vec3 R,
      (∀ s : Vec3 R, su2Bracket rR w s = ⟨rR.zero, rR.zero, rR.zero⟩) ↔
        w = ⟨rR.zero, rR.zero, rR.zero⟩) ∧
    (∀ (G : GaugeConnection rR) (t : R) (a : G.O1),
      G.Pminus (G.perturbedCurv t a) =
        G.add2 (G.add2 (G.Pminus G.F0) (G.smul2 t (G.Pminus (G.dA1 a))))
               (G.smul2 (rR.mul t t) (G.Pminus (G.quadCurv a)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G s
    rw [G.dA_sq, G.Pminus_adF]
  · intro ⟨w0, w1, w2⟩
    constructor
    · intro hall
      have h0 := hall ⟨rR.one, rR.zero, rR.zero⟩
      have h1 := hall ⟨rR.zero, rR.one, rR.zero⟩
      unfold su2Bracket subR at h0 h1
      simp only [cr_mul_zero, cr_mul_one, cr_neg_zero, rR.zero_add, cr_add_zero] at h0 h1
      have hw2 : w2 = rR.zero := congrArg Vec3.v1 h0
      have hw1 : w1 = rR.zero := by
        have h := congrArg Vec3.v2 h0
        have := congrArg rR.neg h
        rw [cr_neg_neg, cr_neg_zero] at this
        exact this
      have hw0 : w0 = rR.zero := congrArg Vec3.v2 h1
      rw [hw0, hw1, hw2]
    · intro hw s
      rw [hw]
      unfold su2Bracket subR
      simp only [cr_zero_mul, cr_neg_zero, rR.zero_add]
  · intro G t a
    rw [G.perturbedCurv_eq, G.Pminus_add, G.Pminus_add, G.Pminus_smul, G.Pminus_smul]

/-! ### Section 6: Pillar 4 — Atiyah–Singer Formal Power Series & AHS Index Formula -/

private theorem cr_inv2_sq_inv3_cancel {R : Type} (rR : CRingInv6 R)
    (a b : R) (h : rR.mul (natR rR 24) a = rR.mul (natR rR 24) b) : a = b := by
  have h24 : natR rR 24 =
      rR.mul (rR.add rR.one rR.one)
        (rR.mul (rR.add rR.one rR.one)
          (rR.mul (rR.add rR.one rR.one) (rR.add (rR.add rR.one rR.one) rR.one))) := by
    have h2 : natR rR 2 = rR.add rR.one rR.one := by simp only [natR, rR.zero_add]
    have h3 : natR rR 3 = rR.add (rR.add rR.one rR.one) rR.one := by simp only [natR, rR.zero_add]
    rw [← h3, ← h2, ← natR_mul, ← natR_mul, ← natR_mul]
  rw [h24] at h
  simp only [rR.mul_assoc] at h
  have h1 := cr_mul_two_cancel rR h
  have h2 := cr_mul_two_cancel rR h1
  have h3 := cr_mul_two_cancel rR h2
  exact cr_mul_three_cancel rR h3

private theorem h2_inv2 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 2) rR.inv2 = rR.one := by
  change rR.mul (rR.add (rR.add rR.zero rR.one) rR.one) rR.inv2 = rR.one
  rw [rR.zero_add, rR.two_mul_inv2]

private theorem h3_inv3 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 3) rR.inv3 = rR.one := by
  change rR.mul (rR.add (rR.add (rR.add rR.zero rR.one) rR.one) rR.one) rR.inv3 = rR.one
  rw [rR.zero_add, rR.three_mul_inv3]

private theorem h24_inv2 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 24) rR.inv2 = natR rR 12 := by
  have : natR rR 24 = rR.mul (natR rR 12) (natR rR 2) := natR_mul rR 12 2
  rw [this, rR.mul_assoc, h2_inv2 rR, cr_mul_one]

private theorem h24_inv4 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 24) (rR.mul rR.inv2 rR.inv2) = natR rR 6 := by
  rw [← rR.mul_assoc, h24_inv2 rR]
  have : natR rR 12 = rR.mul (natR rR 6) (natR rR 2) := natR_mul rR 6 2
  rw [this, rR.mul_assoc, h2_inv2 rR, cr_mul_one]

private theorem h24_inv6 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 24) (rR.mul rR.inv2 rR.inv3) = natR rR 4 := by
  rw [← rR.mul_assoc, h24_inv2 rR]
  have : natR rR 12 = rR.mul (natR rR 4) (natR rR 3) := natR_mul rR 4 3
  rw [this, rR.mul_assoc, h3_inv3 rR, cr_mul_one]

private theorem h24_inv12 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 24) (rR.mul (rR.mul rR.inv2 rR.inv2) rR.inv3) = natR rR 2 := by
  rw [← rR.mul_assoc, h24_inv4 rR]
  have : natR rR 6 = rR.mul (natR rR 2) (natR rR 3) := natR_mul rR 2 3
  rw [this, rR.mul_assoc, h3_inv3 rR, cr_mul_one]

private theorem h24_inv24 {R : Type} (rR : CRingInv6 R) :
    rR.mul (natR rR 24) (rR.mul (rR.mul rR.inv2 rR.inv2) (rR.mul rR.inv2 rR.inv3)) = rR.one := by
  rw [← rR.mul_assoc, h24_inv4 rR]
  have : natR rR 6 = rR.mul (natR rR 3) (natR rR 2) := natR_mul rR 3 2
  rw [this, ← rR.mul_assoc, rR.mul_assoc (natR rR 3), h2_inv2 rR, cr_mul_one, h3_inv3 rR]

private def p2Scale {R : Type} (rR : CRingInv6 R) (c : R) (p : Poly2Deg4 R) : Poly2Deg4 R :=
  { c00 := rR.mul c p.c00, c10 := rR.mul c p.c10, c01 := rR.mul c p.c01,
    c20 := rR.mul c p.c20, c11 := rR.mul c p.c11, c02 := rR.mul c p.c02,
    c30 := rR.mul c p.c30, c21 := rR.mul c p.c21, c12 := rR.mul c p.c12, c03 := rR.mul c p.c03,
    c40 := rR.mul c p.c40, c31 := rR.mul c p.c31, c22 := rR.mul c p.c22, c13 := rR.mul c p.c13,
    c04 := rR.mul c p.c04 }

private theorem p2Scale_24_inj {R : Type} (rR : CRingInv6 R) {p q : Poly2Deg4 R}
    (h : p2Scale rR (natR rR 24) p = p2Scale rR (natR rR 24) q) : p = q := by
  cases p; cases q
  injection h with h00 h10 h01 h20 h11 h02 h30 h21 h12 h03 h40 h31 h22 h13 h04
  congr 1 <;> exact cr_inv2_sq_inv3_cancel rR _ _ ‹_›

private theorem p2Scale_add {R : Type} (rR : CRingInv6 R) (c : R) (p q : Poly2Deg4 R) :
    p2Scale rR c (p2Add rR p q) = p2Add rR (p2Scale rR c p) (p2Scale rR c q) := by
  unfold p2Scale p2Add
  simp only [rR.left_distrib]

private theorem p2Scale_neg {R : Type} (rR : CRingInv6 R) (c : R) (p : Poly2Deg4 R) :
    p2Scale rR c (p2Neg rR p) = p2Neg rR (p2Scale rR c p) := by
  unfold p2Scale p2Neg
  simp only [cr_mul_neg]

private theorem p2Scale_sub {R : Type} (rR : CRingInv6 R) (c : R) (p q : Poly2Deg4 R) :
    p2Scale rR c (p2Sub rR p q) = p2Sub rR (p2Scale rR c p) (p2Scale rR c q) := by
  unfold p2Sub
  rw [p2Scale_add, p2Scale_neg]

private theorem cr_mul_scale2 {R : Type} (rR : CRingInv6 R) (c1 c2 a b : R) :
    rR.mul (rR.mul c1 c2) (rR.mul a b) = rR.mul (rR.mul c1 a) (rR.mul c2 b) := by
  rw [rR.mul_assoc c1 c2, ← rR.mul_assoc c2 a b, rR.mul_comm c2 a,
      rR.mul_assoc a c2 b, ← rR.mul_assoc c1 a]

private theorem p2Scale_mul {R : Type} (rR : CRingInv6 R) (c1 c2 : R) (p q : Poly2Deg4 R) :
    p2Scale rR (rR.mul c1 c2) (p2Mul rR p q) =
      p2Mul rR (p2Scale rR c1 p) (p2Scale rR c2 q) := by
  unfold p2Scale p2Mul
  simp only [rR.left_distrib, cr_mul_scale2]

private theorem p2Scale_24_expLin {R : Type} (rR : CRingInv6 R) (a b : Int) :
    p2Scale rR (natR rR 24) (p2ExpLin rR (intR rR a) (intR rR b)) =
      { c00 := intR rR 24
        c10 := intR rR (24 * a)
        c01 := intR rR (24 * b)
        c20 := intR rR (12 * (a * a))
        c11 := intR rR (12 * (a * b + b * a))
        c02 := intR rR (12 * (b * b))
        c30 := intR rR (4 * (a * a * a))
        c21 := intR rR (4 * (a * a * b + (a * b + b * a) * a))
        c12 := intR rR (4 * ((a * b + b * a) * b + b * b * a))
        c03 := intR rR (4 * (b * b * b))
        c40 := intR rR (a * a * a * a)
        c31 := intR rR (a * a * a * b + (a * a * b + (a * b + b * a) * a) * a)
        c22 := intR rR ((a * a * b + (a * b + b * a) * a) * b + ((a * b + b * a) * b + b * b * a) * a)
        c13 := intR rR (((a * b + b * a) * b + b * b * a) * b + b * b * b * a)
        c04 := intR rR (b * b * b * b) } := by
  unfold p2Scale p2ExpLin p2Add p2Mul p2Const
  dsimp only
  simp only [cr_zero_mul, cr_mul_zero, rR.zero_add, cr_add_zero, cr_mul_one,
             ← rR.mul_assoc (natR rR 24) (rR.mul rR.inv2 rR.inv3),
             ← rR.mul_assoc (natR rR 24) (rR.mul (rR.mul rR.inv2 rR.inv2) (rR.mul rR.inv2 rR.inv3)),
             h24_inv6 rR, h24_inv24 rR, rR.one_mul]
  simp only [← rR.mul_assoc (natR rR 24) rR.inv2, h24_inv2 rR]
  have h4 : natR rR 4 = intR rR 4 := rfl
  have h12 : natR rR 12 = intR rR 12 := rfl
  have h24 : natR rR 24 = intR rR 24 := rfl
  simp only [h4, h12, h24, ← intR_add, ← intR_mul]

private theorem p2Scale_24_chSelfDualSymbol {R : Type} (rR : CRingInv6 R) :
    p2Scale rR (natR rR 24) (chSelfDualSymbol rR) =
      { c00 := intR rR 0,  c10 := intR rR 0,  c01 := intR rR 0,
        c20 := intR rR 0,  c11 := intR rR (-48), c02 := intR rR 0,
        c30 := intR rR 0,  c21 := intR rR 0,  c12 := intR rR 0, c03 := intR rR 0,
        c40 := intR rR 0,  c31 := intR rR (-8), c22 := intR rR 12, c13 := intR rR (-8),
        c04 := intR rR 0 } := by
  unfold chSelfDualSymbol
  have h1 : rR.one = intR rR 1 := by simp only [intR, natR, rR.zero_add]
  have hm1 : rR.neg rR.one = intR rR (-1) := by rw [h1, ← intR_neg]
  have h0 : rR.zero = intR rR 0 := rfl
  rw [hm1, h1, h0]
  simp only [p2Scale_add, p2Scale_sub, p2Scale_24_expLin]
  unfold p2Sub
  unfold p2Add p2Neg p2Scale p2Const
  dsimp only
  have h24 : natR rR 24 = intR rR 24 := rfl
  simp only [h24, h0, ← intR_add, ← intR_neg, ← intR_mul]
  rfl

private theorem p2_chSelfDualSymbol_factor {R : Type} (rR : CRingInv6 R) :
    let e1 := p2ExpLin rR rR.one rR.zero
    let em1 := p2ExpLin rR (rR.neg rR.one) rR.zero
    let e2 := p2ExpLin rR rR.zero rR.one
    let em2 := p2ExpLin rR rR.zero (rR.neg rR.one)
    let oneP := p2Const rR rR.one
    chSelfDualSymbol rR =
      p2Add rR (p2Mul rR (p2Sub rR oneP e1) (p2Sub rR oneP em2))
               (p2Mul rR (p2Sub rR oneP em1) (p2Sub rR oneP e2)) := by
  dsimp only
  apply p2Scale_24_inj rR
  apply p2Scale_24_inj rR
  have hscale_comp : ∀ p : Poly2Deg4 R,
      p2Scale rR (natR rR 24) (p2Scale rR (natR rR 24) p) =
        p2Scale rR (rR.mul (natR rR 24) (natR rR 24)) p := by
    intro p; unfold p2Scale; simp only [rR.mul_assoc]
  rw [p2Scale_24_chSelfDualSymbol rR, hscale_comp, p2Scale_add, p2Scale_mul, p2Scale_mul,
      p2Scale_sub, p2Scale_sub, p2Scale_sub, p2Scale_sub]
  have h1 : rR.one = intR rR 1 := by simp only [intR, natR, rR.zero_add]
  have hm1 : rR.neg rR.one = intR rR (-1) := by rw [h1, ← intR_neg]
  have h0 : rR.zero = intR rR 0 := rfl
  have h24 : natR rR 24 = intR rR 24 := rfl
  rw [hm1, h1, h0]
  simp only [p2Scale_24_expLin]
  unfold p2Sub
  unfold p2Add p2Neg p2Mul p2Scale p2Const
  dsimp only
  simp only [h24, h0, ← intR_add, ← intR_neg, ← intR_mul]
  rfl

private theorem p2Scale_24_toddLin_x1 {R : Type} (rR : CRingInv6 R) (b4 : R) (a : Int) :
    p2Scale rR (natR rR 24) (p2ToddLin rR b4 (intR rR a) rR.zero) =
      { c00 := intR rR 24, c10 := intR rR (12 * a), c01 := intR rR 0,
        c20 := intR rR (2 * (a * a)), c11 := intR rR 0, c02 := intR rR 0,
        c30 := intR rR 0, c21 := intR rR 0, c12 := intR rR 0, c03 := intR rR 0,
        c40 := rR.mul (intR rR 24) (rR.mul b4 (intR rR (a * a * (a * a)))),
        c31 := intR rR 0, c22 := intR rR 0, c13 := intR rR 0, c04 := intR rR 0 } := by
  unfold p2Scale p2ToddLin p2Add p2Mul p2Const
  dsimp only
  simp only [cr_zero_mul, cr_mul_zero, rR.zero_add, cr_add_zero, cr_mul_one,
             ← rR.mul_assoc (natR rR 24) rR.inv2,
             ← rR.mul_assoc (natR rR 24) (rR.mul (rR.mul rR.inv2 rR.inv2) rR.inv3),
             h24_inv2 rR, h24_inv12 rR]
  have h0 : rR.zero = intR rR 0 := rfl
  have h2 : natR rR 2 = intR rR 2 := rfl
  have h12 : natR rR 12 = intR rR 12 := rfl
  have h24 : natR rR 24 = intR rR 24 := rfl
  simp only [h0, h2, h12, h24, ← intR_mul]

private theorem p2Scale_24_toddLin_x2 {R : Type} (rR : CRingInv6 R) (b4 : R) (b : Int) :
    p2Scale rR (natR rR 24) (p2ToddLin rR b4 rR.zero (intR rR b)) =
      { c00 := intR rR 24, c10 := intR rR 0, c01 := intR rR (12 * b),
        c20 := intR rR 0, c11 := intR rR 0, c02 := intR rR (2 * (b * b)),
        c30 := intR rR 0, c21 := intR rR 0, c12 := intR rR 0, c03 := intR rR 0,
        c40 := intR rR 0, c31 := intR rR 0, c22 := intR rR 0, c13 := intR rR 0,
        c04 := rR.mul (intR rR 24) (rR.mul b4 (intR rR (b * b * (b * b)))) } := by
  unfold p2Scale p2ToddLin p2Add p2Mul p2Const
  dsimp only
  simp only [cr_zero_mul, cr_mul_zero, rR.zero_add, cr_add_zero, cr_mul_one,
             ← rR.mul_assoc (natR rR 24) rR.inv2,
             ← rR.mul_assoc (natR rR 24) (rR.mul (rR.mul rR.inv2 rR.inv2) rR.inv3),
             h24_inv2 rR, h24_inv12 rR]
  have h0 : rR.zero = intR rR 0 := rfl
  have h2 : natR rR 2 = intR rR 2 := rfl
  have h12 : natR rR 12 = intR rR 12 := rfl
  have h24 : natR rR 24 = intR rR 24 := rfl
  simp only [h0, h2, h12, h24, ← intR_mul]

private theorem p2_atiyah_singer_integrand {R : Type} (rR : CRingInv6 R) (b4 : R) :
    p2Mul rR (chSelfDualSymbol rR) (tdComplexTangent rR b4) =
      p2Mul rR (p2Euler rR)
        (p2Add rR (p2Const rR (rR.neg (rR.add rR.one rR.one)))
          (p2Sub rR (p2Mul rR (p2Const rR rR.inv2) (p2Euler rR))
                    (p2Mul rR (p2Const rR (rR.mul rR.inv2 rR.inv3)) (p2Pontryagin1 rR)))) := by
  apply p2Scale_24_inj rR
  apply p2Scale_24_inj rR
  apply p2Scale_24_inj rR
  apply p2Scale_24_inj rR
  apply p2Scale_24_inj rR
  have hscale_comp : ∀ (c1 c2 : R) (p : Poly2Deg4 R),
      p2Scale rR c1 (p2Scale rR c2 p) = p2Scale rR (rR.mul c1 c2) p := by
    intro c1 c2 p; unfold p2Scale; simp only [rR.mul_assoc]
  have h5 : ∀ p : Poly2Deg4 R,
      p2Scale rR (natR rR 24) (p2Scale rR (natR rR 24) (p2Scale rR (natR rR 24)
        (p2Scale rR (natR rR 24) (p2Scale rR (natR rR 24) p)))) =
      p2Scale rR (rR.mul (natR rR 24) (rR.mul (rR.mul (natR rR 24) (natR rR 24))
                                              (rR.mul (natR rR 24) (natR rR 24)))) p := by
    intro p
    simp only [hscale_comp, rR.mul_assoc]
  rw [h5, h5]
  unfold tdComplexTangent
  rw [p2Scale_mul rR (natR rR 24) (rR.mul (rR.mul (natR rR 24) (natR rR 24)) (rR.mul (natR rR 24) (natR rR 24))),
      p2Scale_mul rR (rR.mul (natR rR 24) (natR rR 24)) (rR.mul (natR rR 24) (natR rR 24)),
      p2Scale_mul rR (natR rR 24) (natR rR 24),
      p2Scale_mul rR (natR rR 24) (natR rR 24),
      p2Scale_24_chSelfDualSymbol rR]
  have h1 : rR.one = intR rR 1 := by simp only [intR, natR, rR.zero_add]
  have hm1 : rR.neg rR.one = intR rR (-1) := by rw [h1, ← intR_neg]
  rw [hm1, h1]
  rw [p2Scale_24_toddLin_x1 rR b4 1, p2Scale_24_toddLin_x1 rR b4 (-1),
      p2Scale_24_toddLin_x2 rR b4 1, p2Scale_24_toddLin_x2 rR b4 (-1)]
  rw [p2Scale_mul rR (natR rR 24) (rR.mul (rR.mul (natR rR 24) (natR rR 24)) (rR.mul (natR rR 24) (natR rR 24)))]
  have h4_eq : rR.mul (rR.mul (natR rR 24) (natR rR 24)) (rR.mul (natR rR 24) (natR rR 24)) =
      rR.mul (intR rR 13824) (natR rR 24) := by
    have h24 : natR rR 24 = intR rR 24 := rfl
    rw [h24]; simp only [← intR_mul]; rfl
  rw [h4_eq, ← hscale_comp (intR rR 13824) (natR rR 24)]
  rw [p2Scale_add, p2Scale_sub, p2Scale_add, p2Scale_sub]
  have h12_inv3 : rR.mul (natR rR 12) rR.inv3 = natR rR 4 := by
    have : natR rR 12 = rR.mul (natR rR 4) (natR rR 3) := natR_mul rR 4 3
    rw [this, rR.mul_assoc, h3_inv3 rR, cr_mul_one]
  have h0 : intR rR 0 = rR.zero := rfl
  have h24 : natR rR 24 = intR rR 24 := rfl
  have h12 : natR rR 12 = intR rR 12 := rfl
  have h4 : natR rR 4 = intR rR 4 := rfl
  unfold p2Sub
  unfold p2Add p2Neg p2Mul p2Scale p2Const p2Euler p2Pontryagin1
  dsimp only
  simp only [h0, cr_zero_mul, cr_mul_zero, rR.zero_add, cr_add_zero, cr_mul_one,
             cr_mul_neg, cr_neg_zero,
             ← rR.mul_assoc (natR rR 24) rR.inv2, h24_inv2 rR, h12_inv3]
  have h0' : rR.zero = intR rR 0 := rfl
  rw [h24, h12, h4, h0']
  simp only [← intR_add, ← intR_neg, ← intR_mul]
  rfl

private theorem chSU2Adjoint_eq {R : Type} (rR : CRingInv6 R) (c2 : R) :
    chSU2Adjoint rR c2 = ⟨natR rR 3, rR.neg (rR.mul (natR rR 4) c2)⟩ := by
  unfold chSU2Adjoint cohomMul chSU2Fund subR
  dsimp only
  congr 1
  · have h1 : rR.one = intR rR 1 := by simp only [intR, natR, rR.zero_add]
    have h3 : natR rR 3 = intR rR 3 := rfl
    rw [h1, h3]
    simp only [← intR_add, ← intR_neg, ← intR_mul]
    rfl
  · rw [cr_mul_neg, cr_neg_mul, ← cr_neg_add,
        rR.mul_comm c2 (rR.add rR.one rR.one), ← cr_right_distrib]
    congr 1; congr 1
    have h1 : rR.one = intR rR 1 := by simp only [intR, natR, rR.zero_add]
    have h4 : natR rR 4 = intR rR 4 := rfl
    rw [h1, h4]
    simp only [← intR_add]
    rfl

private theorem ahs_index_formula {R : Type} (rR : CRingInv6 R) (b1 b2p b2m k : Int) :
    let chi := intR rR (2 - 2 * b1 + b2p + b2m)
    let sig := intR rR (b2p - b2m)
    let p1Val := rR.mul (natR rR 3) sig
    let c2Val := rR.neg (intR rR k)
    (cohomMul rR (chSU2Adjoint rR c2Val) (ahsUntwistedClass rR chi p1Val)).deg4 =
      intR rR (3 * (1 - b1 + b2m) - 8 * k) := by
  dsimp only
  rw [chSU2Adjoint_eq rR]
  unfold cohomMul ahsUntwistedClass subR
  dsimp only
  have h2i : rR.mul (natR rR 2) rR.inv2 = rR.one := by
    change rR.mul (rR.add (rR.add rR.zero rR.one) rR.one) rR.inv2 = rR.one
    rw [rR.zero_add, rR.two_mul_inv2]
  have h3i : rR.mul (natR rR 3) rR.inv3 = rR.one := by
    change rR.mul (rR.add (rR.add (rR.add rR.zero rR.one) rR.one) rR.one) rR.inv3 = rR.one
    rw [rR.zero_add, rR.three_mul_inv3]
  have h6i6 : rR.mul (natR rR 2) (rR.mul (natR rR 3) (rR.mul rR.inv2 rR.inv3)) = rR.one := by
    rw [rR.mul_comm rR.inv2 rR.inv3, ← rR.mul_assoc (natR rR 3) rR.inv3 rR.inv2, h3i, rR.one_mul, h2i]
  apply cr_mul_two_cancel rR
  have h2_eq : rR.add rR.one rR.one = natR rR 2 := by simp only [natR, rR.zero_add]
  rw [h2_eq]
  have h3_inv6 : rR.mul (natR rR 2) (rR.mul (natR rR 3)
      (rR.add (rR.mul rR.inv2 (intR rR (2 - 2 * b1 + b2p + b2m)))
              (rR.neg (rR.mul (rR.mul rR.inv2 rR.inv3) (rR.mul (natR rR 3) (intR rR (b2p - b2m))))))) =
      rR.mul (natR rR 3) (rR.add (intR rR (2 - 2 * b1 + b2p + b2m)) (rR.neg (intR rR (b2p - b2m)))) := by
    rw [rR.left_distrib (natR rR 3), rR.left_distrib (natR rR 2),
        cr_mul_neg, cr_mul_neg, rR.left_distrib (natR rR 3), cr_mul_neg]
    congr 1
    · rw [← rR.mul_assoc (natR rR 2) (natR rR 3), rR.mul_comm (natR rR 2) (natR rR 3),
          rR.mul_assoc (natR rR 3) (natR rR 2), ← rR.mul_assoc (natR rR 2) rR.inv2, h2i, rR.one_mul]
    · congr 1
      rw [← rR.mul_assoc (natR rR 3) (rR.mul rR.inv2 rR.inv3),
          ← rR.mul_assoc (natR rR 2) (rR.mul (natR rR 3) (rR.mul rR.inv2 rR.inv3)),
          h6i6, rR.one_mul]
  rw [rR.left_distrib (natR rR 2), h3_inv6]
  have hnat2 : natR rR 2 = intR rR 2 := rfl
  have hnat3 : natR rR 3 = intR rR 3 := rfl
  have hnat4 : natR rR 4 = intR rR 4 := rfl
  rw [hnat2, hnat3, hnat4]
  simp only [← intR_neg, ← intR_mul, ← intR_add]
  congr 1
  omega

/-! ### Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_272663.main :=
  ⟨fun _ rR w b => pillar1_hodge rR w b,
   fun _ rR xi normSqInv hnorm => pillar2_symbol_exact rR xi normSqInv hnorm,
   fun _ rR => pillar3_curvature_and_su2 rR,
   fun _ rR b4 =>
     ⟨p2_chSelfDualSymbol_factor rR,
      p2_atiyah_singer_integrand rR b4,
      chSU2Adjoint_eq rR,
      ahs_index_formula rR⟩⟩
