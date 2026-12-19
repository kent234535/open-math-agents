import OMAStatements.S_mo_389099

namespace OMA.S_mo_389099

/-! ### Section 1: Pillar 1 Proof (Action Groupoids & Classifying Stacks) -/

private theorem prove_pillar1 : Pillar1ClassifyingStackAutomorphisms := by
  refine ⟨?_, ?_⟩
  · intro G X A x
    exact ⟨{
      toFun := fun g => g
      invFun := fun g => g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul := fun _ _ => rfl
    }⟩
  · intro G
    exact ⟨{
      toFun := fun g => g.1
      invFun := fun g => ⟨g, rfl⟩
      left_inv := fun g => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_mul := fun _ _ => rfl
    }⟩

/-! ### Section 2: OrderedField23 Algebraic & Order Helpers (Zero `Classical.choice`) -/

private lemma f_add_zero (F : OrderedField23) (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma f_add_right_neg (F : OrderedField23) (a : F.carrier) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private lemma f_neg_unique (F : OrderedField23) {a b : F.carrier}
    (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at h1
  exact h1

private lemma f_neg_zero (F : OrderedField23) : F.neg F.zero = F.zero :=
  (f_neg_unique F (F.zero_add F.zero)).symm

private lemma f_neg_neg (F : OrderedField23) (a : F.carrier) : F.neg (F.neg a) = a :=
  (f_neg_unique F (F.add_left_neg a)).symm

private lemma f_neg_add (F : OrderedField23) (a b : F.carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_unique F
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a),
      f_add_right_neg, f_add_zero, f_add_right_neg]

private lemma f_add_cancel_left (F : OrderedField23) {a b c : F.carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private lemma f_mul_one (F : OrderedField23) (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma f_right_distrib (F : OrderedField23) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma f_mul_zero (F : OrderedField23) (a : F.carrier) : F.mul a F.zero = F.zero := by
  apply f_add_cancel_left F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, f_add_zero]

private lemma f_zero_mul (F : OrderedField23) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private lemma f_mul_neg (F : OrderedField23) (a b : F.carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero]

private lemma f_neg_mul (F : OrderedField23) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private lemma f_neg_mul_neg (F : OrderedField23) (a b : F.carrier) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private lemma f_ne_zero_of_pos (F : OrderedField23) {a : F.carrier}
    (h : F.lt F.zero a) : a ≠ F.zero := by
  intro heq
  rw [heq] at h
  exact F.lt_irrefl F.zero h

private lemma f_pos_of_neg_lt_zero (F : OrderedField23) {a : F.carrier}
    (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.add_lt_add_left a F.zero (F.neg a) h
  rw [F.add_left_neg, f_add_zero] at h1
  exact h1

private lemma f_add_pos (F : OrderedField23) {a b : F.carrier}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  have h1 := F.add_lt_add_left F.zero b a hb
  rw [f_add_zero] at h1
  exact F.lt_trans F.zero a (F.add a b) ha h1

private lemma f_inv_pos (F : OrderedField23) {a : F.carrier}
    (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.lt_trichotomy F.zero (F.inv a) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 := F.mul_inv_cancel a (f_ne_zero_of_pos F ha)
    rw [← heq, f_mul_zero] at h1
    exact f_ne_zero_of_pos F F.zero_lt_one h1.symm
  · exfalso
    have hnpos : F.lt F.zero (F.neg (F.inv a)) := f_pos_of_neg_lt_zero F hneg
    have hmul : F.lt F.zero (F.mul a (F.neg (F.inv a))) := F.mul_pos a _ ha hnpos
    rw [f_mul_neg, F.mul_inv_cancel a (f_ne_zero_of_pos F ha)] at hmul
    have h0 := f_add_pos F F.zero_lt_one hmul
    rw [f_add_right_neg] at h0
    exact F.lt_irrefl F.zero h0

private lemma f_sq_pos (F : OrderedField23) {a : F.carrier}
    (ha : a ≠ F.zero) : F.lt F.zero (F.mul a a) := by
  rcases F.lt_trichotomy F.zero a with hpos | heq | hneg
  · exact F.mul_pos a a hpos hpos
  · exact absurd heq.symm ha
  · have hn := f_pos_of_neg_lt_zero F hneg
    have hm := F.mul_pos _ _ hn hn
    rw [f_neg_mul_neg] at hm
    exact hm

private lemma f_sq_nonneg (F : OrderedField23) (a : F.carrier) :
    F.lt F.zero (F.mul a a) ∨ F.mul a a = F.zero := by
  rcases F.lt_trichotomy F.zero a with hpos | heq | hneg
  · exact Or.inl (F.mul_pos a a hpos hpos)
  · rw [← heq, f_mul_zero]; exact Or.inr rfl
  · have hn := f_pos_of_neg_lt_zero F hneg
    have hm := F.mul_pos _ _ hn hn
    rw [f_neg_mul_neg] at hm
    exact Or.inl hm

private lemma f_mul_eq_zero_of_ne_left (F : OrderedField23) {a b : F.carrier}
    (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
  exact h1

private lemma f_mul4 (F : OrderedField23) (p q r s : F.carrier) :
    F.mul (F.mul p q) (F.mul r s) = F.mul (F.mul p r) (F.mul q s) := by
  rw [F.mul_assoc p q (F.mul r s), ← F.mul_assoc q r s, F.mul_comm q r,
      F.mul_assoc r q s, ← F.mul_assoc p r (F.mul q s)]

private lemma ofNatF_add (F : OrderedField23) (m : Nat) :
    ∀ n : Nat, ofNatF F (m + n) = F.add (ofNatF F m) (ofNatF F n)
  | 0 => (f_add_zero F (ofNatF F m)).symm
  | n + 1 => by
    change F.add (ofNatF F (m + n)) F.one = F.add (ofNatF F m) (F.add (ofNatF F n) F.one)
    rw [ofNatF_add F m n, F.add_assoc]

private lemma ofNatF_mul (F : OrderedField23) (m : Nat) :
    ∀ n : Nat, ofNatF F (m * n) = F.mul (ofNatF F m) (ofNatF F n)
  | 0 => (f_mul_zero F (ofNatF F m)).symm
  | n + 1 => by
    rw [Nat.mul_succ, ofNatF_add, ofNatF_mul F m n]
    change F.add (F.mul (ofNatF F m) (ofNatF F n)) (ofNatF F m) =
      F.mul (ofNatF F m) (F.add (ofNatF F n) F.one)
    rw [F.left_distrib, f_mul_one]

private lemma ofNatF_pos (F : OrderedField23) :
    ∀ n : Nat, F.lt F.zero (ofNatF F (n + 1))
  | 0 => by
    change F.lt F.zero (F.add F.zero F.one)
    rw [F.zero_add]
    exact F.zero_lt_one
  | n + 1 => f_add_pos F (ofNatF_pos F n) F.zero_lt_one

private lemma ofIntF_one (F : OrderedField23) : ofIntF F 1 = F.one := by
  change F.add F.zero F.one = F.one
  rw [F.zero_add]

private lemma ofIntF_two (F : OrderedField23) : ofIntF F 2 = F.add F.one F.one := by
  change F.add (F.add F.zero F.one) F.one = F.add F.one F.one
  rw [F.zero_add]

private lemma ofIntF_three (F : OrderedField23) :
    ofIntF F 3 = F.add (F.add F.one F.one) F.one := by
  change F.add (F.add (F.add F.zero F.one) F.one) F.one = F.add (F.add F.one F.one) F.one
  rw [F.zero_add]

private lemma ofIntF_neg (F : OrderedField23) (z : Int) :
    ofIntF F (-z) = F.neg (ofIntF F z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change ofNatF F 0 = F.neg (ofNatF F 0)
      unfold ofNatF
      exact (f_neg_zero F).symm
    | succ k => rfl
  | negSucc n =>
    change ofNatF F (n + 1) = F.neg (F.neg (ofNatF F (n + 1)))
    exact (f_neg_neg F _).symm

private lemma ofNatF_sub (F : OrderedField23) {m n : Nat} (h : n ≤ m) :
    ofNatF F (m - n) = F.add (ofNatF F m) (F.neg (ofNatF F n)) := by
  have heq : m = (m - n) + n := by omega
  have h1 : ofNatF F m = F.add (ofNatF F (m - n)) (ofNatF F n) := by
    conv => lhs; rw [heq]
    exact ofNatF_add F (m - n) n
  have h2 := congrArg (fun t => F.add t (F.neg (ofNatF F n))) h1
  rw [F.add_assoc, f_add_right_neg, f_add_zero] at h2
  exact h2.symm

private lemma ofIntF_add (F : OrderedField23) (a b : Int) :
    ofIntF F (a + b) = F.add (ofIntF F a) (ofIntF F b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ofNatF_add F m n
    | negSucc n =>
      if h : n + 1 ≤ m then
        have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq]
        exact ofNatF_sub F h
      else
        have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq]
        change F.neg (ofNatF F (n - m + 1)) = F.add (ofNatF F m) (F.neg (ofNatF F (n + 1)))
        have hsub : n - m + 1 = (n + 1) - m := by omega
        rw [hsub, ofNatF_sub F (by omega), f_neg_add, f_neg_neg, F.add_comm]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, F.add_comm]
      if h : m + 1 ≤ n then
        have heq : Int.ofNat n + Int.negSucc m = Int.ofNat (n - (m + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq]
        exact ofNatF_sub F h
      else
        have heq : Int.ofNat n + Int.negSucc m = Int.negSucc (m - n) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq]
        change F.neg (ofNatF F (m - n + 1)) = F.add (ofNatF F n) (F.neg (ofNatF F (m + 1)))
        have hsub : m - n + 1 = (m + 1) - n := by omega
        rw [hsub, ofNatF_sub F (by omega), f_neg_add, f_neg_neg, F.add_comm]
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      change F.neg (ofNatF F (m + n + 1 + 1)) = F.add (F.neg (ofNatF F (m + 1))) (F.neg (ofNatF F (n + 1)))
      have hsum : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hsum, ofNatF_add, f_neg_add]

private lemma ofIntF_mul (F : OrderedField23) (a b : Int) :
    ofIntF F (a * b) = F.mul (ofIntF F a) (ofIntF F b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ofNatF_mul F m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * -(Int.ofNat (n + 1)) = -(Int.ofNat (m * (n + 1)))
        rw [Int.mul_neg]
        rfl
      rw [heq, ofIntF_neg]
      change F.neg (ofNatF F (m * (n + 1))) = F.mul (ofNatF F m) (F.neg (ofNatF F (n + 1)))
      rw [ofNatF_mul, f_mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change -(Int.ofNat (m + 1)) * Int.ofNat n = -(Int.ofNat ((m + 1) * n))
        rw [Int.neg_mul]
        rfl
      rw [heq, ofIntF_neg]
      change F.neg (ofNatF F ((m + 1) * n)) = F.mul (F.neg (ofNatF F (m + 1))) (ofNatF F n)
      rw [ofNatF_mul, f_neg_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change -(Int.ofNat (m + 1)) * -(Int.ofNat (n + 1)) = Int.ofNat ((m + 1) * (n + 1))
        rw [Int.neg_mul_neg]
        rfl
      rw [heq]
      change ofNatF F ((m + 1) * (n + 1)) = F.mul (F.neg (ofNatF F (m + 1))) (F.neg (ofNatF F (n + 1)))
      rw [ofNatF_mul, f_neg_mul_neg]

private lemma ofIntF_eq_zero (F : OrderedField23) {z : Int} (h : ofIntF F z = F.zero) : z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => exact absurd h (f_ne_zero_of_pos F (ofNatF_pos F k))
  | negSucc k =>
    have hpos := ofNatF_pos F k
    have hneg : ofNatF F (k + 1) = F.zero := by
      have h1 : F.neg (F.neg (ofNatF F (k + 1))) = F.neg F.zero := congrArg F.neg h
      rw [f_neg_neg, f_neg_zero] at h1
      exact h1
    exact absurd hneg (f_ne_zero_of_pos F hpos)

private lemma ofIntF_inj (F : OrderedField23) {a b : Int} (h : ofIntF F a = ofIntF F b) : a = b := by
  have hsub : ofIntF F (a + -b) = F.zero := by
    rw [ofIntF_add, ofIntF_neg, h, f_add_right_neg]
  have hz := ofIntF_eq_zero F hsub
  omega

/-! ### Section 3: Pillar 2 Proof (Genus-1 Complex Torus Projectivity) -/

private lemma finSumF_two (F : OrderedField23) (f : Fin 2 → F.carrier) :
    finSumF F 2 f = F.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  unfold finSumF finSumF finSumF
  rw [F.zero_add]

private lemma genusOne_sq (F : OrderedField23) (x y : F.carrier) (hy : F.lt F.zero y)
    (u : Fin (2 * 1) → F.carrier) (i : Fin (2 * 1)) :
    matApply F (genusOneJMat F x y) (matApply F (genusOneJMat F x y) u) i = F.neg (u i) := by
  have hyne : y ≠ F.zero := f_ne_zero_of_pos F hy
  have hyy : F.mul y (F.inv y) = F.one := F.mul_inv_cancel y hyne
  let yi := F.inv y
  let a := F.mul x yi
  let b := F.add y (F.mul (F.mul x x) yi)
  have hba : F.mul b yi = F.add F.one (F.mul a a) := by
    change F.mul (F.add y (F.mul (F.mul x x) yi)) yi = F.add F.one (F.mul (F.mul x yi) (F.mul x yi))
    rw [f_right_distrib, hyy]
    congr 1
    rw [F.mul_assoc x x yi, F.mul_assoc x (F.mul x yi) yi,
        F.mul_comm (F.mul x yi) yi, ← F.mul_assoc x yi (F.mul x yi)]
  have hJ0 : matApply F (genusOneJMat F x y) u ⟨0, by omega⟩ =
      F.add (F.neg (F.mul a (u ⟨0, by omega⟩))) (F.neg (F.mul b (u ⟨1, by omega⟩))) := by
    unfold matApply
    rw [finSumF_two]
    change F.add (F.mul (F.neg a) (u ⟨0, by omega⟩)) (F.mul (F.neg b) (u ⟨1, by omega⟩)) = _
    rw [f_neg_mul, f_neg_mul]
  have hJ1 : matApply F (genusOneJMat F x y) u ⟨1, by omega⟩ =
      F.add (F.mul yi (u ⟨0, by omega⟩)) (F.mul a (u ⟨1, by omega⟩)) := by
    unfold matApply
    rw [finSumF_two]
    rfl
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
    unfold matApply
    rw [finSumF_two]
    change F.add (F.mul (F.neg a) (matApply F (genusOneJMat F x y) u ⟨0, by omega⟩))
      (F.mul (F.neg b) (matApply F (genusOneJMat F x y) u ⟨1, by omega⟩)) = F.neg (u ⟨0, by omega⟩)
    rw [hJ0, hJ1]
    change F.add (F.mul (F.neg a) (F.add (F.neg (F.mul a (u ⟨0, by omega⟩))) (F.neg (F.mul b (u ⟨1, by omega⟩)))))
      (F.mul (F.neg b) (F.add (F.mul yi (u ⟨0, by omega⟩)) (F.mul a (u ⟨1, by omega⟩)))) = F.neg (u ⟨0, by omega⟩)
    rw [F.left_distrib, F.left_distrib,
        f_neg_mul_neg, f_neg_mul_neg, f_neg_mul, f_neg_mul,
        ← F.mul_assoc a a, ← F.mul_assoc a b, ← F.mul_assoc b yi, ← F.mul_assoc b a,
        hba, F.mul_comm b a, f_right_distrib, F.one_mul, f_neg_add]
    let t0 := F.mul (F.mul a a) (u ⟨0, by omega⟩)
    let t1 := F.mul (F.mul a b) (u ⟨1, by omega⟩)
    let u0 := u ⟨0, by omega⟩
    change F.add (F.add t0 t1) (F.add (F.add (F.neg u0) (F.neg t0)) (F.neg t1)) = F.neg u0
    rw [F.add_assoc t0 t1, ← F.add_assoc t1 (F.add (F.neg u0) (F.neg t0)) (F.neg t1),
        F.add_comm t1 (F.add (F.neg u0) (F.neg t0)), F.add_assoc (F.add (F.neg u0) (F.neg t0)) t1 (F.neg t1),
        f_add_right_neg, f_add_zero, F.add_comm (F.neg u0) (F.neg t0),
        ← F.add_assoc t0 (F.neg t0) (F.neg u0), f_add_right_neg, F.zero_add]
  | 1 =>
    unfold matApply
    rw [finSumF_two]
    change F.add (F.mul yi (matApply F (genusOneJMat F x y) u ⟨0, by omega⟩))
      (F.mul a (matApply F (genusOneJMat F x y) u ⟨1, by omega⟩)) = F.neg (u ⟨1, by omega⟩)
    rw [hJ0, hJ1]
    change F.add (F.mul yi (F.add (F.neg (F.mul a (u ⟨0, by omega⟩))) (F.neg (F.mul b (u ⟨1, by omega⟩)))))
      (F.mul a (F.add (F.mul yi (u ⟨0, by omega⟩)) (F.mul a (u ⟨1, by omega⟩)))) = F.neg (u ⟨1, by omega⟩)
    rw [F.left_distrib, F.left_distrib,
        f_mul_neg, f_mul_neg,
        ← F.mul_assoc yi a, ← F.mul_assoc yi b, ← F.mul_assoc a yi, ← F.mul_assoc a a,
        F.mul_comm yi b, hba, F.mul_comm yi a, f_right_distrib, F.one_mul, f_neg_add]
    let t0 := F.mul (F.mul a yi) (u ⟨0, by omega⟩)
    let t1 := F.mul (F.mul a a) (u ⟨1, by omega⟩)
    let u1 := u ⟨1, by omega⟩
    change F.add (F.add (F.neg t0) (F.add (F.neg u1) (F.neg t1))) (F.add t0 t1) = F.neg u1
    rw [F.add_assoc (F.neg t0), F.add_comm (F.add (F.neg u1) (F.neg t1)) (F.add t0 t1),
        ← F.add_assoc (F.neg t0) (F.add t0 t1), ← F.add_assoc (F.neg t0) t0 t1,
        F.add_left_neg, F.zero_add, F.add_comm t1, F.add_assoc (F.neg u1) (F.neg t1) t1,
        F.add_left_neg, f_add_zero]
  | iv' + 2 => omega

private def stdSympForm1 : IntAltForm 1 where
  mat i j :=
    match i.val, j.val with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0
  diag_zero i := by
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | iv' + 2 => omega
  skew i j := by
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | iv' + 2, _ => omega
    | _, jv' + 2 => omega

private lemma evalAltForm_std1 (F : OrderedField23) (u v : Fin (2 * 1) → F.carrier) :
    evalAltForm F stdSympForm1 u v =
    F.add (F.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩))
          (F.neg (F.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))) := by
  unfold evalAltForm
  rw [finSumF_two, finSumF_two, finSumF_two]
  change F.add
    (F.add (F.mul F.zero (F.mul (u ⟨0, by omega⟩) (v ⟨0, by omega⟩)))
           (F.mul (F.neg (F.add F.zero F.one)) (F.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))))
    (F.add (F.mul (F.add F.zero F.one) (F.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)))
           (F.mul F.zero (F.mul (u ⟨1, by omega⟩) (v ⟨1, by omega⟩)))) = _
  rw [F.zero_add, f_zero_mul, f_zero_mul, F.zero_add, f_add_zero,
      f_neg_mul, F.one_mul, F.one_mul, F.add_comm]

private lemma prove_pillar2 : Pillar2RiemannConditionsAndGenusOne := by
  intro F x y hy
  let J : ComplexStruct F 1 :=
    { J := genusOneJMat F x y
      sq_eq_neg_id := genusOne_sq F x y hy }
  refine ⟨J, rfl, stdSympForm1, ?_, ?_⟩
  · -- First Riemann relation: E1(J u, J v) = E1(u, v)
    intro u v
    rw [evalAltForm_std1, evalAltForm_std1]
    have hyne : y ≠ F.zero := f_ne_zero_of_pos F hy
    have hyy : F.mul y (F.inv y) = F.one := F.mul_inv_cancel y hyne
    let yi := F.inv y
    let a := F.mul x yi
    let b := F.add y (F.mul (F.mul x x) yi)
    have hdet : F.add (F.mul b yi) (F.neg (F.mul a a)) = F.one := by
      have hba : F.mul b yi = F.add F.one (F.mul a a) := by
        change F.mul (F.add y (F.mul (F.mul x x) yi)) yi = F.add F.one (F.mul (F.mul x yi) (F.mul x yi))
        rw [f_right_distrib, hyy]
        congr 1
        rw [F.mul_assoc x x yi, F.mul_assoc x (F.mul x yi) yi,
            F.mul_comm (F.mul x yi) yi, ← F.mul_assoc x yi (F.mul x yi)]
      rw [hba, F.add_assoc, f_add_right_neg, f_add_zero]
    have hJ : ∀ w : Fin (2 * 1) → F.carrier,
        matApply F J.J w ⟨0, by omega⟩ =
          F.add (F.neg (F.mul a (w ⟨0, by omega⟩))) (F.neg (F.mul b (w ⟨1, by omega⟩))) ∧
        matApply F J.J w ⟨1, by omega⟩ =
          F.add (F.mul yi (w ⟨0, by omega⟩)) (F.mul a (w ⟨1, by omega⟩)) := by
      intro w
      constructor
      · unfold matApply; rw [finSumF_two]
        change F.add (F.mul (F.neg a) (w ⟨0, by omega⟩)) (F.mul (F.neg b) (w ⟨1, by omega⟩)) = _
        rw [f_neg_mul, f_neg_mul]
      · unfold matApply; rw [finSumF_two]; rfl
    rcases hJ u with ⟨hu0, hu1⟩
    rcases hJ v with ⟨hv0, hv1⟩
    rw [hu0, hu1, hv0, hv1]
    let u0 := u ⟨0, by omega⟩
    let u1 := u ⟨1, by omega⟩
    let v0 := v ⟨0, by omega⟩
    let v1 := v ⟨1, by omega⟩
    change F.add (F.mul (F.add (F.mul yi u0) (F.mul a u1)) (F.add (F.neg (F.mul a v0)) (F.neg (F.mul b v1))))
      (F.neg (F.mul (F.add (F.neg (F.mul a u0)) (F.neg (F.mul b u1))) (F.add (F.mul yi v0) (F.mul a v1)))) =
      F.add (F.mul u1 v0) (F.neg (F.mul u0 v1))
    -- Expand both products using distributivity
    have hL1 : F.mul (F.add (F.mul yi u0) (F.mul a u1)) (F.add (F.neg (F.mul a v0)) (F.neg (F.mul b v1))) =
        F.add (F.add (F.neg (F.mul (F.mul yi a) (F.mul u0 v0)))
                     (F.neg (F.mul (F.mul yi b) (F.mul u0 v1))))
              (F.add (F.neg (F.mul (F.mul a a) (F.mul u1 v0)))
                     (F.neg (F.mul (F.mul a b) (F.mul u1 v1)))) := by
      rw [f_right_distrib, F.left_distrib, F.left_distrib,
          f_mul_neg, f_mul_neg, f_mul_neg, f_mul_neg,
          f_mul4 F yi u0 a v0, f_mul4 F yi u0 b v1, f_mul4 F a u1 a v0, f_mul4 F a u1 b v1]
    have hL2 : F.neg (F.mul (F.add (F.neg (F.mul a u0)) (F.neg (F.mul b u1)))
                            (F.add (F.mul yi v0) (F.mul a v1))) =
        F.add (F.add (F.mul (F.mul yi a) (F.mul u0 v0))
                     (F.mul (F.mul a a) (F.mul u0 v1)))
              (F.add (F.mul (F.mul yi b) (F.mul u1 v0))
                     (F.mul (F.mul a b) (F.mul u1 v1))) := by
      rw [f_right_distrib, F.left_distrib, F.left_distrib,
          f_neg_mul, f_neg_mul, f_neg_mul, f_neg_mul,
          f_neg_add, f_neg_add, f_neg_add, f_neg_neg, f_neg_neg, f_neg_neg, f_neg_neg,
          f_mul4 F a u0 yi v0, f_mul4 F a u0 a v1, f_mul4 F b u1 yi v0, f_mul4 F b u1 a v1,
          F.mul_comm a yi, F.mul_comm b yi, F.mul_comm b a]
    rw [hL1, hL2]
    have hcoeff1 : F.add (F.neg (F.mul (F.mul a a) (F.mul u1 v0)))
                         (F.mul (F.mul yi b) (F.mul u1 v0)) = F.mul u1 v0 := by
      rw [F.add_comm, F.mul_comm yi b, ← f_neg_mul, ← f_right_distrib, hdet, F.one_mul]
    have hcoeff2 : F.add (F.neg (F.mul (F.mul yi b) (F.mul u0 v1)))
                         (F.mul (F.mul a a) (F.mul u0 v1)) = F.neg (F.mul u0 v1) := by
      rw [F.mul_comm yi b, ← f_neg_mul, ← f_right_distrib]
      have hnegdet : F.add (F.neg (F.mul b yi)) (F.mul a a) = F.neg F.one := by
        rw [← hdet, f_neg_add, f_neg_neg]
      rw [hnegdet, f_neg_mul, F.one_mul]
    let p00 := F.mul (F.mul yi a) (F.mul u0 v0)
    let p01a := F.neg (F.mul (F.mul yi b) (F.mul u0 v1))
    let p01b := F.mul (F.mul a a) (F.mul u0 v1)
    let p10a := F.neg (F.mul (F.mul a a) (F.mul u1 v0))
    let p10b := F.mul (F.mul yi b) (F.mul u1 v0)
    let p11 := F.mul (F.mul a b) (F.mul u1 v1)
    change F.add (F.add (F.add (F.neg p00) p01a) (F.add p10a (F.neg p11)))
                 (F.add (F.add p00 p01b) (F.add p10b p11)) =
      F.add (F.mul u1 v0) (F.neg (F.mul u0 v1))
    have hstep1 : F.add (F.add (F.neg p00) p01a) (F.add p00 p01b) = F.add p01a p01b := by
      rw [F.add_assoc (F.neg p00) p01a, F.add_comm p01a (F.add p00 p01b),
          ← F.add_assoc (F.neg p00), ← F.add_assoc (F.neg p00) p00 p01b,
          F.add_left_neg, F.zero_add, F.add_comm]
    have hstep2 : F.add (F.add p10a (F.neg p11)) (F.add p10b p11) = F.add p10a p10b := by
      rw [F.add_assoc p10a (F.neg p11), F.add_comm p10b p11,
          ← F.add_assoc (F.neg p11) p11 p10b, F.add_left_neg, F.zero_add]
    have hrearr : ∀ w1 w2 w3 w4 : F.carrier,
        F.add (F.add w1 w2) (F.add w3 w4) = F.add (F.add w1 w3) (F.add w2 w4) := by
      intro w1 w2 w3 w4
      rw [F.add_assoc w1 w2, ← F.add_assoc w2 w3 w4, F.add_comm w2 w3,
          F.add_assoc w3 w2 w4, ← F.add_assoc w1 w3]
    rw [hrearr, hstep1, hstep2, hcoeff1, hcoeff2, F.add_comm]
  · -- Second Riemann relation: E1(J u, u) = yi*(u0 + x*u1)^2 + y*u1^2 > 0
    intro u ⟨i, hi⟩
    rw [evalAltForm_std1]
    have hyne : y ≠ F.zero := f_ne_zero_of_pos F hy
    have hyi_pos : F.lt F.zero (F.inv y) := f_inv_pos F hy
    let yi := F.inv y
    let u0 := u ⟨0, by omega⟩
    let u1 := u ⟨1, by omega⟩
    have hJ0 : matApply F J.J u ⟨0, by omega⟩ =
        F.add (F.neg (F.mul (F.mul x yi) u0)) (F.neg (F.mul (F.add y (F.mul (F.mul x x) yi)) u1)) := by
      unfold matApply; rw [finSumF_two]
      change F.add (F.mul (F.neg (F.mul x yi)) u0)
        (F.mul (F.neg (F.add y (F.mul (F.mul x x) yi))) u1) = _
      rw [f_neg_mul, f_neg_mul]
    have hJ1 : matApply F J.J u ⟨1, by omega⟩ =
        F.add (F.mul yi u0) (F.mul (F.mul x yi) u1) := by
      unfold matApply; rw [finSumF_two]; rfl
    rw [hJ0, hJ1]
    have hquad : F.add (F.mul (F.add (F.mul yi u0) (F.mul (F.mul x yi) u1)) u0)
          (F.neg (F.mul (F.add (F.neg (F.mul (F.mul x yi) u0))
                               (F.neg (F.mul (F.add y (F.mul (F.mul x x) yi)) u1))) u1)) =
        F.add (F.mul yi (F.mul (F.add u0 (F.mul x u1)) (F.add u0 (F.mul x u1))))
              (F.mul y (F.mul u1 u1)) := by
      rw [f_right_distrib, f_right_distrib, f_neg_mul, f_neg_mul, f_neg_add, f_neg_neg, f_neg_neg,
          f_right_distrib F y (F.mul (F.mul x x) yi) u1, f_right_distrib F (F.mul y u1)]
      have hexp : F.mul yi (F.mul (F.add u0 (F.mul x u1)) (F.add u0 (F.mul x u1))) =
          F.add (F.add (F.mul (F.mul yi u0) u0) (F.mul (F.mul (F.mul x yi) u1) u0))
                (F.add (F.mul (F.mul (F.mul x yi) u0) u1)
                       (F.mul (F.mul (F.mul (F.mul x x) yi) u1) u1)) := by
        rw [f_right_distrib, F.left_distrib u0, F.left_distrib (F.mul x u1),
            F.left_distrib yi, F.left_distrib yi, F.left_distrib yi]
        congr 1 <;> congr 1
        · rw [← F.mul_assoc]
        · rw [F.mul_comm u0 (F.mul x u1), ← F.mul_assoc yi (F.mul x u1) u0,
              ← F.mul_assoc yi x u1, F.mul_comm yi x]
        · rw [← F.mul_assoc yi (F.mul x u1) u0, ← F.mul_assoc yi x u1, F.mul_comm yi x,
              F.mul_assoc (F.mul x yi) u1 u0, F.mul_comm u1 u0, ← F.mul_assoc (F.mul x yi) u0 u1]
        · rw [← F.mul_assoc yi (F.mul x u1), ← F.mul_assoc yi x u1, F.mul_comm yi x,
              F.mul_assoc (F.mul x yi) u1 (F.mul x u1), F.mul_comm u1 (F.mul x u1),
              ← F.mul_assoc (F.mul x yi) (F.mul x u1) u1, ← F.mul_assoc (F.mul x yi) x u1,
              F.mul_comm (F.mul x yi) x, ← F.mul_assoc x x yi]
      rw [hexp, F.mul_assoc y u1 u1]
      let t1 := F.mul (F.mul yi u0) u0
      let t2 := F.mul (F.mul (F.mul x yi) u1) u0
      let t3 := F.mul (F.mul (F.mul x yi) u0) u1
      let t4 := F.mul (F.mul (F.mul (F.mul x x) yi) u1) u1
      let t5 := F.mul y (F.mul u1 u1)
      change F.add (F.add t1 t2) (F.add t3 (F.add t5 t4)) =
             F.add (F.add (F.add t1 t2) (F.add t3 t4)) t5
      rw [F.add_comm t5 t4, ← F.add_assoc t3 t4 t5, ← F.add_assoc (F.add t1 t2) (F.add t3 t4) t5]
    rw [hquad]
    rcases F.lt_trichotomy F.zero u1 with hu1p | hu1z | hu1n
    · have h2pos : F.lt F.zero (F.mul y (F.mul u1 u1)) := F.mul_pos y _ hy (F.mul_pos u1 u1 hu1p hu1p)
      rcases f_sq_nonneg F (F.add u0 (F.mul x u1)) with h1p | h1z
      · exact f_add_pos F (F.mul_pos yi _ hyi_pos h1p) h2pos
      · rw [h1z, f_mul_zero, F.zero_add]; exact h2pos
    · have hu1_eq : u1 = F.zero := hu1z.symm
      have hu0_ne : u0 ≠ F.zero := by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact hi
        | 1 => exact absurd hu1_eq hi
        | iv' + 2 => omega
      rw [hu1_eq, f_mul_zero, f_add_zero, f_mul_zero, f_mul_zero, f_add_zero]
      exact F.mul_pos yi _ hyi_pos (f_sq_pos F hu0_ne)
    · have h2pos : F.lt F.zero (F.mul y (F.mul u1 u1)) :=
        F.mul_pos y _ hy (f_sq_pos F (fun h => by rw [h] at hu1n; exact F.lt_irrefl F.zero hu1n))
      rcases f_sq_nonneg F (F.add u0 (F.mul x u1)) with h1p | h1z
      · exact f_add_pos F (F.mul_pos yi _ hyi_pos h1p) h2pos
      · rw [h1z, f_mul_zero, F.zero_add]; exact h2pos

/-! ### Section 4: Pillar 3 Proof (`{1, sqrt(2), sqrt(3), sqrt(6)}` Linear Independence) -/

private lemma int_mul_coeff (c d x y : Int) : (c * x) * (d * y) = (c * d) * (x * y) := by
  rw [Int.mul_assoc, ← Int.mul_assoc x d y, Int.mul_comm x d, Int.mul_assoc d x y, ← Int.mul_assoc]

private lemma int_sq_even (x : Int) (h : (x * x) % 2 = 0) : x % 2 = 0 := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · exact h0
  · exfalso
    let k := x / 2
    have hx1 : x = 2 * k + 1 := by omega
    have hsq : x * x = 2 * (2 * (k * k) + 2 * k) + 1 := by
      rw [hx1, Int.add_mul, Int.mul_add, Int.mul_add, int_mul_coeff 2 2 k k]
      omega
    omega

private lemma sqrt2_irr_aux : ∀ n : Nat, ∀ p q : Int,
    p.natAbs + q.natAbs ≤ n → p * p = 2 * (q * q) → p = 0 ∧ q = 0 := by
  intro n
  induction n with
  | zero =>
    intro p q hle _
    omega
  | succ n ih =>
    intro p q hle heq
    if hp0 : p = 0 then
      subst hp0
      have hq0 : q * q = 0 := by omega
      have hq : q = 0 := by
        cases Int.mul_eq_zero.mp hq0 with
        | inl h => exact h
        | inr h => exact h
      exact ⟨rfl, hq⟩
    else
      have hp_even : p % 2 = 0 := int_sq_even p (by omega)
      let p' := p / 2
      have hp_eq : p = 2 * p' := by omega
      have hq_sq : q * q = 2 * (p' * p') := by
        rw [hp_eq] at heq
        have h1 : (2 * p') * (2 * p') = 4 * (p' * p') := int_mul_coeff 2 2 p' p'
        omega
      have hq_even : q % 2 = 0 := int_sq_even q (by omega)
      let q' := q / 2
      have hq_eq : q = 2 * q' := by omega
      have hrec : p' * p' = 2 * (q' * q') := by
        rw [hq_eq] at hq_sq
        have h1 : (2 * q') * (2 * q') = 4 * (q' * q') := int_mul_coeff 2 2 q' q'
        omega
      have hlt : p'.natAbs + q'.natAbs ≤ n := by omega
      rcases ih p' q' hlt hrec with ⟨hp', hq'⟩
      omega

private lemma sqrt6_irr_aux : ∀ n : Nat, ∀ p q : Int,
    p.natAbs + q.natAbs ≤ n → p * p = 6 * (q * q) → p = 0 ∧ q = 0 := by
  intro n
  induction n with
  | zero =>
    intro p q hle _
    omega
  | succ n ih =>
    intro p q hle heq
    if hp0 : p = 0 then
      subst hp0
      have hq0 : q * q = 0 := by omega
      have hq : q = 0 := by
        cases Int.mul_eq_zero.mp hq0 with
        | inl h => exact h
        | inr h => exact h
      exact ⟨rfl, hq⟩
    else
      have hp_even : p % 2 = 0 := int_sq_even p (by omega)
      let p' := p / 2
      have hp_eq : p = 2 * p' := by omega
      have hq_sq : 3 * (q * q) = 2 * (p' * p') := by
        rw [hp_eq] at heq
        have h1 : (2 * p') * (2 * p') = 4 * (p' * p') := int_mul_coeff 2 2 p' p'
        omega
      have hq_even : q % 2 = 0 := int_sq_even q (by omega)
      let q' := q / 2
      have hq_eq : q = 2 * q' := by omega
      have hrec : p' * p' = 6 * (q' * q') := by
        rw [hq_eq] at hq_sq
        have h1 : (2 * q') * (2 * q') = 4 * (q' * q') := int_mul_coeff 2 2 q' q'
        omega
      have hlt : p'.natAbs + q'.natAbs ≤ n := by omega
      rcases ih p' q' hlt hrec with ⟨hp', hq'⟩
      omega

private lemma lin_indep_sqrt2 (F : OrderedField23) (a b : Int)
    (h : F.add (ofIntF F a) (F.mul (ofIntF F b) F.alpha) = F.zero) :
    a = 0 ∧ b = 0 := by
  have heq : ofIntF F a = F.neg (F.mul (ofIntF F b) F.alpha) := by
    rw [F.add_comm] at h
    exact f_neg_unique F h
  have hsq : F.mul (ofIntF F a) (ofIntF F a) =
      F.mul (F.neg (F.mul (ofIntF F b) F.alpha)) (F.neg (F.mul (ofIntF F b) F.alpha)) := by
    rw [heq]
  rw [f_neg_mul_neg, F.mul_assoc (ofIntF F b) F.alpha,
      ← F.mul_assoc F.alpha (ofIntF F b) F.alpha, F.mul_comm F.alpha (ofIntF F b),
      F.mul_assoc (ofIntF F b) F.alpha F.alpha, F.alpha_sq,
      ← F.mul_assoc (ofIntF F b) (ofIntF F b), F.mul_comm _ (F.add F.one F.one)] at hsq
  have h2 : F.add F.one F.one = ofIntF F 2 := (ofIntF_two F).symm
  rw [h2, ← ofIntF_mul, ← ofIntF_mul, ← ofIntF_mul] at hsq
  have hint : a * a = 2 * (b * b) := ofIntF_inj F hsq
  exact sqrt2_irr_aux (a.natAbs + b.natAbs) a b (Nat.le_refl _) hint

private lemma mod3_both_zero (x y : Int)
    (h1 : (x * x + 2 * (y * y)) % 3 = 0) (h2 : (x * y) % 3 = 0) :
    x % 3 = 0 ∧ y % 3 = 0 := by
  have hsq_mod : ∀ z : Int, (z * z) % 3 = ((z % 3) * (z % 3)) % 3 := by
    intro z
    let q := z / 3
    let r := z % 3
    have hz : z = 3 * q + r := by omega
    have hexp : z * z = 3 * (3 * (q * q) + 2 * (q * r)) + r * r := by
      conv => lhs; rw [hz]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, int_mul_coeff 3 3 q q,
          Int.mul_assoc 3 q r, Int.mul_comm r (3 * q), Int.mul_assoc 3 q r]
      omega
    rw [hexp]
    change (3 * (3 * (q * q) + 2 * (q * r)) + r * r) % 3 = (r * r) % 3
    omega
  have hmul_mod : (x * y) % 3 = ((x % 3) * (y % 3)) % 3 := by
    let qx := x / 3
    let rx := x % 3
    let qy := y / 3
    let ry := y % 3
    have hx : x = 3 * qx + rx := by omega
    have hy : y = 3 * qy + ry := by omega
    have hexp : x * y = 3 * (3 * (qx * qy) + qx * ry + qy * rx) + rx * ry := by
      conv => lhs; rw [hx, hy]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, int_mul_coeff 3 3 qx qy,
          Int.mul_assoc 3 qx ry, Int.mul_comm rx (3 * qy), Int.mul_assoc 3 qy rx]
      omega
    rw [hexp]
    change (3 * (3 * (qx * qy) + qx * ry + qy * rx) + rx * ry) % 3 = (rx * ry) % 3
    omega
  have h1' : ((x % 3) * (x % 3) + 2 * ((y % 3) * (y % 3))) % 3 = 0 := by
    have hx2 := hsq_mod x
    have hy2 := hsq_mod y
    omega
  have h2' : ((x % 3) * (y % 3)) % 3 = 0 := by omega
  have hxr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hyr : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hxr with hx0 | hx1 | hx2 <;> rcases hyr with hy0 | hy1 | hy2
  · exact ⟨hx0, hy0⟩
  · rw [hx0, hy1] at h1'; omega
  · rw [hx0, hy2] at h1'; omega
  · rw [hx1, hy0] at h1'; omega
  · rw [hx1, hy1] at h2'; omega
  · rw [hx1, hy2] at h2'; omega
  · rw [hx2, hy0] at h1'; omega
  · rw [hx2, hy1] at h2'; omega
  · rw [hx2, hy2] at h2'; omega

private lemma lin_indep_sqrt23_aux (F : OrderedField23) :
    ∀ n : Nat, ∀ c0 c1 c2 c3 : Int,
      c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs ≤ n →
      F.add (F.add (F.add (ofIntF F c0) (F.mul (ofIntF F c1) F.alpha))
        (F.mul (ofIntF F c2) F.beta))
        (F.mul (ofIntF F c3) (F.mul F.alpha F.beta)) = F.zero →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  intro n
  induction n with
  | zero =>
    intro c0 c1 c2 c3 hle _
    omega
  | succ n ih =>
    intro c0 c1 c2 c3 hle heq
    -- Group as (c0 + c1*alpha) + (c2 + c3*alpha)*beta = 0
    let A := F.add (ofIntF F c0) (F.mul (ofIntF F c1) F.alpha)
    let B := F.add (ofIntF F c2) (F.mul (ofIntF F c3) F.alpha)
    have hAB : F.add A (F.mul B F.beta) = F.zero := by
      change F.add (F.add (ofIntF F c0) (F.mul (ofIntF F c1) F.alpha))
        (F.mul (F.add (ofIntF F c2) (F.mul (ofIntF F c3) F.alpha)) F.beta) = F.zero
      rw [f_right_distrib, F.mul_assoc (ofIntF F c3) F.alpha F.beta, ← F.add_assoc]
      exact heq
    have hAeq : A = F.neg (F.mul B F.beta) := by
      rw [F.add_comm] at hAB
      exact f_neg_unique F hAB
    have hsq : F.mul A A = F.mul (F.mul B B) (F.mul F.beta F.beta) := by
      conv => lhs; rw [hAeq]
      rw [f_neg_mul_neg, F.mul_assoc B F.beta, ← F.mul_assoc F.beta B F.beta,
          F.mul_comm F.beta B, F.mul_assoc B F.beta F.beta, ← F.mul_assoc B B]
    have hsq_expand : ∀ p q : Int,
        F.mul (F.add (ofIntF F p) (F.mul (ofIntF F q) F.alpha))
              (F.add (ofIntF F p) (F.mul (ofIntF F q) F.alpha)) =
        F.add (ofIntF F (p * p + 2 * (q * q))) (F.mul (ofIntF F (2 * (p * q))) F.alpha) := by
      intro p q
      rw [f_right_distrib, F.left_distrib, F.left_distrib]
      have h2 : F.add F.one F.one = ofIntF F 2 := (ofIntF_two F).symm
      have ht1 : F.mul (ofIntF F p) (ofIntF F p) = ofIntF F (p * p) := (ofIntF_mul F p p).symm
      have ht2 : F.mul (F.mul (ofIntF F q) F.alpha) (F.mul (ofIntF F q) F.alpha) =
          ofIntF F (2 * (q * q)) := by
        rw [F.mul_assoc (ofIntF F q) F.alpha, ← F.mul_assoc F.alpha (ofIntF F q) F.alpha,
            F.mul_comm F.alpha (ofIntF F q), F.mul_assoc (ofIntF F q) F.alpha F.alpha,
            F.alpha_sq, ← F.mul_assoc (ofIntF F q) (ofIntF F q), F.mul_comm _ (F.add F.one F.one),
            h2, ← ofIntF_mul, ← ofIntF_mul]
      have ht3 : F.mul (ofIntF F p) (F.mul (ofIntF F q) F.alpha) =
          F.mul (ofIntF F (p * q)) F.alpha := by
        rw [← F.mul_assoc, ← ofIntF_mul]
      have ht4 : F.mul (F.mul (ofIntF F q) F.alpha) (ofIntF F p) =
          F.mul (ofIntF F (p * q)) F.alpha := by
        rw [F.mul_comm _ (ofIntF F p), ht3]
      rw [ht1, ht2, ht3, ht4]
      have hcross : F.add (F.mul (ofIntF F (p * q)) F.alpha) (F.mul (ofIntF F (p * q)) F.alpha) =
          F.mul (ofIntF F (2 * (p * q))) F.alpha := by
        rw [← f_right_distrib, ← ofIntF_add]
        have h2pq : p * q + p * q = 2 * (p * q) := by omega
        rw [h2pq]
      have hre4 : ∀ w1 w2 w3 w4 : F.carrier,
          F.add (F.add w1 w2) (F.add w3 w4) = F.add (F.add w1 w4) (F.add w2 w3) := by
        intro w1 w2 w3 w4
        rw [F.add_assoc w1 w2, F.add_comm w3 w4, ← F.add_assoc w2 w4 w3,
            F.add_comm w2 w4, F.add_assoc w4 w2 w3, ← F.add_assoc w1 w4]
      rw [hre4, hcross, ← ofIntF_add]
    have h3 : F.add (F.add F.one F.one) F.one = ofIntF F 3 := (ofIntF_three F).symm
    rw [hsq_expand c0 c1, hsq_expand c2 c3, F.beta_sq, h3, f_right_distrib,
        ← ofIntF_mul, F.mul_comm (F.mul _ F.alpha) (ofIntF F 3),
        ← F.mul_assoc (ofIntF F 3), ← ofIntF_mul] at hsq
    have hzero : F.add (ofIntF F ((c0 * c0 + 2 * (c1 * c1)) - (c2 * c2 + 2 * (c3 * c3)) * 3))
        (F.mul (ofIntF F (2 * (c0 * c1) - 3 * (2 * (c2 * c3)))) F.alpha) = F.zero := by
      have hsub : F.add
          (F.add (ofIntF F (c0 * c0 + 2 * (c1 * c1))) (F.mul (ofIntF F (2 * (c0 * c1))) F.alpha))
          (F.neg (F.add (ofIntF F ((c2 * c2 + 2 * (c3 * c3)) * 3))
            (F.mul (ofIntF F (3 * (2 * (c2 * c3)))) F.alpha))) = F.zero := by
        rw [hsq, f_add_right_neg]
      rw [f_neg_add, ← f_neg_mul] at hsub
      have hre : ∀ w1 w2 w3 w4 : F.carrier,
          F.add (F.add w1 w2) (F.add w3 w4) = F.add (F.add w1 w3) (F.add w2 w4) := by
        intro w1 w2 w3 w4
        rw [F.add_assoc w1 w2, ← F.add_assoc w2 w3 w4, F.add_comm w2 w3,
            F.add_assoc w3 w2 w4, ← F.add_assoc w1 w3]
      rw [hre, ← ofIntF_neg, ← ofIntF_neg, ← ofIntF_add, ← f_right_distrib, ← ofIntF_add] at hsub
      exact hsub
    rcases lin_indep_sqrt2 F _ _ hzero with ⟨heq1, heq2⟩
    have hm01 : c0 % 3 = 0 ∧ c1 % 3 = 0 := mod3_both_zero c0 c1 (by omega) (by omega)
    let c0' := c0 / 3
    let c1' := c1 / 3
    have hc0 : c0 = 3 * c0' := by omega
    have hc1 : c1 = 3 * c1' := by omega
    have h23_1 : (c2 * c2 + 2 * (c3 * c3)) % 3 = 0 := by
      rw [hc0, hc1] at heq1
      have ha0 : (3 * c0') * (3 * c0') = 9 * (c0' * c0') := int_mul_coeff 3 3 c0' c0'
      have ha1 : (3 * c1') * (3 * c1') = 9 * (c1' * c1') := int_mul_coeff 3 3 c1' c1'
      omega
    have h23_2 : (c2 * c3) % 3 = 0 := by
      rw [hc0, hc1] at heq2
      have ha01 : (3 * c0') * (3 * c1') = 9 * (c0' * c1') := int_mul_coeff 3 3 c0' c1'
      omega
    have hm23 : c2 % 3 = 0 ∧ c3 % 3 = 0 := mod3_both_zero c2 c3 h23_1 h23_2
    let c2' := c2 / 3
    let c3' := c3 / 3
    have hc2 : c2 = 3 * c2' := by omega
    have hc3 : c3 = 3 * c3' := by omega
    if hall0 : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 then
      exact hall0
    else
      have hscaled : F.mul (ofIntF F 3)
          (F.add (F.add (F.add (ofIntF F c0') (F.mul (ofIntF F c1') F.alpha))
            (F.mul (ofIntF F c2') F.beta))
            (F.mul (ofIntF F c3') (F.mul F.alpha F.beta))) = F.zero := by
        rw [F.left_distrib, F.left_distrib, F.left_distrib,
            ← F.mul_assoc (ofIntF F 3), ← F.mul_assoc (ofIntF F 3), ← F.mul_assoc (ofIntF F 3),
            ← ofIntF_mul, ← ofIntF_mul, ← ofIntF_mul, ← ofIntF_mul,
            ← hc0, ← hc1, ← hc2, ← hc3]
        exact heq
      have h3ne : ofIntF F 3 ≠ F.zero := f_ne_zero_of_pos F (ofNatF_pos F 2)
      have heq' := f_mul_eq_zero_of_ne_left F h3ne hscaled
      have hlt : c0'.natAbs + c1'.natAbs + c2'.natAbs + c3'.natAbs ≤ n := by omega
      rcases ih c0' c1' c2' c3' hlt heq' with ⟨h0', h1', h2', h3'⟩
      omega

private theorem prove_pillar3 : Pillar3LinearIndependenceSqrt23 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q h; exact sqrt2_irr_aux (p.natAbs + q.natAbs) p q (Nat.le_refl _) h
  · intro p q h; exact sqrt6_irr_aux (p.natAbs + q.natAbs) p q (Nat.le_refl _) h
  · intro F c0 c1 c2 c3 h
    exact lin_indep_sqrt23_aux F (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs) c0 c1 c2 c3
      (Nat.le_refl _) h

/-! ### Section 5: Pillar 4 Proof (Non-Projective 2D Complex Torus `T_0` & Stack `B T_0`) -/

private lemma finSumF_four (F : OrderedField23) (f : Fin 4 → F.carrier) :
    finSumF F 4 f =
    F.add (F.add (F.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩) := by
  unfold finSumF finSumF finSumF finSumF finSumF
  rw [F.zero_add]

private lemma nonProjJ0_sq (F : OrderedField23) (u : Fin (2 * 2) → F.carrier) (i : Fin (2 * 2)) :
    matApply F (nonProjJMat F) (matApply F (nonProjJMat F) u) i = F.neg (u i) := by
  let two := F.add F.one F.one
  let ab := F.mul F.alpha F.beta
  let d := F.inv ab
  have hab_pos : F.lt F.zero ab := F.mul_pos F.alpha F.beta F.alpha_pos F.beta_pos
  have hab_ne : ab ≠ F.zero := f_ne_zero_of_pos F hab_pos
  have hab_d : F.mul ab d = F.one := F.mul_inv_cancel ab hab_ne
  have htwo_neg_one : F.add (F.neg two) F.one = F.neg F.one := by
    change F.add (F.neg (F.add F.one F.one)) F.one = F.neg F.one
    rw [f_neg_add, F.add_assoc, F.add_left_neg, f_add_zero]
  have h1_neg_two : F.add F.one (F.neg two) = F.neg F.one := by
    rw [F.add_comm, htwo_neg_one]
  have hneg2u : ∀ w : F.carrier, F.add (F.neg (F.mul two w)) w = F.neg w := by
    intro w
    have h1 : F.add (F.neg (F.mul two w)) w = F.add (F.mul (F.neg two) w) (F.mul F.one w) := by
      rw [f_neg_mul, F.one_mul]
    rw [h1, ← f_right_distrib, htwo_neg_one, f_neg_mul, F.one_mul]
  have h1neg2u : ∀ w : F.carrier, F.add w (F.neg (F.mul two w)) = F.neg w := by
    intro w
    rw [F.add_comm, hneg2u w]
  have hJ : ∀ w : Fin (2 * 2) → F.carrier,
      matApply F (nonProjJMat F) w ⟨0, by omega⟩ =
        F.add (F.neg (F.mul two (w ⟨2, by omega⟩))) (F.neg (F.mul F.alpha (w ⟨3, by omega⟩))) ∧
      matApply F (nonProjJMat F) w ⟨1, by omega⟩ =
        F.add (F.neg (F.mul F.beta (w ⟨2, by omega⟩))) (F.neg (F.mul ab (w ⟨3, by omega⟩))) ∧
      matApply F (nonProjJMat F) w ⟨2, by omega⟩ =
        F.add (w ⟨0, by omega⟩) (F.neg (F.mul (F.mul F.alpha d) (w ⟨1, by omega⟩))) ∧
      matApply F (nonProjJMat F) w ⟨3, by omega⟩ =
        F.add (F.neg (F.mul (F.mul F.beta d) (w ⟨0, by omega⟩))) (F.mul (F.mul two d) (w ⟨1, by omega⟩)) := by
    intro w
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold matApply; rw [finSumF_four])
    · change F.add (F.add (F.add (F.mul F.zero (w ⟨0, by omega⟩)) (F.mul F.zero (w ⟨1, by omega⟩)))
        (F.mul (F.neg two) (w ⟨2, by omega⟩))) (F.mul (F.neg F.alpha) (w ⟨3, by omega⟩)) = _
      rw [f_zero_mul, f_zero_mul, F.zero_add, F.zero_add, f_neg_mul, f_neg_mul]
    · change F.add (F.add (F.add (F.mul F.zero (w ⟨0, by omega⟩)) (F.mul F.zero (w ⟨1, by omega⟩)))
        (F.mul (F.neg F.beta) (w ⟨2, by omega⟩))) (F.mul (F.neg ab) (w ⟨3, by omega⟩)) = _
      rw [f_zero_mul, f_zero_mul, F.zero_add, F.zero_add, f_neg_mul, f_neg_mul]
    · change F.add (F.add (F.add (F.mul F.one (w ⟨0, by omega⟩)) (F.mul (F.neg (F.mul F.alpha d)) (w ⟨1, by omega⟩)))
        (F.mul F.zero (w ⟨2, by omega⟩))) (F.mul F.zero (w ⟨3, by omega⟩)) = _
      rw [F.one_mul, f_zero_mul, f_zero_mul, f_add_zero, f_add_zero, f_neg_mul]
    · change F.add (F.add (F.add (F.mul (F.neg (F.mul F.beta d)) (w ⟨0, by omega⟩)) (F.mul (F.mul two d) (w ⟨1, by omega⟩)))
        (F.mul F.zero (w ⟨2, by omega⟩))) (F.mul F.zero (w ⟨3, by omega⟩)) = _
      rw [f_zero_mul, f_zero_mul, f_add_zero, f_add_zero, f_neg_mul]
  rcases hJ u with ⟨hu0, hu1, hu2, hu3⟩
  rcases hJ (matApply F (nonProjJMat F) u) with ⟨h0, h1, h2, h3⟩
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
    rw [h0, hu2, hu3]
    rw [F.left_distrib two, F.left_distrib F.alpha,
        f_mul_neg, f_mul_neg, f_neg_add, f_neg_add, f_neg_neg, f_neg_neg,
        ← F.mul_assoc two (F.mul F.alpha d), ← F.mul_assoc F.alpha (F.mul F.beta d),
        ← F.mul_assoc F.alpha (F.mul two d), ← F.mul_assoc F.alpha F.beta d, hab_d, F.one_mul]
    have hcomm : F.mul two (F.mul F.alpha d) = F.mul F.alpha (F.mul two d) := by
      rw [← F.mul_assoc two F.alpha d, F.mul_comm two F.alpha, F.mul_assoc F.alpha two d]
    rw [hcomm]
    let u0 := u ⟨0, by omega⟩
    let c := F.mul (F.mul F.alpha (F.mul two d)) (u ⟨1, by omega⟩)
    change F.add (F.add (F.neg (F.mul two u0)) c) (F.add u0 (F.neg c)) = F.neg u0
    rw [F.add_assoc (F.neg (F.mul two u0)) c, F.add_comm u0 (F.neg c),
        ← F.add_assoc c (F.neg c) u0, f_add_right_neg, F.zero_add, hneg2u u0]
  | 1 =>
    rw [h1, hu2, hu3]
    rw [F.left_distrib F.beta, F.left_distrib ab,
        f_mul_neg, f_mul_neg, f_neg_add, f_neg_add, f_neg_neg, f_neg_neg,
        ← F.mul_assoc F.beta (F.mul F.alpha d), ← F.mul_assoc ab (F.mul F.beta d),
        ← F.mul_assoc ab (F.mul two d)]
    have hba : F.mul F.beta (F.mul F.alpha d) = F.one := by
      rw [← F.mul_assoc F.beta F.alpha d, F.mul_comm F.beta F.alpha]; exact hab_d
    have hbd : F.mul ab (F.mul F.beta d) = F.beta := by
      rw [F.mul_comm F.beta d, ← F.mul_assoc ab d F.beta, hab_d, F.one_mul]
    have h2d : F.mul ab (F.mul two d) = two := by
      rw [F.mul_comm two d, ← F.mul_assoc ab d two, hab_d, F.one_mul]
    rw [hba, hbd, h2d, F.one_mul]
    let b0 := F.mul F.beta (u ⟨0, by omega⟩)
    let u1 := u ⟨1, by omega⟩
    change F.add (F.add (F.neg b0) u1) (F.add b0 (F.neg (F.mul two u1))) = F.neg u1
    rw [F.add_assoc (F.neg b0) u1, ← F.add_assoc u1 b0, F.add_comm u1 b0,
        ← F.add_assoc (F.neg b0) (F.add b0 u1), ← F.add_assoc (F.neg b0) b0 u1,
        F.add_left_neg, F.zero_add, h1neg2u u1]
  | 2 =>
    rw [h2, hu0, hu1]
    rw [F.left_distrib (F.mul F.alpha d), f_mul_neg, f_mul_neg,
        f_neg_add, f_neg_neg, f_neg_neg,
        ← F.mul_assoc (F.mul F.alpha d) F.beta, ← F.mul_assoc (F.mul F.alpha d) ab]
    have hab1 : F.mul (F.mul F.alpha d) F.beta = F.one := by
      rw [F.mul_comm F.alpha d, F.mul_assoc d F.alpha F.beta, F.mul_comm d ab]; exact hab_d
    have hab2 : F.mul (F.mul F.alpha d) ab = F.alpha := by
      rw [F.mul_assoc F.alpha d ab, F.mul_comm d ab, hab_d, f_mul_one]
    rw [hab1, hab2, F.one_mul]
    let u2 := u ⟨2, by omega⟩
    let a3 := F.mul F.alpha (u ⟨3, by omega⟩)
    change F.add (F.add (F.neg (F.mul two u2)) (F.neg a3)) (F.add u2 a3) = F.neg u2
    rw [F.add_assoc (F.neg (F.mul two u2)) (F.neg a3), F.add_comm u2 a3,
        ← F.add_assoc (F.neg a3) a3 u2, F.add_left_neg, F.zero_add, hneg2u u2]
  | 3 =>
    rw [h3, hu0, hu1]
    rw [F.left_distrib (F.mul F.beta d), F.left_distrib (F.mul two d),
        f_mul_neg, f_mul_neg, f_mul_neg, f_mul_neg, f_neg_add, f_neg_neg, f_neg_neg,
        ← F.mul_assoc (F.mul F.beta d) two, ← F.mul_assoc (F.mul F.beta d) F.alpha,
        ← F.mul_assoc (F.mul two d) F.beta, ← F.mul_assoc (F.mul two d) ab]
    have hcomm : F.mul (F.mul F.beta d) two = F.mul (F.mul two d) F.beta := by
      rw [F.mul_comm F.beta d, F.mul_assoc d F.beta two, F.mul_comm F.beta two,
          ← F.mul_assoc d two F.beta, F.mul_comm d two]
    have hab1 : F.mul (F.mul F.beta d) F.alpha = F.one := by
      rw [F.mul_comm F.beta d, F.mul_assoc d F.beta F.alpha, F.mul_comm F.beta F.alpha,
          F.mul_comm d ab]; exact hab_d
    have hab2 : F.mul (F.mul two d) ab = two := by
      rw [F.mul_assoc two d ab, F.mul_comm d ab, hab_d, f_mul_one]
    rw [hcomm, hab1, hab2, F.one_mul]
    let c2 := F.mul (F.mul (F.mul two d) F.beta) (u ⟨2, by omega⟩)
    let u3 := u ⟨3, by omega⟩
    change F.add (F.add c2 u3) (F.add (F.neg c2) (F.neg (F.mul two u3))) = F.neg u3
    rw [F.add_assoc c2 u3, ← F.add_assoc u3 (F.neg c2), F.add_comm u3 (F.neg c2),
        ← F.add_assoc c2 (F.add (F.neg c2) u3), ← F.add_assoc c2 (F.neg c2) u3,
        f_add_right_neg, F.zero_add, h1neg2u u3]
  | iv' + 4 => omega

private lemma evalAltForm_4_ab (F : OrderedField23) (E : IntAltForm 2)
    (x0 x1 y0 y1 : F.carrier) :
    evalAltForm F E
      (fun i => match i.val with | 0 => x0 | 1 => x1 | _ => F.zero)
      (fun j => match j.val with | 0 => y0 | 1 => y1 | _ => F.zero) =
    F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨1, by omega⟩))
      (F.add (F.mul x0 y1) (F.neg (F.mul x1 y0))) := by
  unfold evalAltForm
  rw [finSumF_four, finSumF_four, finSumF_four, finSumF_four, finSumF_four]
  dsimp only
  have h00 := E.diag_zero ⟨0, by omega⟩
  have h11 := E.diag_zero ⟨1, by omega⟩
  have h10 := E.skew ⟨1, by omega⟩ ⟨0, by omega⟩
  rw [h00, h11, h10, ofIntF_neg]
  change F.add (F.add (F.add
    (F.add (F.add (F.add (F.mul F.zero (F.mul x0 y0))
      (F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨1, by omega⟩)) (F.mul x0 y1)))
      (F.mul _ (F.mul x0 F.zero))) (F.mul _ (F.mul x0 F.zero)))
    (F.add (F.add (F.add (F.mul (F.neg (ofIntF F (E.mat ⟨0, by omega⟩ ⟨1, by omega⟩))) (F.mul x1 y0))
      (F.mul F.zero (F.mul x1 y1)))
      (F.mul _ (F.mul x1 F.zero))) (F.mul _ (F.mul x1 F.zero))))
    (F.add (F.add (F.add (F.mul _ (F.mul F.zero y0)) (F.mul _ (F.mul F.zero y1)))
      (F.mul _ (F.mul F.zero F.zero))) (F.mul _ (F.mul F.zero F.zero))))
    (F.add (F.add (F.add (F.mul _ (F.mul F.zero y0)) (F.mul _ (F.mul F.zero y1)))
      (F.mul _ (F.mul F.zero F.zero))) (F.mul _ (F.mul F.zero F.zero))) = _
  simp only [f_zero_mul, f_mul_zero, F.zero_add, f_add_zero, f_neg_mul, ← f_mul_neg, ← F.left_distrib]

private lemma evalAltForm_4_e2_e3 (F : OrderedField23) (E : IntAltForm 2) :
    evalAltForm F E
      (fun i => match i.val with | 2 => F.one | _ => F.zero)
      (fun j => match j.val with | 3 => F.one | _ => F.zero) =
    ofIntF F (E.mat ⟨2, by omega⟩ ⟨3, by omega⟩) := by
  unfold evalAltForm
  rw [finSumF_four, finSumF_four, finSumF_four, finSumF_four, finSumF_four]
  dsimp only
  simp only [f_mul_zero, F.zero_add, f_add_zero, F.one_mul, f_mul_one]

private lemma evalAltForm_4_ab_e3 (F : OrderedField23) (E : IntAltForm 2) (x0 x1 : F.carrier) :
    evalAltForm F E
      (fun i => match i.val with | 0 => x0 | 1 => x1 | _ => F.zero)
      (fun j => match j.val with | 3 => F.one | _ => F.zero) =
    F.add (F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨3, by omega⟩)) x0)
          (F.mul (ofIntF F (E.mat ⟨1, by omega⟩ ⟨3, by omega⟩)) x1) := by
  unfold evalAltForm
  rw [finSumF_four, finSumF_four, finSumF_four, finSumF_four, finSumF_four]
  dsimp only
  simp only [f_mul_zero, F.zero_add, f_add_zero, f_mul_one]

private lemma evalAltForm_4_e2_ab (F : OrderedField23) (E : IntAltForm 2) (y0 y1 : F.carrier) :
    evalAltForm F E
      (fun i => match i.val with | 2 => F.one | _ => F.zero)
      (fun j => match j.val with | 0 => y0 | 1 => y1 | _ => F.zero) =
    F.add (F.neg (F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨2, by omega⟩)) y0))
          (F.neg (F.mul (ofIntF F (E.mat ⟨1, by omega⟩ ⟨2, by omega⟩)) y1)) := by
  unfold evalAltForm
  rw [finSumF_four, finSumF_four, finSumF_four, finSumF_four, finSumF_four]
  dsimp only
  simp only [f_zero_mul, f_mul_zero, F.zero_add, f_add_zero, F.one_mul]
  rw [E.skew ⟨2, by omega⟩ ⟨0, by omega⟩, E.skew ⟨2, by omega⟩ ⟨1, by omega⟩,
      ofIntF_neg, ofIntF_neg, f_neg_mul, f_neg_mul]

private lemma ns_zero_of_riemann1 (F : OrderedField23) (J0 : ComplexStruct F 2)
    (hJ0 : J0.J = nonProjJMat F) (E : IntAltForm 2) (hR1 : SatisfiesRiemann1 F J0 E) :
    ∀ i j : Fin 4, E.mat i j = 0 := by
  let two := F.add F.one F.one
  let ab := F.mul F.alpha F.beta
  let d := F.inv ab
  have hab_d : F.mul ab d = F.one :=
    F.mul_inv_cancel ab (f_ne_zero_of_pos F (F.mul_pos F.alpha F.beta F.alpha_pos F.beta_pos))
  -- Step 1: evaluate at u = e2, v = e3 => E(0,1)*alpha*beta = E(2,3)
  let e2 : Fin 4 → F.carrier := fun i => match i.val with | 2 => F.one | _ => F.zero
  let e3 : Fin 4 → F.carrier := fun i => match i.val with | 3 => F.one | _ => F.zero
  have hJe2 : matApply F J0.J e2 =
      (fun i => match i.val with | 0 => F.neg two | 1 => F.neg F.beta | _ => F.zero) := by
    funext i
    rw [hJ0]
    unfold matApply; rw [finSumF_four]; unfold nonProjJMat e2; dsimp only
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp only [f_mul_zero, f_mul_one, F.zero_add, f_add_zero]; rfl
    | 1 => simp only [f_mul_zero, f_mul_one, F.zero_add, f_add_zero]
    | 2 => simp only [f_mul_zero, f_zero_mul, F.zero_add]
    | 3 => simp only [f_mul_zero, f_zero_mul, F.zero_add]
    | iv' + 4 => omega
  have hJe3 : matApply F J0.J e3 =
      (fun i => match i.val with | 0 => F.neg F.alpha | 1 => F.neg ab | _ => F.zero) := by
    funext i
    rw [hJ0]
    unfold matApply; rw [finSumF_four]; unfold nonProjJMat e3; dsimp only
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp only [f_mul_zero, f_mul_one, F.zero_add]
    | 1 => simp only [f_mul_zero, f_mul_one, F.zero_add]; rfl
    | 2 => simp only [f_mul_zero, f_zero_mul, F.zero_add]
    | 3 => simp only [f_mul_zero, f_zero_mul, F.zero_add]
    | iv' + 4 => omega
  have h1 := hR1 e2 e3
  rw [hJe2, hJe3, evalAltForm_4_ab, evalAltForm_4_e2_e3] at h1
  have hdetY : F.add (F.mul (F.neg two) (F.neg ab)) (F.neg (F.mul (F.neg F.beta) (F.neg F.alpha))) = ab := by
    rw [f_neg_mul_neg, f_neg_mul_neg, F.mul_comm F.beta F.alpha]
    change F.add (F.mul (F.add F.one F.one) ab) (F.neg ab) = ab
    rw [f_right_distrib, F.one_mul, F.add_assoc, f_add_right_neg, f_add_zero]
  rw [hdetY] at h1
  have hlin1 : F.add (F.add (F.add (ofIntF F (E.mat ⟨2, by omega⟩ ⟨3, by omega⟩))
      (F.mul (ofIntF F 0) F.alpha)) (F.mul (ofIntF F 0) F.beta))
      (F.mul (ofIntF F (-E.mat ⟨0, by omega⟩ ⟨1, by omega⟩)) (F.mul F.alpha F.beta)) = F.zero := by
    change F.add (F.add (F.add (ofIntF F (E.mat ⟨2, by omega⟩ ⟨3, by omega⟩))
      (F.mul F.zero F.alpha)) (F.mul F.zero F.beta))
      (F.mul (ofIntF F (-E.mat ⟨0, by omega⟩ ⟨1, by omega⟩)) ab) = F.zero
    rw [f_zero_mul, f_zero_mul, f_add_zero, f_add_zero, ofIntF_neg, f_neg_mul, ← h1, f_add_right_neg]
  rcases lin_indep_sqrt23_aux F _ _ _ _ _ (Nat.le_refl _) hlin1 with ⟨hc, _, _, ha⟩
  have hE01 : E.mat ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by omega
  have hE23 : E.mat ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 := hc
  -- Step 2: evaluate at u = (2, beta, 0, 0), v = e3 => b1*alpha + b3*alpha*beta = 2*b2 + b4*beta
  let uY : Fin 4 → F.carrier := fun i => match i.val with | 0 => two | 1 => F.beta | _ => F.zero
  have hJuY : matApply F J0.J uY = e2 := by
    funext i
    rw [hJ0]
    unfold matApply; rw [finSumF_four]; unfold nonProjJMat uY e2; dsimp only
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp only [f_mul_zero, f_zero_mul, F.zero_add]
    | 1 => simp only [f_mul_zero, f_zero_mul, F.zero_add]
    | 2 =>
      simp only [f_mul_zero, F.one_mul, f_add_zero, f_neg_mul]
      have hbd : F.mul (F.mul F.alpha d) F.beta = F.one := by
        rw [F.mul_comm F.alpha d, F.mul_assoc d F.alpha F.beta, F.mul_comm d ab]; exact hab_d
      rw [hbd]
      change F.add (F.add F.one F.one) (F.neg F.one) = F.one
      rw [F.add_assoc, f_add_right_neg, f_add_zero]
    | 3 =>
      simp only [f_mul_zero, f_add_zero, f_neg_mul]
      have hcomm : F.mul (F.mul F.beta d) two = F.mul (F.mul two d) F.beta := by
        rw [F.mul_comm F.beta d, F.mul_assoc d F.beta two, F.mul_comm F.beta two,
            ← F.mul_assoc d two F.beta, F.mul_comm d two]
      rw [hcomm, F.add_left_neg]
    | iv' + 4 => omega
  have h2 := hR1 uY e3
  rw [hJuY, hJe3, evalAltForm_4_e2_ab, evalAltForm_4_ab_e3] at h2
  rw [f_mul_neg, f_mul_neg, f_neg_neg, f_neg_neg] at h2
  have h2_two : F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨3, by omega⟩)) two =
      ofIntF F (2 * E.mat ⟨0, by omega⟩ ⟨3, by omega⟩) := by
    have ht : two = ofIntF F 2 := (ofIntF_two F).symm
    rw [ht, ← ofIntF_mul, Int.mul_comm]
  rw [h2_two] at h2
  have hlin2 : F.add (F.add (F.add (ofIntF F (-(2 * E.mat ⟨0, by omega⟩ ⟨3, by omega⟩)))
      (F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨2, by omega⟩)) F.alpha))
      (F.mul (ofIntF F (-E.mat ⟨1, by omega⟩ ⟨3, by omega⟩)) F.beta))
      (F.mul (ofIntF F (E.mat ⟨1, by omega⟩ ⟨2, by omega⟩)) (F.mul F.alpha F.beta)) = F.zero := by
    rw [ofIntF_neg, ofIntF_neg, f_neg_mul]
    let p0 := ofIntF F (2 * E.mat ⟨0, by omega⟩ ⟨3, by omega⟩)
    let p1 := F.mul (ofIntF F (E.mat ⟨0, by omega⟩ ⟨2, by omega⟩)) F.alpha
    let p2 := F.mul (ofIntF F (E.mat ⟨1, by omega⟩ ⟨3, by omega⟩)) F.beta
    let p3 := F.mul (ofIntF F (E.mat ⟨1, by omega⟩ ⟨2, by omega⟩)) ab
    have h2' : F.add p1 p3 = F.add p0 p2 := h2
    change F.add (F.add (F.add (F.neg p0) p1) (F.neg p2)) p3 = F.zero
    have hre : F.add (F.add (F.add (F.neg p0) p1) (F.neg p2)) p3 =
        F.add (F.add p1 p3) (F.neg (F.add p0 p2)) := by
      rw [f_neg_add, F.add_assoc (F.neg p0) p1, F.add_comm p1 (F.neg p2),
          ← F.add_assoc (F.neg p0) (F.neg p2), F.add_assoc (F.add (F.neg p0) (F.neg p2)) p1 p3,
          F.add_comm]
    rw [hre, h2', f_add_right_neg]
  rcases lin_indep_sqrt23_aux F _ _ _ _ _ (Nat.le_refl _) hlin2 with ⟨hb2, hb1, hb4, hb3⟩
  have hE02 : E.mat ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := hb1
  have hE03 : E.mat ⟨0, by omega⟩ ⟨3, by omega⟩ = 0 := by omega
  have hE12 : E.mat ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := hb3
  have hE13 : E.mat ⟨1, by omega⟩ ⟨3, by omega⟩ = 0 := by omega
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => exact E.diag_zero ⟨0, by omega⟩
  | 1, 1 => exact E.diag_zero ⟨1, by omega⟩
  | 2, 2 => exact E.diag_zero ⟨2, by omega⟩
  | 3, 3 => exact E.diag_zero ⟨3, by omega⟩
  | 0, 1 => exact hE01
  | 0, 2 => exact hE02
  | 0, 3 => exact hE03
  | 1, 2 => exact hE12
  | 1, 3 => exact hE13
  | 2, 3 => exact hE23
  | 1, 0 => rw [E.skew, hE01]; rfl
  | 2, 0 => rw [E.skew, hE02]; rfl
  | 3, 0 => rw [E.skew, hE03]; rfl
  | 2, 1 => rw [E.skew, hE12]; rfl
  | 3, 1 => rw [E.skew, hE13]; rfl
  | 3, 2 => rw [E.skew, hE23]; rfl
  | iv' + 4, _ => omega
  | _, jv' + 4 => omega

private def torusSetoid (F : OrderedField23) : Setoid (Fin 4 → F.carrier) where
  r := LatticeEquiv F
  iseqv :=
    { refl := fun u => ⟨fun _ => 0, fun i => by change u i = F.add (u i) F.zero; rw [f_add_zero]⟩
      symm := fun {u v} ⟨k, hk⟩ => ⟨fun i => -k i, fun i => by
        rw [hk i, ofIntF_neg, F.add_assoc, f_add_right_neg, f_add_zero]⟩
      trans := fun {u v w} ⟨k1, h1⟩ ⟨k2, h2⟩ => ⟨fun i => k2 i + k1 i, fun i => by
        rw [h1 i, h2 i, ofIntF_add, F.add_assoc]⟩ }

private def torusGroup (F : OrderedField23) : GrpData where
  carrier := Quotient (torusSetoid F)
  one := Quotient.mk (torusSetoid F) (fun _ => F.zero)
  mul := Quotient.lift₂
    (fun u v => Quotient.mk (torusSetoid F) (fun i => F.add (u i) (v i)))
    (fun u1 v1 u2 v2 ⟨k1, hk1⟩ ⟨k2, hk2⟩ => by
      apply Quotient.sound
      refine ⟨fun i => k1 i + k2 i, fun i => ?_⟩
      dsimp only
      rw [hk1 i, hk2 i, ofIntF_add]
      rw [F.add_assoc (u2 i) (ofIntF F (k1 i)), ← F.add_assoc (ofIntF F (k1 i)) (v2 i),
          F.add_comm (ofIntF F (k1 i)) (v2 i), F.add_assoc (v2 i), ← F.add_assoc (u2 i) (v2 i)])
  inv := Quotient.lift
    (fun u => Quotient.mk (torusSetoid F) (fun i => F.neg (u i)))
    (fun u1 u2 ⟨k, hk⟩ => by
      apply Quotient.sound
      refine ⟨fun i => -k i, fun i => ?_⟩
      dsimp only
      rw [hk i, f_neg_add, ofIntF_neg])
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun u v w => ?_)
    apply Quotient.sound
    refine ⟨fun _ => 0, fun i => ?_⟩
    change F.add (F.add (u i) (v i)) (w i) = F.add (F.add (u i) (F.add (v i) (w i))) F.zero
    rw [F.add_assoc, f_add_zero]
  one_mul a := by
    refine Quotient.inductionOn a (fun u => ?_)
    apply Quotient.sound
    refine ⟨fun _ => 0, fun i => ?_⟩
    change F.add F.zero (u i) = F.add (u i) F.zero
    rw [F.zero_add, f_add_zero]
  mul_one a := by
    refine Quotient.inductionOn a (fun u => ?_)
    apply Quotient.sound
    refine ⟨fun _ => 0, fun i => ?_⟩
    change F.add (u i) F.zero = F.add (u i) F.zero
    rfl
  mul_left_inv a := by
    refine Quotient.inductionOn a (fun u => ?_)
    apply Quotient.sound
    refine ⟨fun _ => 0, fun i => ?_⟩
    change F.add (F.neg (u i)) (u i) = F.add F.zero F.zero
    rw [F.add_left_neg, F.zero_add]

private theorem prove_pillar4 : Pillar4NonProjectiveTorusAndStackWitness := by
  intro F
  refine ⟨?_, ?_⟩
  · let J0 : ComplexStruct F 2 :=
      { J := nonProjJMat F
        sq_eq_neg_id := nonProjJ0_sq F }
    refine ⟨J0, rfl, ns_zero_of_riemann1 F J0 rfl, ?_⟩
    rintro ⟨E, hR1, hR2⟩
    have hzero := ns_zero_of_riemann1 F J0 rfl E hR1
    let e0 : Fin 4 → F.carrier := fun i => if i.val = 0 then F.one else F.zero
    have hpos := hR2 e0 ⟨⟨0, by omega⟩, f_ne_zero_of_pos F F.zero_lt_one⟩
    have heval0 : evalAltForm F E (matApply F J0.J e0) e0 = F.zero := by
      unfold evalAltForm
      rw [finSumF_four, finSumF_four, finSumF_four, finSumF_four, finSumF_four]
      simp only [hzero]
      change F.add (F.add (F.add
        (F.add (F.add (F.add (F.mul F.zero _) (F.mul F.zero _)) (F.mul F.zero _)) (F.mul F.zero _))
        (F.add (F.add (F.add (F.mul F.zero _) (F.mul F.zero _)) (F.mul F.zero _)) (F.mul F.zero _)))
        (F.add (F.add (F.add (F.mul F.zero _) (F.mul F.zero _)) (F.mul F.zero _)) (F.mul F.zero _)))
        (F.add (F.add (F.add (F.mul F.zero _) (F.mul F.zero _)) (F.mul F.zero _)) (F.mul F.zero _)) = F.zero
      simp only [f_zero_mul, F.zero_add]
    rw [heval0] at hpos
    exact F.lt_irrefl F.zero hpos
  · let T0 := torusGroup F
    let q : (Fin 4 → F.carrier) → T0.carrier := Quotient.mk (torusSetoid F)
    refine ⟨T0, q, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
    · intro a
      change Quotient (torusSetoid F) at a
      exact Quotient.inductionOn a (fun v => ⟨v, rfl⟩)
    · intro u v
      rfl
    · exact prove_pillar1.2 T0
    · let two := F.add F.one F.one
      have h2pos : F.lt F.zero two := f_add_pos F F.zero_lt_one F.zero_lt_one
      have h2ne : two ≠ F.zero := f_ne_zero_of_pos F h2pos
      let half := F.inv two
      let vHalf : Fin 4 → F.carrier := fun i => if i.val = 0 then half else F.zero
      refine ⟨q vHalf, ?_, ?_⟩
      · intro heq
        rcases Quotient.exact heq with ⟨k, hk⟩
        have h0 := hk ⟨0, by omega⟩
        dsimp only [vHalf] at h0
        simp only [↓reduceIte] at h0
        rw [F.zero_add] at h0
        have hmul := congrArg (F.mul two) h0
        rw [F.mul_inv_cancel two h2ne] at hmul
        have h2int : two = ofIntF F 2 := (ofIntF_two F).symm
        have h1int : F.one = ofIntF F 1 := (ofIntF_one F).symm
        rw [h1int, h2int, ← ofIntF_mul] at hmul
        have hint : 1 = 2 * k ⟨0, by omega⟩ := ofIntF_inj F hmul
        omega
      · apply Quotient.sound
        refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_⟩
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          dsimp only [vHalf]
          simp only [↓reduceIte]
          rw [F.zero_add]
          change F.add half half = ofIntF F 1
          rw [ofIntF_one]
          have hhh : F.add half half = F.mul two half := by
            change F.add half half = F.mul (F.add F.one F.one) half
            rw [f_right_distrib, F.one_mul]
          rw [hhh, F.mul_inv_cancel two h2ne]
        | 1 => dsimp only [vHalf]; change F.add F.zero F.zero = F.add F.zero F.zero; rfl
        | 2 => dsimp only [vHalf]; change F.add F.zero F.zero = F.add F.zero F.zero; rfl
        | 3 => dsimp only [vHalf]; change F.add F.zero F.zero = F.add F.zero F.zero; rfl
        | iv' + 4 => omega

private theorem torsor_aut : TrivialTorsorAutomorphisms := by
  intro D
  have hp (i : D.I) : D.pull i (D.G D.top).one = (D.G i).one := by
    let G := D.G i
    let u := D.pull i (D.G D.top).one
    have h : u = G.mul u u := by
      have hh := D.pull_mul i (D.G D.top).one (D.G D.top).one
      rw [(D.G D.top).one_mul] at hh
      exact hh
    have hh := congrArg (G.mul (G.inv u)) h
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at hh
    exact hh.symm
  have compose (g h : (D.G D.top).carrier) (i : D.I) (x : (D.G i).carrier) :
      translate D ((D.G D.top).mul g h) i x = translate D g i (translate D h i x) := by
    unfold translate
    rw [D.pull_mul, (D.G i).mul_assoc]
  refine ⟨?_, ?_, compose, ?_⟩
  · intro a ha
    refine ⟨a D.top (D.G D.top).one, ?_, ?_⟩
    · funext i x
      unfold translate
      rw [← ha.2.1, hp, ← ha.1, (D.G i).one_mul]
    · intro h he
      rw [he]
      unfold translate
      rw [D.pull_top, (D.G D.top).mul_one]
  · intro g
    refine ⟨?_, ?_, ?_⟩
    · intro i x y
      exact ((D.G i).mul_assoc _ _ _).symm
    · intro i x
      unfold translate
      rw [D.pull_top, D.pull_mul]
    · intro i j f x
      unfold translate
      rw [D.restrict_mul, D.restrict_pull]
  · intro g i x
    let G := D.G D.top
    have hright : G.mul g (G.inv g) = G.one := by
      calc
        _ = G.mul G.one (G.mul g (G.inv g)) := (G.one_mul _).symm
        _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) (G.mul g (G.inv g)) :=
          congrArg (fun t => G.mul t (G.mul g (G.inv g))) (G.mul_left_inv (G.inv g)).symm
        _ = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc (G.inv g) g, G.mul_left_inv, G.one_mul, G.mul_left_inv]
    rw [← compose, ← compose, (D.G D.top).mul_left_inv, hright]
    unfold translate
    rw [hp, (D.G i).one_mul]
    exact ⟨rfl, rfl⟩

end OMA.S_mo_389099

/-! ### Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_389099.main :=
  ⟨OMA.S_mo_389099.torsor_aut, OMA.S_mo_389099.prove_pillar1, OMA.S_mo_389099.prove_pillar2,
   OMA.S_mo_389099.prove_pillar3, OMA.S_mo_389099.prove_pillar4⟩
