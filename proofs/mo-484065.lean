import OMAStatements.S_mo_484065

namespace OMA.S_mo_484065

/-! ### Section 1: Elementary CommRing, Integer Cast, and Finite-Sum Helpers -/

private theorem r_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (R : CommRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel (R : CommRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_eq_of_add_eq_zero (R : CommRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, R.add_neg]

private theorem r_add_self_eq_self (R : CommRing) {a : R.Carrier}
    (h : a = R.add a a) : a = R.zero := by
  apply r_add_left_cancel R (a := a)
  rw [← h, r_add_zero]

private theorem r_neg_zero (R : CommRing) : R.neg R.zero = R.zero :=
  (r_neg_eq_of_add_eq_zero R (R.zero_add R.zero)).symm

private theorem r_neg_neg (R : CommRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_eq_of_add_eq_zero R (r_neg_add R a)).symm

private theorem r_add_four (R : CommRing) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem r_neg_add_distrib (R : CommRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply r_neg_eq_of_add_eq_zero R
  rw [r_add_four, R.add_neg, R.add_neg, R.zero_add]

private theorem r_sub_zero (R : CommRing) (a : R.Carrier) : rsub R a R.zero = a := by
  unfold rsub; rw [r_neg_zero, r_add_zero]

private theorem r_add_sub_cancel (R : CommRing) (a b : R.Carrier) :
    rsub R (R.add a b) b = a := by
  unfold rsub; rw [R.add_assoc, R.add_neg, r_add_zero]

private theorem r_sub_add_cancel (R : CommRing) (a b : R.Carrier) :
    R.add (rsub R a b) b = a := by
  unfold rsub; rw [R.add_assoc, r_neg_add, r_add_zero]

private theorem r_mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_self_eq_self R
  rw [← R.left_distrib, R.zero_add]

private theorem r_zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_right_distrib (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_neg (R : CommRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, R.add_neg, r_mul_zero]

private theorem r_neg_mul (R : CommRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_mul_sub (R : CommRing) (a b c : R.Carrier) :
    R.mul a (rsub R b c) = rsub R (R.mul a b) (R.mul a c) := by
  unfold rsub; rw [R.left_distrib, r_mul_neg]

private theorem r_sub_mul (R : CommRing) (a b c : R.Carrier) :
    R.mul (rsub R a b) c = rsub R (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, r_mul_sub, R.mul_comm c a, R.mul_comm c b]

private theorem natCast_add (R : CommRing) (a : Nat) : ∀ b : Nat,
    natCast R (a + b) = R.add (natCast R a) (natCast R b)
  | 0 => by simp [natCast, r_add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc]
    show R.add (natCast R (a + b)) R.one = R.add (natCast R a) (R.add (natCast R b) R.one)
    rw [natCast_add R a b, R.add_assoc]

private theorem natCast_mul (R : CommRing) (a : Nat) : ∀ b : Nat,
    natCast R (a * b) = R.mul (natCast R a) (natCast R b)
  | 0 => by simp [natCast, r_mul_zero]
  | b + 1 => by
    rw [Nat.mul_succ, natCast_add, natCast_mul R a b]
    show R.add (R.mul (natCast R a) (natCast R b)) (natCast R a) =
         R.mul (natCast R a) (R.add (natCast R b) R.one)
    rw [R.left_distrib, r_mul_one]

private theorem intCast_zero (R : CommRing) : intCast R 0 = R.zero := rfl

private theorem intCast_one (R : CommRing) : intCast R 1 = R.one := by
  show R.add R.zero R.one = R.one
  exact R.zero_add R.one

private theorem intCast_neg (R : CommRing) (x : Int) :
    intCast R (-x) = R.neg (intCast R x) := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => exact (r_neg_zero R).symm
    | succ m => rfl
  | negSucc m =>
    show natCast R (m + 1) = R.neg (R.neg (natCast R (m + 1)))
    exact (r_neg_neg R _).symm

private theorem natCast_sub_of_le (R : CommRing) {a b : Nat} (h : b ≤ a) :
    intCast R ((a : Int) - (b : Int)) = rsub R (natCast R a) (natCast R b) := by
  have heq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  rw [heq]
  show natCast R (a - b) = rsub R (natCast R a) (natCast R b)
  have hsum : (a - b) + b = a := Nat.sub_add_cancel h
  conv => rhs; rw [← hsum]
  rw [natCast_add, r_add_sub_cancel]

private theorem intCast_add (R : CommRing) (x y : Int) :
    intCast R (x + y) = R.add (intCast R x) (intCast R y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      exact natCast_add R a b
    | negSucc b =>
      have h1 : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h1]
      by_cases hle : b + 1 ≤ a
      · exact natCast_sub_of_le R hle
      · have hgt : a ≤ b + 1 := by omega
        have h2 : (a : Int) - ((b + 1 : Nat) : Int) = -(((b + 1 : Nat) : Int) - (a : Int)) := by omega
        rw [h2, intCast_neg, natCast_sub_of_le R hgt]
        unfold rsub
        rw [r_neg_add_distrib, r_neg_neg, R.add_comm]
        rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h1 : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h1]
      by_cases hle : a + 1 ≤ b
      · rw [natCast_sub_of_le R hle]; unfold rsub; rw [R.add_comm]; rfl
      · have hgt : b ≤ a + 1 := by omega
        have h2 : (b : Int) - ((a + 1 : Nat) : Int) = -(((a + 1 : Nat) : Int) - (b : Int)) := by omega
        rw [h2, intCast_neg, natCast_sub_of_le R hgt]
        unfold rsub
        rw [r_neg_add_distrib, r_neg_neg]
        rfl
    | negSucc b =>
      have h1 : Int.negSucc a + Int.negSucc b = -(((a + 1) + (b + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h1, intCast_neg]
      show R.neg (natCast R ((a + 1) + (b + 1))) =
           R.add (R.neg (natCast R (a + 1))) (R.neg (natCast R (b + 1)))
      rw [natCast_add, r_neg_add_distrib]

private theorem intCast_sub (R : CommRing) (x y : Int) :
    intCast R (x - y) = rsub R (intCast R x) (intCast R y) := by
  have h : x - y = x + (-y) := by omega
  rw [h, intCast_add, intCast_neg]
  rfl

private theorem intCast_mul (R : CommRing) (x y : Int) :
    intCast R (x * y) = R.mul (intCast R x) (intCast R y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      exact natCast_mul R a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -((a * (b + 1) : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, intCast_neg]
      show R.neg (natCast R (a * (b + 1))) = R.mul (natCast R a) (R.neg (natCast R (b + 1)))
      rw [natCast_mul, r_mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(((a + 1) * b : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, intCast_neg]
      show R.neg (natCast R ((a + 1) * b)) = R.mul (R.neg (natCast R (a + 1))) (natCast R b)
      rw [natCast_mul, r_neg_mul]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = (((a + 1) * (b + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
      rw [h]
      show natCast R ((a + 1) * (b + 1)) =
           R.mul (R.neg (natCast R (a + 1))) (R.neg (natCast R (b + 1)))
      rw [natCast_mul, r_neg_mul, r_mul_neg, r_neg_neg]

private theorem sumFin_zero (R : CommRing) : ∀ (n : Nat),
    sumFin R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
    show R.add R.zero (sumFin R n (fun _ => R.zero)) = R.zero
    rw [R.zero_add, sumFin_zero R n]

private theorem sumFin_congr (R : CommRing) : ∀ (n : Nat) (f g : Fin n → R.Carrier),
    (∀ i, f i = g i) → sumFin R n f = sumFin R n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)) =
         R.add (g ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => g i.succ))
    rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_congr R n _ _ (fun i => h i.succ)]

private theorem sumFin_add (R : CommRing) : ∀ (n : Nat) (f g : Fin n → R.Carrier),
    sumFin R n (fun i => R.add (f i) (g i)) = R.add (sumFin R n f) (sumFin R n g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | n + 1, f, g => by
    show R.add (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩))
               (sumFin R n (fun i => R.add (f i.succ) (g i.succ))) =
         R.add (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)))
               (R.add (g ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => g i.succ)))
    rw [sumFin_add R n, r_add_four]

private theorem sumFin_neg (R : CommRing) : ∀ (n : Nat) (f : Fin n → R.Carrier),
    sumFin R n (fun i => R.neg (f i)) = R.neg (sumFin R n f)
  | 0, _ => (r_neg_zero R).symm
  | n + 1, f => by
    show R.add (R.neg (f ⟨0, Nat.zero_lt_succ n⟩)) (sumFin R n (fun i => R.neg (f i.succ))) =
         R.neg (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)))
    rw [sumFin_neg R n, r_neg_add_distrib]

private theorem sumFin_sub (R : CommRing) (n : Nat) (f g : Fin n → R.Carrier) :
    sumFin R n (fun i => rsub R (f i) (g i)) = rsub R (sumFin R n f) (sumFin R n g) := by
  unfold rsub
  rw [sumFin_add, sumFin_neg]

private theorem sumFin_mul_left (R : CommRing) (c : R.Carrier) : ∀ (n : Nat) (f : Fin n → R.Carrier),
    sumFin R n (fun i => R.mul c (f i)) = R.mul c (sumFin R n f)
  | 0, _ => (r_mul_zero R c).symm
  | n + 1, f => by
    show R.add (R.mul c (f ⟨0, Nat.zero_lt_succ n⟩)) (sumFin R n (fun i => R.mul c (f i.succ))) =
         R.mul c (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)))
    rw [sumFin_mul_left R c n, R.left_distrib]

private theorem sumFin_mul_right (R : CommRing) (c : R.Carrier) (n : Nat) (f : Fin n → R.Carrier) :
    sumFin R n (fun i => R.mul (f i) c) = R.mul (sumFin R n f) c := by
  rw [sumFin_congr R n _ _ (fun i => R.mul_comm (f i) c), sumFin_mul_left, R.mul_comm]

private theorem sumFin_comm (R : CommRing) : ∀ (n m : Nat) (f : Fin n → Fin m → R.Carrier),
    sumFin R n (fun i => sumFin R m (fun j => f i j)) =
    sumFin R m (fun j => sumFin R n (fun i => f i j))
  | 0, m, _ => (sumFin_zero R m).symm
  | n + 1, m, f => by
    show R.add (sumFin R m (fun j => f ⟨0, Nat.zero_lt_succ n⟩ j))
               (sumFin R n (fun i => sumFin R m (fun j => f i.succ j))) =
         sumFin R m (fun j => R.add (f ⟨0, Nat.zero_lt_succ n⟩ j)
                                    (sumFin R n (fun i => f i.succ j)))
    rw [sumFin_comm R n m (fun i j => f i.succ j), ← sumFin_add R m]

private theorem sumFin_intCast (R : CommRing) : ∀ (n : Nat) (f : Fin n → Int),
    sumFin R n (fun i => intCast R (f i)) = intCast R (sumFinInt n f)
  | 0, _ => rfl
  | n + 1, f => by
    show R.add (intCast R (f ⟨0, Nat.zero_lt_succ n⟩))
               (sumFin R n (fun i => intCast R (f i.succ))) =
         intCast R (f ⟨0, Nat.zero_lt_succ n⟩ + sumFinInt n (fun i => f i.succ))
    rw [sumFin_intCast R n, intCast_add]

private theorem sumFin_mem_intCast (R : CommRing) : ∀ (n : Nat) (f : Fin n → R.Carrier),
    (∀ i, ∃ m : Int, f i = intCast R m) → ∃ M : Int, sumFin R n f = intCast R M
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, f, h => by
    rcases h ⟨0, Nat.zero_lt_succ n⟩ with ⟨m0, hm0⟩
    rcases sumFin_mem_intCast R n (fun i => f i.succ) (fun i => h i.succ) with ⟨ms, hms⟩
    refine ⟨m0 + ms, ?_⟩
    show R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)) = intCast R (m0 + ms)
    rw [hm0, hms, intCast_add]

/-! ### Section 2: Part 1 — Simplicial Cochain Complex & Kronecker Pairing Duality -/

private theorem r_d1_d0_alg (R : CommRing) (fa fb fc : R.Carrier) :
    R.add (rsub R (rsub R fc fb) (rsub R fc fa)) (rsub R fb fa) = R.zero := by
  unfold rsub
  rw [r_neg_add_distrib, r_neg_neg,
      R.add_assoc (R.add fc (R.neg fb)),
      R.add_comm (R.add (R.neg fc) fa),
      ← R.add_assoc (R.add fc (R.neg fb)) (R.add fb (R.neg fa)),
      R.add_assoc fc (R.neg fb) (R.add fb (R.neg fa)),
      ← R.add_assoc (R.neg fb) fb (R.neg fa),
      r_neg_add, R.zero_add,
      r_add_four, R.add_neg, r_neg_add, R.zero_add]

private theorem part1_d1_d0 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (f : Cochain0 R n) (a b c : Fin n) :
    cobdry1 R K (cobdry0 R K f) a b c = R.zero := by
  unfold cobdry1
  cases hf : K.hasFace a b c
  · rfl
  · rw [if_pos rfl]
    rcases K.face_edges a b c hf with ⟨hab, hbc, hac⟩
    unfold cobdry0
    rw [hab, hbc, hac, if_pos rfl, if_pos rfl, if_pos rfl]
    exact r_d1_d0_alg R (f a) (f b) (f c)

private theorem r_d2_d1_alg (R : CommRing) (xcd xbd xbc xad xac xab : R.Carrier) :
    rsub R
      (R.add (R.add (rsub R xcd xbd) xbc) (R.add (rsub R xbd xad) xab))
      (R.add (R.add (rsub R xcd xad) xac) (R.add (rsub R xbc xac) xab)) = R.zero := by
  unfold rsub
  have hL : R.add (R.add (R.add xcd (R.neg xbd)) xbc)
                  (R.add (R.add xbd (R.neg xad)) xab) =
            R.add (R.add xcd (R.neg xad)) (R.add xbc xab) := by
    rw [r_add_four, ← R.add_assoc (R.add xcd (R.neg xbd)) xbd (R.neg xad),
        R.add_assoc xcd (R.neg xbd) xbd, r_neg_add, r_add_zero]
  have hR : R.add (R.add (R.add xcd (R.neg xad)) xac)
                  (R.add (R.add xbc (R.neg xac)) xab) =
            R.add (R.add xcd (R.neg xad)) (R.add xbc xab) := by
    rw [R.add_assoc (R.add xcd (R.neg xad)) xac,
        ← R.add_assoc xac (R.add xbc (R.neg xac)) xab,
        R.add_comm xac (R.add xbc (R.neg xac)),
        R.add_assoc xbc (R.neg xac) xac,
        r_neg_add, r_add_zero]
  rw [hL, hR, R.add_neg]

private theorem part1_d2_d1 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (a b c d : Fin n) :
    cobdry2 R K (cobdry1 R K α) a b c d = R.zero := by
  unfold cobdry2
  cases ht : K.hasTet a b c d
  · rfl
  · rw [if_pos rfl]
    rcases K.tet_faces a b c d ht with ⟨hbcd, hacd, habd, habc⟩
    unfold cobdry1
    rw [hbcd, hacd, habd, habc, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
    exact r_d2_d1_alg R (α c d) (α b d) (α b c) (α a d) (α a c) (α a b)

private theorem part1_pair1_d0 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (f : Cochain0 R n) (c : Chain1 n) :
    pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c) := by
  unfold pair1 cobdry0
  have h1 :
      sumFin R n (fun a => sumFin R n (fun b =>
        if K.hasEdge a b = true then
          R.mul (intCast R (c a b)) (if K.hasEdge a b = true then rsub R (f b) (f a) else R.zero)
        else R.zero)) =
      sumFin R n (fun a => sumFin R n (fun b =>
        rsub R (if K.hasEdge a b = true then R.mul (intCast R (c a b)) (f b) else R.zero)
               (if K.hasEdge a b = true then R.mul (intCast R (c a b)) (f a) else R.zero))) := by
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    cases K.hasEdge a b
    · exact (r_sub_zero R R.zero).symm
    · exact r_mul_sub R (intCast R (c a b)) (f b) (f a)
  rw [h1]
  rw [sumFin_congr R n _ _ (fun a => sumFin_sub R n _ _), sumFin_sub R n]
  rw [sumFin_comm R n n (fun a b => if K.hasEdge a b = true then R.mul (intCast R (c a b)) (f b) else R.zero)]
  rw [← sumFin_sub R n]
  unfold pair0 bdry1
  apply sumFin_congr; intro v
  rw [intCast_sub, r_sub_mul]
  rw [← sumFin_intCast R n, ← sumFin_intCast R n]
  rw [← sumFin_mul_right R (f v) n, ← sumFin_mul_right R (f v) n]
  have hA : sumFin R n (fun a => if K.hasEdge a v = true then R.mul (intCast R (c a v)) (f v) else R.zero) =
            sumFin R n (fun a => R.mul (intCast R (if K.hasEdge a v = true then c a v else 0)) (f v)) := by
    apply sumFin_congr; intro a
    cases K.hasEdge a v
    · exact (r_zero_mul R (f v)).symm
    · rfl
  have hB : sumFin R n (fun b => if K.hasEdge v b = true then R.mul (intCast R (c v b)) (f v) else R.zero) =
            sumFin R n (fun b => R.mul (intCast R (if K.hasEdge v b = true then c v b else 0)) (f v)) := by
    apply sumFin_congr; intro b
    cases K.hasEdge v b
    · exact (r_zero_mul R (f v)).symm
    · rfl
  rw [hA, hB]

private theorem part1_pair2_d1 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (c : Chain2 n) :
    pair2 R K (cobdry1 R K α) c = pair1 R K α (bdry2 K c) := by
  unfold pair2 cobdry1
  have hsplit :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
        if K.hasFace a b d = true then
          R.mul (intCast R (c a b d))
                (if K.hasFace a b d = true then R.add (rsub R (α b d) (α a d)) (α a b) else R.zero)
        else R.zero))) =
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
        R.add (rsub R (if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α b d) else R.zero)
                      (if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α a d) else R.zero))
              (if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α a b) else R.zero)))) := by
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    apply sumFin_congr; intro d
    cases K.hasFace a b d
    · simp only [Bool.false_eq_true, ite_false]; rw [r_sub_zero, R.zero_add]
    · simp only [ite_true]; rw [R.left_distrib, r_mul_sub]
  rw [hsplit]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b => sumFin_add R n _ _))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_add R n _ _), sumFin_add R n]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b => sumFin_sub R n _ _))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_sub R n _ _), sumFin_sub R n]
  have hT1 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
        if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α b d) else R.zero))) =
      sumFin R n (fun u => sumFin R n (fun v =>
        if K.hasEdge u v = true then
          R.mul (intCast R (sumFinInt n (fun a => if K.hasFace a u v = true then c a u v else 0))) (α u v)
        else R.zero)) := by
    rw [sumFin_comm R n n (fun a b => sumFin R n (fun d =>
          if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α b d) else R.zero))]
    apply sumFin_congr; intro u
    rw [sumFin_comm R n n (fun a v =>
          if K.hasFace a u v = true then R.mul (intCast R (c a u v)) (α u v) else R.zero)]
    apply sumFin_congr; intro v
    cases huv : K.hasEdge u v
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro a
      cases hf : K.hasFace a u v
      · rfl
      · have hbc := (K.face_edges a u v hf).2.1
        rw [huv] at hbc; exact Bool.noConfusion hbc
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (α u v) n]
      apply sumFin_congr; intro a
      cases K.hasFace a u v
      · exact (r_zero_mul R (α u v)).symm
      · rfl
  have hT2 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
        if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α a d) else R.zero))) =
      sumFin R n (fun u => sumFin R n (fun v =>
        if K.hasEdge u v = true then
          R.mul (intCast R (sumFinInt n (fun b => if K.hasFace u b v = true then c u b v else 0))) (α u v)
        else R.zero)) := by
    apply sumFin_congr; intro u
    rw [sumFin_comm R n n (fun b v =>
          if K.hasFace u b v = true then R.mul (intCast R (c u b v)) (α u v) else R.zero)]
    apply sumFin_congr; intro v
    cases huv : K.hasEdge u v
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro b
      cases hf : K.hasFace u b v
      · rfl
      · have hac := (K.face_edges u b v hf).2.2
        rw [huv] at hac; exact Bool.noConfusion hac
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (α u v) n]
      apply sumFin_congr; intro b
      cases K.hasFace u b v
      · exact (r_zero_mul R (α u v)).symm
      · rfl
  have hT3 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
        if K.hasFace a b d = true then R.mul (intCast R (c a b d)) (α a b) else R.zero))) =
      sumFin R n (fun u => sumFin R n (fun v =>
        if K.hasEdge u v = true then
          R.mul (intCast R (sumFinInt n (fun d => if K.hasFace u v d = true then c u v d else 0))) (α u v)
        else R.zero)) := by
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    cases huv : K.hasEdge u v
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro d
      cases hf : K.hasFace u v d
      · rfl
      · have hab := (K.face_edges u v d hf).1
        rw [huv] at hab; exact Bool.noConfusion hab
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (α u v) n]
      apply sumFin_congr; intro d
      cases K.hasFace u v d
      · exact (r_zero_mul R (α u v)).symm
      · rfl
  rw [hT1, hT2, hT3]
  rw [← sumFin_sub R n, ← sumFin_add R n]
  unfold pair1 bdry2
  apply sumFin_congr; intro u
  rw [← sumFin_sub R n, ← sumFin_add R n]
  apply sumFin_congr; intro v
  cases K.hasEdge u v
  · simp only [Bool.false_eq_true, ite_false]; rw [r_sub_zero, R.zero_add]
  · simp only [ite_true]
    rw [intCast_add, intCast_sub, r_right_distrib, r_sub_mul]

private theorem r_pair3_alg (R : CommRing) (s1 s2 s3 s4 b : R.Carrier) :
    rsub R (R.add (R.mul s1 b) (R.mul s3 b)) (R.add (R.mul s2 b) (R.mul s4 b)) =
    R.mul (rsub R (R.add (rsub R s1 s2) s3) s4) b := by
  unfold rsub
  rw [r_neg_add_distrib, r_add_four, r_right_distrib, r_right_distrib, r_right_distrib,
      r_neg_mul, r_neg_mul]
  rw [R.add_assoc, R.add_assoc, R.add_assoc]

private theorem part1_pair3_d2 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (β : Cochain2 R n) (c : Chain3 n) :
    pair3 R K (cobdry2 R K β) c = pair2 R K β (bdry3 K c) := by
  unfold pair3 cobdry2
  have hsplit :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
        if K.hasTet a b d e = true then
          R.mul (intCast R (c a b d e))
                (if K.hasTet a b d e = true then
                   rsub R (R.add (β b d e) (β a b e)) (R.add (β a d e) (β a b d))
                 else R.zero)
        else R.zero)))) =
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
        rsub R
          (R.add (if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β b d e) else R.zero)
                 (if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β a b e) else R.zero))
          (R.add (if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β a d e) else R.zero)
                 (if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β a b d) else R.zero)))))) := by
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    apply sumFin_congr; intro d
    apply sumFin_congr; intro e
    cases K.hasTet a b d e
    · simp only [Bool.false_eq_true, ite_false]; rw [R.zero_add, r_sub_zero]
    · simp only [ite_true]; rw [r_mul_sub, R.left_distrib, R.left_distrib]
  rw [hsplit]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b =>
        sumFin_congr R n _ _ (fun d => sumFin_sub R n _ _)))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b => sumFin_sub R n _ _))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_sub R n _ _), sumFin_sub R n]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b =>
        sumFin_congr R n _ _ (fun d => sumFin_add R n _ _)))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b => sumFin_add R n _ _))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_add R n _ _), sumFin_add R n]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b =>
        sumFin_congr R n _ _ (fun d => sumFin_add R n _ _)))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_congr R n _ _ (fun b => sumFin_add R n _ _))]
  rw [sumFin_congr R n _ _ (fun a => sumFin_add R n _ _), sumFin_add R n]
  have hT1 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
        if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β b d e) else R.zero)))) =
      sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w =>
        if K.hasFace u v w = true then
          R.mul (intCast R (sumFinInt n (fun a => if K.hasTet a u v w = true then c a u v w else 0))) (β u v w)
        else R.zero))) := by
    rw [sumFin_comm R n n (fun a b => sumFin R n (fun d => sumFin R n (fun e =>
          if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β b d e) else R.zero)))]
    apply sumFin_congr; intro u
    rw [sumFin_comm R n n (fun a d => sumFin R n (fun e =>
          if K.hasTet a u d e = true then R.mul (intCast R (c a u d e)) (β u d e) else R.zero))]
    apply sumFin_congr; intro v
    rw [sumFin_comm R n n (fun a w =>
          if K.hasTet a u v w = true then R.mul (intCast R (c a u v w)) (β u v w) else R.zero)]
    apply sumFin_congr; intro w
    cases hf : K.hasFace u v w
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro a
      cases ht : K.hasTet a u v w
      · rfl
      · have h1 := (K.tet_faces a u v w ht).1
        rw [hf] at h1; exact Bool.noConfusion h1
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (β u v w) n]
      apply sumFin_congr; intro a
      cases K.hasTet a u v w
      · exact (r_zero_mul R (β u v w)).symm
      · rfl
  have hT2 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
        if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β a d e) else R.zero)))) =
      sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w =>
        if K.hasFace u v w = true then
          R.mul (intCast R (sumFinInt n (fun b => if K.hasTet u b v w = true then c u b v w else 0))) (β u v w)
        else R.zero))) := by
    apply sumFin_congr; intro u
    rw [sumFin_comm R n n (fun b d => sumFin R n (fun e =>
          if K.hasTet u b d e = true then R.mul (intCast R (c u b d e)) (β u d e) else R.zero))]
    apply sumFin_congr; intro v
    rw [sumFin_comm R n n (fun b w =>
          if K.hasTet u b v w = true then R.mul (intCast R (c u b v w)) (β u v w) else R.zero)]
    apply sumFin_congr; intro w
    cases hf : K.hasFace u v w
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro b
      cases ht : K.hasTet u b v w
      · rfl
      · have h2 := (K.tet_faces u b v w ht).2.1
        rw [hf] at h2; exact Bool.noConfusion h2
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (β u v w) n]
      apply sumFin_congr; intro b
      cases K.hasTet u b v w
      · exact (r_zero_mul R (β u v w)).symm
      · rfl
  have hT3 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
        if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β a b e) else R.zero)))) =
      sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w =>
        if K.hasFace u v w = true then
          R.mul (intCast R (sumFinInt n (fun d => if K.hasTet u v d w = true then c u v d w else 0))) (β u v w)
        else R.zero))) := by
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    rw [sumFin_comm R n n (fun d w =>
          if K.hasTet u v d w = true then R.mul (intCast R (c u v d w)) (β u v w) else R.zero)]
    apply sumFin_congr; intro w
    cases hf : K.hasFace u v w
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro d
      cases ht : K.hasTet u v d w
      · rfl
      · have h3 := (K.tet_faces u v d w ht).2.2.1
        rw [hf] at h3; exact Bool.noConfusion h3
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (β u v w) n]
      apply sumFin_congr; intro d
      cases K.hasTet u v d w
      · exact (r_zero_mul R (β u v w)).symm
      · rfl
  have hT4 :
      sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
        if K.hasTet a b d e = true then R.mul (intCast R (c a b d e)) (β a b d) else R.zero)))) =
      sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w =>
        if K.hasFace u v w = true then
          R.mul (intCast R (sumFinInt n (fun e => if K.hasTet u v w e = true then c u v w e else 0))) (β u v w)
        else R.zero))) := by
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    apply sumFin_congr; intro w
    cases hf : K.hasFace u v w
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
      intro e
      cases ht : K.hasTet u v w e
      · rfl
      · have h4 := (K.tet_faces u v w e ht).2.2.2
        rw [hf] at h4; exact Bool.noConfusion h4
    · rw [if_pos rfl, ← sumFin_intCast R n, ← sumFin_mul_right R (β u v w) n]
      apply sumFin_congr; intro e
      cases K.hasTet u v w e
      · exact (r_zero_mul R (β u v w)).symm
      · rfl
  rw [hT1, hT2, hT3, hT4]
  rw [← sumFin_add R n, ← sumFin_add R n, ← sumFin_sub R n]
  unfold pair2 bdry3
  apply sumFin_congr; intro u
  rw [← sumFin_add R n, ← sumFin_add R n, ← sumFin_sub R n]
  apply sumFin_congr; intro v
  rw [← sumFin_add R n, ← sumFin_add R n, ← sumFin_sub R n]
  apply sumFin_congr; intro w
  cases K.hasFace u v w
  · simp only [Bool.false_eq_true, ite_false]; rw [R.zero_add, r_sub_zero]
  · simp only [ite_true]
    rw [intCast_sub, intCast_add, intCast_sub]
    exact r_pair3_alg R _ _ _ _ (β u v w)

/-! ### Section 3: Part 2 — Degree-1 Circular Coordinates -/

private theorem part2_smooth_lift (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α₀ : Chain1 n) (f : Cochain0 R n) (α : Cochain1 R n)
    (hα : ∀ a b : Fin n, K.hasEdge a b = true →
      α a b = R.add (intCast R (α₀ a b)) (cobdry0 R K f a b)) :
    HasCircularLift R K α f := by
  intro a b hab
  refine ⟨α₀ a b, ?_⟩
  rw [hα a b hab]
  unfold cobdry0
  rw [hab, if_pos rfl, r_add_sub_cancel]

private theorem part2_lift_periods (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (θ : Cochain0 R n) (hlift : HasCircularLift R K α θ)
    (z : Chain1 n) (hz : IsCycle1 K z) :
    ∃ m : Int, pair1 R K α z = intCast R m := by
  let δ : Cochain1 R n := fun a b => rsub R (α a b) (cobdry0 R K θ a b)
  have hsplit : pair1 R K α z = R.add (pair1 R K δ z) (pair1 R K (cobdry0 R K θ) z) := by
    unfold pair1
    rw [← sumFin_add R n]
    apply sumFin_congr; intro a
    rw [← sumFin_add R n]
    apply sumFin_congr; intro b
    cases K.hasEdge a b
    · exact (R.zero_add R.zero).symm
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, ← R.left_distrib]
      dsimp only [δ]
      rw [r_sub_add_cancel]
  have hcob : pair1 R K (cobdry0 R K θ) z = R.zero := by
    rw [part1_pair1_d0]
    unfold pair0
    rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
    intro v
    rw [hz v, intCast_zero, r_zero_mul]
  rw [hsplit, hcob, r_add_zero]
  unfold pair1
  apply sumFin_mem_intCast R n
  intro a
  apply sumFin_mem_intCast R n
  intro b
  cases hab : K.hasEdge a b
  · exact ⟨0, rfl⟩
  · rw [if_pos rfl]
    rcases hlift a b hab with ⟨m, hm⟩
    refine ⟨z a b * m, ?_⟩
    dsimp only [δ]
    unfold cobdry0
    rw [hab, if_pos rfl, hm, intCast_mul]

/-! ### Section 4: Part 3 — Degree-2 Integrality Obstruction on S^2 = partial Delta_3 -/

private theorem part3_fundCycle_isCycle : IsCycle2 sphereS2 fundCycleS2 := by
  intro u v
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

private theorem part3_cycles_generated (z : Chain2 4) (hz : IsCycle2 sphereS2 z) :
    ∃ d : Int, ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
      z a b c = d * fundCycleS2 a b c := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  have h23 : z f0 f2 f3 + z f1 f2 f3 = 0 := by
    have h := hz f2 f3
    change ((z f0 f2 f3 + (z f1 f2 f3 + (0 + (0 + 0)))) - (0 + (0 + (0 + (0 + 0))))) +
           (0 + (0 + (0 + (0 + 0)))) = 0 at h
    omega
  have h13 : z f0 f1 f3 - z f1 f2 f3 = 0 := by
    have h := hz f1 f3
    change ((z f0 f1 f3 + (0 + (0 + (0 + 0)))) - (0 + (0 + (z f1 f2 f3 + (0 + 0))))) +
           (0 + (0 + (0 + (0 + 0)))) = 0 at h
    omega
  have h12 : z f0 f1 f2 + z f1 f2 f3 = 0 := by
    have h := hz f1 f2
    change ((z f0 f1 f2 + (0 + (0 + (0 + 0)))) - (0 + (0 + (0 + (0 + 0))))) +
           (0 + (0 + (0 + (z f1 f2 f3 + 0)))) = 0 at h
    omega
  refine ⟨z f1 f2 f3, ?_⟩
  intro a b c hf
  match a, b, c with
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ => change z f1 f2 f3 = z f1 f2 f3 * 1; omega
  | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩ => change z f0 f2 f3 = z f1 f2 f3 * -1; omega
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ => change z f0 f1 f3 = z f1 f2 f3 * 1; omega
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => change z f0 f1 f2 = z f1 f2 f3 * -1; omega
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨0, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨1, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩, ⟨3, _⟩ =>
    exact Bool.noConfusion hf

private theorem part3_pullback_integral (R : CommRing) (n : Nat) (K : SimplicialComplex n)
    (Φ : Chain2 n → Chain2 4)
    (hΦ : ∀ z : Chain2 n, IsCycle2 K z → IsCycle2 sphereS2 (Φ z))
    (ω : Cochain2 R 4) (hω : pair2 R sphereS2 ω fundCycleS2 = R.one)
    (z : Chain2 n) (hz : IsCycle2 K z) :
    ∃ d : Int, pair2 R sphereS2 ω (Φ z) = intCast R d := by
  rcases part3_cycles_generated (Φ z) (hΦ z hz) with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  have hscale : pair2 R sphereS2 ω (Φ z) = R.mul (intCast R d) (pair2 R sphereS2 ω fundCycleS2) := by
    unfold pair2
    rw [← sumFin_mul_left R (intCast R d) 4]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_left R (intCast R d) 4]
    apply sumFin_congr; intro b
    rw [← sumFin_mul_left R (intCast R d) 4]
    apply sumFin_congr; intro c
    cases hf : sphereS2.hasFace a b c
    · exact (r_mul_zero R (intCast R d)).symm
    · rw [if_pos rfl, if_pos rfl, hd a b c hf, intCast_mul, R.mul_assoc]
  rw [hscale, hω, r_mul_one]

private theorem part3_cohomologous_integral (R : CommRing) (n : Nat) (K : SimplicialComplex n)
    (β : Cochain2 R n) (β₀ : Chain2 n) (η : Cochain1 R n)
    (hβ : ∀ a b c : Fin n, K.hasFace a b c = true →
      β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R K η a b c))
    (z : Chain2 n) (hz : IsCycle2 K z) :
    ∃ m : Int, pair2 R K β z = intCast R m := by
  have hsplit : pair2 R K β z =
      R.add (pair2 R K (fun a b c => intCast R (β₀ a b c)) z)
            (pair2 R K (cobdry1 R K η) z) := by
    unfold pair2
    rw [← sumFin_add R n]
    apply sumFin_congr; intro a
    rw [← sumFin_add R n]
    apply sumFin_congr; intro b
    rw [← sumFin_add R n]
    apply sumFin_congr; intro c
    cases hf : K.hasFace a b c
    · exact (R.zero_add R.zero).symm
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, hβ a b c hf, R.left_distrib]
  have hcob : pair2 R K (cobdry1 R K η) z = R.zero := by
    rw [part1_pair2_d1]
    unfold pair1
    rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
    intro u
    rw [sumFin_congr R n _ (fun _ => R.zero), sumFin_zero]
    intro v
    cases K.hasEdge u v
    · rfl
    · rw [if_pos rfl, hz u v, intCast_zero, r_zero_mul]
  rw [hsplit, hcob, r_add_zero]
  unfold pair2
  apply sumFin_mem_intCast R n; intro a
  apply sumFin_mem_intCast R n; intro b
  apply sumFin_mem_intCast R n; intro c
  cases K.hasFace a b c
  · exact ⟨0, rfl⟩
  · exact ⟨z a b c * β₀ a b c, by rw [if_pos rfl, intCast_mul]⟩

/-! ### Section 5: Part 4 — Exact Integrality Criterion on S^2, Obstruction, and Q Witness -/

private theorem pair2_sphere_fund (R : CommRing) (β : Cochain2 R 4) :
    pair2 R sphereS2 β fundCycleS2 =
    R.add (R.add (R.neg (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
                 (R.add (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩)
                        (R.neg (β ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩))))
          (β ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  change
    R.add
      (R.add
        (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
        (R.add
          (R.add R.zero (R.add R.zero (R.add (R.mul (intCast R (-1)) (β f0 f1 f2))
            (R.add (R.mul (intCast R 1) (β f0 f1 f3)) R.zero))))
          (R.add
            (R.add R.zero (R.add R.zero (R.add R.zero (R.add (R.mul (intCast R (-1)) (β f0 f2 f3)) R.zero))))
            (R.add (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero)))) R.zero))))
      (R.add
        (R.add
          (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
          (R.add
            (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
            (R.add
              (R.add R.zero (R.add R.zero (R.add R.zero (R.add (R.mul (intCast R 1) (β f1 f2 f3)) R.zero))))
              (R.add (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero)))) R.zero))))
        (R.add
          (R.add
            (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
            (R.add
              (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
              (R.add
                (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
                (R.add (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero)))) R.zero))))
          (R.add
            (R.add
              (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
              (R.add
                (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
                (R.add
                  (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero))))
                  (R.add (R.add R.zero (R.add R.zero (R.add R.zero (R.add R.zero R.zero)))) R.zero))))
            R.zero))) =
    R.add (R.add (R.neg (β f0 f1 f2)) (R.add (β f0 f1 f3) (R.neg (β f0 f2 f3)))) (β f1 f2 f3)
  have h1 : intCast R (1 : Int) = R.one := intCast_one R
  have hm1 : intCast R (-1 : Int) = R.neg R.one := by rw [intCast_neg, intCast_one]
  rw [h1, hm1, R.one_mul, R.one_mul, r_neg_mul, r_neg_mul, R.one_mul, R.one_mul]
  repeat first | rw [R.zero_add] | rw [r_add_zero]
  rw [R.add_assoc (R.neg (β f0 f1 f2)) (β f0 f1 f3) (R.neg (β f0 f2 f3))]

private theorem r_sphere_cancel (R : CommRing) (x012 x013 x023 x123 : R.Carrier) :
    x123 = R.add (R.add (R.add (R.neg x012) (R.add x013 (R.neg x023))) x123)
                 (R.add (rsub R x023 x013) x012) := by
  unfold rsub
  have hcancel :
      R.add (R.add (R.neg x012) (R.add x013 (R.neg x023)))
            (R.add (R.add x023 (R.neg x013)) x012) = R.zero := by
    rw [R.add_comm (R.add x023 (R.neg x013)) x012, r_add_four, r_neg_add, R.zero_add,
        r_add_four, R.add_comm (R.neg x023) (R.neg x013), r_add_four, R.add_neg, R.add_neg, R.zero_add]
  rw [R.add_comm (R.add (R.neg x012) (R.add x013 (R.neg x023))) x123,
      R.add_assoc, hcancel, r_add_zero]

private theorem part4_sphere_iff (R : CommRing) (β : Cochain2 R 4) :
    (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
      ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
        β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ↔
    (∃ m : Int, pair2 R sphereS2 β fundCycleS2 = intCast R m) := by
  constructor
  · rintro ⟨β₀, η, hβ⟩
    exact part3_cohomologous_integral R 4 sphereS2 β β₀ η hβ fundCycleS2 part3_fundCycle_isCycle
  · rintro ⟨m, hm⟩
    let β₀ : Chain2 4 := fun a b c =>
      if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then m else 0
    let η : Cochain1 R 4 := fun u v =>
      if u.val = 1 ∧ v.val = 2 then β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      else if u.val = 1 ∧ v.val = 3 then β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      else if u.val = 2 ∧ v.val = 3 then β ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      else R.zero
    refine ⟨β₀, η, ?_⟩
    intro a b c hf
    match a, b, c with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
      change β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
        R.add (intCast R 0) (R.add (rsub R (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) R.zero) R.zero)
      rw [intCast_zero, R.zero_add, r_sub_zero, r_add_zero]
    | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ =>
      change β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ =
        R.add (intCast R 0) (R.add (rsub R (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩) R.zero) R.zero)
      rw [intCast_zero, R.zero_add, r_sub_zero, r_add_zero]
    | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩ =>
      change β ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
        R.add (intCast R 0) (R.add (rsub R (β ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) R.zero) R.zero)
      rw [intCast_zero, R.zero_add, r_sub_zero, r_add_zero]
    | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ =>
      change β ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
        R.add (intCast R m)
          (R.add (rsub R (β ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)
                         (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩))
                 (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
      rw [← hm, pair2_sphere_fund]
      exact r_sphere_cancel R _ _ _ _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨0, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨1, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩, ⟨3, _⟩ =>
      exact Bool.noConfusion hf

private theorem part4_obstruction (R : CommRing) (half : R.Carrier)
    (hhalf : R.add half half = R.one)
    (hno : ∀ m : Int, R.add (intCast R m) (intCast R m) ≠ R.one) :
    ∃ β : Cochain2 R 4,
      IsCocycle2 R sphereS2 β ∧
      pair2 R sphereS2 β fundCycleS2 = half ∧
      ¬ (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
          ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
            β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ∧
      ∀ (Φ : Chain2 4 → Chain2 4),
        (∀ z : Chain2 4, IsCycle2 sphereS2 z → IsCycle2 sphereS2 (Φ z)) →
        ∀ (ω : Cochain2 R 4),
          pair2 R sphereS2 ω fundCycleS2 = R.one →
          pair2 R sphereS2 ω (Φ fundCycleS2) ≠ pair2 R sphereS2 β fundCycleS2 := by
  let β : Cochain2 R 4 := fun a b c =>
    if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then half else R.zero
  have hper : pair2 R sphereS2 β fundCycleS2 = half := by
    rw [pair2_sphere_fund]
    change R.add (R.add (R.neg R.zero) (R.add R.zero (R.neg R.zero))) half = half
    rw [r_neg_zero, R.zero_add, R.zero_add, R.zero_add]
  refine ⟨β, ?_, hper, ?_, ?_⟩
  · intro a b c d; rfl
  · intro hex
    rcases (part4_sphere_iff R β).mp hex with ⟨m, hm⟩
    rw [hper] at hm
    have h1 := hhalf
    rw [hm] at h1
    exact hno m h1
  · intro Φ hΦ ω hω heq
    rcases part3_pullback_integral R 4 sphereS2 Φ hΦ ω hω fundCycleS2 part3_fundCycle_isCycle with ⟨d, hd⟩
    rw [hd, hper] at heq
    have h1 := hhalf
    rw [← heq] at h1
    exact hno d h1

/-! ### Section 6: Constructive Q Witness (Zero Classical.choice) -/

private def ratRel (x y : Int × Nat) : Prop :=
  x.1 * ((y.2 + 1 : Nat) : Int) = y.1 * ((x.2 + 1 : Nat) : Int)

private def QCar : Type := Quot ratRel

private def qLift2 (f : Int × Nat → Int × Nat → QCar)
    (hr : ∀ a b1 b2, ratRel b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, ratRel a1 a2 → f a1 b = f a2 b) : QCar → QCar → QCar :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a1 a2 ha => funext (fun y => @Quot.ind _ ratRel (fun z => Quot.lift (f a1) (hr a1) z = Quot.lift (f a2) (hr a2) z) (fun b => hl a1 a2 b ha) y))

private theorem ratRel_mul_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  Int.eq_of_mul_eq_mul_right hc h

private def qZero : QCar := Quot.mk ratRel (0, 0)
private def qOne : QCar := Quot.mk ratRel (1, 0)
private def qHalf : QCar := Quot.mk ratRel (1, 1)

private def qNeg : QCar → QCar :=
  Quot.lift (fun x => Quot.mk ratRel (-x.1, x.2)) (by
    intro x y h
    apply Quot.sound
    show (-x.1) * ((y.2 + 1 : Nat) : Int) = (-y.1) * ((x.2 + 1 : Nat) : Int)
    rw [Int.neg_mul, Int.neg_mul, h])

private def qAddPair (x y : Int × Nat) : Int × Nat :=
  (x.1 * ((y.2 + 1 : Nat) : Int) + y.1 * ((x.2 + 1 : Nat) : Int), (x.2 + 1) * (y.2 + 1) - 1)

private theorem nat_succ_mul_sub (m n : Nat) :
    (((m + 1) * (n + 1) - 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
  have hpos : 1 ≤ (m + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le n))
  rw [Nat.sub_add_cancel hpos]
  exact Int.natCast_mul (m + 1) (n + 1)

private theorem qAddPair_den (x y : Int × Nat) :
    (((qAddPair x y).2 + 1 : Nat) : Int) = ((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) := by
  have hpos : 1 ≤ (x.2 + 1) * (y.2 + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le x.2)) (Nat.succ_le_succ (Nat.zero_le y.2))
  dsimp only [qAddPair]
  rw [Nat.sub_add_cancel hpos]
  exact Int.natCast_mul (x.2 + 1) (y.2 + 1)

private def qAdd : QCar → QCar → QCar :=
  qLift2 (fun x y => Quot.mk ratRel (qAddPair x y))
    (by
      intro a b1 b2 hb
      apply Quot.sound
      show (qAddPair a b1).1 * (((qAddPair a b2).2 + 1 : Nat) : Int) =
           (qAddPair a b2).1 * (((qAddPair a b1).2 + 1 : Nat) : Int)
      rw [qAddPair_den, qAddPair_den]
      dsimp only [qAddPair, ratRel] at hb ⊢
      have h1 : (a.1 * ((b1.2 + 1 : Nat) : Int) + b1.1 * ((a.2 + 1 : Nat) : Int)) *
                (((a.2 + 1 : Nat) : Int) * ((b2.2 + 1 : Nat) : Int)) =
                a.1 * ((b1.2 + 1 : Nat) : Int) * (((a.2 + 1 : Nat) : Int) * ((b2.2 + 1 : Nat) : Int)) +
                (b1.1 * ((b2.2 + 1 : Nat) : Int)) * (((a.2 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int)) := by
        rw [Int.add_mul]
        congr 1
        rw [Int.mul_assoc b1.1, ← Int.mul_assoc ((a.2 + 1 : Nat) : Int),
            Int.mul_comm (((a.2 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int)) ((b2.2 + 1 : Nat) : Int),
            ← Int.mul_assoc]
      have h2 : (a.1 * ((b2.2 + 1 : Nat) : Int) + b2.1 * ((a.2 + 1 : Nat) : Int)) *
                (((a.2 + 1 : Nat) : Int) * ((b1.2 + 1 : Nat) : Int)) =
                a.1 * ((b1.2 + 1 : Nat) : Int) * (((a.2 + 1 : Nat) : Int) * ((b2.2 + 1 : Nat) : Int)) +
                (b2.1 * ((b1.2 + 1 : Nat) : Int)) * (((a.2 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int)) := by
        rw [Int.add_mul]
        congr 1
        · rw [Int.mul_assoc a.1, Int.mul_assoc a.1]
          congr 1
          rw [← Int.mul_assoc ((b1.2 + 1 : Nat) : Int), Int.mul_comm ((b2.2 + 1 : Nat) : Int) (((a.2 + 1 : Nat) : Int) * ((b1.2 + 1 : Nat) : Int)),
              Int.mul_comm ((a.2 + 1 : Nat) : Int) ((b1.2 + 1 : Nat) : Int),
              Int.mul_assoc ((b1.2 + 1 : Nat) : Int), Int.mul_comm ((a.2 + 1 : Nat) : Int) ((b2.2 + 1 : Nat) : Int),
              ← Int.mul_assoc ((b1.2 + 1 : Nat) : Int)]
        · rw [Int.mul_assoc b2.1, ← Int.mul_assoc ((a.2 + 1 : Nat) : Int),
              Int.mul_comm (((a.2 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int)) ((b1.2 + 1 : Nat) : Int),
              ← Int.mul_assoc]
      rw [h1, h2, hb])
    (by
      intro a1 a2 b ha
      apply Quot.sound
      show (qAddPair a1 b).1 * (((qAddPair a2 b).2 + 1 : Nat) : Int) =
           (qAddPair a2 b).1 * (((qAddPair a1 b).2 + 1 : Nat) : Int)
      rw [qAddPair_den, qAddPair_den]
      dsimp only [qAddPair, ratRel] at ha ⊢
      have h1 : (a1.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a1.2 + 1 : Nat) : Int)) *
                (((a2.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) =
                (a1.1 * ((a2.2 + 1 : Nat) : Int)) * (((b.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) +
                b.1 * (((a1.2 + 1 : Nat) : Int) * ((a2.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) := by
        rw [Int.add_mul]
        congr 1
        · rw [Int.mul_assoc a1.1, ← Int.mul_assoc ((b.2 + 1 : Nat) : Int),
              Int.mul_comm ((b.2 + 1 : Nat) : Int) ((a2.2 + 1 : Nat) : Int),
              Int.mul_assoc ((a2.2 + 1 : Nat) : Int), ← Int.mul_assoc a1.1]
        · rw [Int.mul_assoc b.1, Int.mul_assoc ((a1.2 + 1 : Nat) : Int)]
      have h2 : (a2.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a2.2 + 1 : Nat) : Int)) *
                (((a1.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) =
                (a2.1 * ((a1.2 + 1 : Nat) : Int)) * (((b.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) +
                b.1 * (((a1.2 + 1 : Nat) : Int) * ((a2.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) := by
        rw [Int.add_mul]
        congr 1
        · rw [Int.mul_assoc a2.1, ← Int.mul_assoc ((b.2 + 1 : Nat) : Int),
              Int.mul_comm ((b.2 + 1 : Nat) : Int) ((a1.2 + 1 : Nat) : Int),
              Int.mul_assoc ((a1.2 + 1 : Nat) : Int), ← Int.mul_assoc a2.1]
        · rw [Int.mul_assoc b.1, ← Int.mul_assoc ((a2.2 + 1 : Nat) : Int),
              Int.mul_comm ((a2.2 + 1 : Nat) : Int) ((a1.2 + 1 : Nat) : Int)]
      rw [h1, h2, ha])

private def qMulPair (x y : Int × Nat) : Int × Nat :=
  (x.1 * y.1, (x.2 + 1) * (y.2 + 1) - 1)

private theorem qMulPair_den (x y : Int × Nat) :
    (((qMulPair x y).2 + 1 : Nat) : Int) = ((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) :=
  qAddPair_den x y

private def qMul : QCar → QCar → QCar :=
  qLift2 (fun x y => Quot.mk ratRel (qMulPair x y))
    (by
      intro a b1 b2 hb
      apply Quot.sound
      show (qMulPair a b1).1 * (((qMulPair a b2).2 + 1 : Nat) : Int) =
           (qMulPair a b2).1 * (((qMulPair a b1).2 + 1 : Nat) : Int)
      rw [qMulPair_den, qMulPair_den]
      dsimp only [qMulPair, ratRel] at hb ⊢
      have h1 : (a.1 * b1.1) * (((a.2 + 1 : Nat) : Int) * ((b2.2 + 1 : Nat) : Int)) =
                (a.1 * ((a.2 + 1 : Nat) : Int)) * (b1.1 * ((b2.2 + 1 : Nat) : Int)) := by
        rw [Int.mul_assoc a.1, ← Int.mul_assoc b1.1,
            Int.mul_comm b1.1 ((a.2 + 1 : Nat) : Int),
            Int.mul_assoc ((a.2 + 1 : Nat) : Int), ← Int.mul_assoc a.1]
      have h2 : (a.1 * b2.1) * (((a.2 + 1 : Nat) : Int) * ((b1.2 + 1 : Nat) : Int)) =
                (a.1 * ((a.2 + 1 : Nat) : Int)) * (b2.1 * ((b1.2 + 1 : Nat) : Int)) := by
        rw [Int.mul_assoc a.1, ← Int.mul_assoc b2.1,
            Int.mul_comm b2.1 ((a.2 + 1 : Nat) : Int),
            Int.mul_assoc ((a.2 + 1 : Nat) : Int), ← Int.mul_assoc a.1]
      rw [h1, h2, hb])
    (by
      intro a1 a2 b ha
      apply Quot.sound
      show (qMulPair a1 b).1 * (((qMulPair a2 b).2 + 1 : Nat) : Int) =
           (qMulPair a2 b).1 * (((qMulPair a1 b).2 + 1 : Nat) : Int)
      rw [qMulPair_den, qMulPair_den]
      dsimp only [qMulPair, ratRel] at ha ⊢
      have h1 : (a1.1 * b.1) * (((a2.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) =
                (a1.1 * ((a2.2 + 1 : Nat) : Int)) * (b.1 * ((b.2 + 1 : Nat) : Int)) := by
        rw [Int.mul_assoc a1.1, ← Int.mul_assoc b.1,
            Int.mul_comm b.1 ((a2.2 + 1 : Nat) : Int),
            Int.mul_assoc ((a2.2 + 1 : Nat) : Int), ← Int.mul_assoc a1.1]
      have h2 : (a2.1 * b.1) * (((a1.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) =
                (a2.1 * ((a1.2 + 1 : Nat) : Int)) * (b.1 * ((b.2 + 1 : Nat) : Int)) := by
        rw [Int.mul_assoc a2.1, ← Int.mul_assoc b.1,
            Int.mul_comm b.1 ((a1.2 + 1 : Nat) : Int),
            Int.mul_assoc ((a1.2 + 1 : Nat) : Int), ← Int.mul_assoc a2.1]
      rw [h1, h2, ha])

private theorem q_add_assoc_alg (a b c da db dc : Int) :
    ((a * db + b * da) * dc + c * (da * db)) * (da * (db * dc)) =
    (a * (db * dc) + (b * dc + c * db) * da) * (da * db * dc) := by
  have hden : da * (db * dc) = (da * db) * dc := (Int.mul_assoc da db dc).symm
  rw [hden]
  congr 1
  rw [Int.add_mul, Int.mul_assoc a db dc, Int.mul_assoc b da dc, Int.add_assoc]
  congr 1
  rw [Int.add_mul, Int.mul_comm da dc, ← Int.mul_assoc b dc da, Int.mul_comm da db, ← Int.mul_assoc c db da]

private theorem q_distrib_alg (a b c da db dc : Int) :
    a * (b * dc + c * db) * (da * db * (da * dc)) =
    (a * b * (da * dc) + a * c * (da * db)) * (da * (db * dc)) := by
  have hL : a * (b * dc + c * db) * (da * db * (da * dc)) =
            (a * b * dc + a * c * db) * (da * (da * (db * dc))) := by
    rw [Int.mul_add, ← Int.mul_assoc a b dc, ← Int.mul_assoc a c db]
    congr 1
    rw [Int.mul_assoc da db (da * dc), ← Int.mul_assoc db da dc,
        Int.mul_comm db da, Int.mul_assoc da db dc]
  have hR : (a * b * (da * dc) + a * c * (da * db)) * (da * (db * dc)) =
            (a * b * dc + a * c * db) * (da * (da * (db * dc))) := by
    have h1 : a * b * (da * dc) = a * b * dc * da := by
      rw [Int.mul_comm da dc, ← Int.mul_assoc]
    have h2 : a * c * (da * db) = a * c * db * da := by
      rw [Int.mul_comm da db, ← Int.mul_assoc]
    rw [h1, h2, ← Int.add_mul, Int.mul_assoc]
  rw [hL, hR]

private def qCommRing : CommRing where
  Carrier := QCar
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    show (qAddPair (qAddPair a b) c).1 * (((qAddPair a (qAddPair b c)).2 + 1 : Nat) : Int) =
         (qAddPair a (qAddPair b c)).1 * (((qAddPair (qAddPair a b) c).2 + 1 : Nat) : Int)
    rw [qAddPair_den, qAddPair_den, qAddPair_den, qAddPair_den]
    dsimp only [qAddPair]
    rw [nat_succ_mul_sub, nat_succ_mul_sub]
    exact q_add_assoc_alg a.1 b.1 c.1 ((a.2 + 1 : Nat) : Int) ((b.2 + 1 : Nat) : Int) ((c.2 + 1 : Nat) : Int)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    show (qAddPair (0, 0) a).1 * ((a.2 + 1 : Nat) : Int) =
         a.1 * (((qAddPair (0, 0) a).2 + 1 : Nat) : Int)
    rw [qAddPair_den]
    dsimp only [qAddPair]
    show (0 * ((a.2 + 1 : Nat) : Int) + a.1 * 1) * ((a.2 + 1 : Nat) : Int) =
         a.1 * (1 * ((a.2 + 1 : Nat) : Int))
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    show (qAddPair a (-a.1, a.2)).1 * ((0 + 1 : Nat) : Int) =
         0 * (((qAddPair a (-a.1, a.2)).2 + 1 : Nat) : Int)
    dsimp only [qAddPair]
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    show (qAddPair a b).1 * (((qAddPair b a).2 + 1 : Nat) : Int) =
         (qAddPair b a).1 * (((qAddPair a b).2 + 1 : Nat) : Int)
    rw [qAddPair_den, qAddPair_den]
    dsimp only [qAddPair]
    rw [Int.add_comm (a.1 * ((b.2 + 1 : Nat) : Int)), Int.mul_comm ((b.2 + 1 : Nat) : Int)]
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    show (qMulPair (qMulPair a b) c).1 * (((qMulPair a (qMulPair b c)).2 + 1 : Nat) : Int) =
         (qMulPair a (qMulPair b c)).1 * (((qMulPair (qMulPair a b) c).2 + 1 : Nat) : Int)
    rw [qMulPair_den, qMulPair_den, qMulPair_den, qMulPair_den]
    dsimp only [qMulPair]
    rw [Int.mul_assoc a.1 b.1 c.1, Int.mul_assoc ((a.2 + 1 : Nat) : Int)]
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    show (qMulPair (1, 0) a).1 * ((a.2 + 1 : Nat) : Int) =
         a.1 * (((qMulPair (1, 0) a).2 + 1 : Nat) : Int)
    rw [qMulPair_den]
    dsimp only [qMulPair]
    show 1 * a.1 * ((a.2 + 1 : Nat) : Int) = a.1 * (1 * ((a.2 + 1 : Nat) : Int))
    rw [Int.one_mul, Int.one_mul]
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    show (qMulPair a b).1 * (((qMulPair b a).2 + 1 : Nat) : Int) =
         (qMulPair b a).1 * (((qMulPair a b).2 + 1 : Nat) : Int)
    rw [qMulPair_den, qMulPair_den]
    dsimp only [qMulPair]
    rw [Int.mul_comm a.1 b.1, Int.mul_comm ((b.2 + 1 : Nat) : Int)]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    show (qMulPair a (qAddPair b c)).1 * (((qAddPair (qMulPair a b) (qMulPair a c)).2 + 1 : Nat) : Int) =
         (qAddPair (qMulPair a b) (qMulPair a c)).1 * (((qMulPair a (qAddPair b c)).2 + 1 : Nat) : Int)
    rw [qAddPair_den, qMulPair_den, qMulPair_den, qMulPair_den, qAddPair_den]
    dsimp only [qMulPair, qAddPair]
    rw [nat_succ_mul_sub, nat_succ_mul_sub]
    exact q_distrib_alg a.1 b.1 c.1 ((a.2 + 1 : Nat) : Int) ((b.2 + 1 : Nat) : Int) ((c.2 + 1 : Nat) : Int)

private theorem q_natCast (k : Nat) :
    natCast qCommRing k = Quot.mk ratRel ((k : Int), 0) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    show qAdd (natCast qCommRing m) qOne = Quot.mk ratRel (((m + 1 : Nat) : Int), 0)
    rw [ih]
    apply Quot.sound
    show (qAddPair ((m : Int), 0) (1, 0)).1 * ((0 + 1 : Nat) : Int) =
         ((m + 1 : Nat) : Int) * (((qAddPair ((m : Int), 0) (1, 0)).2 + 1 : Nat) : Int)
    dsimp only [qAddPair]
    omega

private theorem q_intCast (m : Int) :
    intCast qCommRing m = Quot.mk ratRel (m, 0) := by
  cases m with
  | ofNat k => exact q_natCast k
  | negSucc k =>
    show qNeg (natCast qCommRing (k + 1)) = Quot.mk ratRel (Int.negSucc k, 0)
    rw [q_natCast]
    apply Quot.sound
    show (-((k + 1 : Nat) : Int)) * ((0 + 1 : Nat) : Int) =
         Int.negSucc k * ((0 + 1 : Nat) : Int)
    rw [Int.negSucc_eq, Int.natCast_add]; rfl

private def qIsOne : QCar → Prop :=
  Quot.lift (fun x => x.1 = ((x.2 + 1 : Nat) : Int)) (by
    intro x y h
    apply propext
    dsimp only [ratRel] at h
    have hx : ((x.2 + 1 : Nat) : Int) ≠ 0 := by omega
    have hy : ((y.2 + 1 : Nat) : Int) ≠ 0 := by omega
    constructor
    · intro h1
      rw [h1, Int.mul_comm] at h
      exact (ratRel_mul_cancel hx h).symm
    · intro h2
      rw [h2, Int.mul_comm ((y.2 + 1 : Nat) : Int)] at h
      exact ratRel_mul_cancel hy h)

private theorem part4_witness :
    ∃ (R : CommRing) (half : R.Carrier),
      R.add half half = R.one ∧
      ∀ m : Int, R.add (intCast R m) (intCast R m) ≠ R.one := by
  refine ⟨qCommRing, qHalf, ?_, ?_⟩
  · apply Quot.sound
    show (qAddPair (1, 1) (1, 1)).1 * ((0 + 1 : Nat) : Int) =
         1 * (((qAddPair (1, 1) (1, 1)).2 + 1 : Nat) : Int)
    rfl
  · intro m heq
    change qAdd (intCast qCommRing m) (intCast qCommRing m) = qOne at heq
    rw [q_intCast] at heq
    have h1 := congrArg qIsOne heq
    have hone : qIsOne qOne := rfl
    have h2 : qIsOne (qAdd (Quot.mk ratRel (m, 0)) (Quot.mk ratRel (m, 0))) := h1.mpr hone
    change m * 1 + m * 1 = ((1 * 1 - 1 + 1 : Nat) : Int) at h2
    omega

end OMA.S_mo_484065

theorem OMA.solution : type_of% @OMA.S_mo_484065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R n K
    exact ⟨OMA.S_mo_484065.part1_d1_d0 R K,
           OMA.S_mo_484065.part1_d2_d1 R K,
           OMA.S_mo_484065.part1_pair1_d0 R K,
           OMA.S_mo_484065.part1_pair2_d1 R K,
           OMA.S_mo_484065.part1_pair3_d2 R K⟩
  · intro R n K
    exact ⟨OMA.S_mo_484065.part2_smooth_lift R K,
           OMA.S_mo_484065.part2_lift_periods R K⟩
  · exact ⟨OMA.S_mo_484065.part3_fundCycle_isCycle,
           OMA.S_mo_484065.part3_cycles_generated,
           OMA.S_mo_484065.part3_pullback_integral,
           OMA.S_mo_484065.part3_cohomologous_integral⟩
  · exact ⟨OMA.S_mo_484065.part4_sphere_iff,
           OMA.S_mo_484065.part4_obstruction,
           OMA.S_mo_484065.part4_witness⟩
