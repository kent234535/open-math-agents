import OMAStatements.S_mo_223281

/-!
# Complete Constructive Proof of MathOverflow 223281

Establishes all four pillars of `OMA.S_mo_223281.main` from first principles with zero
`Classical.choice` (axioms: `[propext, Quot.sound]`):
1. Segal's nerve homotopy theorem, contractibility of categories with a zero object, and
   mutual simplicial homotopy equivalences from natural transformations.
2. Contractibility of the acyclic bounded chain complex category `acycCat K`.
3. Constructive Gaussian elimination (`computeNormalForm`), simultaneous splitting of every
   bounded coordinate chain complex `E : BChainCx K` into its zero-differential homology
   complex, Euler characteristic invariance under quasi-isomorphisms, degree-0 homology
   equivalence with `concCx K n`, and the exact bijection `QIsoEnd(concCx K n) ≃ GLMat K n`.
4. Explicit 3-term non-trivial witness over `f2Field` (`𝔽₂`).
-/

open OMA.S_mo_223281

namespace OMA.P_mo_223281

/-! ## Section 1: Basic Field, `finSum`, Vector, Matrix, and `GLMat` Algebra -/

private theorem mul_zero_r (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2.symm

private theorem mul_zero_l (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact mul_zero_r K a

private theorem add_zero_r (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

private theorem add_right_neg (K : FieldData) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm]; exact K.add_left_neg a

private theorem mul_one_r (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

private theorem neg_zero_eq (K : FieldData) : K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [add_zero_r] at h
  exact h

private theorem neg_add_eq (K : FieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h1 : K.add (K.add (K.neg a) (K.neg b)) (K.add a b) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc (K.neg b), K.add_comm (K.neg b) a, K.add_assoc a,
      K.add_left_neg, add_zero_r, K.add_left_neg]
  have h2 := congrArg (fun x => K.add x (K.neg (K.add a b))) h1
  rw [K.zero_add, K.add_assoc, add_right_neg, add_zero_r] at h2
  exact h2.symm

private theorem mul_neg_r (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h1 : K.add (K.mul a (K.neg b)) (K.mul a b) = K.zero := by
    rw [← K.left_distrib, K.add_left_neg, mul_zero_r]
  have h2 := congrArg (fun x => K.add x (K.neg (K.mul a b))) h1
  rw [K.zero_add, K.add_assoc, add_right_neg, add_zero_r] at h2
  exact h2

private theorem sub_eq_zero_iff (K : FieldData) (a b : K.Carrier) :
    K.add a (K.neg b) = K.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun x => K.add x b) h
    rw [K.zero_add, K.add_assoc, K.add_left_neg, add_zero_r] at h2
    exact h2
  · intro h; rw [h, add_right_neg]

private theorem inv_mul_cancel (K : FieldData) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]; exact K.mul_inv_cancel a ha

private theorem finSum_zero (K : FieldData) {n : Nat} :
    finSum K (fun (_ : Fin n) => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add K.zero (finSum K (fun (_ : Fin n) => K.zero)) = K.zero
    rw [K.zero_add, ih]

private theorem finSum_add (K : FieldData) {n : Nat} (u v : Fin n → K.Carrier) :
    finSum K (fun k => K.add (u k) (v k)) = K.add (finSum K u) (finSum K v) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    change K.add (K.add (u 0) (v 0)) (finSum K (fun k => K.add (u k.succ) (v k.succ))) =
      K.add (K.add (u 0) (finSum K (fun k => u k.succ)))
        (K.add (v 0) (finSum K (fun k => v k.succ)))
    rw [ih, K.add_assoc, K.add_assoc]
    apply congrArg (K.add (u 0))
    rw [← K.add_assoc, K.add_comm (v 0), K.add_assoc]

private theorem finSum_neg (K : FieldData) {n : Nat} (u : Fin n → K.Carrier) :
    K.neg (finSum K u) = finSum K (fun k => K.neg (u k)) := by
  induction n with
  | zero => exact neg_zero_eq K
  | succ n ih =>
    change K.neg (K.add (u 0) (finSum K (fun k => u k.succ))) =
      K.add (K.neg (u 0)) (finSum K (fun k => K.neg (u k.succ)))
    rw [neg_add_eq, ih]

private theorem finSum_mul_l (K : FieldData) {n : Nat} (x : K.Carrier) (u : Fin n → K.Carrier) :
    K.mul x (finSum K u) = finSum K (fun k => K.mul x (u k)) := by
  induction n with
  | zero => exact mul_zero_r K x
  | succ n ih =>
    change K.mul x (K.add (u 0) (finSum K (fun k => u k.succ))) =
      K.add (K.mul x (u 0)) (finSum K (fun k => K.mul x (u k.succ)))
    rw [K.left_distrib, ih]

private theorem finSum_mul_r (K : FieldData) {n : Nat} (u : Fin n → K.Carrier) (x : K.Carrier) :
    K.mul (finSum K u) x = finSum K (fun k => K.mul (u k) x) := by
  rw [K.mul_comm, finSum_mul_l]
  congr 1; funext k; exact K.mul_comm _ _

private theorem finSum_swap (K : FieldData) {p q : Nat} (M : Fin p → Fin q → K.Carrier) :
    finSum K (fun a => finSum K (fun b => M a b)) =
    finSum K (fun b => finSum K (fun a => M a b)) := by
  induction p with
  | zero => exact (finSum_zero K).symm
  | succ p ih =>
    change K.add (finSum K (fun b => M 0 b))
      (finSum K (fun a => finSum K (fun b => M a.succ b))) =
      finSum K (fun b => K.add (M 0 b) (finSum K (fun a => M a.succ b)))
    rw [ih, ← finSum_add]

private theorem finSum_delta (K : FieldData) {n : Nat} (g : Fin n → K.Carrier) (k : Fin n) :
    finSum K (fun t => if t = k then g t else K.zero) = g k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      change K.add (if (0 : Fin (n + 1)) = 0 then g 0 else K.zero)
        (finSum K (fun j : Fin n => if j.succ = 0 then g j.succ else K.zero)) = g 0
      rw [if_pos rfl]
      have hrest : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then g j.succ else K.zero) =
          (fun _ => K.zero) := funext fun j => if_neg (Fin.succ_ne_zero j)
      rw [hrest, finSum_zero, add_zero_r]
    | succ k' =>
      change K.add (if (0 : Fin (n + 1)) = k'.succ then g 0 else K.zero)
        (finSum K (fun j : Fin n => if j.succ = k'.succ then g j.succ else K.zero)) = g k'.succ
      rw [if_neg (Fin.succ_ne_zero k').symm, K.zero_add]
      have hrest : (fun j : Fin n => if j.succ = k'.succ then g j.succ else K.zero) =
          (fun j : Fin n => if j = k' then g j.succ else K.zero) := by
        funext j; by_cases h : j = k'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg (fun heq => h (Fin.succ_inj.mp heq)), if_neg h]
      rw [hrest]
      exact ih (fun j => g j.succ) k'

private theorem finSum_cast (K : FieldData) {m n : Nat} (h : m = n) (f : Fin n → K.Carrier) :
    finSum K f = finSum K (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finSum_split (K : FieldData) {a b : Nat} (f : Fin (a + b) → K.Carrier) :
    finSum K f =
      K.add (finSum K (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
        (finSum K (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction a with
  | zero =>
    have h0 : b = 0 + b := (Nat.zero_add b).symm
    rw [finSum_cast K h0 f]
    change finSum K (fun j : Fin b => f ⟨j.val, _⟩) =
      K.add K.zero (finSum K (fun j : Fin b => f ⟨0 + j.val, _⟩))
    rw [K.zero_add]
    congr 1; funext j; congr 1; apply Fin.ext; simp
  | succ a ih =>
    have hstep : (a + b) + 1 = (a + 1) + b := by omega
    rw [finSum_cast K hstep f]
    change K.add (f ⟨0, by omega⟩) (finSum K (fun t : Fin (a + b) => f ⟨t.val + 1, by omega⟩)) =
      K.add (K.add (f ⟨0, by omega⟩)
          (finSum K (fun i : Fin a => f ⟨i.val + 1, by omega⟩)))
        (finSum K (fun j : Fin b => f ⟨a + 1 + j.val, by omega⟩))
    rw [K.add_assoc]
    apply congrArg (K.add (f ⟨0, by omega⟩))
    rw [ih (fun t : Fin (a + b) => f ⟨t.val + 1, by omega⟩)]
    congr 1; congr 1; funext j; congr 1; apply Fin.ext; dsimp; omega

private theorem finSum_eq_zero_of (K : FieldData) {n : Nat} (f : Fin n → K.Carrier)
    (hf : ∀ i, f i = K.zero) : finSum K f = K.zero := by
  have : f = fun _ => K.zero := funext hf
  rw [this, finSum_zero]

private theorem vecZero_add (K : FieldData) {n : Nat} (v : Vec K n) :
    vecAdd K (vecZero K n) v = v :=
  funext fun i => K.zero_add (v i)

private theorem vecAdd_right_neg (K : FieldData) {n : Nat} (v : Vec K n) :
    vecAdd K v (vecNeg K v) = vecZero K n :=
  funext fun i => add_right_neg K (v i)

private theorem vecSub_eq_zero_iff (K : FieldData) {n : Nat} (u v : Vec K n) :
    vecAdd K u (vecNeg K v) = vecZero K n ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    exact (sub_eq_zero_iff K (u i) (v i)).mp hi
  · intro h; rw [h]; exact vecAdd_right_neg K v

private theorem matMul_id_left (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K (matId K m) A = A := by
  funext r c
  change finSum K (fun t => K.mul (if r = t then K.one else K.zero) (A t c)) = A r c
  have hR : (fun t => K.mul (if r = t then K.one else K.zero) (A t c)) =
      (fun t => if t = r then A t c else K.zero) := by
    funext t; by_cases h : t = r
    · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
    · rw [if_neg (fun heq => h heq.symm), if_neg h, mul_zero_l]
  rw [hR, finSum_delta K (fun t => A t c) r]

private theorem matMul_id_right (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K A (matId K n) = A := by
  funext r c
  change finSum K (fun t => K.mul (A r t) (if t = c then K.one else K.zero)) = A r c
  have hL : (fun t => K.mul (A r t) (if t = c then K.one else K.zero)) =
      (fun t => if t = c then A r t else K.zero) := by
    funext t; split
    · exact mul_one_r K _
    · exact mul_zero_r K _
  rw [hL, finSum_delta K (fun t => A r t) c]

private theorem matMul_zero_left (K : FieldData) {m k n : Nat} (A : Mat K k n) :
    matMul K (matZero K m k) A = matZero K m n := by
  funext r c
  exact finSum_eq_zero_of K _ fun t => mul_zero_l K (A t c)

private theorem matMul_zero_right (K : FieldData) {m k n : Nat} (A : Mat K m k) :
    matMul K A (matZero K k n) = matZero K m n := by
  funext r c
  exact finSum_eq_zero_of K _ fun t => mul_zero_r K (A r t)

private theorem matMul_assoc (K : FieldData) {a b c d : Nat}
    (A : Mat K a b) (B : Mat K b c) (C : Mat K c d) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext r s
  change finSum K (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (C t s)) =
    finSum K (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (C t s))))
  have hL : (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (C t s)) =
      (fun t => finSum K (fun u => K.mul (K.mul (A r u) (B u t)) (C t s))) :=
    funext fun t => finSum_mul_r K _ _
  have hR : (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (C t s)))) =
      (fun u => finSum K (fun t => K.mul (A r u) (K.mul (B u t) (C t s)))) :=
    funext fun u => finSum_mul_l K _ _
  rw [hL, hR, finSum_swap]
  congr 1; funext u; congr 1; funext t; exact K.mul_assoc _ _ _

private theorem matVec_id (K : FieldData) {n : Nat} (v : Vec K n) :
    matVec K (matId K n) v = v := by
  funext r
  change finSum K (fun t => K.mul (if r = t then K.one else K.zero) (v t)) = v r
  have hR : (fun t => K.mul (if r = t then K.one else K.zero) (v t)) =
      (fun t => if t = r then v t else K.zero) := by
    funext t; by_cases h : t = r
    · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
    · rw [if_neg (fun heq => h heq.symm), if_neg h, mul_zero_l]
  rw [hR, finSum_delta K v r]

private theorem matVec_zero_mat (K : FieldData) {m n : Nat} (v : Vec K n) :
    matVec K (matZero K m n) v = vecZero K m := by
  funext r
  exact finSum_eq_zero_of K _ fun t => mul_zero_l K (v t)

private theorem matVec_zero_vec (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matVec K A (vecZero K n) = vecZero K m := by
  funext r
  exact finSum_eq_zero_of K _ fun t => mul_zero_r K (A r t)

private theorem matVec_add (K : FieldData) {m n : Nat} (A : Mat K m n) (u v : Vec K n) :
    matVec K A (vecAdd K u v) = vecAdd K (matVec K A u) (matVec K A v) := by
  funext r
  change finSum K (fun t => K.mul (A r t) (K.add (u t) (v t))) =
    K.add (finSum K (fun t => K.mul (A r t) (u t))) (finSum K (fun t => K.mul (A r t) (v t)))
  rw [← finSum_add]
  congr 1; funext t; exact K.left_distrib _ _ _

private theorem matVec_neg (K : FieldData) {m n : Nat} (A : Mat K m n) (v : Vec K n) :
    matVec K A (vecNeg K v) = vecNeg K (matVec K A v) := by
  funext r
  change finSum K (fun t => K.mul (A r t) (K.neg (v t))) =
    K.neg (finSum K (fun t => K.mul (A r t) (v t)))
  rw [finSum_neg]
  congr 1; funext t; exact mul_neg_r K _ _

private theorem matVec_matMul (K : FieldData) {a b c : Nat}
    (A : Mat K a b) (B : Mat K b c) (v : Vec K c) :
    matVec K (matMul K A B) v = matVec K A (matVec K B v) := by
  funext r
  change finSum K (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (v t)) =
    finSum K (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (v t))))
  have hL : (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (v t)) =
      (fun t => finSum K (fun u => K.mul (K.mul (A r u) (B u t)) (v t))) :=
    funext fun t => finSum_mul_r K _ _
  have hR : (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (v t)))) =
      (fun u => finSum K (fun t => K.mul (A r u) (K.mul (B u t) (v t)))) :=
    funext fun u => finSum_mul_l K _ _
  rw [hL, hR, finSum_swap]
  congr 1; funext u; congr 1; funext t; exact K.mul_assoc _ _ _

private def glId (K : FieldData) (n : Nat) : GLMat K n where
  mat := matId K n
  inv := matId K n
  left_inv := matMul_id_left K (matId K n)
  right_inv := matMul_id_left K (matId K n)

private def glInv {K : FieldData} {n : Nat} (A : GLMat K n) : GLMat K n where
  mat := A.inv
  inv := A.mat
  left_inv := A.right_inv
  right_inv := A.left_inv

private def glMul {K : FieldData} {n : Nat} (A B : GLMat K n) : GLMat K n where
  mat := matMul K A.mat B.mat
  inv := matMul K B.inv A.inv
  left_inv := by
    rw [matMul_assoc, ← matMul_assoc K A.inv A.mat B.mat, A.left_inv, matMul_id_left, B.left_inv]
  right_inv := by
    rw [matMul_assoc, ← matMul_assoc K B.mat B.inv A.inv, B.right_inv, matMul_id_left, A.right_inv]

private def glCast {K : FieldData} {m n : Nat} (h : m = n) (A : GLMat K m) : GLMat K n := by
  subst h; exact A

private theorem glMat_ext {K : FieldData} {n : Nat} (A B : GLMat K n) (h : A.mat = B.mat) : A = B := by
  cases A with | mk Am Ai Al Ar =>
  cases B with | mk Bm Bi Bl Br =>
  dsimp at h
  subst h
  have hi : Ai = Bi := by
    calc Ai = matMul K Ai (matId K n) := (matMul_id_right K Ai).symm
      _ = matMul K Ai (matMul K Am Bi) := by rw [Br]
      _ = matMul K (matMul K Ai Am) Bi := (matMul_assoc K Ai Am Bi).symm
      _ = matMul K (matId K n) Bi := by rw [Al]
      _ = Bi := matMul_id_left K Bi
  subst hi
  rfl

/-! ## Section 2: Elementary Matrices & Constructive Matrix Normal Form -/

/-- Canonical `m × n` matrix of rank `r` with `1`s on the first `r` diagonal entries. -/
private def diagRankMat (K : FieldData) (m n r : Nat) : Mat K m n :=
  fun i j => if i.val = j.val ∧ i.val < r then K.one else K.zero

/-- Constructive search for a nonzero entry in a vector. -/
private def findNonzeroVec (K : FieldData) : ∀ {k : Nat}, (Fin k → K.Carrier) → Option (Fin k)
  | 0, _ => none
  | k + 1, v =>
    match K.decEq (v ⟨0, Nat.zero_lt_succ k⟩) K.zero with
    | isFalse _ => some ⟨0, Nat.zero_lt_succ k⟩
    | isTrue _ =>
      match findNonzeroVec K (fun i : Fin k => v i.succ) with
      | none => none
      | some j => some j.succ

private theorem findNonzeroVec_some (K : FieldData) {k : Nat} (v : Fin k → K.Carrier) (j : Fin k)
    (h : findNonzeroVec K v = some j) : v j ≠ K.zero := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold findNonzeroVec at h
    cases h0 : K.decEq (v ⟨0, Nat.zero_lt_succ k⟩) K.zero with
    | isFalse hne =>
      rw [h0] at h
      injection h with hj
      rw [← hj]
      exact hne
    | isTrue _ =>
      rw [h0] at h
      cases h1 : findNonzeroVec K (fun i : Fin k => v i.succ) with
      | none => rw [h1] at h; cases h
      | some j' =>
        rw [h1] at h
        injection h with hj
        rw [← hj]
        exact ih (fun i => v i.succ) j' h1

private theorem findNonzeroVec_none (K : FieldData) {k : Nat} (v : Fin k → K.Carrier)
    (h : findNonzeroVec K v = none) (j : Fin k) : v j = K.zero := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold findNonzeroVec at h
    cases h0 : K.decEq (v ⟨0, Nat.zero_lt_succ k⟩) K.zero with
    | isFalse _ => rw [h0] at h; cases h
    | isTrue hz =>
      rw [h0] at h
      cases h1 : findNonzeroVec K (fun i : Fin k => v i.succ) with
      | some j' => rw [h1] at h; cases h
      | none =>
        cases j using Fin.cases with
        | zero => exact hz
        | succ j' => exact ih (fun i => v i.succ) h1 j'

/-- Constructive search for a nonzero entry in a matrix. -/
private def findNonzeroMat (K : FieldData) : ∀ {a b : Nat}, Mat K a b → Option (Fin a × Fin b)
  | 0, _, _ => none
  | a + 1, _, A =>
    match findNonzeroVec K (A ⟨0, Nat.zero_lt_succ a⟩) with
    | some j => some (⟨0, Nat.zero_lt_succ a⟩, j)
    | none =>
      match findNonzeroMat K (fun i : Fin a => A i.succ) with
      | none => none
      | some (i', j) => some (i'.succ, j)

private theorem findNonzeroMat_some (K : FieldData) {a b : Nat} (A : Mat K a b)
    (p : Fin a × Fin b) (h : findNonzeroMat K A = some p) : A p.1 p.2 ≠ K.zero := by
  induction a with
  | zero => exact Fin.elim0 p.1
  | succ a ih =>
    unfold findNonzeroMat at h
    cases h0 : findNonzeroVec K (A ⟨0, Nat.zero_lt_succ a⟩) with
    | some j =>
      rw [h0] at h
      injection h with hp
      rw [← hp]
      exact findNonzeroVec_some K (A ⟨0, Nat.zero_lt_succ a⟩) j h0
    | none =>
      rw [h0] at h
      cases h1 : findNonzeroMat K (fun i : Fin a => A i.succ) with
      | none => rw [h1] at h; cases h
      | some p' =>
        rw [h1] at h
        injection h with hp
        rw [← hp]
        exact ih (fun i => A i.succ) p' h1

private theorem findNonzeroMat_none (K : FieldData) {a b : Nat} (A : Mat K a b)
    (h : findNonzeroMat K A = none) (i : Fin a) (j : Fin b) : A i j = K.zero := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    unfold findNonzeroMat at h
    cases h0 : findNonzeroVec K (A ⟨0, Nat.zero_lt_succ a⟩) with
    | some _ => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      cases h1 : findNonzeroMat K (fun r : Fin a => A r.succ) with
      | some _ => rw [h1] at h; cases h
      | none =>
        cases i using Fin.cases with
        | zero => exact findNonzeroVec_none K (A ⟨0, Nat.zero_lt_succ a⟩) h0 j
        | succ i' => exact ih (fun r => A r.succ) h1 i'

/-- Transposition on `Fin n` swapping `a` and `b`. -/
private def swapIdx {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

private theorem swapIdx_invol {n : Nat} (a b i : Fin n) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx
  by_cases ha : i = a
  · rw [if_pos ha, ha]
    by_cases hba : b = a
    · rw [if_pos hba, hba]
    · rw [if_neg hba, if_pos rfl]
  · rw [if_neg ha]
    by_cases hb : i = b
    · rw [if_pos hb, if_pos rfl, hb]
    · rw [if_neg hb, if_neg ha, if_neg hb]

/-- Elementary permutation matrix swapping indices `a` and `b`. -/
private def swapMat (K : FieldData) {n : Nat} (a b : Fin n) : Mat K n n :=
  fun i j => if swapIdx a b i = j then K.one else K.zero

private def swapGL (K : FieldData) {n : Nat} (a b : Fin n) : GLMat K n where
  mat := swapMat K a b
  inv := swapMat K a b
  left_inv := by
    funext i j
    change finSum K (fun t => K.mul (if swapIdx a b i = t then K.one else K.zero)
      (if swapIdx a b t = j then K.one else K.zero)) = if i = j then K.one else K.zero
    have hfn : (fun t => K.mul (if swapIdx a b i = t then K.one else K.zero)
        (if swapIdx a b t = j then K.one else K.zero)) =
        (fun t => if t = swapIdx a b i then (if swapIdx a b t = j then K.one else K.zero) else K.zero) := by
      funext t; by_cases ht : t = swapIdx a b i
      · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => ht heq.symm), if_neg ht, mul_zero_l]
    rw [hfn, finSum_delta, swapIdx_invol]
  right_inv := by
    funext i j
    change finSum K (fun t => K.mul (if swapIdx a b i = t then K.one else K.zero)
      (if swapIdx a b t = j then K.one else K.zero)) = if i = j then K.one else K.zero
    have hfn : (fun t => K.mul (if swapIdx a b i = t then K.one else K.zero)
        (if swapIdx a b t = j then K.one else K.zero)) =
        (fun t => if t = swapIdx a b i then (if swapIdx a b t = j then K.one else K.zero) else K.zero) := by
      funext t; by_cases ht : t = swapIdx a b i
      · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => ht heq.symm), if_neg ht, mul_zero_l]
    rw [hfn, finSum_delta, swapIdx_invol]

private theorem swapMat_mul_left (K : FieldData) {m n : Nat} (a b : Fin m) (A : Mat K m n)
    (i : Fin m) (j : Fin n) : matMul K (swapMat K a b) A i j = A (swapIdx a b i) j := by
  change finSum K (fun t => K.mul (if swapIdx a b i = t then K.one else K.zero) (A t j)) =
    A (swapIdx a b i) j
  have hfn : (fun t => K.mul (if swapIdx a b i = t then K.one else K.zero) (A t j)) =
      (fun t => if t = swapIdx a b i then A t j else K.zero) := by
    funext t; by_cases ht : t = swapIdx a b i
    · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
    · rw [if_neg (fun heq => ht heq.symm), if_neg ht, mul_zero_l]
  rw [hfn, finSum_delta]

private theorem swapMat_mul_right (K : FieldData) {m n : Nat} (a b : Fin n) (A : Mat K m n)
    (i : Fin m) (j : Fin n) : matMul K A (swapMat K a b) i j = A i (swapIdx a b j) := by
  change finSum K (fun t => K.mul (A i t) (if swapIdx a b t = j then K.one else K.zero)) =
    A i (swapIdx a b j)
  have hfn : (fun t => K.mul (A i t) (if swapIdx a b t = j then K.one else K.zero)) =
      (fun t => if t = swapIdx a b j then A i t else K.zero) := by
    funext t; by_cases ht : t = swapIdx a b j
    · rw [ht, swapIdx_invol, if_pos rfl, if_pos rfl, mul_one_r]
    · have hne : swapIdx a b t ≠ j := fun heq => ht (by rw [← heq, swapIdx_invol])
      rw [if_neg hne, if_neg ht, mul_zero_r]
  rw [hfn, finSum_delta]

/-- Elementary matrix scaling row `0` by `c` (with `c ≠ 0`). -/
private def scaleRow0Mat (K : FieldData) (m : Nat) (c : K.Carrier) : Mat K (m + 1) (m + 1) :=
  fun i j => if i = j then (if i = 0 then c else K.one) else K.zero

private def scaleRow0GL (K : FieldData) (m : Nat) (c : K.Carrier) (hc : c ≠ K.zero) :
    GLMat K (m + 1) where
  mat := scaleRow0Mat K m c
  inv := scaleRow0Mat K m (K.inv c)
  left_inv := by
    funext i j
    change finSum K (fun t => K.mul (scaleRow0Mat K m (K.inv c) i t) (scaleRow0Mat K m c t j)) =
      if i = j then K.one else K.zero
    have hfn : (fun t => K.mul (scaleRow0Mat K m (K.inv c) i t) (scaleRow0Mat K m c t j)) =
        (fun t => if t = i then K.mul (if i = 0 then K.inv c else K.one)
          (scaleRow0Mat K m c t j) else K.zero) := by
      funext t; unfold scaleRow0Mat
      by_cases ht : t = i
      · rw [ht, if_pos rfl, if_pos rfl]
      · rw [if_neg (fun heq => ht heq.symm), if_neg ht, mul_zero_l]
    rw [hfn, finSum_delta]
    unfold scaleRow0Mat
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
      by_cases hi : i = 0
      · rw [if_pos hi, if_pos hi, inv_mul_cancel K c hc]
      · rw [if_neg hi, if_neg hi, K.one_mul]
    · rw [if_neg hij, if_neg hij, mul_zero_r]
  right_inv := by
    funext i j
    change finSum K (fun t => K.mul (scaleRow0Mat K m c i t) (scaleRow0Mat K m (K.inv c) t j)) =
      if i = j then K.one else K.zero
    have hfn : (fun t => K.mul (scaleRow0Mat K m c i t) (scaleRow0Mat K m (K.inv c) t j)) =
        (fun t => if t = i then K.mul (if i = 0 then c else K.one)
          (scaleRow0Mat K m (K.inv c) t j) else K.zero) := by
      funext t; unfold scaleRow0Mat
      by_cases ht : t = i
      · rw [ht, if_pos rfl, if_pos rfl]
      · rw [if_neg (fun heq => ht heq.symm), if_neg ht, mul_zero_l]
    rw [hfn, finSum_delta]
    unfold scaleRow0Mat
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
      by_cases hi : i = 0
      · rw [if_pos hi, if_pos hi, K.mul_inv_cancel c hc]
      · rw [if_neg hi, if_neg hi, K.one_mul]
    · rw [if_neg hij, if_neg hij, mul_zero_r]

private theorem scaleRow0Mat_mul_left (K : FieldData) {m n : Nat} (c : K.Carrier)
    (A : Mat K (m + 1) n) (i : Fin (m + 1)) (j : Fin n) :
    matMul K (scaleRow0Mat K m c) A i j = K.mul (if i = 0 then c else K.one) (A i j) := by
  change finSum K (fun t => K.mul (scaleRow0Mat K m c i t) (A t j)) = _
  have hfn : (fun t => K.mul (scaleRow0Mat K m c i t) (A t j)) =
      (fun t => if t = i then K.mul (if i = 0 then c else K.one) (A t j) else K.zero) := by
    funext t; unfold scaleRow0Mat
    by_cases ht : t = i
    · rw [ht, if_pos rfl, if_pos rfl]
    · rw [if_neg (fun heq => ht heq.symm), if_neg ht, mul_zero_l]
  rw [hfn, finSum_delta]

/-- Elementary lower-triangular matrix adding `v i' * row 0` to `row i'.succ`. -/
private def elimCol0Mat (K : FieldData) {m : Nat} (v : Fin m → K.Carrier) :
    Mat K (m + 1) (m + 1) :=
  fun i j =>
    Fin.cases (if j = 0 then K.one else K.zero)
      (fun i' => Fin.cases (v i') (fun j' => if i' = j' then K.one else K.zero) j) i

private theorem elimCol0Mat_mul_left (K : FieldData) {m n : Nat} (v : Fin m → K.Carrier)
    (A : Mat K (m + 1) n) :
    (∀ j, matMul K (elimCol0Mat K v) A 0 j = A 0 j) ∧
    (∀ (i' : Fin m) (j : Fin n),
      matMul K (elimCol0Mat K v) A i'.succ j = K.add (K.mul (v i') (A 0 j)) (A i'.succ j)) := by
  constructor
  · intro j
    change finSum K (fun t => K.mul (if t = 0 then K.one else K.zero) (A t j)) = A 0 j
    have hfn : (fun t => K.mul (if t = 0 then K.one else K.zero) (A t j)) =
        (fun t => if t = 0 then A t j else K.zero) := by
      funext t; split
      · exact K.one_mul _
      · exact mul_zero_l K _
    rw [hfn, finSum_delta]
  · intro i' j
    change K.add (K.mul (v i') (A 0 j))
      (finSum K (fun t' : Fin m => K.mul (if i' = t' then K.one else K.zero) (A t'.succ j))) = _
    congr 1
    have hfn : (fun t' : Fin m => K.mul (if i' = t' then K.one else K.zero) (A t'.succ j)) =
        (fun t' : Fin m => if t' = i' then A t'.succ j else K.zero) := by
      funext t'; by_cases h : t' = i'
      · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => h heq.symm), if_neg h, mul_zero_l]
    rw [hfn, finSum_delta]

private def elimCol0GL (K : FieldData) {m : Nat} (v : Fin m → K.Carrier) : GLMat K (m + 1) where
  mat := elimCol0Mat K (fun i' => K.neg (v i'))
  inv := elimCol0Mat K v
  left_inv := by
    funext i j
    cases i using Fin.cases with
    | zero =>
      rw [(elimCol0Mat_mul_left K v _).1 j]
      change (if j = 0 then K.one else K.zero) = (if (0 : Fin (m + 1)) = j then K.one else K.zero)
      by_cases hj : j = 0
      · rw [hj, if_pos rfl]
      · rw [if_neg hj, if_neg (fun heq => hj heq.symm)]
    | succ i' =>
      rw [(elimCol0Mat_mul_left K v _).2 i' j]
      cases j using Fin.cases with
      | zero =>
        change K.add (K.mul (v i') K.one) (K.neg (v i')) =
          if i'.succ = (0 : Fin (m + 1)) then K.one else K.zero
        rw [mul_one_r, add_right_neg, if_neg (Fin.succ_ne_zero i')]
      | succ j' =>
        change K.add (K.mul (v i') (if j'.succ = (0 : Fin (m + 1)) then K.one else K.zero))
            (if i' = j' then K.one else K.zero) =
          if i'.succ = j'.succ then K.one else K.zero
        rw [if_neg (Fin.succ_ne_zero j'), mul_zero_r, K.zero_add]
        by_cases h : i' = j'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg (fun heq => h (Fin.succ_inj.mp heq))]
  right_inv := by
    funext i j
    cases i using Fin.cases with
    | zero =>
      rw [(elimCol0Mat_mul_left K (fun i' => K.neg (v i')) _).1 j]
      change (if j = 0 then K.one else K.zero) = (if (0 : Fin (m + 1)) = j then K.one else K.zero)
      by_cases hj : j = 0
      · rw [hj, if_pos rfl]
      · rw [if_neg hj, if_neg (fun heq => hj heq.symm)]
    | succ i' =>
      rw [(elimCol0Mat_mul_left K (fun i' => K.neg (v i')) _).2 i' j]
      cases j using Fin.cases with
      | zero =>
        change K.add (K.mul (K.neg (v i')) K.one) (v i') =
          if i'.succ = (0 : Fin (m + 1)) then K.one else K.zero
        rw [mul_one_r, K.add_left_neg, if_neg (Fin.succ_ne_zero i')]
      | succ j' =>
        change K.add (K.mul (K.neg (v i')) (if j'.succ = (0 : Fin (m + 1)) then K.one else K.zero))
            (if i' = j' then K.one else K.zero) =
          if i'.succ = j'.succ then K.one else K.zero
        rw [if_neg (Fin.succ_ne_zero j'), mul_zero_r, K.zero_add]
        by_cases h : i' = j'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg (fun heq => h (Fin.succ_inj.mp heq))]

/-- Elementary upper-triangular matrix adding `w j' * col 0` to `col j'.succ`. -/
private def elimRow0Mat (K : FieldData) {n : Nat} (w : Fin n → K.Carrier) :
    Mat K (n + 1) (n + 1) :=
  fun i j =>
    Fin.cases (Fin.cases K.one w j)
      (fun i' => Fin.cases K.zero (fun j' => if i' = j' then K.one else K.zero) j) i

private theorem elimRow0Mat_mul_right (K : FieldData) {m n : Nat} (w : Fin n → K.Carrier)
    (A : Mat K m (n + 1)) :
    (∀ i, matMul K A (elimRow0Mat K w) i 0 = A i 0) ∧
    (∀ (i : Fin m) (j' : Fin n),
      matMul K A (elimRow0Mat K w) i j'.succ = K.add (K.mul (A i 0) (w j')) (A i j'.succ)) := by
  constructor
  · intro i
    change K.add (K.mul (A i 0) K.one) (finSum K (fun t' : Fin n => K.mul (A i t'.succ) K.zero)) =
      A i 0
    rw [mul_one_r, finSum_eq_zero_of K _ (fun t' => mul_zero_r K _), add_zero_r]
  · intro i j'
    change K.add (K.mul (A i 0) (w j'))
      (finSum K (fun t' : Fin n => K.mul (A i t'.succ) (if t' = j' then K.one else K.zero))) = _
    congr 1
    have hfn : (fun t' : Fin n => K.mul (A i t'.succ) (if t' = j' then K.one else K.zero)) =
        (fun t' : Fin n => if t' = j' then A i t'.succ else K.zero) := by
      funext t'; split
      · exact mul_one_r K _
      · exact mul_zero_r K _
    rw [hfn, finSum_delta]

private def elimRow0GL (K : FieldData) {n : Nat} (w : Fin n → K.Carrier) : GLMat K (n + 1) where
  mat := elimRow0Mat K (fun j' => K.neg (w j'))
  inv := elimRow0Mat K w
  left_inv := by
    funext i j
    cases j using Fin.cases with
    | zero =>
      rw [(elimRow0Mat_mul_right K (fun j' => K.neg (w j')) _).1 i]
      cases i using Fin.cases with
      | zero => rfl
      | succ i' => exact (if_neg (Fin.succ_ne_zero i')).symm
    | succ j' =>
      rw [(elimRow0Mat_mul_right K (fun j' => K.neg (w j')) _).2 i j']
      cases i using Fin.cases with
      | zero =>
        change K.add (K.mul K.one (K.neg (w j'))) (w j') =
          if (0 : Fin (n + 1)) = j'.succ then K.one else K.zero
        rw [K.one_mul, K.add_left_neg, if_neg (Fin.succ_ne_zero j').symm]
      | succ i' =>
        change K.add (K.mul K.zero (K.neg (w j'))) (if i' = j' then K.one else K.zero) =
          if i'.succ = j'.succ then K.one else K.zero
        rw [mul_zero_l, K.zero_add]
        by_cases h : i' = j'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg (fun heq => h (Fin.succ_inj.mp heq))]
  right_inv := by
    funext i j
    cases j using Fin.cases with
    | zero =>
      rw [(elimRow0Mat_mul_right K w _).1 i]
      cases i using Fin.cases with
      | zero => rfl
      | succ i' => exact (if_neg (Fin.succ_ne_zero i')).symm
    | succ j' =>
      rw [(elimRow0Mat_mul_right K w _).2 i j']
      cases i using Fin.cases with
      | zero =>
        change K.add (K.mul K.one (w j')) (K.neg (w j')) =
          if (0 : Fin (n + 1)) = j'.succ then K.one else K.zero
        rw [K.one_mul, add_right_neg, if_neg (Fin.succ_ne_zero j').symm]
      | succ i' =>
        change K.add (K.mul K.zero (w j')) (if i' = j' then K.one else K.zero) =
          if i'.succ = j'.succ then K.one else K.zero
        rw [mul_zero_l, K.zero_add]
        by_cases h : i' = j'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg (fun heq => h (Fin.succ_inj.mp heq))]

/-- Block lift `1 ⊕ A : Mat K (m + 1) (n + 1)`. -/
private def matLift (K : FieldData) {m n : Nat} (A : Mat K m n) : Mat K (m + 1) (n + 1) :=
  fun i j =>
    Fin.cases (Fin.cases K.one (fun _ => K.zero) j)
      (fun i' => Fin.cases K.zero (fun j' => A i' j') j) i

private theorem matLift_mul (K : FieldData) {a b c : Nat} (A : Mat K a b) (B : Mat K b c) :
    matMul K (matLift K A) (matLift K B) = matLift K (matMul K A B) := by
  funext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      change K.add (K.mul K.one K.one) (finSum K (fun _ : Fin b => K.mul K.zero K.zero)) = K.one
      rw [K.one_mul, finSum_eq_zero_of K _ (fun _ => mul_zero_r K _), add_zero_r]
    | succ j' =>
      change K.add (K.mul K.one K.zero) (finSum K (fun t' : Fin b => K.mul K.zero (B t' j'))) = K.zero
      rw [mul_zero_r, finSum_eq_zero_of K _ (fun _ => mul_zero_l K _), K.zero_add]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      change K.add (K.mul K.zero K.one) (finSum K (fun t' : Fin b => K.mul (A i' t') K.zero)) = K.zero
      rw [mul_zero_l, finSum_eq_zero_of K _ (fun _ => mul_zero_r K _), K.zero_add]
    | succ j' =>
      change K.add (K.mul K.zero K.zero) (finSum K (fun t' : Fin b => K.mul (A i' t') (B t' j'))) =
        finSum K (fun t' : Fin b => K.mul (A i' t') (B t' j'))
      rw [mul_zero_r, K.zero_add]

private theorem matLift_id (K : FieldData) (n : Nat) : matLift K (matId K n) = matId K (n + 1) := by
  funext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => exact (if_neg (Fin.succ_ne_zero j').symm).symm
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact (if_neg (Fin.succ_ne_zero i')).symm
    | succ j' =>
      change (if i' = j' then K.one else K.zero) = if i'.succ = j'.succ then K.one else K.zero
      by_cases h : i' = j'
      · rw [h, if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg (fun heq => h (Fin.succ_inj.mp heq))]

private def glLift (K : FieldData) {n : Nat} (A : GLMat K n) : GLMat K (n + 1) where
  mat := matLift K A.mat
  inv := matLift K A.inv
  left_inv := by rw [matLift_mul, A.left_inv, matLift_id]
  right_inv := by rw [matLift_mul, A.right_inv, matLift_id]

/-- Block diagonal matrix `A ⊕ B : Mat K (a + b) (a + b)`. -/
private def blockDiagMat (K : FieldData) {a b : Nat} (A : Mat K a a) (B : Mat K b b) :
    Mat K (a + b) (a + b) :=
  fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else K.zero
    else
      if hj : j.val < a then K.zero
      else B ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩

private theorem blockDiagMat_mul (K : FieldData) {a b : Nat}
    (A₁ A₂ : Mat K a a) (B₁ B₂ : Mat K b b) :
    matMul K (blockDiagMat K A₁ B₁) (blockDiagMat K A₂ B₂) =
      blockDiagMat K (matMul K A₁ A₂) (matMul K B₁ B₂) := by
  funext i j
  change finSum K (fun t => K.mul (blockDiagMat K A₁ B₁ i t) (blockDiagMat K A₂ B₂ t j)) = _
  rw [finSum_split K]
  unfold blockDiagMat
  by_cases hi : i.val < a
  · by_cases hj : j.val < a
    · simp only [hi, hj, dite_true]
      have h1 : (fun t : Fin a =>
          K.mul (if h : t.val < a then A₁ ⟨i.val, hi⟩ ⟨t.val, h⟩ else K.zero)
            (if h : t.val < a then A₂ ⟨t.val, h⟩ ⟨j.val, hj⟩ else K.zero)) =
          (fun t : Fin a => K.mul (A₁ ⟨i.val, hi⟩ t) (A₂ t ⟨j.val, hj⟩)) := by
        funext t; simp only [t.isLt, dite_true]
      have h2 : (fun t : Fin b =>
          K.mul (if h : a + t.val < a then A₁ ⟨i.val, hi⟩ ⟨a + t.val, h⟩ else K.zero)
            (if h : a + t.val < a then A₂ ⟨a + t.val, h⟩ ⟨j.val, hj⟩ else K.zero)) =
          (fun _ => K.zero) := by
        funext t
        have hnot : ¬ (a + t.val < a) := by omega
        simp only [hnot, dite_false, mul_zero_r]
      rw [h1, h2, finSum_zero, add_zero_r]; rfl
    · simp only [hi, hj, dite_true, dite_false]
      have h1 : (fun t : Fin a =>
          K.mul (if h : t.val < a then A₁ ⟨i.val, hi⟩ ⟨t.val, h⟩ else K.zero)
            (if h : t.val < a then K.zero else B₂ ⟨t.val - a, by omega⟩ ⟨j.val - a, by omega⟩)) =
          (fun _ => K.zero) := by
        funext t; simp only [t.isLt, dite_true, mul_zero_r]
      have h2 : (fun t : Fin b =>
          K.mul (if h : a + t.val < a then A₁ ⟨i.val, hi⟩ ⟨a + t.val, h⟩ else K.zero)
            (if h : a + t.val < a then K.zero else B₂ ⟨a + t.val - a, by omega⟩ ⟨j.val - a, by omega⟩)) =
          (fun _ => K.zero) := by
        funext t
        have hnot : ¬ (a + t.val < a) := by omega
        simp only [hnot, dite_false, mul_zero_l]
      rw [h1, h2, finSum_zero, finSum_zero, K.zero_add]
  · by_cases hj : j.val < a
    · simp only [hi, hj, dite_true, dite_false]
      have h1 : (fun t : Fin a =>
          K.mul (if h : t.val < a then K.zero else B₁ ⟨i.val - a, by omega⟩ ⟨t.val - a, by omega⟩)
            (if h : t.val < a then A₂ ⟨t.val, h⟩ ⟨j.val, hj⟩ else K.zero)) =
          (fun _ => K.zero) := by
        funext t; simp only [t.isLt, dite_true, mul_zero_l]
      have h2 : (fun t : Fin b =>
          K.mul (if h : a + t.val < a then K.zero else B₁ ⟨i.val - a, by omega⟩ ⟨a + t.val - a, by omega⟩)
            (if h : a + t.val < a then A₂ ⟨a + t.val, h⟩ ⟨j.val, hj⟩ else K.zero)) =
          (fun _ => K.zero) := by
        funext t
        have hnot : ¬ (a + t.val < a) := by omega
        simp only [hnot, dite_false, mul_zero_r]
      rw [h1, h2, finSum_zero, finSum_zero, K.zero_add]
    · simp only [hi, hj, dite_false]
      have h1 : (fun t : Fin a =>
          K.mul (if h : t.val < a then K.zero else B₁ ⟨i.val - a, by omega⟩ ⟨t.val - a, by omega⟩)
            (if h : t.val < a then K.zero else B₂ ⟨t.val - a, by omega⟩ ⟨j.val - a, by omega⟩)) =
          (fun _ => K.zero) := by
        funext t; simp only [t.isLt, dite_true, mul_zero_r]
      have h2 : (fun t : Fin b =>
          K.mul (if h : a + t.val < a then K.zero else B₁ ⟨i.val - a, by omega⟩ ⟨a + t.val - a, by omega⟩)
            (if h : a + t.val < a then K.zero else B₂ ⟨a + t.val - a, by omega⟩ ⟨j.val - a, by omega⟩)) =
          (fun t : Fin b => K.mul (B₁ ⟨i.val - a, by omega⟩ t) (B₂ t ⟨j.val - a, by omega⟩)) := by
        funext t
        have hnot : ¬ (a + t.val < a) := by omega
        simp only [hnot, dite_false]
        have hsub : (⟨a + t.val - a, by omega⟩ : Fin b) = t := by apply Fin.ext; dsimp; omega
        rw [hsub]
      rw [h1, h2, finSum_zero, K.zero_add]; rfl

private theorem blockDiagMat_id (K : FieldData) (a b : Nat) :
    blockDiagMat K (matId K a) (matId K b) = matId K (a + b) := by
  funext i j
  unfold blockDiagMat matId
  by_cases hi : i.val < a
  · by_cases hj : j.val < a
    · simp only [hi, hj, dite_true]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val, hi⟩ : Fin a) ≠ ⟨j.val, hj⟩ := fun heq => h (Fin.ext (by have := congrArg Fin.val heq; exact this))
        rw [if_neg hne, if_neg h]
    · simp only [hi, hj, dite_true, dite_false]
      have h : i ≠ j := fun heq => hj (heq ▸ hi)
      rw [if_neg h]
  · by_cases hj : j.val < a
    · simp only [hi, hj, dite_true, dite_false]
      have h : i ≠ j := fun heq => hi (heq.symm ▸ hj)
      rw [if_neg h]
    · simp only [hi, hj, dite_false]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val - a, by omega⟩ : Fin b) ≠ ⟨j.val - a, by omega⟩ := fun heq =>
          h (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        rw [if_neg hne, if_neg h]

private def glBlockDiag (K : FieldData) {a b : Nat} (A : GLMat K a) (B : GLMat K b) :
    GLMat K (a + b) where
  mat := blockDiagMat K A.mat B.mat
  inv := blockDiagMat K A.inv B.inv
  left_inv := by rw [blockDiagMat_mul, A.left_inv, B.left_inv, blockDiagMat_id]
  right_inv := by rw [blockDiagMat_mul, A.right_inv, B.right_inv, blockDiagMat_id]

/-- Constructive rank normal form `P * A * Q = diagRankMat K m n rank`. -/
private structure NormalForm (K : FieldData) {m n : Nat} (A : Mat K m n) where
  rank : Nat
  rank_le_m : rank ≤ m
  rank_le_n : rank ≤ n
  P : GLMat K m
  Q : GLMat K n
  eq_diag : matMul K (matMul K P.mat A) Q.mat = diagRankMat K m n rank

/-- Constructive Gaussian elimination computing `NormalForm K A` with zero `Classical.choice`. -/
private def computeNormalForm (K : FieldData) : ∀ {m n : Nat} (A : Mat K m n), NormalForm K A
  | 0, n, A =>
    { rank := 0
      rank_le_m := Nat.zero_le 0
      rank_le_n := Nat.zero_le n
      P := glId K 0
      Q := glId K n
      eq_diag := funext fun i => Fin.elim0 i }
  | m + 1, 0, A =>
    { rank := 0
      rank_le_m := Nat.zero_le (m + 1)
      rank_le_n := Nat.zero_le 0
      P := glId K (m + 1)
      Q := glId K 0
      eq_diag := by funext _ j; exact Fin.elim0 j }
  | m + 1, n + 1, A =>
    match hfind : findNonzeroMat K A with
    | none =>
      { rank := 0
        rank_le_m := Nat.zero_le (m + 1)
        rank_le_n := Nat.zero_le (n + 1)
        P := glId K (m + 1)
        Q := glId K (n + 1)
        eq_diag := by
          dsimp only [glId]
          rw [matMul_id_left, matMul_id_right]
          funext i j
          rw [findNonzeroMat_none K A hfind i j]
          unfold diagRankMat
          simp }
    | some (i₀, j₀) =>
      let P₁ := swapGL K (0 : Fin (m + 1)) i₀
      let Q₁ := swapGL K (0 : Fin (n + 1)) j₀
      let A₁ := matMul K (matMul K P₁.mat A) Q₁.mat
      have hA1_00 : A₁ 0 0 ≠ K.zero := by
        have h1 : A₁ 0 0 = A i₀ j₀ := by
          dsimp only [A₁, P₁, Q₁, swapGL]
          rw [swapMat_mul_right, swapMat_mul_left]
          have hs1 : swapIdx (0 : Fin (m + 1)) i₀ 0 = i₀ := by unfold swapIdx; simp
          have hs2 : swapIdx (0 : Fin (n + 1)) j₀ 0 = j₀ := by unfold swapIdx; simp
          rw [hs1, hs2]
        rw [h1]
        exact findNonzeroMat_some K A (i₀, j₀) hfind
      let c := K.inv (A₁ 0 0)
      have hc : c ≠ K.zero := fun hcz => by
        have h1 := K.mul_inv_cancel (A₁ 0 0) hA1_00
        change K.mul (A₁ 0 0) c = K.one at h1
        rw [hcz, mul_zero_r] at h1
        exact K.zero_ne_one h1
      let P₂ := scaleRow0GL K m c hc
      let A₂ := matMul K P₂.mat A₁
      have hA2_00 : A₂ 0 0 = K.one := by
        dsimp only [A₂, P₂, scaleRow0GL]
        rw [scaleRow0Mat_mul_left, if_pos rfl]
        exact inv_mul_cancel K (A₁ 0 0) hA1_00
      let P₃ := elimCol0GL K (fun i' : Fin m => A₂ i'.succ 0)
      let A₃ := matMul K P₃.mat A₂
      have hA3_00 : A₃ 0 0 = K.one := by
        dsimp only [A₃, P₃, elimCol0GL]
        rw [(elimCol0Mat_mul_left K _ A₂).1 0]
        exact hA2_00
      have hA3_col0 : ∀ i' : Fin m, A₃ i'.succ 0 = K.zero := fun i' => by
        dsimp only [A₃, P₃, elimCol0GL]
        rw [(elimCol0Mat_mul_left K _ A₂).2 i' 0, hA2_00, mul_one_r, K.add_left_neg]
      let Q₃ := elimRow0GL K (fun j' : Fin n => A₃ 0 j'.succ)
      let A₄ := matMul K A₃ Q₃.mat
      have hA4_00 : A₄ 0 0 = K.one := by
        dsimp only [A₄, Q₃, elimRow0GL]
        rw [(elimRow0Mat_mul_right K _ A₃).1 0]
        exact hA3_00
      have hA4_col0 : ∀ i' : Fin m, A₄ i'.succ 0 = K.zero := fun i' => by
        dsimp only [A₄, Q₃, elimRow0GL]
        rw [(elimRow0Mat_mul_right K _ A₃).1 i'.succ]
        exact hA3_col0 i'
      have hA4_row0 : ∀ j' : Fin n, A₄ 0 j'.succ = K.zero := fun j' => by
        dsimp only [A₄, Q₃, elimRow0GL]
        rw [(elimRow0Mat_mul_right K _ A₃).2 0 j', hA3_00, K.one_mul, K.add_left_neg]
      let B : Mat K m n := fun i' j' => A₄ i'.succ j'.succ
      let nfB := computeNormalForm K B
      let P₄ := glLift K nfB.P
      let Q₄ := glLift K nfB.Q
      let P := glMul P₄ (glMul P₃ (glMul P₂ P₁))
      let Q := glMul Q₁ (glMul Q₃ Q₄)
      { rank := nfB.rank + 1
        rank_le_m := Nat.succ_le_succ nfB.rank_le_m
        rank_le_n := Nat.succ_le_succ nfB.rank_le_n
        P := P
        Q := Q
        eq_diag := by
          have hA4_eq : A₄ = matLift K B := by
            funext i j
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact hA4_00
              | succ j' => exact hA4_row0 j'
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact hA4_col0 i'
              | succ j' => rfl
          have hStep : matMul K (matMul K P.mat A) Q.mat =
              matMul K (matMul K P₄.mat A₄) Q₄.mat := by
            dsimp only [P, Q, glMul, A₄, A₃, A₂, A₁]
            simp only [matMul_assoc]
          rw [hStep, hA4_eq]
          dsimp only [P₄, Q₄, glLift]
          rw [matLift_mul, matLift_mul, nfB.eq_diag]
          funext i j
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero =>
              change K.one = if (0 : Nat) = 0 ∧ 0 < nfB.rank + 1 then K.one else K.zero
              rw [if_pos ⟨rfl, Nat.zero_lt_succ _⟩]
            | succ j' =>
              change K.zero = if (0 : Nat) = j'.val + 1 ∧ 0 < nfB.rank + 1 then K.one else K.zero
              rw [if_neg (by omega)]
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              change K.zero = if i'.val + 1 = 0 ∧ i'.val + 1 < nfB.rank + 1 then K.one else K.zero
              rw [if_neg (by omega)]
            | succ j' =>
              change (if i'.val = j'.val ∧ i'.val < nfB.rank then K.one else K.zero) =
                if i'.val + 1 = j'.val + 1 ∧ i'.val + 1 < nfB.rank + 1 then K.one else K.zero
              by_cases h : i'.val = j'.val ∧ i'.val < nfB.rank
              · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
              · rw [if_neg h, if_neg (by omega)] }

/-! ## Section 3: Rank Uniqueness, Dimension Invariance, and GL Invertibility -/

private theorem matVec_diagRankMat (K : FieldData) (m n r : Nat) (hr_n : r ≤ n)
    (v : Vec K n) (i : Fin m) :
    matVec K (diagRankMat K m n r) v i =
      if hi : i.val < r then v ⟨i.val, Nat.lt_of_lt_of_le hi hr_n⟩ else K.zero := by
  change finSum K (fun j => K.mul (if i.val = j.val ∧ i.val < r then K.one else K.zero) (v j)) = _
  by_cases hi : i.val < r
  · rw [dif_pos hi]
    let k : Fin n := ⟨i.val, Nat.lt_of_lt_of_le hi hr_n⟩
    have hfn : (fun j : Fin n =>
        K.mul (if i.val = j.val ∧ i.val < r then K.one else K.zero) (v j)) =
        (fun j : Fin n => if j = k then v j else K.zero) := by
      funext j; by_cases hjk : j = k
      · rw [hjk, if_pos rfl, if_pos ⟨rfl, hi⟩, K.one_mul]
      · have hne : ¬ (i.val = j.val ∧ i.val < r) := fun ⟨heq, _⟩ =>
          hjk (Fin.ext heq.symm)
        rw [if_neg hne, if_neg hjk, mul_zero_l]
    rw [hfn]; exact finSum_delta K (fun j => v j) k
  · rw [dif_neg hi]
    exact finSum_eq_zero_of K _ fun j => by
      rw [if_neg (fun h => hi h.2), mul_zero_l]

/-- If `matVec K A` is injective, then `n ≤ m` (and in fact `nf.rank = n`). -/
private theorem mat_injective_rank_eq (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v) :
    (computeNormalForm K A).rank = n := by
  let nf := computeNormalForm K A
  have hle : nf.rank ≤ n := nf.rank_le_n
  by_cases hlt : nf.rank < n
  · exfalso
    let e : Vec K n := fun j => if j.val = nf.rank then K.one else K.zero
    let u : Vec K n := matVec K nf.Q.mat e
    have hAu : matVec K A u = vecZero K m := by
      have hD : matVec K (diagRankMat K m n nf.rank) e = vecZero K m := by
        funext i
        rw [matVec_diagRankMat K m n nf.rank hle]
        by_cases hi : i.val < nf.rank
        · rw [dif_pos hi]; dsimp only [e, vecZero]; exact if_neg (by omega)
        · rw [dif_neg hi]; rfl
      have hPAu : matVec K nf.P.mat (matVec K A u) = vecZero K m := by
        dsimp only [u]
        rw [← matVec_matMul, ← matVec_matMul, nf.eq_diag]
        exact hD
      calc matVec K A u = matVec K (matId K m) (matVec K A u) := (matVec_id K _).symm
        _ = matVec K (matMul K nf.P.inv nf.P.mat) (matVec K A u) := by rw [nf.P.left_inv]
        _ = matVec K nf.P.inv (matVec K nf.P.mat (matVec K A u)) := matVec_matMul K _ _ _
        _ = matVec K nf.P.inv (vecZero K m) := by rw [hPAu]
        _ = vecZero K m := matVec_zero_vec K _
    have hu0 : u = vecZero K n := hinj u (vecZero K n) (by rw [hAu, matVec_zero_vec])
    have he0 : e = vecZero K n := by
      calc e = matVec K (matId K n) e := (matVec_id K e).symm
        _ = matVec K (matMul K nf.Q.inv nf.Q.mat) e := by rw [nf.Q.left_inv]
        _ = matVec K nf.Q.inv u := matVec_matMul K _ _ _
        _ = matVec K nf.Q.inv (vecZero K n) := by rw [hu0]
        _ = vecZero K n := matVec_zero_vec K _
    have hval := congrFun he0 ⟨nf.rank, hlt⟩
    dsimp only [e, vecZero] at hval
    rw [if_pos rfl] at hval
    exact K.zero_ne_one hval.symm
  · exact Nat.le_antisymm hle (Nat.le_of_not_lt hlt)

private theorem mat_injective_le (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v) : n ≤ m := by
  have hr := mat_injective_rank_eq K A hinj
  have hle := (computeNormalForm K A).rank_le_m
  omega

/-- If `matVec K A` is surjective, then `nf.rank = m` (so `m ≤ n`). -/
private theorem mat_surjective_rank_eq (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hsurj : ∀ w : Vec K m, ∃ v : Vec K n, matVec K A v = w) :
    (computeNormalForm K A).rank = m := by
  let nf := computeNormalForm K A
  have hle : nf.rank ≤ m := nf.rank_le_m
  by_cases hlt : nf.rank < m
  · exfalso
    let e : Vec K m := fun i => if i.val = nf.rank then K.one else K.zero
    let w : Vec K m := matVec K nf.P.inv e
    rcases hsurj w with ⟨v, hv⟩
    let y : Vec K n := matVec K nf.Q.inv v
    have hDy : matVec K (diagRankMat K m n nf.rank) y = e := by
      calc matVec K (diagRankMat K m n nf.rank) y
          = matVec K (matMul K (matMul K nf.P.mat A) nf.Q.mat) (matVec K nf.Q.inv v) := by
            rw [← nf.eq_diag]
        _ = matVec K (matMul K nf.P.mat A) (matVec K nf.Q.mat (matVec K nf.Q.inv v)) :=
            matVec_matMul K _ _ _
        _ = matVec K (matMul K nf.P.mat A) (matVec K (matMul K nf.Q.mat nf.Q.inv) v) := by
            rw [matVec_matMul K nf.Q.mat nf.Q.inv v]
        _ = matVec K (matMul K nf.P.mat A) v := by rw [nf.Q.right_inv, matVec_id]
        _ = matVec K nf.P.mat (matVec K A v) := matVec_matMul K _ _ _
        _ = matVec K nf.P.mat w := by rw [hv]
        _ = matVec K (matMul K nf.P.mat nf.P.inv) e := (matVec_matMul K _ _ _).symm
        _ = e := by rw [nf.P.right_inv, matVec_id]
    have hval := congrFun hDy ⟨nf.rank, hlt⟩
    rw [matVec_diagRankMat K m n nf.rank nf.rank_le_n] at hval
    have hnot : ¬ (nf.rank < nf.rank) := Nat.lt_irrefl _
    rw [dif_neg hnot] at hval
    dsimp only [e] at hval
    rw [if_pos rfl] at hval
    exact K.zero_ne_one hval
  · exact Nat.le_antisymm hle (Nat.le_of_not_lt hlt)

/-- A bijective linear map `K^n → K^m` forces `m = n`. -/
private theorem mat_bijective_dim_eq (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v)
    (hsurj : ∀ w : Vec K m, ∃ v : Vec K n, matVec K A v = w) : m = n := by
  have h1 := mat_injective_rank_eq K A hinj
  have h2 := mat_surjective_rank_eq K A hsurj
  omega

/-- A bijective square matrix `A : Mat K n n` admits an explicit inverse in `GLMat K n`. -/
private def glOfBijective (K : FieldData) {n : Nat} (A : Mat K n n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v) : GLMat K n :=
  let nf := computeNormalForm K A
  have hr : nf.rank = n := mat_injective_rank_eq K A hinj
  have hD : diagRankMat K n n nf.rank = matId K n := by
    funext i j
    unfold diagRankMat matId
    rw [hr]
    by_cases hij : i = j
    · subst hij; rw [if_pos ⟨rfl, i.isLt⟩, if_pos rfl]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_neg (fun h => hne h.1), if_neg hij]
  have hPAQ : matMul K (matMul K nf.P.mat A) nf.Q.mat = matId K n := by
    rw [nf.eq_diag, hD]
  { mat := A
    inv := matMul K nf.Q.mat nf.P.mat
    left_inv := by
      have h1 : matMul K (matMul K nf.Q.mat nf.P.mat) A =
          matMul K (matMul K nf.Q.mat (matMul K (matMul K nf.P.mat A) nf.Q.mat)) nf.Q.inv := by
        simp only [matMul_assoc, nf.Q.right_inv, matMul_id_right]
      rw [h1, hPAQ, matMul_id_right, nf.Q.right_inv]
    right_inv := by
      have h1 : matMul K A (matMul K nf.Q.mat nf.P.mat) =
          matMul K nf.P.inv (matMul K (matMul K (matMul K nf.P.mat A) nf.Q.mat) nf.P.mat) := by
        simp only [← matMul_assoc, nf.P.left_inv, matMul_id_left]
      rw [h1, hPAQ, matMul_id_left, nf.P.left_inv] }

/-! ## Section 4: Pillar 1 — Segal's Nerve Homotopy Theorem & Contractibility -/

private theorem pillar1_natTrans_htpy (C D : SmallCat) (F G : CatFunctor C D)
    (η : NatTrans F G) :
    Nonempty (CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G)) :=
  ⟨{ h0 := η.app
     diag := fun {_ Y} f => D.comp (η.app Y) (F.map f)
     lower_tri := fun _ => rfl
     upper_tri := fun f => (η.naturality f).symm }⟩

private theorem pillar1_zeroObj_contractible (C : SmallCat) (z : ZeroObj C) :
    Nonempty (CatNerveHtpy (nerveOfFunctor (constFunctor C C z.zero)) (catNerveId C)) ∧
    Nonempty (CatNerveHtpy (catNerveId C) (nerveOfFunctor (constFunctor C C z.zero))) := by
  have η₁ : NatTrans (constFunctor C C z.zero) (functorId C) :=
    { app := z.toObj
      naturality := fun {X Y} f => by
        change C.comp (z.toObj Y) (C.id z.zero) = C.comp f (z.toObj X)
        rw [C.comp_id, z.to_uniq Y (C.comp f (z.toObj X))] }
  have η₂ : NatTrans (functorId C) (constFunctor C C z.zero) :=
    { app := z.fromObj
      naturality := fun {X Y} f => by
        change C.comp (z.fromObj Y) f = C.comp (C.id z.zero) (z.fromObj X)
        rw [C.id_comp, z.from_uniq X (C.comp (z.fromObj Y) f)] }
  exact ⟨pillar1_natTrans_htpy C C _ _ η₁, pillar1_natTrans_htpy C C _ _ η₂⟩

private theorem pillar1_mutual_htpy (V C : SmallCat) (I : CatFunctor V C) (H : CatFunctor C V)
    (ηV : NatTrans (functorComp H I) (functorId V))
    (ηC : NatTrans (functorComp I H) (functorId C)) :
    Nonempty (CatNerveHtpy (catNerveComp (nerveOfFunctor H) (nerveOfFunctor I)) (catNerveId V)) ∧
    Nonempty (CatNerveHtpy (catNerveComp (nerveOfFunctor I) (nerveOfFunctor H)) (catNerveId C)) :=
  ⟨pillar1_natTrans_htpy V V (functorComp H I) (functorId V) ηV,
   pillar1_natTrans_htpy C C (functorComp I H) (functorId C) ηC⟩

/-! ## Section 5: Pillar 2 — Contractibility of `acycCat K` -/

private theorem zeroCx_acyclic (K : FieldData) : IsAcyclic (zeroCx K) := by
  intro n z
  refine ⟨vecZero K 0, ?_⟩
  funext i; exact Fin.elim0 i

private theorem pillar2_acycCat_contractible (K : FieldData) :
    ∃ z : ZeroObj (acycCat K),
      z.zero.val = zeroCx K ∧
      Nonempty (CatNerveHtpy
        (nerveOfFunctor (constFunctor (acycCat K) (acycCat K) z.zero))
        (catNerveId (acycCat K))) := by
  let Z : (acycCat K).Obj := ⟨zeroCx K, zeroCx_acyclic K⟩
  let toObj : ∀ X : (acycCat K).Obj, (acycCat K).Hom Z X := fun X =>
    ⟨{ f := fun n => matZero K (X.val.dim n) 0
       comm := fun n => by
         funext r c; exact Fin.elim0 c },
     ⟨fun n u v _ => ⟨vecZero K 0, funext fun i => Fin.elim0 i⟩,
      fun n z' => by
        rcases X.property n z' with ⟨w', hw'⟩
        refine ⟨⟨vecZero K 0, ?_⟩, vecNeg K w', ?_⟩
        · cases n with
          | zero => trivial
          | succ m => funext i; exact Fin.elim0 i
        · rw [hw']; change vecAdd K (matVec K (matZero K (X.val.dim n) 0) (vecZero K 0)) (vecNeg K (matVec K (X.val.d n) w')) = matVec K (X.val.d n) (vecNeg K w'); rw [matVec_zero_vec, vecZero_add, matVec_neg]⟩⟩
  let fromObj : ∀ X : (acycCat K).Obj, (acycCat K).Hom X Z := fun X =>
    ⟨{ f := fun n => matZero K 0 (X.val.dim n)
       comm := fun n => by funext r; exact Fin.elim0 r },
     ⟨fun n u v _ => by
        rcases X.property n u with ⟨wu, hwu⟩
        rcases X.property n v with ⟨wv, hwv⟩
        refine ⟨vecAdd K wu (vecNeg K wv), ?_⟩
        rw [hwu, hwv, matVec_add, matVec_neg],
      fun n z' => ⟨⟨vecZero K (X.val.dim n), by
        cases n with
        | zero => trivial
        | succ m => exact matVec_zero_vec K (X.val.d m)⟩,
        vecZero K 0, funext fun i => Fin.elim0 i⟩⟩⟩
  let z : ZeroObj (acycCat K) :=
    { zero := Z
      toObj := toObj
      fromObj := fromObj
      to_uniq := fun X f => by
        apply Subtype.ext
        cases f with | mk fm _ =>
        cases fm with | mk ff _ =>
        show ChainMap.mk ff _ = ChainMap.mk (fun n => matZero K (X.val.dim n) 0) _
        congr 1; funext n r c; exact Fin.elim0 c
      from_uniq := fun X f => by
        apply Subtype.ext
        cases f with | mk fm _ =>
        cases fm with | mk ff _ =>
        show ChainMap.mk ff _ = ChainMap.mk (fun n => matZero K 0 (X.val.dim n)) _
        congr 1; funext n r; exact Fin.elim0 r }
  exact ⟨z, rfl, (pillar1_zeroObj_contractible (acycCat K) z).1⟩

/-! ## Section 6: Pillar 3 — Constructive Splitting, Betti/Euler Invariance & `∐ BGL_n(K)` -/

/-- Outgoing rank `r_out E n`: `0` for `n = 0`, and `rank(d_{n-1})` for `n = k + 1`. -/
private def rOut {K : FieldData} (E : BChainCx K) : Nat → Nat
  | 0 => 0
  | k + 1 => (computeNormalForm K (E.d k)).rank

private theorem rOut_le_dim {K : FieldData} (E : BChainCx K) : ∀ n, rOut E n ≤ E.dim n
  | 0 => Nat.zero_le _
  | k + 1 => (computeNormalForm K (E.d k)).rank_le_n

/-- Outgoing column-change matrix `Q_out E n ∈ GL(E.dim n)`. -/
private def qOut {K : FieldData} (E : BChainCx K) : ∀ n, GLMat K (E.dim n)
  | 0 => glId K (E.dim 0)
  | k + 1 => (computeNormalForm K (E.d k)).Q

/-- Transformed incoming differential `M_n = Q_out(n)⁻¹ * d_n`. -/
private def mIn {K : FieldData} (E : BChainCx K) (n : Nat) :
    Mat K (E.dim n) (E.dim (n + 1)) :=
  matMul K (qOut E n).inv (E.d n)

/-- Top `rOut E n` rows of `mIn E n` vanish (by `d_{n-1} ∘ d_n = 0`). -/
private theorem mIn_top_zero {K : FieldData} (E : BChainCx K) (n : Nat)
    (i : Fin (E.dim n)) (hi : i.val < rOut E n) (j : Fin (E.dim (n + 1))) :
    mIn E n i j = K.zero := by
  cases n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k =>
    let nf := computeNormalForm K (E.d k)
    have hmul : matMul K (diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank) (mIn E (k + 1)) =
        matZero K (E.dim k) (E.dim (k + 2)) := by
      dsimp only [mIn, qOut]
      rw [← nf.eq_diag, matMul_assoc, matMul_assoc, ← matMul_assoc K nf.Q.mat nf.Q.inv (E.d (k + 1)),
        nf.Q.right_inv, matMul_id_left, ← matMul_assoc, matMul_assoc K nf.P.mat (E.d k) (E.d (k + 1)),
        E.dd_zero k, matMul_zero_right]
    let col : Vec K (E.dim (k + 1)) := fun t => mIn E (k + 1) t j
    have hcol : matVec K (diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank) col =
        vecZero K (E.dim k) := by
      funext r
      exact congrFun (congrFun hmul r) j
    have hi_k : i.val < E.dim k := Nat.lt_of_lt_of_le hi nf.rank_le_m
    have hval := congrFun hcol ⟨i.val, hi_k⟩
    rw [matVec_diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank nf.rank_le_n col ⟨i.val, hi_k⟩] at hval
    have hi' : (⟨i.val, hi_k⟩ : Fin (E.dim k)).val < nf.rank := hi
    rw [dif_pos hi'] at hval
    exact hval

/-- Bottom `(E.dim n - rOut E n) × E.dim (n + 1)` submatrix `B_n` of `mIn E n`. -/
private def bIn {K : FieldData} (E : BChainCx K) (n : Nat) :
    Mat K (E.dim n - rOut E n) (E.dim (n + 1)) :=
  fun i j => mIn E n ⟨rOut E n + i.val, by have := rOut_le_dim E n; omega⟩ j

/-- Incoming rank `sIn E n := rank(bIn E n)`. -/
private def sIn {K : FieldData} (E : BChainCx K) (n : Nat) : Nat :=
  (computeNormalForm K (bIn E n)).rank

private theorem sIn_le_sub {K : FieldData} (E : BChainCx K) (n : Nat) :
    sIn E n ≤ E.dim n - rOut E n :=
  (computeNormalForm K (bIn E n)).rank_le_m

/-- Key rank identity: `sIn E n = rOut E (n + 1)` (both equal `rank(E.d n)`). -/
private theorem sIn_eq_rOut_succ {K : FieldData} (E : BChainCx K) (n : Nat) :
    sIn E n = rOut E (n + 1) := by
  let nfB := computeNormalForm K (bIn E n)
  let nfD := computeNormalForm K (E.d n)
  have hle1 : nfB.rank ≤ nfD.rank := by
    let padV : Mat K (E.dim (n + 1)) nfB.rank :=
      fun t j => nfB.Q.mat t ⟨j.val, Nat.lt_of_lt_of_le j.isLt nfB.rank_le_n⟩
    let L : Mat K nfD.rank nfB.rank :=
      fun i j => matMul K (matMul K nfD.P.mat (E.d n)) padV
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt nfD.rank_le_m⟩ j
    apply mat_injective_le K L
    intro u v huv
    have hdiff : matVec K L (vecAdd K u (vecNeg K v)) = vecZero K nfD.rank := by
      rw [matVec_add, matVec_neg, huv, vecAdd_right_neg]
    let x : Vec K nfB.rank := vecAdd K u (vecNeg K v)
    let x' : Vec K (E.dim (n + 1)) := fun j =>
      if hj : j.val < nfB.rank then x ⟨j.val, hj⟩ else K.zero
    have hpad : matVec K padV x = matVec K nfB.Q.mat x' := by
      funext t
      change finSum K (fun j : Fin nfB.rank =>
          K.mul (nfB.Q.mat t ⟨j.val, _⟩) (x j)) =
        finSum K (fun j : Fin (E.dim (n + 1)) => K.mul (nfB.Q.mat t j) (x' j))
      have hsplit := finSum_split K (a := nfB.rank) (b := E.dim (n + 1) - nfB.rank)
        (fun j : Fin (nfB.rank + (E.dim (n + 1) - nfB.rank)) =>
          K.mul (nfB.Q.mat t ⟨j.val, by have := nfB.rank_le_n; omega⟩)
            (x' ⟨j.val, by have := nfB.rank_le_n; omega⟩))
      have heqDim : nfB.rank + (E.dim (n + 1) - nfB.rank) = E.dim (n + 1) := by
        have := nfB.rank_le_n; omega
      have hR : finSum K (fun j : Fin (E.dim (n + 1)) => K.mul (nfB.Q.mat t j) (x' j)) =
          finSum K (fun j : Fin (nfB.rank + (E.dim (n + 1) - nfB.rank)) =>
            K.mul (nfB.Q.mat t ⟨j.val, by have := nfB.rank_le_n; omega⟩)
              (x' ⟨j.val, by have := nfB.rank_le_n; omega⟩)) :=
        finSum_cast K heqDim (fun j => K.mul (nfB.Q.mat t j) (x' j))
      rw [hR, hsplit]
      have hz2 : finSum K (fun j : Fin (E.dim (n + 1) - nfB.rank) =>
          K.mul (nfB.Q.mat t ⟨nfB.rank + j.val, by have := nfB.rank_le_n; omega⟩)
            (x' ⟨nfB.rank + j.val, by have := nfB.rank_le_n; omega⟩)) = K.zero := by
        apply finSum_eq_zero_of K; intro j
        dsimp only [x']
        rw [dif_neg (by omega), mul_zero_r]
      rw [hz2, add_zero_r]
      congr 1; funext j; dsimp only [x']; rw [dif_pos j.isLt]
    have hPDx : matVec K (matMul K nfD.P.mat (E.d n)) (matVec K nfB.Q.mat x') = vecZero K (E.dim n) := by
      funext i
      by_cases hi : i.val < nfD.rank
      · have hLval := congrFun hdiff ⟨i.val, hi⟩
        have hstep : matVec K L x ⟨i.val, hi⟩ =
            matVec K (matMul K nfD.P.mat (E.d n)) (matVec K padV x) i := by
          dsimp only [L]
          rw [← matVec_matMul]
          rfl
        rw [← hpad, ← hstep, hLval]; rfl
      · let y := matVec K nfD.Q.inv (matVec K nfB.Q.mat x')
        have hEq : matVec K (matMul K nfD.P.mat (E.d n)) (matVec K nfB.Q.mat x') =
            matVec K (diagRankMat K (E.dim n) (E.dim (n + 1)) nfD.rank) y := by
          calc matVec K (matMul K nfD.P.mat (E.d n)) (matVec K nfB.Q.mat x')
              = matVec K (matMul K nfD.P.mat (E.d n))
                  (matVec K (matMul K nfD.Q.mat nfD.Q.inv) (matVec K nfB.Q.mat x')) := by
                rw [nfD.Q.right_inv, matVec_id]
            _ = matVec K (matMul K nfD.P.mat (E.d n)) (matVec K nfD.Q.mat y) := by
                rw [matVec_matMul K nfD.Q.mat nfD.Q.inv]
            _ = matVec K (matMul K (matMul K nfD.P.mat (E.d n)) nfD.Q.mat) y :=
                (matVec_matMul K (matMul K nfD.P.mat (E.d n)) nfD.Q.mat y).symm
            _ = matVec K (diagRankMat K (E.dim n) (E.dim (n + 1)) nfD.rank) y := by
                rw [nfD.eq_diag]
        rw [hEq, matVec_diagRankMat K (E.dim n) (E.dim (n + 1)) nfD.rank nfD.rank_le_n, dif_neg hi]
        rfl
    have hDx : matVec K (E.d n) (matVec K nfB.Q.mat x') = vecZero K (E.dim n) := by
      calc matVec K (E.d n) (matVec K nfB.Q.mat x')
          = matVec K (matId K (E.dim n)) (matVec K (E.d n) (matVec K nfB.Q.mat x')) :=
            (matVec_id K _).symm
        _ = matVec K (matMul K nfD.P.inv nfD.P.mat) (matVec K (E.d n) (matVec K nfB.Q.mat x')) := by
            rw [nfD.P.left_inv]
        _ = matVec K nfD.P.inv (matVec K (matMul K nfD.P.mat (E.d n)) (matVec K nfB.Q.mat x')) := by
            rw [matVec_matMul, matVec_matMul]
        _ = matVec K nfD.P.inv (vecZero K (E.dim n)) := by rw [hPDx]
        _ = vecZero K (E.dim n) := matVec_zero_vec K _
    have hBx : matVec K (bIn E n) (matVec K nfB.Q.mat x') = vecZero K (E.dim n - rOut E n) := by
      funext i
      have hM : matVec K (mIn E n) (matVec K nfB.Q.mat x') = vecZero K (E.dim n) := by
        dsimp only [mIn]
        rw [matVec_matMul, hDx, matVec_zero_vec]
      exact congrFun hM ⟨rOut E n + i.val, by have := rOut_le_dim E n; omega⟩
    have hDBx : matVec K (diagRankMat K (E.dim n - rOut E n) (E.dim (n + 1)) nfB.rank) x' =
        vecZero K (E.dim n - rOut E n) := by
      rw [← nfB.eq_diag, matVec_matMul, matVec_matMul, hBx, matVec_zero_vec]
    have hx0 : x = vecZero K nfB.rank := by
      funext j
      have hval := congrFun hDBx ⟨j.val, Nat.lt_of_lt_of_le j.isLt nfB.rank_le_m⟩
      rw [matVec_diagRankMat K (E.dim n - rOut E n) (E.dim (n + 1)) nfB.rank nfB.rank_le_n] at hval
      rw [dif_pos j.isLt] at hval
      dsimp only [x'] at hval
      rw [dif_pos j.isLt] at hval
      exact hval
    exact (vecSub_eq_zero_iff K u v).mp hx0
  have hle2 : nfD.rank ≤ nfB.rank := by
    let padQ : Mat K (E.dim (n + 1)) nfD.rank :=
      fun t j => nfD.Q.mat t ⟨j.val, Nat.lt_of_lt_of_le j.isLt nfD.rank_le_n⟩
    let L : Mat K nfB.rank nfD.rank :=
      fun i j => matMul K (matMul K nfB.P.mat (bIn E n)) padQ
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt nfB.rank_le_m⟩ j
    apply mat_injective_le K L
    intro u v huv
    have hdiff : matVec K L (vecAdd K u (vecNeg K v)) = vecZero K nfB.rank := by
      rw [matVec_add, matVec_neg, huv, vecAdd_right_neg]
    let x : Vec K nfD.rank := vecAdd K u (vecNeg K v)
    let x' : Vec K (E.dim (n + 1)) := fun j =>
      if hj : j.val < nfD.rank then x ⟨j.val, hj⟩ else K.zero
    have hpad : matVec K padQ x = matVec K nfD.Q.mat x' := by
      funext t
      change finSum K (fun j : Fin nfD.rank =>
          K.mul (nfD.Q.mat t ⟨j.val, _⟩) (x j)) =
        finSum K (fun j : Fin (E.dim (n + 1)) => K.mul (nfD.Q.mat t j) (x' j))
      have hsplit := finSum_split K (a := nfD.rank) (b := E.dim (n + 1) - nfD.rank)
        (fun j : Fin (nfD.rank + (E.dim (n + 1) - nfD.rank)) =>
          K.mul (nfD.Q.mat t ⟨j.val, by have := nfD.rank_le_n; omega⟩)
            (x' ⟨j.val, by have := nfD.rank_le_n; omega⟩))
      have heqDim : nfD.rank + (E.dim (n + 1) - nfD.rank) = E.dim (n + 1) := by
        have := nfD.rank_le_n; omega
      have hR : finSum K (fun j : Fin (E.dim (n + 1)) => K.mul (nfD.Q.mat t j) (x' j)) =
          finSum K (fun j : Fin (nfD.rank + (E.dim (n + 1) - nfD.rank)) =>
            K.mul (nfD.Q.mat t ⟨j.val, by have := nfD.rank_le_n; omega⟩)
              (x' ⟨j.val, by have := nfD.rank_le_n; omega⟩)) :=
        finSum_cast K heqDim (fun j => K.mul (nfD.Q.mat t j) (x' j))
      rw [hR, hsplit]
      have hz2 : finSum K (fun j : Fin (E.dim (n + 1) - nfD.rank) =>
          K.mul (nfD.Q.mat t ⟨nfD.rank + j.val, by have := nfD.rank_le_n; omega⟩)
            (x' ⟨nfD.rank + j.val, by have := nfD.rank_le_n; omega⟩)) = K.zero := by
        apply finSum_eq_zero_of K; intro j
        dsimp only [x']
        rw [dif_neg (by omega), mul_zero_r]
      rw [hz2, add_zero_r]
      congr 1; funext j; dsimp only [x']; rw [dif_pos j.isLt]
    have hPBx : matVec K (matMul K nfB.P.mat (bIn E n)) (matVec K nfD.Q.mat x') =
        vecZero K (E.dim n - rOut E n) := by
      funext i
      by_cases hi : i.val < nfB.rank
      · have hLval := congrFun hdiff ⟨i.val, hi⟩
        have hstep : matVec K L x ⟨i.val, hi⟩ =
            matVec K (matMul K nfB.P.mat (bIn E n)) (matVec K padQ x) i := by
          dsimp only [L]
          rw [← matVec_matMul]
          rfl
        rw [← hpad, ← hstep, hLval]; rfl
      · let y := matVec K nfB.Q.inv (matVec K nfD.Q.mat x')
        have hEq : matVec K (matMul K nfB.P.mat (bIn E n)) (matVec K nfD.Q.mat x') =
            matVec K (diagRankMat K (E.dim n - rOut E n) (E.dim (n + 1)) nfB.rank) y := by
          calc matVec K (matMul K nfB.P.mat (bIn E n)) (matVec K nfD.Q.mat x')
              = matVec K (matMul K nfB.P.mat (bIn E n))
                  (matVec K (matMul K nfB.Q.mat nfB.Q.inv) (matVec K nfD.Q.mat x')) := by
                rw [nfB.Q.right_inv, matVec_id]
            _ = matVec K (matMul K nfB.P.mat (bIn E n)) (matVec K nfB.Q.mat y) := by
                rw [matVec_matMul K nfB.Q.mat nfB.Q.inv]
            _ = matVec K (matMul K (matMul K nfB.P.mat (bIn E n)) nfB.Q.mat) y :=
                (matVec_matMul K (matMul K nfB.P.mat (bIn E n)) nfB.Q.mat y).symm
            _ = matVec K (diagRankMat K (E.dim n - rOut E n) (E.dim (n + 1)) nfB.rank) y := by
                rw [nfB.eq_diag]
        rw [hEq, matVec_diagRankMat K _ _ nfB.rank nfB.rank_le_n, dif_neg hi]
        rfl
    have hBx : matVec K (bIn E n) (matVec K nfD.Q.mat x') = vecZero K (E.dim n - rOut E n) := by
      calc matVec K (bIn E n) (matVec K nfD.Q.mat x')
          = matVec K (matId K _) (matVec K (bIn E n) (matVec K nfD.Q.mat x')) :=
            (matVec_id K _).symm
        _ = matVec K (matMul K nfB.P.inv nfB.P.mat) (matVec K (bIn E n) (matVec K nfD.Q.mat x')) := by
            rw [nfB.P.left_inv]
        _ = matVec K nfB.P.inv (matVec K (matMul K nfB.P.mat (bIn E n)) (matVec K nfD.Q.mat x')) := by
            rw [matVec_matMul, matVec_matMul]
        _ = matVec K nfB.P.inv (vecZero K _) := by rw [hPBx]
        _ = vecZero K _ := matVec_zero_vec K _
    have hMx : matVec K (mIn E n) (matVec K nfD.Q.mat x') = vecZero K (E.dim n) := by
      funext i
      by_cases hi : i.val < rOut E n
      · exact finSum_eq_zero_of K _ fun j => by rw [mIn_top_zero E n i hi j, mul_zero_l]
      · have hval := congrFun hBx ⟨i.val - rOut E n, by have := rOut_le_dim E n; omega⟩
        have hidx : (⟨rOut E n + (i.val - rOut E n), by have := rOut_le_dim E n; omega⟩ : Fin (E.dim n)) = i := by
          apply Fin.ext; dsimp; omega
        change finSum K (fun j => K.mul (mIn E n ⟨rOut E n + (i.val - rOut E n), by have := rOut_le_dim E n; omega⟩ j)
          (matVec K nfD.Q.mat x' j)) = K.zero at hval
        rw [hidx] at hval
        exact hval
    have hDx : matVec K (E.d n) (matVec K nfD.Q.mat x') = vecZero K (E.dim n) := by
      calc matVec K (E.d n) (matVec K nfD.Q.mat x')
          = matVec K (matId K (E.dim n)) (matVec K (E.d n) (matVec K nfD.Q.mat x')) :=
            (matVec_id K _).symm
        _ = matVec K (matMul K (qOut E n).mat (qOut E n).inv)
              (matVec K (E.d n) (matVec K nfD.Q.mat x')) := by rw [(qOut E n).right_inv]
        _ = matVec K (qOut E n).mat (matVec K (mIn E n) (matVec K nfD.Q.mat x')) := by
            dsimp only [mIn]; rw [matVec_matMul, matVec_matMul]
        _ = matVec K (qOut E n).mat (vecZero K (E.dim n)) := by rw [hMx]
        _ = vecZero K (E.dim n) := matVec_zero_vec K _
    have hDDx : matVec K (diagRankMat K (E.dim n) (E.dim (n + 1)) nfD.rank) x' =
        vecZero K (E.dim n) := by
      rw [← nfD.eq_diag, matVec_matMul, matVec_matMul, hDx, matVec_zero_vec]
    have hx0 : x = vecZero K nfD.rank := by
      funext j
      have hval := congrFun hDDx ⟨j.val, Nat.lt_of_lt_of_le j.isLt nfD.rank_le_m⟩
      rw [matVec_diagRankMat K (E.dim n) (E.dim (n + 1)) nfD.rank nfD.rank_le_n] at hval
      rw [dif_pos j.isLt] at hval
      dsimp only [x'] at hval
      rw [dif_pos j.isLt] at hval
      exact hval
    exact (vecSub_eq_zero_iff K u v).mp hx0
  exact Nat.le_antisymm hle1 hle2

/-- Constructive Betti number `betti E n = E.dim n - rOut E n - sIn E n`. -/
private def betti {K : FieldData} (E : BChainCx K) (n : Nat) : Nat :=
  E.dim n - rOut E n - sIn E n

private theorem betti_support {K : FieldData} (E : BChainCx K) :
    ∀ n, E.top < n → betti E n = 0 := fun n hn => by
  unfold betti
  rw [E.dim_support n hn]
  omega

/-- Combined basis-change matrix `T_n = Q_out(n) * (I_{rOut n} ⊕ U_n⁻¹) ∈ GL(E.dim n)`. -/
private def basisT {K : FieldData} (E : BChainCx K) (n : Nat) : GLMat K (E.dim n) :=
  let U := (computeNormalForm K (bIn E n)).P
  let hsum : rOut E n + (E.dim n - rOut E n) = E.dim n := by
    have := rOut_le_dim E n; omega
  glMul (qOut E n) (glCast hsum (glBlockDiag K (glId K (rOut E n)) (glInv U)))

/-- Helper: `matVec` of `glCast` of `blockDiagMat` acts componentwise on top/bottom blocks. -/
private theorem basisT_inv_top {K : FieldData} (E : BChainCx K) (n : Nat) (v : Vec K (E.dim n))
    (i : Fin (E.dim n)) (hi : i.val < rOut E n) :
    matVec K (basisT E n).inv v i = matVec K (qOut E n).inv v i := by
  let U := (computeNormalForm K (bIn E n)).P
  have hsum : rOut E n + (E.dim n - rOut E n) = E.dim n := by have := rOut_le_dim E n; omega
  have hblk : ∀ (a b m : Nat) (h : a + b = m) (B : GLMat K b) (w : Vec K m)
      (k : Fin m) (hk : k.val < a),
      matVec K (glCast h (glBlockDiag K (glId K a) B)).inv w k = w k := by
    intro a b m h B w k hk
    subst h
    change finSum K (fun t => K.mul (blockDiagMat K (matId K a) B.inv k t) (w t)) = w k
    have hfn : (fun t : Fin (a + b) => K.mul (blockDiagMat K (matId K a) B.inv k t) (w t)) =
        (fun t : Fin (a + b) => if t = k then w t else K.zero) := by
      funext t
      unfold blockDiagMat matId
      simp only [hk, dite_true]
      by_cases ht : t.val < a
      · simp only [ht, dite_true]
        by_cases htk : t = k
        · subst htk; rw [if_pos rfl, if_pos rfl, K.one_mul]
        · have hne : (⟨k.val, hk⟩ : Fin a) ≠ ⟨t.val, ht⟩ :=
            fun heq => htk (Fin.ext (congrArg Fin.val heq).symm)
          rw [if_neg hne, if_neg htk, mul_zero_l]
      · simp only [ht, dite_false, mul_zero_l]
        have htk : t ≠ k := fun heq => ht (heq ▸ hk)
        rw [if_neg htk]
    rw [hfn]; exact finSum_delta K (fun t => w t) k
  dsimp only [basisT, glMul]
  rw [matVec_matMul]
  exact hblk (rOut E n) (E.dim n - rOut E n) (E.dim n) hsum (glInv U)
    (matVec K (qOut E n).inv v) i hi

private theorem basisT_inv_bot {K : FieldData} (E : BChainCx K) (n : Nat) (v : Vec K (E.dim n))
    (i : Fin (E.dim n - rOut E n)) :
    matVec K (basisT E n).inv v ⟨rOut E n + i.val, by have := rOut_le_dim E n; omega⟩ =
      matVec K (computeNormalForm K (bIn E n)).P.mat
        (fun j : Fin (E.dim n - rOut E n) =>
          matVec K (qOut E n).inv v ⟨rOut E n + j.val, by have := rOut_le_dim E n; omega⟩) i := by
  let U := (computeNormalForm K (bIn E n)).P
  have hsum : rOut E n + (E.dim n - rOut E n) = E.dim n := by have := rOut_le_dim E n; omega
  have hblk : ∀ (a b m : Nat) (h : a + b = m) (B : GLMat K b) (w : Vec K m) (k : Fin b),
      matVec K (glCast h (glBlockDiag K (glId K a) (glInv B))).inv w
        ⟨a + k.val, by omega⟩ =
        matVec K B.mat (fun j : Fin b => w ⟨a + j.val, by omega⟩) k := by
    intro a b m h B w k
    subst h
    change finSum K (fun t : Fin (a + b) =>
        K.mul (blockDiagMat K (matId K a) B.mat ⟨a + k.val, _⟩ t) (w t)) =
      finSum K (fun j : Fin b => K.mul (B.mat k j) (w ⟨a + j.val, _⟩))
    rw [finSum_split K]
    have hz1 : finSum K (fun t : Fin a =>
        K.mul (blockDiagMat K (matId K a) B.mat ⟨a + k.val, by omega⟩ ⟨t.val, by omega⟩)
          (w ⟨t.val, by omega⟩)) = K.zero := by
      apply finSum_eq_zero_of K; intro t
      unfold blockDiagMat
      have hnot : ¬ (a + k.val < a) := by omega
      simp only [hnot, t.isLt, dite_false, dite_true, mul_zero_l]
    rw [hz1, K.zero_add]
    congr 1; funext j
    unfold blockDiagMat
    have hnot1 : ¬ (a + k.val < a) := by omega
    have hnot2 : ¬ (a + j.val < a) := by omega
    simp only [hnot1, hnot2, dite_false]
    have hk' : (⟨a + k.val - a, by omega⟩ : Fin b) = k := by apply Fin.ext; dsimp; omega
    have hj' : (⟨a + j.val - a, by omega⟩ : Fin b) = j := by apply Fin.ext; dsimp; omega
    rw [hk', hj']
  dsimp only [basisT, glMul]
  rw [matVec_matMul]
  exact hblk (rOut E n) (E.dim n - rOut E n) (E.dim n) hsum U (matVec K (qOut E n).inv v) i

/-- Cycle criterion in `basisT` coordinates: `v ∈ Z_n(E)` iff the first `rOut E n` coordinates of
`T_n⁻¹ v` vanish. -/
private theorem isCycle_iff_basisT {K : FieldData} (E : BChainCx K) (n : Nat) (v : Vec K (E.dim n)) :
    IsCycle E n v ↔ ∀ i : Fin (E.dim n), i.val < rOut E n → matVec K (basisT E n).inv v i = K.zero := by
  cases n with
  | zero =>
    constructor
    · intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    · intro _; trivial
  | succ k =>
    let nf := computeNormalForm K (E.d k)
    constructor
    · intro hcyc i hi
      rw [basisT_inv_top E (k + 1) v i hi]
      have hPD : matVec K (diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank)
          (matVec K nf.Q.inv v) = vecZero K (E.dim k) := by
        rw [← nf.eq_diag, matVec_matMul, ← matVec_matMul K nf.Q.mat nf.Q.inv, nf.Q.right_inv,
          matVec_id, matVec_matMul, hcyc, matVec_zero_vec]
      have hi' : i.val < nf.rank := hi
      have hval := congrFun hPD ⟨i.val, Nat.lt_of_lt_of_le hi' nf.rank_le_m⟩
      rw [matVec_diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank nf.rank_le_n] at hval
      rw [dif_pos hi'] at hval
      exact hval
    · intro htop
      have hPD : matVec K (diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank)
          (matVec K nf.Q.inv v) = vecZero K (E.dim k) := by
        funext r
        rw [matVec_diagRankMat K (E.dim k) (E.dim (k + 1)) nf.rank nf.rank_le_n]
        by_cases hr : r.val < nf.rank
        · rw [dif_pos hr]
          have h0 := htop ⟨r.val, Nat.lt_of_lt_of_le hr nf.rank_le_n⟩ hr
          rw [basisT_inv_top E (k + 1) v ⟨r.val, Nat.lt_of_lt_of_le hr nf.rank_le_n⟩ hr] at h0
          exact h0
        · rw [dif_neg hr]; rfl
      have hPdv : matVec K nf.P.mat (matVec K (E.d k) v) = vecZero K (E.dim k) := by
        calc matVec K nf.P.mat (matVec K (E.d k) v)
            = matVec K (matMul K nf.P.mat (E.d k)) (matVec K (matMul K nf.Q.mat nf.Q.inv) v) := by
              rw [nf.Q.right_inv, matVec_id, matVec_matMul]
          _ = matVec K (matMul K (matMul K nf.P.mat (E.d k)) nf.Q.mat) (matVec K nf.Q.inv v) := by
              rw [matVec_matMul K (matMul K nf.P.mat (E.d k)) nf.Q.mat, matVec_matMul K nf.Q.mat nf.Q.inv v]
          _ = vecZero K (E.dim k) := by rw [nf.eq_diag]; exact hPD
      calc matVec K (E.d k) v
          = matVec K (matId K (E.dim k)) (matVec K (E.d k) v) := (matVec_id K _).symm
        _ = matVec K (matMul K nf.P.inv nf.P.mat) (matVec K (E.d k) v) := by rw [nf.P.left_inv]
        _ = matVec K nf.P.inv (matVec K nf.P.mat (matVec K (E.d k) v)) := matVec_matMul K _ _ _
        _ = vecZero K (E.dim k) := by rw [hPdv, matVec_zero_vec]

/-- Boundary criterion in `basisT` coordinates: `v ∈ im(d_n)` iff `T_n⁻¹ v` vanishes outside
`[rOut E n, rOut E n + sIn E n)`. -/
private theorem isBoundary_iff_basisT {K : FieldData} (E : BChainCx K) (n : Nat)
    (v : Vec K (E.dim n)) :
    (∃ w : Vec K (E.dim (n + 1)), v = matVec K (E.d n) w) ↔
      (∀ i : Fin (E.dim n), i.val < rOut E n → matVec K (basisT E n).inv v i = K.zero) ∧
      (∀ i : Fin (E.dim n), rOut E n + sIn E n ≤ i.val → matVec K (basisT E n).inv v i = K.zero) := by
  let nfB := computeNormalForm K (bIn E n)
  constructor
  · rintro ⟨w, rfl⟩
    constructor
    · intro i hi
      rw [basisT_inv_top E n (matVec K (E.d n) w) i hi, ← matVec_matMul]
      exact finSum_eq_zero_of K _ fun j => by
        change K.mul (mIn E n i j) (w j) = K.zero
        rw [mIn_top_zero E n i hi j, mul_zero_l]
    · intro i hi
      let i' : Fin (E.dim n - rOut E n) := ⟨i.val - rOut E n, by have := rOut_le_dim E n; omega⟩
      have hidx : (⟨rOut E n + i'.val, by have := rOut_le_dim E n; omega⟩ : Fin (E.dim n)) = i := by
        apply Fin.ext; dsimp only [i']; omega
      rw [← hidx, basisT_inv_bot E n (matVec K (E.d n) w) i']
      have hB : (fun j : Fin (E.dim n - rOut E n) =>
          matVec K (qOut E n).inv (matVec K (E.d n) w) ⟨rOut E n + j.val, by have := rOut_le_dim E n; omega⟩) =
          matVec K (bIn E n) w := by
        funext j; rw [← matVec_matMul]; rfl
      rw [hB, ← matVec_matMul]
      have hD : matVec K (matMul K nfB.P.mat (bIn E n)) w =
          matVec K (diagRankMat K (E.dim n - rOut E n) (E.dim (n + 1)) nfB.rank)
            (matVec K nfB.Q.inv w) := by
        calc matVec K (matMul K nfB.P.mat (bIn E n)) w
            = matVec K (matMul K nfB.P.mat (bIn E n))
                (matVec K (matMul K nfB.Q.mat nfB.Q.inv) w) := by rw [nfB.Q.right_inv, matVec_id]
          _ = matVec K (matMul K nfB.P.mat (bIn E n))
                (matVec K nfB.Q.mat (matVec K nfB.Q.inv w)) := by rw [matVec_matMul K nfB.Q.mat nfB.Q.inv w]
          _ = matVec K (matMul K (matMul K nfB.P.mat (bIn E n)) nfB.Q.mat)
                (matVec K nfB.Q.inv w) := (matVec_matMul K _ nfB.Q.mat _).symm
          _ = matVec K (diagRankMat K (E.dim n - rOut E n) (E.dim (n + 1)) nfB.rank)
                (matVec K nfB.Q.inv w) := by rw [nfB.eq_diag]
      rw [hD, matVec_diagRankMat K _ _ nfB.rank nfB.rank_le_n]
      have hnot : ¬ (i'.val < nfB.rank) := by
        change ¬ (i.val - rOut E n < sIn E n)
        omega
      rw [dif_neg hnot]
  · rintro ⟨htop, hbot⟩
    let z : Vec K (E.dim n) := matVec K (basisT E n).inv v
    let y : Vec K (E.dim (n + 1)) := fun j =>
      if hj : j.val < nfB.rank then
        z ⟨rOut E n + j.val, by have := rOut_le_dim E n; have := nfB.rank_le_m; omega⟩
      else K.zero
    refine ⟨matVec K nfB.Q.mat y, ?_⟩
    have hEqT : matVec K (basisT E n).inv (matVec K (E.d n) (matVec K nfB.Q.mat y)) = z := by
      funext i
      by_cases hi : i.val < rOut E n
      · rw [basisT_inv_top E n _ i hi, ← matVec_matMul]
        have hz : matVec K (matMul K (qOut E n).inv (E.d n)) (matVec K nfB.Q.mat y) i = K.zero :=
          finSum_eq_zero_of K _ fun j => by
            change K.mul (mIn E n i j) (matVec K nfB.Q.mat y j) = K.zero
            rw [mIn_top_zero E n i hi j, mul_zero_l]
        rw [hz]
        exact (htop i hi).symm
      · let i' : Fin (E.dim n - rOut E n) := ⟨i.val - rOut E n, by have := rOut_le_dim E n; omega⟩
        have hidx : (⟨rOut E n + i'.val, by have := rOut_le_dim E n; omega⟩ : Fin (E.dim n)) = i := by
          apply Fin.ext; dsimp only [i']; omega
        rw [← hidx, basisT_inv_bot E n _ i']
        have hB : (fun j : Fin (E.dim n - rOut E n) =>
            matVec K (qOut E n).inv (matVec K (E.d n) (matVec K nfB.Q.mat y)) ⟨rOut E n + j.val, by have := rOut_le_dim E n; omega⟩) =
            matVec K (bIn E n) (matVec K nfB.Q.mat y) := by
          funext j; rw [← matVec_matMul]; rfl
        rw [hB, ← matVec_matMul, ← matVec_matMul, nfB.eq_diag,
          matVec_diagRankMat K _ _ nfB.rank nfB.rank_le_n]
        by_cases hlt : i'.val < nfB.rank
        · rw [dif_pos hlt]
          dsimp only [y]
          rw [dif_pos hlt]
        · rw [dif_neg hlt]
          have hge : rOut E n + sIn E n ≤ i.val := by change ¬ (i.val - rOut E n < sIn E n) at hlt; omega
          have h0 := hbot i hge
          rw [← hidx] at h0
          exact h0.symm
    calc v = matVec K (matId K (E.dim n)) v := (matVec_id K v).symm
      _ = matVec K (matMul K (basisT E n).mat (basisT E n).inv) v := by rw [(basisT E n).right_inv]
      _ = matVec K (basisT E n).mat z := matVec_matMul K _ _ _
      _ = matVec K (basisT E n).mat
            (matVec K (basisT E n).inv (matVec K (E.d n) (matVec K nfB.Q.mat y))) := by rw [hEqT]
      _ = matVec K (matMul K (basisT E n).mat (basisT E n).inv)
            (matVec K (E.d n) (matVec K nfB.Q.mat y)) := (matVec_matMul K _ _ _).symm
      _ = matVec K (E.d n) (matVec K nfB.Q.mat y) := by rw [(basisT E n).right_inv, matVec_id]

/-- Explicit inclusion `incl : zeroDiffCx K E.top (betti E) → E` (last `betti E n` columns of `T_n`). -/
private def splitIncl {K : FieldData} (E : BChainCx K) :
    ChainMap (zeroDiffCx K E.top (betti E) (betti_support E)) E where
  f := fun n i j =>
    (basisT E n).mat i ⟨rOut E n + sIn E n + j.val, by
      have := rOut_le_dim E n; have := sIn_le_sub E n; have hj := j.isLt; dsimp only [zeroDiffCx, betti] at hj; omega⟩
  comm := fun n => by
    refine Eq.trans ?_ (matMul_zero_right K _).symm
    funext r c
    have hcol : matVec K (E.d n) (fun t =>
        (basisT E (n + 1)).mat t ⟨rOut E (n + 1) + sIn E (n + 1) + c.val, by
          have := rOut_le_dim E (n + 1); have := sIn_le_sub E (n + 1); have hc := c.isLt; dsimp only [zeroDiffCx, betti] at hc; omega⟩) =
        vecZero K (E.dim n) := by
      apply (isCycle_iff_basisT E (n + 1) _).mpr
      intro i hi
      let colIdx : Fin (E.dim (n + 1)) := ⟨rOut E (n + 1) + sIn E (n + 1) + c.val, by
        have := rOut_le_dim E (n + 1); have := sIn_le_sub E (n + 1); have hc := c.isLt; dsimp only [zeroDiffCx, betti] at hc; omega⟩
      have hTT := congrFun (congrFun (basisT E (n + 1)).left_inv i) colIdx
      change finSum K (fun t => K.mul ((basisT E (n + 1)).inv i t) ((basisT E (n + 1)).mat t colIdx)) =
        if i = colIdx then K.one else K.zero at hTT
      have hne : i ≠ colIdx := fun heq => by
        have := congrArg Fin.val heq; dsimp only [colIdx] at this; omega
      rw [if_neg hne] at hTT
      exact hTT
    exact congrFun hcol r

/-- Explicit projection `proj : E → zeroDiffCx K E.top (betti E)` (last `betti E n` rows of `T_n⁻¹`). -/
private def splitProj {K : FieldData} (E : BChainCx K) :
    ChainMap E (zeroDiffCx K E.top (betti E) (betti_support E)) where
  f := fun n i j =>
    (basisT E n).inv ⟨rOut E n + sIn E n + i.val, by
      have := rOut_le_dim E n; have := sIn_le_sub E n; have hi := i.isLt; dsimp only [zeroDiffCx, betti] at hi; omega⟩ j
  comm := fun n => by
    refine Eq.trans (matMul_zero_left K _) ?_
    funext i j
    have hbd : ∃ w : Vec K (E.dim (n + 1)),
        (fun t => E.d n t j) = matVec K (E.d n) w :=
      ⟨fun t => if t = j then K.one else K.zero, by
        funext t
        change E.d n t j = finSum K (fun s => K.mul (E.d n t s) (if s = j then K.one else K.zero))
        have hfn : (fun s => K.mul (E.d n t s) (if s = j then K.one else K.zero)) =
            (fun s => if s = j then E.d n t s else K.zero) := by
          funext s; split
          · exact mul_one_r K _
          · exact mul_zero_r K _
        rw [hfn, finSum_delta]⟩
    have hbot := ((isBoundary_iff_basisT E n (fun t => E.d n t j)).mp hbd).2
    exact (hbot ⟨rOut E n + sIn E n + i.val, by
      have := rOut_le_dim E n; have := sIn_le_sub E n; have hi := i.isLt; dsimp only [zeroDiffCx, betti] at hi; omega⟩ (Nat.le_add_right _ _)).symm

private theorem splitProj_comp_incl {K : FieldData} (E : BChainCx K) :
    chainComp (splitProj E) (splitIncl E) =
      chainId (zeroDiffCx K E.top (betti E) (betti_support E)) := by
  show ChainMap.mk (fun n => matMul K ((splitProj E).f n) ((splitIncl E).f n)) _ =
    ChainMap.mk (fun n => matId K (betti E n)) _
  congr 1; funext n i j
  let ri : Fin (E.dim n) := ⟨rOut E n + sIn E n + i.val, by
    have := rOut_le_dim E n; have := sIn_le_sub E n; have hi := i.isLt; dsimp only [zeroDiffCx, betti] at hi; omega⟩
  let rj : Fin (E.dim n) := ⟨rOut E n + sIn E n + j.val, by
    have := rOut_le_dim E n; have := sIn_le_sub E n; have hj := j.isLt; dsimp only [zeroDiffCx, betti] at hj; omega⟩
  have hTT := congrFun (congrFun (basisT E n).left_inv ri) rj
  change finSum K (fun t => K.mul ((basisT E n).inv ri t) ((basisT E n).mat t rj)) =
    if ri = rj then K.one else K.zero at hTT
  change finSum K (fun t => K.mul ((basisT E n).inv ri t) ((basisT E n).mat t rj)) =
    if i = j then K.one else K.zero
  rw [hTT]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, if_pos rfl]
  · have hne : ri ≠ rj := fun heq => hij (Fin.ext (by
      have := congrArg Fin.val heq; dsimp only [ri, rj] at this; omega))
    rw [if_neg hne, if_neg hij]

private theorem splitIncl_basisT_inv {K : FieldData} (E : BChainCx K) (n : Nat)
    (v : Vec K (betti E n)) (i : Fin (E.dim n)) :
    matVec K (basisT E n).inv (matVec K ((splitIncl E).f n) v) i =
      if hi : rOut E n + sIn E n ≤ i.val then
        v ⟨i.val - (rOut E n + sIn E n), by
          have := rOut_le_dim E n; have := sIn_le_sub E n; dsimp only [betti]; omega⟩
      else K.zero := by
  have hmv : matVec K (basisT E n).inv (matVec K ((splitIncl E).f n) v) =
      matVec K (matMul K (basisT E n).inv ((splitIncl E).f n)) v :=
    (matVec_matMul K (basisT E n).inv ((splitIncl E).f n) v).symm
  rw [hmv]
  change finSum K (fun j : Fin (betti E n) =>
      K.mul (finSum K (fun t => K.mul ((basisT E n).inv i t)
        ((basisT E n).mat t ⟨rOut E n + sIn E n + j.val, _⟩))) (v j)) = _
  have hinner : ∀ j : Fin (betti E n),
      finSum K (fun t => K.mul ((basisT E n).inv i t)
        ((basisT E n).mat t ⟨rOut E n + sIn E n + j.val, by
          have := rOut_le_dim E n; have := sIn_le_sub E n; have hj := j.isLt; dsimp only [zeroDiffCx, betti] at hj; omega⟩)) =
      if i.val = rOut E n + sIn E n + j.val then K.one else K.zero := fun j => by
    let colIdx : Fin (E.dim n) := ⟨rOut E n + sIn E n + j.val, by
      have := rOut_le_dim E n; have := sIn_le_sub E n; have hj := j.isLt; dsimp only [zeroDiffCx, betti] at hj; omega⟩
    have hTT := congrFun (congrFun (basisT E n).left_inv i) colIdx
    change finSum K (fun t => K.mul ((basisT E n).inv i t) ((basisT E n).mat t colIdx)) =
      if i = colIdx then K.one else K.zero at hTT
    rw [hTT]
    by_cases h : i.val = rOut E n + sIn E n + j.val
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun heq => h (congrArg Fin.val heq)), if_neg h]
  have hfn : (fun j : Fin (betti E n) =>
      K.mul (finSum K (fun t => K.mul ((basisT E n).inv i t)
        ((basisT E n).mat t ⟨rOut E n + sIn E n + j.val, _⟩))) (v j)) =
      (fun j : Fin (betti E n) =>
        K.mul (if i.val = rOut E n + sIn E n + j.val then K.one else K.zero) (v j)) :=
    funext fun j => by rw [hinner j]
  rw [hfn]
  by_cases hi : rOut E n + sIn E n ≤ i.val
  · rw [dif_pos hi]
    let k : Fin (betti E n) := ⟨i.val - (rOut E n + sIn E n), by
      have := rOut_le_dim E n; have := sIn_le_sub E n; dsimp only [betti]; omega⟩
    have hfn2 : (fun j : Fin (betti E n) =>
        K.mul (if i.val = rOut E n + sIn E n + j.val then K.one else K.zero) (v j)) =
        (fun j : Fin (betti E n) => if j = k then v j else K.zero) := by
      funext j; by_cases hjk : j = k
      · rw [hjk, if_pos rfl, if_pos (by dsimp only [k]; omega), K.one_mul]
      · have hne : i.val ≠ rOut E n + sIn E n + j.val := fun heq =>
          hjk (Fin.ext (by dsimp only [k]; omega))
        rw [if_neg hne, if_neg hjk, mul_zero_l]
    rw [hfn2]; exact finSum_delta K (fun j => v j) k
  · rw [dif_neg hi]
    exact finSum_eq_zero_of K _ fun j => by rw [if_neg (by omega), mul_zero_l]

private theorem splitIncl_isQuasiIso {K : FieldData} (E : BChainCx K) :
    IsQuasiIso (splitIncl E) := by
  constructor
  · intro n u v ⟨w', hw'⟩
    refine ⟨vecZero K (betti E (n + 1)), ?_⟩
    change vecAdd K u.val (vecNeg K v.val) =
      matVec K (matZero K (betti E n) (betti E (n + 1))) (vecZero K (betti E (n + 1)))
    rw [matVec_zero_mat]
    have hpi : matMul K ((splitProj E).f n) ((splitIncl E).f n) = matId K (betti E n) :=
      congrArg (fun m => m.f n) (splitProj_comp_incl E)
    have hpd : matMul K ((splitProj E).f n) (E.d n) = matZero K (betti E n) (E.dim (n + 1)) :=
      ((splitProj E).comm n).symm.trans (matMul_zero_left K _)
    have hpu : matVec K ((splitProj E).f n) (matVec K ((splitIncl E).f n) u.val) = u.val :=
      (matVec_matMul K ((splitProj E).f n) ((splitIncl E).f n) u.val).symm.trans
        ((congrArg (fun M => matVec K M u.val) hpi).trans (matVec_id K u.val))
    have hpv : matVec K ((splitProj E).f n) (matVec K ((splitIncl E).f n) v.val) = v.val :=
      (matVec_matMul K ((splitProj E).f n) ((splitIncl E).f n) v.val).symm.trans
        ((congrArg (fun M => matVec K M v.val) hpi).trans (matVec_id K v.val))
    have hpw : matVec K ((splitProj E).f n) (matVec K (E.d n) w') = vecZero K (betti E n) :=
      (matVec_matMul K ((splitProj E).f n) (E.d n) w').symm.trans
        ((congrArg (fun M => matVec K M w') hpd).trans (matVec_zero_mat K w'))
    have h1 := congrArg (matVec K ((splitProj E).f n)) hw'
    rw [matVec_add, matVec_neg, hpu, hpv, hpw] at h1
    exact h1
  · intro n z'
    let z : Vec K (betti E n) := matVec K ((splitProj E).f n) z'.val
    have hz_cyc : IsCycle (zeroDiffCx K E.top (betti E) (betti_support E)) n z := by
      cases n with
      | zero => trivial
      | succ m => exact matVec_zero_mat K z
    have hbd : ∃ w' : Vec K (E.dim (n + 1)),
        vecAdd K (matVec K ((splitIncl E).f n) z) (vecNeg K z'.val) = matVec K (E.d n) w' := by
      apply (isBoundary_iff_basisT E n _).mpr
      constructor
      · intro i hi
        rw [matVec_add, matVec_neg]
        change K.add (matVec K (basisT E n).inv (matVec K ((splitIncl E).f n) z) i)
          (K.neg (matVec K (basisT E n).inv z'.val i)) = K.zero
        rw [splitIncl_basisT_inv, dif_neg (by omega),
          (isCycle_iff_basisT E n z'.val).mp z'.property i hi, neg_zero_eq, K.zero_add]
      · intro i hi
        rw [matVec_add, matVec_neg]
        change K.add (matVec K (basisT E n).inv (matVec K ((splitIncl E).f n) z) i)
          (K.neg (matVec K (basisT E n).inv z'.val i)) = K.zero
        rw [splitIncl_basisT_inv, dif_pos hi]
        have hz_eq : z ⟨i.val - (rOut E n + sIn E n), by
            have := rOut_le_dim E n; have := sIn_le_sub E n; dsimp only [betti]; omega⟩ =
            matVec K (basisT E n).inv z'.val i := by
          dsimp only [z, splitProj]
          have hidx : (⟨rOut E n + sIn E n + (i.val - (rOut E n + sIn E n)), by
              have := rOut_le_dim E n; have := sIn_le_sub E n; omega⟩ : Fin (E.dim n)) = i := by
            apply Fin.ext; dsimp; omega
          change finSum K (fun j => K.mul ((basisT E n).inv ⟨rOut E n + sIn E n + _, _⟩ j) (z'.val j)) =
            finSum K (fun j => K.mul ((basisT E n).inv i j) (z'.val j))
          rw [hidx]
        rw [hz_eq, add_right_neg]
    rcases hbd with ⟨w', hw'⟩
    exact ⟨⟨z, hz_cyc⟩, w', hw'⟩

private theorem splitProj_isQuasiIso {K : FieldData} (E : BChainCx K) :
    IsQuasiIso (splitProj E) := by
  constructor
  · intro n u v ⟨w', hw'⟩
    have hw0 : vecAdd K (matVec K ((splitProj E).f n) u.val)
        (vecNeg K (matVec K ((splitProj E).f n) v.val)) = vecZero K (betti E n) :=
      hw'.trans (matVec_zero_mat K w')
    apply (isBoundary_iff_basisT E n _).mpr
    constructor
    · intro i hi
      rw [matVec_add, matVec_neg]
      change K.add (matVec K (basisT E n).inv u.val i)
        (K.neg (matVec K (basisT E n).inv v.val i)) = K.zero
      rw [(isCycle_iff_basisT E n u.val).mp u.property i hi,
        (isCycle_iff_basisT E n v.val).mp v.property i hi, neg_zero_eq, K.zero_add]
    · intro i hi
      let k : Fin (betti E n) := ⟨i.val - (rOut E n + sIn E n), by
        have := rOut_le_dim E n; have := sIn_le_sub E n; dsimp only [betti]; omega⟩
      have hidx : (⟨rOut E n + sIn E n + k.val, by
          have := rOut_le_dim E n; have := sIn_le_sub E n; have hk := k.isLt; dsimp only [betti] at hk; omega⟩ : Fin (E.dim n)) = i := by
        apply Fin.ext; dsimp only [k]; omega
      have hval := congrFun hw0 k
      rw [matVec_add, matVec_neg]
      change K.add (matVec K (basisT E n).inv u.val i) (K.neg (matVec K (basisT E n).inv v.val i)) =
        K.zero
      rw [← hidx]
      exact hval
  · intro n z'
    let zv : Vec K (betti E n) := z'.val
    let z : Vec K (E.dim n) := matVec K ((splitIncl E).f n) zv
    have hz_cyc : IsCycle E n z := by
      apply (isCycle_iff_basisT E n z).mpr
      intro i hi
      exact (splitIncl_basisT_inv E n zv i).trans (dif_neg (by omega))
    refine ⟨⟨z, hz_cyc⟩, vecZero K (betti E (n + 1)), ?_⟩
    have hpi : matMul K ((splitProj E).f n) ((splitIncl E).f n) = matId K (betti E n) :=
      congrArg (fun m => m.f n) (splitProj_comp_incl E)
    have h1 : matVec K ((splitProj E).f n) z = zv :=
      (matVec_matMul K ((splitProj E).f n) ((splitIncl E).f n) zv).symm.trans
        ((congrArg (fun M => matVec K M zv) hpi).trans (matVec_id K zv))
    change vecAdd K (matVec K ((splitProj E).f n) z) (vecNeg K zv) =
      matVec K (matZero K (betti E n) (betti E (n + 1))) (vecZero K (betti E (n + 1)))
    rw [h1, vecAdd_right_neg, matVec_zero_mat]; rfl

/-- Telescoping alternating sum identity for Euler characteristic. -/
private theorem altNatSum_telescope (r b : Nat → Nat) (hr0 : r 0 = 0) :
    ∀ N : Nat,
      altNatSum N (fun n => r n + r (n + 1) + b n) =
        altNatSum N b + (if N % 2 = 0 then -Int.ofNat (r N) else Int.ofNat (r N))
  | 0 => by
    unfold altNatSum
    rw [hr0]
    rfl
  | N + 1 => by
    unfold altNatSum
    rw [altNatSum_telescope r b hr0 N]
    by_cases hpar : N % 2 = 0
    · have hpar1 : (N + 1) % 2 ≠ 0 := by omega
      rw [if_pos hpar, if_neg hpar1]
      have hadd : ∀ x y : Nat, Int.ofNat (x + y) = Int.ofNat x + Int.ofNat y := fun _ _ => rfl; simp only [hadd]
      omega
    · have hpar1 : (N + 1) % 2 = 0 := by omega
      rw [if_neg hpar, if_pos hpar1]
      have hadd : ∀ x y : Nat, Int.ofNat (x + y) = Int.ofNat x + Int.ofNat y := fun _ _ => rfl; simp only [hadd]
      omega

private theorem eulerChar_eq_betti {K : FieldData} (E : BChainCx K) :
    eulerChar E = altNatSum (E.top + 1) (betti E) := by
  unfold eulerChar
  have hdim : E.dim = fun n => rOut E n + rOut E (n + 1) + betti E n := by
    funext n
    have h1 := rOut_le_dim E n
    have h2 := sIn_le_sub E n
    have h3 := sIn_eq_rOut_succ E n
    unfold betti
    omega
  rw [hdim, altNatSum_telescope (rOut E) (betti E) rfl (E.top + 1)]
  have hrTop : rOut E (E.top + 1) = 0 := by
    have hle := rOut_le_dim E (E.top + 1)
    rw [E.dim_support (E.top + 1) (Nat.lt_succ_self E.top)] at hle
    omega
  rw [hrTop]
  split <;> simp

private theorem altNatSum_extend (f : Nat → Nat) (M N : Nat) (hMN : M ≤ N)
    (hzero : ∀ k, M ≤ k → f k = 0) : altNatSum N f = altNatSum M f := by
  induction N with
  | zero =>
    have : M = 0 := by omega
    subst this; rfl
  | succ N ih =>
    by_cases hlt : M ≤ N
    · change altNatSum N f + (if N % 2 = 0 then 1 else -1) * Int.ofNat (f N) = altNatSum M f
      rw [hzero N hlt, ih hlt]
      simp
    · have : M = N + 1 := by omega
      subst this; rfl

/-- Pillar 3.1: Constructive splitting of every bounded chain complex. -/
private theorem pillar3_splitting (K : FieldData) (E : BChainCx K) :
    ∃ (b : Nat → Nat) (hsupp : ∀ n, E.top < n → b n = 0)
      (incl : ChainMap (zeroDiffCx K E.top b hsupp) E)
      (proj : ChainMap E (zeroDiffCx K E.top b hsupp)),
      IsQuasiIso incl ∧ IsQuasiIso proj ∧
      chainComp proj incl = chainId (zeroDiffCx K E.top b hsupp) ∧
      eulerChar E = altNatSum (E.top + 1) b :=
  ⟨betti E, betti_support E, splitIncl E, splitProj E,
   splitIncl_isQuasiIso E, splitProj_isQuasiIso E,
   splitProj_comp_incl E, eulerChar_eq_betti E⟩

/-- Helper: a chain map preserves cycles. -/
private theorem chainMap_isCycle {K : FieldData} {E E' : BChainCx K} (f : ChainMap E E')
    (n : Nat) (z : Cycles E n) : IsCycle E' n (matVec K (f.f n) z.val) := by
  cases n with
  | zero => trivial
  | succ m =>
    change matVec K (E'.d m) (matVec K (f.f (m + 1)) z.val) = vecZero K (E'.dim m)
    rw [← matVec_matMul, f.comm m, matVec_matMul, z.property, matVec_zero_vec]

/-- Helper: composition of quasi-isomorphisms is a quasi-isomorphism. -/
private theorem isQuasiIso_comp {K : FieldData} {E₁ E₂ E₃ : BChainCx K}
    (g : ChainMap E₂ E₃) (f : ChainMap E₁ E₂) (hg : IsQuasiIso g) (hf : IsQuasiIso f) :
    IsQuasiIso (chainComp g f) := by
  constructor
  · intro n u v ⟨w₃, hw₃⟩
    let hu2 : Cycles E₂ n := ⟨matVec K (f.f n) u.val, chainMap_isCycle f n u⟩
    let hv2 : Cycles E₂ n := ⟨matVec K (f.f n) v.val, chainMap_isCycle f n v⟩
    have hgw : ∃ w', vecAdd K (matVec K (g.f n) hu2.val) (vecNeg K (matVec K (g.f n) hv2.val)) =
        matVec K (E₃.d n) w' := by
      refine ⟨w₃, ?_⟩
      dsimp only [hu2, hv2]
      rw [← matVec_matMul, ← matVec_matMul]
      exact hw₃
    exact hf.1 n u v (hg.1 n hu2 hv2 hgw)
  · intro n z₃
    rcases hg.2 n z₃ with ⟨z₂, w₃, hw₃⟩
    rcases hf.2 n z₂ with ⟨z₁, w₂, hw₂⟩
    refine ⟨z₁, vecAdd K (matVec K (g.f (n + 1)) w₂) w₃, ?_⟩
    have h1 : matVec K (E₃.d n) (vecAdd K (matVec K (g.f (n + 1)) w₂) w₃) =
        vecAdd K (matVec K (g.f n) (matVec K (E₂.d n) w₂)) (matVec K (E₃.d n) w₃) := by
      rw [matVec_add, ← matVec_matMul, g.comm n, matVec_matMul]
    rw [h1, ← hw₂, ← hw₃, matVec_add, matVec_neg]
    funext r
    change K.add (matVec K (matMul K (g.f n) (f.f n)) z₁.val r) (K.neg (z₃.val r)) =
      K.add (K.add (matVec K (g.f n) (matVec K (f.f n) z₁.val) r) (K.neg (matVec K (g.f n) z₂.val r)))
        (K.add (matVec K (g.f n) z₂.val r) (K.neg (z₃.val r)))
    rw [matVec_matMul, K.add_assoc, ← K.add_assoc (K.neg _), K.add_left_neg, K.zero_add]

/-- Pillar 3.2: Every quasi-isomorphism preserves the Euler characteristic. -/
private theorem pillar3_euler_invariance (K : FieldData) (E E' : BChainCx K)
    (f : ChainMap E E') (hf : IsQuasiIso f) : eulerChar E = eulerChar E' := by
  let g := chainComp (splitProj E') (chainComp f (splitIncl E))
  have hg : IsQuasiIso g :=
    isQuasiIso_comp (splitProj E') (chainComp f (splitIncl E))
      (splitProj_isQuasiIso E')
      (isQuasiIso_comp f (splitIncl E) hf (splitIncl_isQuasiIso E))
  have hbetti : ∀ n, betti E' n = betti E n := fun n => by
    apply mat_bijective_dim_eq K (g.f n)
    · intro u v huv
      let hu : Cycles (zeroDiffCx K E.top (betti E) (betti_support E)) n :=
        ⟨u, by cases n with | zero => trivial | succ m => exact matVec_zero_mat K u⟩
      let hv : Cycles (zeroDiffCx K E.top (betti E) (betti_support E)) n :=
        ⟨v, by cases n with | zero => trivial | succ m => exact matVec_zero_mat K v⟩
      have hbd := hg.1 n hu hv ⟨vecZero K (betti E' (n + 1)), by
        change vecAdd K (matVec K (g.f n) u) (vecNeg K (matVec K (g.f n) v)) =
          matVec K (matZero K (betti E' n) (betti E' (n + 1))) (vecZero K (betti E' (n + 1)))
        rw [huv, vecAdd_right_neg, matVec_zero_mat]; rfl⟩
      rcases hbd with ⟨w, hw⟩
      have hw0 : vecAdd K u (vecNeg K v) = vecZero K (betti E n) :=
        hw.trans (matVec_zero_mat K w)
      exact (vecSub_eq_zero_iff K u v).mp hw0
    · intro w
      let hw : Cycles (zeroDiffCx K E'.top (betti E') (betti_support E')) n :=
        ⟨w, by cases n with | zero => trivial | succ m => exact matVec_zero_mat K w⟩
      rcases hg.2 n hw with ⟨z, w', hw'⟩
      have hw0 : vecAdd K (matVec K (g.f n) z.val) (vecNeg K w) = vecZero K (betti E' n) :=
        hw'.trans (matVec_zero_mat K w')
      exact ⟨z.val, (vecSub_eq_zero_iff K (matVec K (g.f n) z.val) w).mp hw0⟩
  have hbeq : betti E' = betti E := funext hbetti
  let M := max E.top E'.top + 1
  rw [eulerChar_eq_betti E, eulerChar_eq_betti E', hbeq]
  have h1 := altNatSum_extend (betti E) (E.top + 1) M (by omega)
    (fun k hk => betti_support E k (by omega))
  have h2 := altNatSum_extend (betti E) (E'.top + 1) M (by omega)
    (fun k hk => by rw [← hbeq]; exact betti_support E' k (by omega))
  rw [← h1, ← h2]

/-- Pillar 3.3: Every complex with degree-0 homology splits onto `concCx K (betti E 0)`. -/
private theorem pillar3_deg0_conc (K : FieldData) (E : BChainCx K) (h0 : HasDeg0Homology E) :
    ∃ (n : Nat) (incl : ChainMap (concCx K n) E) (proj : ChainMap E (concCx K n)),
      IsQuasiIso incl ∧ IsQuasiIso proj ∧ chainComp proj incl = chainId (concCx K n) := by
  have hbetti_pos : ∀ k, k ≠ 0 → betti E k = 0 := fun k hk => by
    by_cases hgt : 0 < betti E k
    · exfalso
      let e0 : Vec K (betti E k) := fun j => if j.val = 0 then K.one else K.zero
      let z : Vec K (E.dim k) := matVec K ((splitIncl E).f k) e0
      have hz_cyc : IsCycle E k z := by
        apply (isCycle_iff_basisT E k z).mpr
        intro i hi
        rw [splitIncl_basisT_inv, dif_neg (by omega)]
      rcases h0 k hk ⟨z, hz_cyc⟩ with ⟨w, hw⟩
      have hpi : matMul K ((splitProj E).f k) ((splitIncl E).f k) = matId K (betti E k) :=
        congrArg (fun m => m.f k) (splitProj_comp_incl E)
      have hpd : matMul K ((splitProj E).f k) (E.d k) = matZero K (betti E k) (E.dim (k + 1)) :=
        ((splitProj E).comm k).symm.trans (matMul_zero_left K _)
      have hL : matVec K ((splitProj E).f k) z = e0 :=
        (matVec_matMul K ((splitProj E).f k) ((splitIncl E).f k) e0).symm.trans
          ((congrArg (fun M => matVec K M e0) hpi).trans (matVec_id K e0))
      have hR : matVec K ((splitProj E).f k) (matVec K (E.d k) w) = vecZero K (betti E k) :=
        (matVec_matMul K ((splitProj E).f k) (E.d k) w).symm.trans
          ((congrArg (fun M => matVec K M w) hpd).trans (matVec_zero_mat K w))
      have h1 : e0 = vecZero K (betti E k) :=
        hL.symm.trans ((congrArg (matVec K ((splitProj E).f k)) hw).trans hR)
      have hval := congrFun h1 ⟨0, hgt⟩
      dsimp only [e0, vecZero] at hval
      rw [if_pos rfl] at hval
      exact K.zero_ne_one hval.symm
    · omega
  let incl0 : ChainMap (concCx K (betti E 0)) E :=
    { f := fun k =>
        match k with
        | 0 => (splitIncl E).f 0
        | _ + 1 => matZero K (E.dim _) 0
      comm := fun k => by
        dsimp only [concCx, zeroDiffCx]
        rw [matMul_zero_right]
        funext r c; exact Fin.elim0 c }
  let proj0 : ChainMap E (concCx K (betti E 0)) :=
    { f := fun k =>
        match k with
        | 0 => (splitProj E).f 0
        | _ + 1 => matZero K 0 (E.dim _)
      comm := fun k => by
        cases k with
        | zero =>
          dsimp only [concCx, zeroDiffCx]
          rw [matMul_zero_left]
          have hc := (splitProj E).comm 0
          dsimp only [zeroDiffCx] at hc
          rw [matMul_zero_left] at hc
          exact hc
        | succ m =>
          funext r; exact Fin.elim0 r }
  have hcomp : chainComp proj0 incl0 = chainId (concCx K (betti E 0)) := by
    show ChainMap.mk (fun k => matMul K (proj0.f k) (incl0.f k)) _ =
      ChainMap.mk (fun k => matId K ((concCx K (betti E 0)).dim k)) _
    congr 1; funext k
    cases k with
    | zero => exact congrArg (fun m => m.f 0) (splitProj_comp_incl E)
    | succ m => funext r; exact Fin.elim0 r
  have hincl0 : IsQuasiIso incl0 := by
    constructor
    · intro k u v h
      cases k with
      | zero =>
        rcases (splitIncl_isQuasiIso E).1 0 u v h with ⟨w, hw⟩
        refine ⟨vecZero K 0, ?_⟩
        exact hw.trans ((matVec_zero_mat K w).trans (matVec_zero_mat K (vecZero K 0)).symm)
      | succ m =>
        exact ⟨vecZero K 0, funext fun r => Fin.elim0 r⟩
    · intro k z'
      cases k with
      | zero =>
        rcases (splitIncl_isQuasiIso E).2 0 z' with ⟨z, w', hw'⟩
        exact ⟨z, w', hw'⟩
      | succ m =>
        rcases h0 (m + 1) (Nat.succ_ne_zero m) z' with ⟨w', hw'⟩
        refine ⟨⟨vecZero K 0, ?_⟩, vecNeg K w', ?_⟩
        · cases m with
          | zero => exact matVec_zero_vec K _
          | succ _ => funext i; exact Fin.elim0 i
        · rw [hw']
          change vecAdd K (matVec K (matZero K (E.dim (m + 1)) 0) (vecZero K 0))
            (vecNeg K (matVec K (E.d (m + 1)) w')) = matVec K (E.d (m + 1)) (vecNeg K w')
          rw [matVec_zero_vec, vecZero_add, matVec_neg]
  have hproj0 : IsQuasiIso proj0 := by
    constructor
    · intro k u v h
      cases k with
      | zero =>
        rcases h with ⟨w', hw'⟩
        have hw0 : vecAdd K (matVec K ((splitProj E).f 0) u.val)
            (vecNeg K (matVec K ((splitProj E).f 0) v.val)) = vecZero K (betti E 0) :=
          hw'.trans (matVec_zero_mat K w')
        exact (splitProj_isQuasiIso E).1 0 u v ⟨vecZero K (betti E 1),
          hw0.trans (matVec_zero_mat K (vecZero K (betti E 1))).symm⟩
      | succ m =>
        rcases h0 (m + 1) (Nat.succ_ne_zero m) u with ⟨wu, hwu⟩
        rcases h0 (m + 1) (Nat.succ_ne_zero m) v with ⟨wv, hwv⟩
        refine ⟨vecAdd K wu (vecNeg K wv), ?_⟩
        rw [hwu, hwv, matVec_add, matVec_neg]
    · intro k z'
      cases k with
      | zero =>
        rcases (splitProj_isQuasiIso E).2 0 z' with ⟨z, w', hw'⟩
        exact ⟨z, vecZero K 0,
          hw'.trans ((matVec_zero_mat K w').trans (matVec_zero_mat K (vecZero K 0)).symm)⟩
      | succ m =>
        refine ⟨⟨vecZero K (E.dim (m + 1)), matVec_zero_vec K (E.d m)⟩, vecZero K 0, ?_⟩
        funext i; exact Fin.elim0 i
  exact ⟨betti E 0, incl0, proj0, hincl0, hproj0, hcomp⟩

/-- Pillar 3.4: Exact bijection `QIsoEnd(concCx K n) ≃ GLMat K n`. -/
private theorem pillar3_concCx_gl_bijection (K : FieldData) (n : Nat) :
    ∃ Φ : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } → GLMat K n,
      (∀ f, (Φ f).mat = f.val.f 0) ∧ IsBijective Φ := by
  let Φ : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } → GLMat K n := fun f =>
    glOfBijective K (f.val.f 0) (fun u v huv => by
      have hbd := f.property.1 0 ⟨u, trivial⟩ ⟨v, trivial⟩ ⟨vecZero K 0, by
        dsimp only [concCx, zeroDiffCx]
        rw [huv, vecAdd_right_neg, matVec_zero_mat]⟩
      rcases hbd with ⟨w, hw⟩
      have hw0 : vecAdd K u (vecNeg K v) = vecZero K n := hw.trans (matVec_zero_mat K w)
      exact (vecSub_eq_zero_iff K u v).mp hw0)
  refine ⟨Φ, fun _ => rfl, ?_, ?_⟩
  · intro x y hxy
    have h0 : x.val.f 0 = y.val.f 0 := congrArg GLMat.mat hxy
    apply Subtype.ext
    cases x with | mk xm _ =>
    cases y with | mk ym _ =>
    cases xm with | mk xf _ =>
    cases ym with | mk yf _ =>
    show ChainMap.mk xf _ = ChainMap.mk yf _
    congr 1; funext k
    cases k with
    | zero => exact h0
    | succ m => funext r; exact Fin.elim0 r
  · intro G
    let cm : ChainMap (concCx K n) (concCx K n) :=
      { f := fun k =>
          match k with
          | 0 => G.mat
          | _ + 1 => matZero K 0 0
        comm := fun k => by
          cases k with
          | zero => funext _ c; exact Fin.elim0 c
          | succ m => funext r; exact Fin.elim0 r }
    have hqi : IsQuasiIso cm := by
      constructor
      · intro k u v ⟨w', hw'⟩
        cases k with
        | zero =>
          have hw0 : vecAdd K (matVec K G.mat u.val) (vecNeg K (matVec K G.mat v.val)) = vecZero K n :=
            hw'.trans (matVec_zero_mat K w')
          have huv : matVec K G.mat u.val = matVec K G.mat v.val :=
            (vecSub_eq_zero_iff K _ _).mp hw0
          let uv : Vec K n := u.val
          let vv : Vec K n := v.val
          have heq : uv = vv := by
            calc uv = matVec K (matId K n) uv := (matVec_id K uv).symm
              _ = matVec K (matMul K G.inv G.mat) uv := by rw [G.left_inv]
              _ = matVec K G.inv (matVec K G.mat uv) := matVec_matMul K G.inv G.mat uv
              _ = matVec K G.inv (matVec K G.mat vv) := by rw [huv]
              _ = matVec K (matMul K G.inv G.mat) vv := (matVec_matMul K G.inv G.mat vv).symm
              _ = vv := by rw [G.left_inv, matVec_id]
          refine ⟨vecZero K 0, ?_⟩
          exact (congrArg (fun t => vecAdd K t (vecNeg K vv)) heq).trans
            ((vecAdd_right_neg K vv).trans (matVec_zero_mat K (vecZero K 0)).symm)
        | succ m => exact ⟨vecZero K 0, funext fun r => Fin.elim0 r⟩
      · intro k z'
        cases k with
        | zero =>
          let zv : Vec K n := z'.val
          refine ⟨⟨matVec K G.inv zv, trivial⟩, vecZero K 0, ?_⟩
          dsimp only [concCx, zeroDiffCx, cm]
          change vecAdd K (matVec K G.mat (matVec K G.inv zv)) (vecNeg K zv) =
            matVec K (matZero K n 0) (vecZero K 0)
          rw [← matVec_matMul K G.mat G.inv zv, G.right_inv, matVec_id, vecAdd_right_neg,
            matVec_zero_mat]
        | succ m =>
          refine ⟨⟨vecZero K 0, ?_⟩, vecZero K 0, funext fun r => Fin.elim0 r⟩
          cases m with
          | zero => exact matVec_zero_vec K _
          | succ _ => funext r; exact Fin.elim0 r
    refine ⟨⟨cm, hqi⟩, ?_⟩
    exact glMat_ext _ _ rfl

/-! ## Section 7: Pillar 4 — Explicit 3-Term Witness over `f2Field` (`𝔽₂`) -/

private def witnessDim : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | _ + 3 => 0

private def witnessD : ∀ n : Nat, Mat f2Field (witnessDim n) (witnessDim (n + 1))
  | 0 => fun _ j => if j.val = 2 then true else false
  | 1 => fun i _ => if i.val = 0 then true else false
  | _ + 2 => matZero f2Field _ _

private def witnessCx : BChainCx f2Field where
  top := 2
  dim := witnessDim
  dim_support := fun n hn => by
    match n with
    | 0 | 1 | 2 => omega
    | _ + 3 => rfl
  d := witnessD
  dd_zero := fun n => by
    match n with
    | 0 =>
      funext r c
      rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
      have hr0 : r = 0 := by change r < 1 at hr; omega
      have hc0 : c = 0 := by change c < 1 at hc; omega
      subst hr0; subst hc0; rfl
    | 1 =>
      funext _ c
      exact Fin.elim0 c
    | 2 =>
      funext _ c
      exact Fin.elim0 c
    | _ + 3 =>
      funext r
      exact Fin.elim0 r

private theorem pillar4_witness :
    ∃ E : BChainCx f2Field,
      E.top = 2 ∧
      E.dim 0 = 1 ∧ E.dim 1 = 3 ∧ E.dim 2 = 1 ∧
      E.d 0 ≠ matZero f2Field (E.dim 0) (E.dim 1) ∧
      E.d 1 ≠ matZero f2Field (E.dim 1) (E.dim 2) ∧
      eulerChar E = -1 ∧
      ∃ (hsupp : ∀ n, 2 < n → (if n = 1 then 1 else 0) = 0)
        (incl : ChainMap (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp) E)
        (proj : ChainMap E (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp)),
        IsQuasiIso incl ∧ IsQuasiIso proj := by
  have hsupp : ∀ n, 2 < n → (if n = 1 then 1 else 0) = 0 := fun n hn => by
    rw [if_neg (by omega)]
  let H := zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp
  let incl : ChainMap H witnessCx :=
    { f := fun n =>
        match n with
        | 1 => fun i _ => if i.val = 1 then true else false
        | 0 => matZero f2Field 1 0
        | _ + 2 => matZero f2Field _ 0
      comm := fun n => by
        match n with
        | 0 =>
          funext r c
          rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
          have hr0 : r = 0 := by change r < 1 at hr; omega
          have hc0 : c = 0 := by change c < 1 at hc; omega
          subst hr0; subst hc0; rfl
        | 1 =>
          funext _ c; exact Fin.elim0 c
        | _ + 2 =>
          funext _ c; exact Fin.elim0 c }
  let proj : ChainMap witnessCx H :=
    { f := fun n =>
        match n with
        | 1 => fun _ j => if j.val = 1 then true else false
        | 0 => matZero f2Field 0 1
        | _ + 2 => matZero f2Field 0 _
      comm := fun n => by
        match n with
        | 0 => funext r; exact Fin.elim0 r
        | 1 =>
          funext r c
          rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
          have hr0 : r = 0 := by change r < 1 at hr; omega
          have hc0 : c = 0 := by change c < 1 at hc; omega
          subst hr0; subst hc0; rfl
        | _ + 2 => funext r; exact Fin.elim0 r }
  have hd0 : witnessCx.d 0 ≠ matZero f2Field (witnessCx.dim 0) (witnessCx.dim 1) := fun h => by
    have hv := congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) ⟨2, by decide⟩
    exact Bool.noConfusion hv
  have hd1 : witnessCx.d 1 ≠ matZero f2Field (witnessCx.dim 1) (witnessCx.dim 2) := fun h => by
    have hv := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, Nat.zero_lt_one⟩
    exact Bool.noConfusion hv
  have hincl : IsQuasiIso incl := by
    constructor
    · intro n u v ⟨w', hw'⟩
      match n with
      | 0 => exact ⟨vecZero f2Field 1, funext fun r => Fin.elim0 r⟩
      | 1 =>
        refine ⟨vecZero f2Field 0, ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0
        have hv1 := congrFun hw' ⟨1, by decide⟩
        change xor (xor (and true (u.val ⟨0, Nat.zero_lt_one⟩)) false)
            (xor (and true (v.val ⟨0, Nat.zero_lt_one⟩)) false) =
          xor (and false (w' ⟨0, Nat.zero_lt_one⟩)) false at hv1
        change xor (u.val ⟨0, Nat.zero_lt_one⟩) (v.val ⟨0, Nat.zero_lt_one⟩) = false
        cases hu : u.val ⟨0, Nat.zero_lt_one⟩ <;> cases hv : v.val ⟨0, Nat.zero_lt_one⟩ <;>
          cases hw0 : w' ⟨0, Nat.zero_lt_one⟩ <;> simp [hu, hv, hw0] at hv1 ⊢
      | _ + 2 => exact ⟨vecZero f2Field 0, funext fun r => Fin.elim0 r⟩
    · intro n z'
      match n with
      | 0 =>
        refine ⟨⟨vecZero f2Field 0, trivial⟩,
          fun j => if j.val = 2 then z'.val ⟨0, Nat.zero_lt_one⟩ else false, ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0
        change xor false (z'.val ⟨0, Nat.zero_lt_one⟩) =
          xor (and false false) (xor (and false false) (xor (and true (z'.val ⟨0, Nat.zero_lt_one⟩)) false))
        cases h0 : z'.val ⟨0, Nat.zero_lt_one⟩ <;> rfl
      | 1 =>
        have hz2 : z'.val ⟨2, by decide⟩ = false := by
          have hc := congrFun z'.property ⟨0, Nat.zero_lt_one⟩
          change xor (and false (z'.val ⟨0, by decide⟩))
            (xor (and false (z'.val ⟨1, by decide⟩))
              (xor (and true (z'.val ⟨2, by decide⟩)) false)) = false at hc
          cases h2 : z'.val ⟨2, by decide⟩
          · rfl
          · rw [h2] at hc; exact Bool.noConfusion hc
        refine ⟨⟨fun _ => z'.val ⟨1, by decide⟩, by funext r; exact Fin.elim0 r⟩,
          fun _ => z'.val ⟨0, by decide⟩, ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        match r, hr with
        | 0, _ =>
          change xor (xor (and false (z'.val ⟨1, by decide⟩)) false) (z'.val ⟨0, by decide⟩) =
            xor (and true (z'.val ⟨0, by decide⟩)) false
          cases h0 : z'.val ⟨0, by decide⟩ <;> cases h1 : z'.val ⟨1, by decide⟩ <;> rfl
        | 1, _ =>
          change xor (xor (and true (z'.val ⟨1, by decide⟩)) false) (z'.val ⟨1, by decide⟩) =
            xor (and false (z'.val ⟨0, by decide⟩)) false
          cases h0 : z'.val ⟨0, by decide⟩ <;> cases h1 : z'.val ⟨1, by decide⟩ <;> rfl
        | 2, _ =>
          change xor (xor (and false (z'.val ⟨1, by decide⟩)) false) (z'.val ⟨2, by decide⟩) =
            xor (and false (z'.val ⟨0, by decide⟩)) false
          rw [hz2]; rfl
      | 2 =>
        have hz0 : z'.val ⟨0, Nat.zero_lt_one⟩ = false := by
          have hc := congrFun z'.property ⟨0, by decide⟩
          change xor (and true (z'.val ⟨0, Nat.zero_lt_one⟩)) false = false at hc
          cases h0 : z'.val ⟨0, Nat.zero_lt_one⟩
          · rfl
          · rw [h0] at hc; exact Bool.noConfusion hc
        refine ⟨⟨vecZero f2Field 0, by exact matVec_zero_vec f2Field _⟩, vecZero f2Field 0, ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0
        change xor false (z'.val ⟨0, Nat.zero_lt_one⟩) = false
        rw [hz0]; rfl
      | _ + 3 =>
        refine ⟨⟨vecZero f2Field 0, by funext r; exact Fin.elim0 r⟩, vecZero f2Field 0,
          funext fun r => Fin.elim0 r⟩
  have hproj : IsQuasiIso proj := by
    constructor
    · intro n u v ⟨w', hw'⟩
      match n with
      | 0 =>
        refine ⟨fun j => if j.val = 2 then xor (u.val ⟨0, Nat.zero_lt_one⟩) (v.val ⟨0, Nat.zero_lt_one⟩) else false, ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0
        change xor (u.val ⟨0, Nat.zero_lt_one⟩) (v.val ⟨0, Nat.zero_lt_one⟩) =
          xor (and false false)
            (xor (and false false)
              (xor (and true (xor (u.val ⟨0, Nat.zero_lt_one⟩) (v.val ⟨0, Nat.zero_lt_one⟩))) false))
        cases hu : u.val ⟨0, Nat.zero_lt_one⟩ <;> cases hv : v.val ⟨0, Nat.zero_lt_one⟩ <;> rfl
      | 1 =>
        have hu2 : u.val ⟨2, by decide⟩ = false := by
          have hc := congrFun u.property ⟨0, Nat.zero_lt_one⟩
          change xor (and false (u.val ⟨0, by decide⟩))
            (xor (and false (u.val ⟨1, by decide⟩))
              (xor (and true (u.val ⟨2, by decide⟩)) false)) = false at hc
          cases h2 : u.val ⟨2, by decide⟩
          · rfl
          · rw [h2] at hc; exact Bool.noConfusion hc
        have hv2 : v.val ⟨2, by decide⟩ = false := by
          have hc := congrFun v.property ⟨0, Nat.zero_lt_one⟩
          change xor (and false (v.val ⟨0, by decide⟩))
            (xor (and false (v.val ⟨1, by decide⟩))
              (xor (and true (v.val ⟨2, by decide⟩)) false)) = false at hc
          cases h2 : v.val ⟨2, by decide⟩
          · rfl
          · rw [h2] at hc; exact Bool.noConfusion hc
        have h1eq : xor (u.val ⟨1, by decide⟩) (v.val ⟨1, by decide⟩) = false := by
          have h0 := congrFun hw' ⟨0, Nat.zero_lt_one⟩
          change xor
              (xor (and false (u.val ⟨0, by decide⟩))
                (xor (and true (u.val ⟨1, by decide⟩)) (xor (and false (u.val ⟨2, by decide⟩)) false)))
              (xor (and false (v.val ⟨0, by decide⟩))
                (xor (and true (v.val ⟨1, by decide⟩)) (xor (and false (v.val ⟨2, by decide⟩)) false))) =
            false at h0
          cases hu1 : u.val ⟨1, by decide⟩ <;> cases hv1 : v.val ⟨1, by decide⟩
          · rfl
          · rw [hu1, hv1] at h0; exact Bool.noConfusion h0
          · rw [hu1, hv1] at h0; exact Bool.noConfusion h0
          · rfl
        refine ⟨fun _ => xor (u.val ⟨0, by decide⟩) (v.val ⟨0, by decide⟩), ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        match r, hr with
        | 0, _ =>
          change xor (u.val ⟨0, by decide⟩) (v.val ⟨0, by decide⟩) =
            xor (and true (xor (u.val ⟨0, by decide⟩) (v.val ⟨0, by decide⟩))) false
          cases hu0 : u.val ⟨0, by decide⟩ <;> cases hv0 : v.val ⟨0, by decide⟩ <;> rfl
        | 1, _ =>
          change xor (u.val ⟨1, by decide⟩) (v.val ⟨1, by decide⟩) =
            xor (and false (xor (u.val ⟨0, by decide⟩) (v.val ⟨0, by decide⟩))) false
          rw [h1eq]; rfl
        | 2, _ =>
          change xor (u.val ⟨2, by decide⟩) (v.val ⟨2, by decide⟩) =
            xor (and false (xor (u.val ⟨0, by decide⟩) (v.val ⟨0, by decide⟩))) false
          rw [hu2, hv2]; rfl
      | 2 =>
        have hu0 : u.val ⟨0, Nat.zero_lt_one⟩ = false := by
          have hc := congrFun u.property ⟨0, by decide⟩
          change xor (and true (u.val ⟨0, Nat.zero_lt_one⟩)) false = false at hc
          cases h0 : u.val ⟨0, Nat.zero_lt_one⟩
          · rfl
          · rw [h0] at hc; exact Bool.noConfusion hc
        have hv0 : v.val ⟨0, Nat.zero_lt_one⟩ = false := by
          have hc := congrFun v.property ⟨0, by decide⟩
          change xor (and true (v.val ⟨0, Nat.zero_lt_one⟩)) false = false at hc
          cases h0 : v.val ⟨0, Nat.zero_lt_one⟩
          · rfl
          · rw [h0] at hc; exact Bool.noConfusion hc
        refine ⟨vecZero f2Field 0, ?_⟩
        funext r
        rcases r with ⟨r, hr⟩
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0
        change xor (u.val ⟨0, Nat.zero_lt_one⟩) (v.val ⟨0, Nat.zero_lt_one⟩) = false
        rw [hu0, hv0]; rfl
      | _ + 3 => exact ⟨vecZero f2Field 0, funext fun r => Fin.elim0 r⟩
    · intro n z'
      match n with
      | 0 =>
        exact ⟨⟨vecZero f2Field 1, trivial⟩, vecZero f2Field 1, funext fun r => Fin.elim0 r⟩
      | 1 =>
        refine ⟨⟨fun j => if j.val = 1 then z'.val ⟨0, Nat.zero_lt_one⟩ else false, by
          funext r; rcases r with ⟨r, hr⟩
          have hr0 : r = 0 := by change r < 1 at hr; omega
          subst hr0
          change xor (and false false)
            (xor (and false (z'.val ⟨0, Nat.zero_lt_one⟩)) (xor (and true false) false)) = false
          cases h : z'.val ⟨0, Nat.zero_lt_one⟩ <;> rfl⟩,
          vecZero f2Field 0, ?_⟩
        funext r; rcases r with ⟨r, hr⟩
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0
        change xor
            (xor (and false false)
              (xor (and true (z'.val ⟨0, Nat.zero_lt_one⟩)) (xor (and false false) false)))
            (z'.val ⟨0, Nat.zero_lt_one⟩) = false
        cases h : z'.val ⟨0, Nat.zero_lt_one⟩ <;> rfl
      | 2 =>
        refine ⟨⟨vecZero f2Field 1, by
          funext r; rcases r with ⟨r, hr⟩
          match r, hr with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl⟩, vecZero f2Field 0,
          funext fun r => Fin.elim0 r⟩
      | _ + 3 =>
        refine ⟨⟨vecZero f2Field 0, matVec_zero_vec f2Field _⟩, vecZero f2Field 0,
          funext fun r => Fin.elim0 r⟩
  exact ⟨witnessCx, rfl, rfl, rfl, rfl, hd0, hd1, rfl, hsupp, incl, proj, hincl, hproj⟩

end OMA.P_mo_223281

theorem OMA.solution : type_of% @OMA.S_mo_223281.main :=
  ⟨⟨OMA.P_mo_223281.pillar1_natTrans_htpy,
    OMA.P_mo_223281.pillar1_zeroObj_contractible,
    OMA.P_mo_223281.pillar1_mutual_htpy⟩,
   OMA.P_mo_223281.pillar2_acycCat_contractible,
   ⟨OMA.P_mo_223281.pillar3_splitting,
    OMA.P_mo_223281.pillar3_euler_invariance,
    OMA.P_mo_223281.pillar3_deg0_conc,
    OMA.P_mo_223281.pillar3_concCx_gl_bijection⟩,
   OMA.P_mo_223281.pillar4_witness⟩
