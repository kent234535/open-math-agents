import OMAStatements.S_mo_25407

/-!
# Proof for mo-25407: Sheaves on Thickened Nodal Cubics

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_25407.main` establishing:
1. Nodal cubic singularity at `(0, 0, 1)` and universal non-reducedness of `C_m = V(h^m)` for `m ≥ 2`.
2. Reduced-node (`m = 1`) conductor splitting `im(U) ∩ im(V) = {0}` for torsion-free modules.
3. Exact strict wildness of `R[u, v]/(u^m v^m)` for all `m ≥ 2`, all rings `R`, and all sizes `n`.
4. Explicit 2-parameter family of pairwise non-isomorphic indecomposable `R_m`-modules (`n = 1`).
-/

open OMA.S_mo_25407

-- ============================================================================
-- Section 1: Basic CommRingData Lemmas and Nodal Cubic Geometry
-- ============================================================================

private theorem cr_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cr_neg_add (R : CommRingData) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem cr_neg_unique (R : CommRingData) {a b : R.Carrier} (h : R.add a b = R.zero) :
    b = R.neg a := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [cr_neg_add]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) R.zero := by rw [h]
    _ = R.neg a := cr_add_zero R _

private theorem cr_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  (cr_neg_unique R (R.zero_add R.zero)).symm

private theorem cr_neg_add_dist (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply cr_neg_unique
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add (R.add a b) (R.neg a)) (R.neg b) := (R.add_assoc _ _ _).symm
    _ = R.add (R.add (R.add b a) (R.neg a)) (R.neg b) := by rw [R.add_comm a b]
    _ = R.add (R.add b (R.add a (R.neg a))) (R.neg b) := by rw [R.add_assoc b a]
    _ = R.add (R.add b R.zero) (R.neg b) := by rw [R.add_neg]
    _ = R.add b (R.neg b) := by rw [cr_add_zero]
    _ = R.zero := R.add_neg b

private theorem cr_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.mul_add, R.zero_add]
  calc R.mul a R.zero
      = R.add (R.mul a R.zero) R.zero := (cr_add_zero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
          rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) :=
          (R.add_assoc _ _ _).symm
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [h]
    _ = R.zero := R.add_neg _

private theorem cr_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private theorem cr_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem cr_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cr_neg_unique
  rw [← R.mul_add, R.add_neg, cr_mul_zero]

private theorem cr_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cr_mul_neg, R.mul_comm]

private theorem cr_add_mul (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private theorem cr_sub_eq_zero_imp_eq (R : CommRingData) {a b : R.Carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  calc a = R.add a R.zero := (cr_add_zero R a).symm
    _ = R.add a (R.add (R.neg b) b) := by rw [cr_neg_add]
    _ = R.add (R.add a (R.neg b)) b := (R.add_assoc _ _ _).symm
    _ = R.add R.zero b := by rw [h]
    _ = b := R.zero_add b

private theorem cr_pow_zero_pos (R : CommRingData) {k : Nat} (hk : 1 ≤ k) :
    crPow R R.zero k = R.zero := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [crPow]
    exact cr_mul_zero R _

private theorem nodal_cubic_geometry (R : CommRingData) :
    nodalCubic R R.zero R.zero R.one = R.zero ∧
    nodalCubicDx R R.zero R.zero R.one = R.zero ∧
    nodalCubicDy R R.zero R.zero R.one = R.zero ∧
    nodalCubicDz R R.zero R.zero R.one = R.zero ∧
    (∀ x y : R.Carrier,
      R.add (R.mul y y) (R.neg (R.mul x x)) =
        R.mul (R.add y (R.neg x)) (R.add y x)) ∧
    (∀ (m : Nat), 2 ≤ m → ∀ x y z : R.Carrier, nodalCubic R x y z = R.zero →
      crPow R (nodalCubic R x y z) m = R.zero ∧
      thickCubicDx R m x y z = R.zero ∧
      thickCubicDy R m x y z = R.zero ∧
      thickCubicDz R m x y z = R.zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nodalCubic
    rw [cr_zero_mul, cr_zero_mul, cr_zero_mul, R.zero_add, R.zero_add, cr_neg_zero]
  · unfold nodalCubicDx
    rw [cr_zero_mul, cr_zero_mul, cr_mul_zero, cr_mul_zero, R.zero_add, cr_neg_zero]
  · unfold nodalCubicDy
    rw [cr_zero_mul, cr_mul_zero]
  · unfold nodalCubicDz
    rw [cr_zero_mul, cr_neg_zero, R.zero_add]
  · intro x y
    rw [cr_add_mul, R.mul_add, R.mul_add, cr_neg_mul, cr_neg_mul]
    rw [R.mul_comm x y]
    calc R.add (R.mul y y) (R.neg (R.mul x x))
        = R.add (R.mul y y) (R.add R.zero (R.neg (R.mul x x))) := by rw [R.zero_add]
      _ = R.add (R.mul y y) (R.add (R.add (R.mul y x) (R.neg (R.mul y x))) (R.neg (R.mul x x))) := by
            rw [R.add_neg]
      _ = R.add (R.mul y y) (R.add (R.mul y x) (R.add (R.neg (R.mul y x)) (R.neg (R.mul x x)))) := by
            rw [R.add_assoc (R.mul y x)]
      _ = R.add (R.add (R.mul y y) (R.mul y x)) (R.add (R.neg (R.mul y x)) (R.neg (R.mul x x))) :=
            (R.add_assoc _ _ _).symm
  · intro m hm x y z h0
    rw [h0]
    have hm1 : 1 ≤ m := by omega
    have hmp : 1 ≤ m - 1 := by omega
    refine ⟨cr_pow_zero_pos R hm1, ?_, ?_, ?_⟩
    · unfold thickCubicDx; rw [h0, cr_pow_zero_pos R hmp, cr_mul_zero, cr_zero_mul]
    · unfold thickCubicDy; rw [h0, cr_pow_zero_pos R hmp, cr_mul_zero, cr_zero_mul]
    · unfold thickCubicDz; rw [h0, cr_pow_zero_pos R hmp, cr_mul_zero, cr_zero_mul]

-- ============================================================================
-- Section 2: Matrix Algebra over CommRingData and Reduced-Node Splitting
-- ============================================================================

private theorem finSumR_zero (R : CommRingData) (n : Nat) :
    finSumR R n (fun _ => R.zero) = R.zero := by
  unfold finSumR
  have hgo : ∀ (k : Nat) (hk : k ≤ n), finSumR.go R n (fun _ => R.zero) k hk = R.zero := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [finSumR.go]
      rw [ih (Nat.le_of_succ_le hk), R.zero_add]
  exact hgo n (Nat.le_refl n)

private theorem finSumR_congr (R : CommRingData) (n : Nat) (f g : Fin n → R.Carrier)
    (h : ∀ i, f i = g i) : finSumR R n f = finSumR R n g := by
  unfold finSumR
  have hgo : ∀ (k : Nat) (hk : k ≤ n), finSumR.go R n f k hk = finSumR.go R n g k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [finSumR.go]
      rw [ih (Nat.le_of_succ_le hk), h]
  exact hgo n (Nat.le_refl n)

private theorem finSumR_add (R : CommRingData) (n : Nat) (f g : Fin n → R.Carrier) :
    finSumR R n (fun i => R.add (f i) (g i)) = R.add (finSumR R n f) (finSumR R n g) := by
  unfold finSumR
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun i => R.add (f i) (g i)) k hk =
      R.add (finSumR.go R n f k hk) (finSumR.go R n g k hk) := by
    intro k hk
    induction k with
    | zero =>
      simp only [finSumR.go, R.zero_add]
    | succ k ih =>
      simp only [finSumR.go]
      rw [ih (Nat.le_of_succ_le hk)]
      have h4 : ∀ a b c d : R.Carrier,
          R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
        intro a b c d
        calc R.add (R.add a b) (R.add c d)
            = R.add a (R.add b (R.add c d)) := R.add_assoc _ _ _
          _ = R.add a (R.add (R.add b c) d) := by rw [← R.add_assoc b c d]
          _ = R.add a (R.add (R.add c b) d) := by rw [R.add_comm b c]
          _ = R.add a (R.add c (R.add b d)) := by rw [R.add_assoc c b d]
          _ = R.add (R.add a c) (R.add b d) := (R.add_assoc _ _ _).symm
      exact h4 _ _ _ _
  exact hgo n (Nat.le_refl n)

private theorem finSumR_mul_left (R : CommRingData) (n : Nat) (c : R.Carrier) (f : Fin n → R.Carrier) :
    finSumR R n (fun i => R.mul c (f i)) = R.mul c (finSumR R n f) := by
  unfold finSumR
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun i => R.mul c (f i)) k hk = R.mul c (finSumR.go R n f k hk) := by
    intro k hk
    induction k with
    | zero =>
      simp only [finSumR.go, cr_mul_zero]
    | succ k ih =>
      simp only [finSumR.go]
      rw [ih (Nat.le_of_succ_le hk), ← R.mul_add]
  exact hgo n (Nat.le_refl n)

private theorem finSumR_mul_right (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier) (c : R.Carrier) :
    finSumR R n (fun i => R.mul (f i) c) = R.mul (finSumR R n f) c := by
  have h1 : (fun i => R.mul (f i) c) = (fun i => R.mul c (f i)) := by
    funext i; exact R.mul_comm (f i) c
  rw [h1, finSumR_mul_left, R.mul_comm]

private theorem finSumR_comm (R : CommRingData) (n m : Nat) (f : Fin n → Fin m → R.Carrier) :
    finSumR R n (fun i => finSumR R m (fun j => f i j)) =
    finSumR R m (fun j => finSumR R n (fun i => f i j)) := by
  unfold finSumR
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun i => finSumR.go R m (fun j => f i j) m (Nat.le_refl m)) k hk =
      finSumR.go R m (fun j => finSumR.go R n (fun i => f i j) k hk) m (Nat.le_refl m) := by
    intro k hk
    induction k with
    | zero =>
      simp only [finSumR.go]
      exact (finSumR_zero R m).symm
    | succ k ih =>
      simp only [finSumR.go]
      rw [ih (Nat.le_of_succ_le hk)]
      exact (finSumR_add R m
        (fun j => finSumR.go R n (fun i => f i j) k (Nat.le_of_succ_le hk))
        (fun j => f ⟨k, hk⟩ j)).symm
  exact hgo n (Nat.le_refl n)

private theorem finSumR_single (R : CommRingData) (n : Nat) (idx : Fin n) (val : R.Carrier) :
    finSumR R n (fun k => if k = idx then val else R.zero) = val := by
  unfold finSumR
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun j => if j = idx then val else R.zero) k hk =
      if idx.val < k then val else R.zero := by
    intro k hk
    induction k with
    | zero => simp [finSumR.go]
    | succ k ih =>
      simp only [finSumR.go]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases heq : (⟨k, hk⟩ : Fin n) = idx
      · have hval : idx.val = k := by rw [← heq]
        have hlt1 : ¬ idx.val < k := by omega
        have hlt2 : idx.val < k + 1 := by omega
        rw [if_pos heq, if_neg hlt1, if_pos hlt2, R.zero_add]
      · have hval : idx.val ≠ k := by
          intro h; apply heq; exact Fin.ext h.symm
        rw [if_neg heq, cr_add_zero]
        by_cases hlt : idx.val < k
        · have hlt2 : idx.val < k + 1 := by omega
          rw [if_pos hlt, if_pos hlt2]
        · have hlt2 : ¬ idx.val < k + 1 := by omega
          rw [if_neg hlt, if_neg hlt2]
  rw [hgo n (Nat.le_refl n), if_pos idx.isLt]

private theorem matAdd_zero_left (R : CommRingData) (n : Nat) (A : Mat R n) :
    matAdd R n (matZero R n) A = A := by
  funext i j; exact R.zero_add (A i j)

private theorem matAdd_zero_right (R : CommRingData) (n : Nat) (A : Mat R n) :
    matAdd R n A (matZero R n) = A := by
  funext i j; exact cr_add_zero R (A i j)

private theorem matMul_zero_left (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n (matZero R n) A = matZero R n := by
  funext i j
  unfold matMul matZero
  rw [finSumR_congr R n _ (fun _ => R.zero) (fun k => cr_zero_mul R (A k j))]
  exact finSumR_zero R n

private theorem matMul_zero_right (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n A (matZero R n) = matZero R n := by
  funext i j
  unfold matMul matZero
  rw [finSumR_congr R n _ (fun _ => R.zero) (fun k => cr_mul_zero R (A i k))]
  exact finSumR_zero R n

private theorem matMul_one_left (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n (matOne R n) A = A := by
  funext i j
  unfold matMul matOne
  have h : (fun k => R.mul (if i = k then R.one else R.zero) (A k j)) =
      (fun k => if k = i then A i j else R.zero) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [R.one_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik, cr_zero_mul]
  rw [h]
  exact finSumR_single R n i (A i j)

private theorem matMul_one_right (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n A (matOne R n) = A := by
  funext i j
  unfold matMul matOne
  have h : (fun k => R.mul (A i k) (if k = j then R.one else R.zero)) =
      (fun k => if k = j then A i j else R.zero) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [cr_mul_one]
    · simp [hkj, cr_mul_zero]
  rw [h]
  exact finSumR_single R n j (A i j)

private theorem matMul_add_left (R : CommRingData) (n : Nat) (A B C : Mat R n) :
    matMul R n A (matAdd R n B C) = matAdd R n (matMul R n A B) (matMul R n A C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSumR_add]
  apply finSumR_congr
  intro k
  exact R.mul_add _ _ _

private theorem matMul_add_right (R : CommRingData) (n : Nat) (A B C : Mat R n) :
    matMul R n (matAdd R n A B) C = matAdd R n (matMul R n A C) (matMul R n B C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSumR_add]
  apply finSumR_congr
  intro k
  exact cr_add_mul R _ _ _

private theorem matVec_zero (R : CommRingData) (n : Nat) (v : Fin n → R.Carrier) :
    matVec R n (matZero R n) v = fun _ => R.zero := by
  funext i
  unfold matVec matZero
  rw [finSumR_congr R n _ (fun _ => R.zero) (fun k => cr_zero_mul R (v k))]
  exact finSumR_zero R n

private theorem matVec_add (R : CommRingData) (n : Nat) (A B : Mat R n) (v : Fin n → R.Carrier) :
    matVec R n (matAdd R n A B) v = fun i => R.add (matVec R n A v i) (matVec R n B v i) := by
  funext i
  unfold matVec matAdd
  rw [← finSumR_add]
  apply finSumR_congr
  intro k
  exact cr_add_mul R _ _ _

private theorem matVec_mul (R : CommRingData) (n : Nat) (A B : Mat R n) (v : Fin n → R.Carrier) :
    matVec R n (matMul R n A B) v = matVec R n A (matVec R n B v) := by
  funext i
  unfold matVec matMul
  have h1 : finSumR R n (fun k => R.mul (finSumR R n (fun r => R.mul (A i r) (B r k))) (v k)) =
      finSumR R n (fun k => finSumR R n (fun r => R.mul (A i r) (R.mul (B r k) (v k)))) := by
    apply finSumR_congr
    intro k
    rw [← finSumR_mul_right]
    apply finSumR_congr
    intro r
    exact R.mul_assoc _ _ _
  have h2 : finSumR R n (fun r => R.mul (A i r) (finSumR R n (fun k => R.mul (B r k) (v k)))) =
      finSumR R n (fun r => finSumR R n (fun k => R.mul (A i r) (R.mul (B r k) (v k)))) := by
    apply finSumR_congr
    intro r
    rw [← finSumR_mul_left]
  rw [h1, h2]
  exact finSumR_comm R n n (fun k r => R.mul (A i r) (R.mul (B r k) (v k)))

private theorem reduced_node_splitting (R : CommRingData) (n : Nat) (U V : Mat R n)
    (hUV : matMul R n U V = matZero R n)
    (hVU : matMul R n V U = matZero R n)
    (hinj : ∀ w : Fin n → R.Carrier, matVec R n (matAdd R n U V) w = (fun _ => R.zero) →
      w = (fun _ => R.zero))
    (y x1 x2 : Fin n → R.Carrier) (h1 : y = matVec R n U x1) (h2 : y = matVec R n V x2) :
    y = fun _ => R.zero := by
  apply hinj y
  rw [matVec_add]
  have hUy : matVec R n U y = fun _ => R.zero := by
    rw [h2, ← matVec_mul, hUV, matVec_zero]
  have hVy : matVec R n V y = fun _ => R.zero := by
    rw [h1, ← matVec_mul, hVU, matVec_zero]
  funext i
  rw [congrFun hUy i, congrFun hVy i, R.zero_add]

-- ============================================================================
-- Section 3: Strict Wildness of R[u, v]/(u^m v^m) via 4×4 Block Matrices
-- ============================================================================

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private theorem wildU_eq (R : CommRingData) (n : Nat) (A : Mat R n) (i j : Fin 4) :
    wildU R n A i j =
    if i = 1 ∧ j = 0 then matOne R n
    else if i = 3 ∧ j = 1 then A
    else if i = 3 ∧ j = 2 then matOne R n
    else matZero R n := by
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> rfl

private theorem wildV_eq (R : CommRingData) (n : Nat) (B : Mat R n) (i j : Fin 4) :
    wildV R n B i j =
    if i = 2 ∧ j = 0 then matOne R n
    else if i = 3 ∧ j = 1 then matOne R n
    else if i = 3 ∧ j = 2 then B
    else matZero R n := by
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> rfl

private theorem bmMul_zero_left (R : CommRingData) (n : Nat) (M : BlockMat4 R n) :
    bmMul R n (bmZero R n) M = bmZero R n := by
  funext i j
  simp only [bmMul, bmZero, matMul_zero_left, matAdd_zero_left]

private theorem wildU_mul_wildV (R : CommRingData) (n : Nat) (A B : Mat R n) :
    bmMul R n (wildU R n A) (wildV R n B) =
    (fun i j => if i = 3 ∧ j = 0 then matOne R n else matZero R n) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmMul, wildU_eq, wildV_eq, matMul_zero_left, matMul_zero_right, matMul_one_right, matAdd_zero_left, matAdd_zero_right]

private theorem wildV_mul_wildU (R : CommRingData) (n : Nat) (A B : Mat R n) :
    bmMul R n (wildV R n B) (wildU R n A) =
    (fun i j => if i = 3 ∧ j = 0 then matOne R n else matZero R n) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmMul, wildU_eq, wildV_eq, matMul_zero_left, matMul_zero_right, matMul_one_right, matAdd_zero_left, matAdd_zero_right]

private theorem wildU_comm_wildV (R : CommRingData) (n : Nat) (A B : Mat R n) :
    bmMul R n (wildU R n A) (wildV R n B) = bmMul R n (wildV R n B) (wildU R n A) := by
  rw [wildU_mul_wildV, wildV_mul_wildU]

private theorem wildU_sq (R : CommRingData) (n : Nat) (A : Mat R n) :
    bmPow R n (wildU R n A) 2 =
    (fun i j => if i = 3 ∧ j = 0 then A else matZero R n) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmPow, bmOne, bmMul, wildU_eq, matMul_zero_left, matMul_zero_right, matMul_one_left,
          matMul_one_right, matAdd_zero_left, matAdd_zero_right]

private theorem wildV_sq (R : CommRingData) (n : Nat) (B : Mat R n) :
    bmPow R n (wildV R n B) 2 =
    (fun i j => if i = 3 ∧ j = 0 then B else matZero R n) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmPow, bmOne, bmMul, wildV_eq, matMul_zero_left, matMul_zero_right, matMul_one_left,
          matMul_one_right, matAdd_zero_left, matAdd_zero_right]

private theorem wildU_cube (R : CommRingData) (n : Nat) (A : Mat R n) :
    bmPow R n (wildU R n A) 3 = bmZero R n := by
  change bmMul R n (bmPow R n (wildU R n A) 2) (wildU R n A) = bmZero R n
  rw [wildU_sq]
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmMul, bmZero, wildU_eq, matMul_zero_left, matMul_zero_right, matAdd_zero_right]

private theorem wildU_pow_ge3 (R : CommRingData) (n : Nat) (A : Mat R n) {m : Nat} (hm : 3 ≤ m) :
    bmPow R n (wildU R n A) m = bmZero R n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 2
    · subst hm3; exact wildU_cube R n A
    · have hge : 3 ≤ m := by omega
      change bmMul R n (bmPow R n (wildU R n A) m) (wildU R n A) = bmZero R n
      rw [ih hge, bmMul_zero_left]

private theorem wildU_pow_mul_wildV_pow (R : CommRingData) (n : Nat) (A B : Mat R n)
    (m : Nat) (hm : 2 ≤ m) :
    bmMul R n (bmPow R n (wildU R n A) m) (bmPow R n (wildV R n B) m) = bmZero R n := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [wildU_sq, wildV_sq]
    funext i j
    revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [bmMul, bmZero, matMul_zero_left, matMul_zero_right, matAdd_zero_right]
  · rw [wildU_pow_ge3 R n A (by omega), bmMul_zero_left]

private theorem wildU_mul_wildV_ne_zero (R : CommRingData) (n : Nat) (A B : Mat R n)
    (h10 : R.one ≠ R.zero) (hn : 0 < n) :
    bmMul R n (wildU R n A) (wildV R n B) ≠ bmZero R n := by
  intro heq
  rw [wildU_mul_wildV] at heq
  have h30 := congrFun (congrFun (congrFun (congrFun heq 3) 0) ⟨0, hn⟩) ⟨0, hn⟩
  simp [bmZero, matOne, matZero] at h30
  exact h10 h30

/-- Exact structural characterization of any block matrix `Q` intertwining `(U_{A1}, V_{B1})` and `(U_{A2}, V_{B2})`. -/
private theorem intertwiner_struct (R : CommRingData) (n : Nat) (A1 B1 A2 B2 : Mat R n)
    (Q : BlockMat4 R n)
    (hU : bmMul R n Q (wildU R n A1) = bmMul R n (wildU R n A2) Q)
    (hV : bmMul R n Q (wildV R n B1) = bmMul R n (wildV R n B2) Q) :
    Q 0 1 = matZero R n ∧ Q 0 2 = matZero R n ∧ Q 0 3 = matZero R n ∧
    Q 1 2 = matZero R n ∧ Q 1 3 = matZero R n ∧
    Q 2 1 = matZero R n ∧ Q 2 3 = matZero R n ∧
    Q 1 1 = Q 0 0 ∧ Q 2 2 = Q 0 0 ∧ Q 3 3 = Q 0 0 ∧
    matMul R n (Q 0 0) A1 = matMul R n A2 (Q 0 0) ∧
    matMul R n (Q 0 0) B1 = matMul R n B2 (Q 0 0) ∧
    Q 3 1 = matAdd R n (matMul R n A2 (Q 1 0)) (Q 2 0) ∧
    Q 3 2 = matAdd R n (Q 1 0) (matMul R n B2 (Q 2 0)) := by
  have u_at : ∀ i j : Fin 4, bmMul R n Q (wildU R n A1) i j = bmMul R n (wildU R n A2) Q i j :=
    fun i j => congrFun (congrFun hU i) j
  have v_at : ∀ i j : Fin 4, bmMul R n Q (wildV R n B1) i j = bmMul R n (wildV R n B2) Q i j :=
    fun i j => congrFun (congrFun hV i) j
  have hQ01 : Q 0 1 = matZero R n := by
    have h := u_at 0 0
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ02 : Q 0 2 = matZero R n := by
    have h := v_at 0 0
    simp [bmMul, wildV_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ03 : Q 0 3 = matZero R n := by
    have h := u_at 0 2
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ12 : Q 1 2 = matZero R n := by
    have h := v_at 1 0
    simp [bmMul, wildV_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ13 : Q 1 3 = matZero R n := by
    have h := v_at 1 1
    simp [bmMul, wildV_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ21 : Q 2 1 = matZero R n := by
    have h := u_at 2 0
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ23 : Q 2 3 = matZero R n := by
    have h := u_at 2 2
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ11 : Q 1 1 = Q 0 0 := by
    have h := u_at 1 0
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matMul_one_left,
          matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ22 : Q 2 2 = Q 0 0 := by
    have h := v_at 2 0
    simp [bmMul, wildV_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matMul_one_left,
          matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ33 : Q 3 3 = Q 0 0 := by
    have h := u_at 3 2
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matMul_one_left,
          matAdd_zero_left, matAdd_zero_right, hQ12, hQ22] at h
    exact h
  have hA : matMul R n (Q 0 0) A1 = matMul R n A2 (Q 0 0) := by
    have h := u_at 3 1
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matAdd_zero_left, matAdd_zero_right, hQ33, hQ11, hQ21] at h
    exact h
  have hB : matMul R n (Q 0 0) B1 = matMul R n B2 (Q 0 0) := by
    have h := v_at 3 2
    simp [bmMul, wildV_eq, matMul_zero_right, matMul_zero_left, matAdd_zero_left, matAdd_zero_right, hQ33, hQ12, hQ22] at h
    exact h
  have hQ31 : Q 3 1 = matAdd R n (matMul R n A2 (Q 1 0)) (Q 2 0) := by
    have h := u_at 3 0
    simp [bmMul, wildU_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matMul_one_left,
          matAdd_zero_left, matAdd_zero_right] at h
    exact h
  have hQ32 : Q 3 2 = matAdd R n (Q 1 0) (matMul R n B2 (Q 2 0)) := by
    have h := v_at 3 0
    simp [bmMul, wildV_eq, matMul_zero_right, matMul_zero_left, matMul_one_right, matMul_one_left,
          matAdd_zero_left, matAdd_zero_right] at h
    exact h
  exact ⟨hQ01, hQ02, hQ03, hQ12, hQ13, hQ21, hQ23, hQ11, hQ22, hQ33, hA, hB, hQ31, hQ32⟩

private def bmDiag (R : CommRingData) (n : Nat) (P : Mat R n) : BlockMat4 R n :=
  fun i j => if i = j then P else matZero R n

private theorem bmMul_diag (R : CommRingData) (n : Nat) (P Q : Mat R n) :
    bmMul R n (bmDiag R n P) (bmDiag R n Q) = bmDiag R n (matMul R n P Q) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmMul, bmDiag, matMul_zero_left, matMul_zero_right, matAdd_zero_left, matAdd_zero_right]

private theorem bmDiag_one (R : CommRingData) (n : Nat) :
    bmDiag R n (matOne R n) = bmOne R n := rfl

private theorem bmDiag_intertwine_U (R : CommRingData) (n : Nat) (A1 A2 P : Mat R n)
    (hA : matMul R n P A1 = matMul R n A2 P) :
    bmMul R n (bmDiag R n P) (wildU R n A1) = bmMul R n (wildU R n A2) (bmDiag R n P) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmMul, bmDiag, wildU_eq, matMul_zero_left, matMul_zero_right, matMul_one_left,
          matMul_one_right, matAdd_zero_left, matAdd_zero_right, hA]

private theorem bmDiag_intertwine_V (R : CommRingData) (n : Nat) (B1 B2 P : Mat R n)
    (hB : matMul R n P B1 = matMul R n B2 P) :
    bmMul R n (bmDiag R n P) (wildV R n B1) = bmMul R n (wildV R n B2) (bmDiag R n P) := by
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [bmMul, bmDiag, wildV_eq, matMul_zero_left, matMul_zero_right, matMul_one_left,
          matMul_one_right, matAdd_zero_left, matAdd_zero_right, hB]

private theorem block_conj_iff_pair_conj (R : CommRingData) (n : Nat) (A1 B1 A2 B2 : Mat R n) :
    BlockConj R n (wildU R n A1) (wildV R n B1) (wildU R n A2) (wildV R n B2) ↔
    PairConj R n A1 B1 A2 B2 := by
  constructor
  · rintro ⟨Q, Qinv, hL, hR, hU, hV⟩
    have hst := intertwiner_struct R n A1 B1 A2 B2 Q hU hV
    rcases hst with ⟨h01, h02, h03, _, _, _, _, _, _, _, hA, hB, _, _⟩
    -- Qinv also intertwines (U2, V2) and (U1, V1) via Qinv * U2 * Q = Qinv * Q * U1 = U1
    -- Even simpler: since Q has 0 in row 0 off-diagonal, (Q * Qinv) 0 0 = Q 0 0 * Qinv 0 0!
    -- For (Qinv * Q) 0 0 = I, we need Qinv 0 1 = Qinv 0 2 = Qinv 0 3 = 0, which follows from
    -- multiplying hU, hV on left and right by Qinv!
    have hbm_assoc : ∀ X Y Z : BlockMat4 R n, bmMul R n (bmMul R n X Y) Z = bmMul R n X (bmMul R n Y Z) := by
      intro X Y Z
      have hmat_assoc : ∀ M1 M2 M3 : Mat R n,
          matMul R n (matMul R n M1 M2) M3 = matMul R n M1 (matMul R n M2 M3) := by
        intro M1 M2 M3
        funext r c
        unfold matMul
        have s1 : finSumR R n (fun k => R.mul (finSumR R n (fun t => R.mul (M1 r t) (M2 t k))) (M3 k c)) =
            finSumR R n (fun k => finSumR R n (fun t => R.mul (M1 r t) (R.mul (M2 t k) (M3 k c)))) := by
          apply finSumR_congr; intro k
          rw [← finSumR_mul_right]
          apply finSumR_congr; intro t
          exact R.mul_assoc _ _ _
        have s2 : finSumR R n (fun t => R.mul (M1 r t) (finSumR R n (fun k => R.mul (M2 t k) (M3 k c)))) =
            finSumR R n (fun t => finSumR R n (fun k => R.mul (M1 r t) (R.mul (M2 t k) (M3 k c)))) := by
          apply finSumR_congr; intro t
          rw [← finSumR_mul_left]
        rw [s1, s2]
        exact finSumR_comm R n n (fun k t => R.mul (M1 r t) (R.mul (M2 t k) (M3 k c)))
      funext i j
      unfold bmMul
      simp only [matMul_add_left, matMul_add_right, hmat_assoc]
      funext r c
      unfold matAdd
      -- Both sides are sums of the same 16 terms in R (commutative associative addition)
      -- Group cleanly via matAdd_assoc / matAdd_comm at the Mat level
      let f : Fin 4 → Fin 4 → R.Carrier :=
        fun k l => matMul R n (X i k) (matMul R n (Y k l) (Z l j)) r c
      have hswap4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : R.Carrier,
          R.add (R.add (R.add (R.add a1 a2) (R.add a3 a4)) (R.add (R.add b1 b2) (R.add b3 b4)))
                (R.add (R.add (R.add c1 c2) (R.add c3 c4)) (R.add (R.add d1 d2) (R.add d3 d4))) =
          R.add (R.add (R.add (R.add a1 b1) (R.add c1 d1)) (R.add (R.add a2 b2) (R.add c2 d2)))
                (R.add (R.add (R.add a3 b3) (R.add c3 d3)) (R.add (R.add a4 b4) (R.add c4 d4))) := by
        have h4 : ∀ p q s t : R.Carrier,
            R.add (R.add p q) (R.add s t) = R.add (R.add p s) (R.add q t) := by
          intro p q s t
          calc R.add (R.add p q) (R.add s t)
              = R.add p (R.add q (R.add s t)) := R.add_assoc _ _ _
            _ = R.add p (R.add (R.add q s) t) := by rw [← R.add_assoc q s t]
            _ = R.add p (R.add (R.add s q) t) := by rw [R.add_comm q s]
            _ = R.add p (R.add s (R.add q t)) := by rw [R.add_assoc s q t]
            _ = R.add (R.add p s) (R.add q t) := (R.add_assoc _ _ _).symm
        intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4
        rw [h4 (R.add a1 a2) (R.add a3 a4) (R.add b1 b2) (R.add b3 b4),
            h4 (R.add c1 c2) (R.add c3 c4) (R.add d1 d2) (R.add d3 d4),
            h4 (R.add (R.add a1 a2) (R.add b1 b2)) (R.add (R.add a3 a4) (R.add b3 b4))
               (R.add (R.add c1 c2) (R.add d1 d2)) (R.add (R.add c3 c4) (R.add d3 d4)),
            h4 a1 a2 b1 b2, h4 c1 c2 d1 d2, h4 a3 a4 b3 b4, h4 c3 c4 d3 d4,
            h4 (R.add a1 b1) (R.add a2 b2) (R.add c1 d1) (R.add c2 d2),
            h4 (R.add a3 b3) (R.add a4 b4) (R.add c3 d3) (R.add c4 d4)]
      exact (hswap4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    have hbm_one_left : ∀ X : BlockMat4 R n, bmMul R n (bmOne R n) X = X := by
      intro X; funext i j
      revert i; refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [bmMul, bmOne, matMul_zero_left, matMul_one_left, matAdd_zero_left, matAdd_zero_right]
    have hbm_one_right : ∀ X : BlockMat4 R n, bmMul R n X (bmOne R n) = X := by
      intro X; funext i j
      revert j; refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [bmMul, bmOne, matMul_zero_right, matMul_one_right, matAdd_zero_left, matAdd_zero_right]
    have hUinv : bmMul R n Qinv (wildU R n A2) = bmMul R n (wildU R n A1) Qinv := by
      calc bmMul R n Qinv (wildU R n A2)
          = bmMul R n (bmMul R n Qinv (wildU R n A2)) (bmOne R n) := (hbm_one_right _).symm
        _ = bmMul R n (bmMul R n Qinv (wildU R n A2)) (bmMul R n Q Qinv) := by rw [hR]
        _ = bmMul R n Qinv (bmMul R n (bmMul R n (wildU R n A2) Q) Qinv) := by
              rw [hbm_assoc, ← hbm_assoc (wildU R n A2) Q Qinv]
        _ = bmMul R n Qinv (bmMul R n (bmMul R n Q (wildU R n A1)) Qinv) := by rw [← hU]
        _ = bmMul R n (bmMul R n Qinv Q) (bmMul R n (wildU R n A1) Qinv) := by
              rw [hbm_assoc Q (wildU R n A1) Qinv, ← hbm_assoc Qinv Q]
        _ = bmMul R n (wildU R n A1) Qinv := by rw [hL, hbm_one_left]
    have hVinv : bmMul R n Qinv (wildV R n B2) = bmMul R n (wildV R n B1) Qinv := by
      calc bmMul R n Qinv (wildV R n B2)
          = bmMul R n (bmMul R n Qinv (wildV R n B2)) (bmOne R n) := (hbm_one_right _).symm
        _ = bmMul R n (bmMul R n Qinv (wildV R n B2)) (bmMul R n Q Qinv) := by rw [hR]
        _ = bmMul R n Qinv (bmMul R n (bmMul R n (wildV R n B2) Q) Qinv) := by
              rw [hbm_assoc, ← hbm_assoc (wildV R n B2) Q Qinv]
        _ = bmMul R n Qinv (bmMul R n (bmMul R n Q (wildV R n B1)) Qinv) := by rw [← hV]
        _ = bmMul R n (bmMul R n Qinv Q) (bmMul R n (wildV R n B1) Qinv) := by
              rw [hbm_assoc Q (wildV R n B1) Qinv, ← hbm_assoc Qinv Q]
        _ = bmMul R n (wildV R n B1) Qinv := by rw [hL, hbm_one_left]
    have hst_inv := intertwiner_struct R n A2 B2 A1 B1 Qinv hUinv hVinv
    rcases hst_inv with ⟨hi01, hi02, hi03, _, _, _, _, _, _, _, _, _, _, _⟩
    refine ⟨Q 0 0, Qinv 0 0, ?_, ?_, hA, hB⟩
    · have h00 := congrFun (congrFun hL 0) 0
      simp only [bmMul, bmOne, ↓reduceIte, hi01, hi02, hi03, matMul_zero_left, matAdd_zero_right] at h00
      exact h00
    · have h00 := congrFun (congrFun hR 0) 0
      simp only [bmMul, bmOne, ↓reduceIte, h01, h02, h03, matMul_zero_left, matAdd_zero_right] at h00
      exact h00
  · rintro ⟨P, Pinv, hL, hR, hA, hB⟩
    refine ⟨bmDiag R n P, bmDiag R n Pinv, ?_, ?_,
            bmDiag_intertwine_U R n A1 A2 P hA, bmDiag_intertwine_V R n B1 B2 P hB⟩
    · rw [bmMul_diag, hL, bmDiag_one]
    · rw [bmMul_diag, hR, bmDiag_one]

private theorem idemp_zero_diag_eq_zero (R : CommRingData) (n : Nat) (A B : Mat R n)
    (Q : BlockMat4 R n)
    (hid : bmMul R n Q Q = Q)
    (hU : bmMul R n Q (wildU R n A) = bmMul R n (wildU R n A) Q)
    (hV : bmMul R n Q (wildV R n B) = bmMul R n (wildV R n B) Q)
    (h00 : Q 0 0 = matZero R n) : Q = bmZero R n := by
  have hst := intertwiner_struct R n A B A B Q hU hV
  rcases hst with ⟨h01, h02, h03, h12, h13, h21, h23, h11, h22, h33, _, _, h31, h32⟩
  rw [h00] at h11 h22 h33
  have h10 : Q 1 0 = matZero R n := by
    have h := congrFun (congrFun hid 1) 0
    simp only [bmMul, h00, h11, h12, h13, matMul_zero_right, matMul_zero_left, matAdd_zero_right] at h
    exact h.symm
  have h20 : Q 2 0 = matZero R n := by
    have h := congrFun (congrFun hid 2) 0
    simp only [bmMul, h00, h21, h22, h23, matMul_zero_right, matMul_zero_left, matAdd_zero_right] at h
    exact h.symm
  have h31z : Q 3 1 = matZero R n := by
    rw [h31, h10, h20, matMul_zero_right, matAdd_zero_left]
  have h32z : Q 3 2 = matZero R n := by
    rw [h32, h10, h20, matMul_zero_right, matAdd_zero_left]
  have h30 : Q 3 0 = matZero R n := by
    have h := congrFun (congrFun hid 3) 0
    simp only [bmMul, h00, h31z, h32z, h33, matMul_zero_right, matMul_zero_left, matAdd_zero_right] at h
    exact h.symm
  funext i j
  revert i j; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [bmZero]
  all_goals first
    | exact h00 | exact h01 | exact h02 | exact h03
    | exact h10 | exact h11 | exact h12 | exact h13
    | exact h20 | exact h21 | exact h22 | exact h23
    | exact h30 | exact h31z | exact h32z | exact h33

private theorem block_indec_iff_pair_indec (R : CommRingData) (n : Nat) (A B : Mat R n) :
    BlockIndec R n (wildU R n A) (wildV R n B) ↔ PairIndec R n A B := by
  constructor
  · intro hBI P hPid hPA hPB
    have hQ := hBI (bmDiag R n P)
      (by rw [bmMul_diag, hPid])
      (bmDiag_intertwine_U R n A A P hPA)
      (bmDiag_intertwine_V R n B B P hPB)
    rcases hQ with h0 | h1
    · left
      have h := congrFun (congrFun h0 0) 0
      simpa [bmDiag, bmZero] using h
    · right
      have h := congrFun (congrFun h1 0) 0
      simpa [bmDiag, bmOne] using h
  · intro hPI Q hQid hQU hQV
    have hst := intertwiner_struct R n A B A B Q hQU hQV
    rcases hst with ⟨h01, h02, h03, _, _, _, _, _, _, _, hA, hB, _, _⟩
    have hP_id : matMul R n (Q 0 0) (Q 0 0) = Q 0 0 := by
      have h := congrFun (congrFun hQid 0) 0
      simp only [bmMul, h01, h02, h03, matMul_zero_left, matAdd_zero_right] at h
      exact h
    rcases hPI (Q 0 0) hP_id hA hB with h0 | h1
    · exact Or.inl (idemp_zero_diag_eq_zero R n A B Q hQid hQU hQV h0)
    · right
      -- Let Q' = I - Q; show Q' is an idempotent intertwiner with Q' 0 0 = 0
      let matNeg (M : Mat R n) : Mat R n := fun r c => R.neg (M r c)
      let Q' : BlockMat4 R n := fun i j => matAdd R n (bmOne R n i j) (matNeg (Q i j))
      have hmat_mul_neg_right : ∀ X Y : Mat R n, matMul R n X (matNeg Y) = matNeg (matMul R n X Y) := by
        intro X Y; funext r c; unfold matMul matNeg
        have hgo : ∀ (k : Nat) (hk : k ≤ n),
            finSumR.go R n (fun t => R.mul (X r t) (R.neg (Y t c))) k hk =
            R.neg (finSumR.go R n (fun t => R.mul (X r t) (Y t c)) k hk) := by
          intro k hk
          induction k with
          | zero => simp [finSumR.go, cr_neg_zero]
          | succ k ih =>
            simp only [finSumR.go]
            rw [ih (Nat.le_of_succ_le hk), cr_mul_neg, ← cr_neg_add_dist]
        exact hgo n (Nat.le_refl n)
      have hmat_mul_neg_left : ∀ X Y : Mat R n, matMul R n (matNeg X) Y = matNeg (matMul R n X Y) := by
        intro X Y; funext r c; unfold matMul matNeg
        have h1' : (fun t => R.mul (R.neg (X r t)) (Y t c)) = (fun t => R.mul (X r t) (R.neg (Y t c))) := by
          funext t; rw [cr_neg_mul, cr_mul_neg]
        rw [h1']
        exact congrFun (congrFun (hmat_mul_neg_right X Y) r) c
      have hbm_add_neg_mul_left : ∀ X Y Z : BlockMat4 R n,
          bmMul R n (fun i j => matAdd R n (X i j) (matNeg (Y i j))) Z =
          fun i j => matAdd R n (bmMul R n X Z i j) (matNeg (bmMul R n Y Z i j)) := by
        intro X Y Z; funext i j; unfold bmMul
        simp only [matMul_add_right, hmat_mul_neg_left]
        funext r c; unfold matAdd matNeg
        have hneg_add : ∀ a b : R.Carrier, R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
          intro a b; symm; apply cr_neg_unique
          calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
              = R.add (R.add (R.add a b) (R.neg a)) (R.neg b) := (R.add_assoc _ _ _).symm
            _ = R.add (R.add (R.add b a) (R.neg a)) (R.neg b) := by rw [R.add_comm a b]
            _ = R.add (R.add b (R.add a (R.neg a))) (R.neg b) := by rw [R.add_assoc b a]
            _ = R.add (R.add b R.zero) (R.neg b) := by rw [R.add_neg]
            _ = R.add b (R.neg b) := by rw [cr_add_zero]
            _ = R.zero := R.add_neg b
        have h4 : ∀ p q s t : R.Carrier,
            R.add (R.add p q) (R.add s t) = R.add (R.add p s) (R.add q t) := by
          intro p q s t
          calc R.add (R.add p q) (R.add s t)
              = R.add p (R.add q (R.add s t)) := R.add_assoc _ _ _
            _ = R.add p (R.add (R.add q s) t) := by rw [← R.add_assoc q s t]
            _ = R.add p (R.add (R.add s q) t) := by rw [R.add_comm q s]
            _ = R.add p (R.add s (R.add q t)) := by rw [R.add_assoc s q t]
            _ = R.add (R.add p s) (R.add q t) := (R.add_assoc _ _ _).symm
        rw [hneg_add, hneg_add, hneg_add]
        rw [h4 (matMul R n _ _ r c) (R.neg _) (matMul R n _ _ r c) (R.neg _),
            h4 (matMul R n _ _ r c) (R.neg _) (matMul R n _ _ r c) (R.neg _),
            h4]
      have hbm_add_neg_mul_right : ∀ X Y Z : BlockMat4 R n,
          bmMul R n X (fun i j => matAdd R n (Y i j) (matNeg (Z i j))) =
          fun i j => matAdd R n (bmMul R n X Y i j) (matNeg (bmMul R n X Z i j)) := by
        intro X Y Z; funext i j; unfold bmMul
        simp only [matMul_add_left, hmat_mul_neg_right]
        funext r c; unfold matAdd matNeg
        have hneg_add : ∀ a b : R.Carrier, R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
          intro a b; symm; apply cr_neg_unique
          calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
              = R.add (R.add (R.add a b) (R.neg a)) (R.neg b) := (R.add_assoc _ _ _).symm
            _ = R.add (R.add (R.add b a) (R.neg a)) (R.neg b) := by rw [R.add_comm a b]
            _ = R.add (R.add b (R.add a (R.neg a))) (R.neg b) := by rw [R.add_assoc b a]
            _ = R.add (R.add b R.zero) (R.neg b) := by rw [R.add_neg]
            _ = R.add b (R.neg b) := by rw [cr_add_zero]
            _ = R.zero := R.add_neg b
        have h4 : ∀ p q s t : R.Carrier,
            R.add (R.add p q) (R.add s t) = R.add (R.add p s) (R.add q t) := by
          intro p q s t
          calc R.add (R.add p q) (R.add s t)
              = R.add p (R.add q (R.add s t)) := R.add_assoc _ _ _
            _ = R.add p (R.add (R.add q s) t) := by rw [← R.add_assoc q s t]
            _ = R.add p (R.add (R.add s q) t) := by rw [R.add_comm q s]
            _ = R.add p (R.add s (R.add q t)) := by rw [R.add_assoc s q t]
            _ = R.add (R.add p s) (R.add q t) := (R.add_assoc _ _ _).symm
        rw [hneg_add, hneg_add, hneg_add]
        rw [h4 (matMul R n _ _ r c) (R.neg _) (matMul R n _ _ r c) (R.neg _),
            h4 (matMul R n _ _ r c) (R.neg _) (matMul R n _ _ r c) (R.neg _),
            h4]
      have hbm_one_left : ∀ X : BlockMat4 R n, bmMul R n (bmOne R n) X = X := by
        intro X; funext i j
        revert i; refine fin4_cases ?_ ?_ ?_ ?_ <;>
          simp [bmMul, bmOne, matMul_zero_left, matMul_one_left, matAdd_zero_left, matAdd_zero_right]
      have hbm_one_right : ∀ X : BlockMat4 R n, bmMul R n X (bmOne R n) = X := by
        intro X; funext i j
        revert j; refine fin4_cases ?_ ?_ ?_ ?_ <;>
          simp [bmMul, bmOne, matMul_zero_right, matMul_one_right, matAdd_zero_left, matAdd_zero_right]
      have hQ'id : bmMul R n Q' Q' = Q' := by
        dsimp only [Q']
        rw [hbm_add_neg_mul_left, hbm_add_neg_mul_right, hbm_add_neg_mul_right]
        simp only [hbm_one_left, hbm_one_right, hQid]
        funext i j r c
        dsimp only [matAdd, matNeg]
        rw [R.add_neg, cr_neg_zero, cr_add_zero]
      have hQ'U : bmMul R n Q' (wildU R n A) = bmMul R n (wildU R n A) Q' := by
        dsimp only [Q']
        rw [hbm_add_neg_mul_left, hbm_add_neg_mul_right, hbm_one_left, hbm_one_right, hQU]
      have hQ'V : bmMul R n Q' (wildV R n B) = bmMul R n (wildV R n B) Q' := by
        dsimp only [Q']
        rw [hbm_add_neg_mul_left, hbm_add_neg_mul_right, hbm_one_left, hbm_one_right, hQV]
      have hQ'00 : Q' 0 0 = matZero R n := by
        dsimp only [Q', bmOne]
        rw [if_pos rfl, h1]
        funext r c; exact R.add_neg _
      have hQ'0 := idemp_zero_diag_eq_zero R n A B Q' hQ'id hQ'U hQ'V hQ'00
      funext i j r c
      have hsub := congrFun (congrFun (congrFun (congrFun hQ'0 i) j) r) c
      exact (cr_sub_eq_zero_imp_eq R hsub).symm

-- ============================================================================
-- Section 4: Explicit 2-Parameter Family of Indecomposables (n = 1)
-- ============================================================================

private theorem two_param_conj_iff (R : CommRingData) (lam1 mu1 lam2 mu2 : R.Carrier) :
    BlockConj R 1 (wildU R 1 (scalarMat R lam1)) (wildV R 1 (scalarMat R mu1))
                  (wildU R 1 (scalarMat R lam2)) (wildV R 1 (scalarMat R mu2)) ↔
    (lam1 = lam2 ∧ mu1 = mu2) := by
  rw [block_conj_iff_pair_conj]
  constructor
  · rintro ⟨P, Pinv, hL, _, hA, hB⟩
    have hp : R.mul (Pinv 0 0) (P 0 0) = R.one := by
      have h := congrFun (congrFun hL 0) 0
      simpa [matMul, finSumR, finSumR.go, matOne, R.zero_add] using h
    have ha : R.mul (P 0 0) lam1 = R.mul lam2 (P 0 0) := by
      have h := congrFun (congrFun hA 0) 0
      simpa [matMul, finSumR, finSumR.go, scalarMat, R.zero_add] using h
    have hb : R.mul (P 0 0) mu1 = R.mul mu2 (P 0 0) := by
      have h := congrFun (congrFun hB 0) 0
      simpa [matMul, finSumR, finSumR.go, scalarMat, R.zero_add] using h
    constructor
    · calc lam1 = R.mul R.one lam1 := (R.one_mul lam1).symm
        _ = R.mul (R.mul (Pinv 0 0) (P 0 0)) lam1 := by rw [hp]
        _ = R.mul (Pinv 0 0) (R.mul (P 0 0) lam1) := R.mul_assoc _ _ _
        _ = R.mul (Pinv 0 0) (R.mul lam2 (P 0 0)) := by rw [ha]
        _ = R.mul (Pinv 0 0) (R.mul (P 0 0) lam2) := by rw [R.mul_comm lam2]
        _ = R.mul (R.mul (Pinv 0 0) (P 0 0)) lam2 := (R.mul_assoc _ _ _).symm
        _ = R.mul R.one lam2 := by rw [hp]
        _ = lam2 := R.one_mul lam2
    · calc mu1 = R.mul R.one mu1 := (R.one_mul mu1).symm
        _ = R.mul (R.mul (Pinv 0 0) (P 0 0)) mu1 := by rw [hp]
        _ = R.mul (Pinv 0 0) (R.mul (P 0 0) mu1) := R.mul_assoc _ _ _
        _ = R.mul (Pinv 0 0) (R.mul mu2 (P 0 0)) := by rw [hb]
        _ = R.mul (Pinv 0 0) (R.mul (P 0 0) mu2) := by rw [R.mul_comm mu2]
        _ = R.mul (R.mul (Pinv 0 0) (P 0 0)) mu2 := (R.mul_assoc _ _ _).symm
        _ = R.mul R.one mu2 := by rw [hp]
        _ = mu2 := R.one_mul mu2
  · rintro ⟨rfl, rfl⟩
    refine ⟨matOne R 1, matOne R 1, matMul_one_left R 1 _, matMul_one_left R 1 _, ?_, ?_⟩
    · rw [matMul_one_left, matMul_one_right]
    · rw [matMul_one_left, matMul_one_right]

private theorem two_param_indec (R : CommRingData)
    (hconn : ∀ e : R.Carrier, R.mul e e = e → e = R.zero ∨ e = R.one)
    (lam mu : R.Carrier) :
    BlockIndec R 1 (wildU R 1 (scalarMat R lam)) (wildV R 1 (scalarMat R mu)) := by
  rw [block_indec_iff_pair_indec]
  intro P hPid _ _
  have he : R.mul (P 0 0) (P 0 0) = P 0 0 := by
    have h := congrFun (congrFun hPid 0) 0
    simpa [matMul, finSumR, finSumR.go, R.zero_add] using h
  rcases hconn (P 0 0) he with h0 | h1
  · left
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    exact h0
  · right
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    exact h1

-- ============================================================================
-- Main Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_25407.main := by
  refine ⟨nodal_cubic_geometry, reduced_node_splitting, ?_, block_conj_iff_pair_conj,
          two_param_conj_iff, two_param_indec⟩
  intro R n A B
  exact ⟨wildU_comm_wildV R n A B,
         wildU_pow_mul_wildV_pow R n A B,
         wildU_mul_wildV_ne_zero R n A B,
         block_indec_iff_pair_indec R n A B⟩
