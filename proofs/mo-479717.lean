import OMAStatements.S_mo_479717

open OMA.S_mo_479717

/-! ### Part 0: Basic commutative ring and finite sum lemmas (zero Classical.choice) -/

private theorem add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem neg_add (R : CommRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem right_distrib (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_left_cancel (R : CommRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero]
  exact add_left_cancel R h

private theorem zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem mul_neg (R : CommRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← R.left_distrib, R.add_neg, mul_zero, R.add_neg]
  exact add_left_cancel R h

private theorem neg_mul (R : CommRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_zero (R : CommRing) : R.neg R.zero = R.zero := by
  have h : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  exact add_left_cancel R h

private theorem add_neg_cancel_right (R : CommRing) (a b : R.Carrier) :
    R.add (R.add a b) (R.neg b) = a := by
  rw [R.add_assoc, R.add_neg, add_zero]

private theorem add_sub_cancel (R : CommRing) (a b : R.Carrier) :
    R.add (R.add a (R.neg b)) b = a := by
  rw [R.add_assoc, neg_add, add_zero]

private theorem add_four (R : CommRing) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem mul_mem_right {R : CommRing} (J : SqZeroIdeal R)
    {a : R.Carrier} (r : R.Carrier) (ha : J.mem a) : J.mem (R.mul a r) := by
  rw [R.mul_comm]
  exact J.mul_mem_left r ha

private theorem sumFin_congr (R : CommRing) :
    ∀ {n : Nat} {f g : Fin n → R.Carrier}, (∀ k, f k = g k) → sumFin R n f = sumFin R n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFin]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_congr R (fun i => h i.succ)]

private theorem sumFin_zero (R : CommRing) :
    ∀ (n : Nat), sumFin R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
      simp only [sumFin]
      rw [sumFin_zero R n, R.zero_add]

private theorem sumFin_add (R : CommRing) :
    ∀ (n : Nat) (f g : Fin n → R.Carrier),
      sumFin R n (fun k => R.add (f k) (g k)) = R.add (sumFin R n f) (sumFin R n g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add R n (fun i => f i.succ) (fun i => g i.succ)]
      exact add_four R (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)
        (sumFin R n (fun i => f i.succ)) (sumFin R n (fun i => g i.succ))

private theorem sumFin_mul_left (R : CommRing) :
    ∀ (n : Nat) (a : R.Carrier) (f : Fin n → R.Carrier),
      R.mul a (sumFin R n f) = sumFin R n (fun k => R.mul a (f k))
  | 0, a, _ => mul_zero R a
  | n + 1, a, f => by
      simp only [sumFin]
      rw [R.left_distrib, sumFin_mul_left R n a (fun i => f i.succ)]

private theorem sumFin_mul_right (R : CommRing) :
    ∀ (n : Nat) (f : Fin n → R.Carrier) (a : R.Carrier),
      R.mul (sumFin R n f) a = sumFin R n (fun k => R.mul (f k) a)
  | 0, _, a => zero_mul R a
  | n + 1, f, a => by
      simp only [sumFin]
      rw [right_distrib, sumFin_mul_right R n (fun i => f i.succ) a]

private theorem sumFin_neg (R : CommRing) :
    ∀ (n : Nat) (f : Fin n → R.Carrier),
      sumFin R n (fun k => R.neg (f k)) = R.neg (sumFin R n f)
  | 0, _ => (neg_zero R).symm
  | n + 1, f => by
      simp only [sumFin]
      rw [sumFin_neg R n (fun i => f i.succ)]
      have h : R.add (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)))
          (R.add (R.neg (f ⟨0, Nat.zero_lt_succ n⟩)) (R.neg (sumFin R n (fun i => f i.succ)))) =
          R.add (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)))
          (R.neg (R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ)))) := by
        rw [add_four, R.add_neg, R.add_neg, R.zero_add, R.add_neg]
      exact add_left_cancel R h

private theorem sumFin_swap (R : CommRing) :
    ∀ (n m : Nat) (f : Fin n → Fin m → R.Carrier),
      sumFin R n (fun i => sumFin R m (fun j => f i j)) =
      sumFin R m (fun j => sumFin R n (fun i => f i j))
  | 0, m, _ => (sumFin_zero R m).symm
  | n + 1, m, f => by
      simp only [sumFin]
      rw [sumFin_swap R n m (fun i j => f i.succ j), ← sumFin_add R m]

private theorem sumFin_mem {R : CommRing} (J : SqZeroIdeal R) :
    ∀ (n : Nat) (f : Fin n → R.Carrier), (∀ k, J.mem (f k)) → J.mem (sumFin R n f)
  | 0, _, _ => J.zero_mem
  | n + 1, f, hf => J.add_mem (hf ⟨0, Nat.zero_lt_succ n⟩)
      (sumFin_mem J n (fun i => f i.succ) (fun i => hf i.succ))

private theorem sumFin_delta_left (R : CommRing) :
    ∀ (n : Nat) (i : Fin n) (f : Fin n → R.Carrier),
      sumFin R n (fun k => R.mul (if i = k then R.one else R.zero) (f k)) = f i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
      refine Fin.cases ?_ ?_ i
      · simp only [sumFin]
        have h0 : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
        have htail :
            sumFin R n (fun k => R.mul (if (0 : Fin (n + 1)) = k.succ then R.one else R.zero) (f k.succ)) =
            R.zero := by
          refine Eq.trans (b := sumFin R n (fun _ => R.zero)) ?_ ?_
          · refine sumFin_congr R (fun k => ?_)
            have hne : ¬((0 : Fin (n + 1)) = k.succ) := fun h => Fin.succ_ne_zero k h.symm
            rw [if_neg hne, zero_mul]
          · exact sumFin_zero R n
        rw [htail, add_zero, if_pos h0, R.one_mul]; rfl
      · intro i'
        simp only [sumFin]
        have hne : ¬(i'.succ = ⟨0, Nat.zero_lt_succ n⟩) := Fin.succ_ne_zero i'
        rw [if_neg hne, zero_mul, R.zero_add]
        refine Eq.trans (b := sumFin R n (fun k => R.mul (if i' = k then R.one else R.zero) (f k.succ))) ?_ ?_
        · refine sumFin_congr R (fun k => ?_)
          have hiff : (i'.succ = k.succ) ↔ (i' = k) := Fin.succ_inj
          if hk : i' = k then
            rw [if_pos (hiff.mpr hk), if_pos hk]
          else
            rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk]
        · exact sumFin_delta_left R n i' (fun k => f k.succ)

private theorem sumFin_delta_right (R : CommRing) :
    ∀ (n : Nat) (j : Fin n) (f : Fin n → R.Carrier),
      sumFin R n (fun k => R.mul (f k) (if k = j then R.one else R.zero)) = f j := by
  intro n j f
  refine Eq.trans (b := sumFin R n (fun k => R.mul (if j = k then R.one else R.zero) (f k))) ?_ ?_
  · refine sumFin_congr R (fun k => ?_)
    rw [R.mul_comm]
    if hk : k = j then
      rw [if_pos hk, if_pos hk.symm]
    else
      rw [if_neg hk, if_neg (fun h => hk h.symm)]
  · exact sumFin_delta_left R n j f

/-! ### Part 1: Matrix algebra and SGA 3 Exp. III Prop. 0.8 for GL_n -/

private def matZero (R : CommRing) (n : Nat) : Mat R n :=
  fun _ _ => R.zero

private def matNeg {R : CommRing} {n : Nat} (A : Mat R n) : Mat R n :=
  fun i j => R.neg (A i j)

private theorem matAdd_assoc {R : CommRing} {n : Nat} (A B C : Mat R n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact R.add_assoc (A i j) (B i j) (C i j)

private theorem matAdd_comm {R : CommRing} {n : Nat} (A B : Mat R n) :
    matAdd A B = matAdd B A := by
  funext i j; exact R.add_comm (A i j) (B i j)

private theorem matAdd_zero {R : CommRing} {n : Nat} (A : Mat R n) :
    matAdd A (matZero R n) = A := by
  funext i j; exact add_zero R (A i j)

private theorem matAdd_sub_cancel {R : CommRing} {n : Nat} (A B : Mat R n) :
    matAdd (matAdd A (matNeg B)) B = A := by
  funext i j; exact add_sub_cancel R (A i j) (B i j)

private theorem matMul_assoc {R : CommRing} {n : Nat} (A B C : Mat R n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  refine Eq.trans (b := sumFin R n (fun l => sumFin R n (fun k => R.mul (R.mul (A i k) (B k l)) (C l j)))) ?_ ?_
  · refine sumFin_congr R (fun l => ?_)
    exact sumFin_mul_right R n (fun k => R.mul (A i k) (B k l)) (C l j)
  · rw [sumFin_swap]
    refine sumFin_congr R (fun k => ?_)
    rw [sumFin_mul_left]
    refine sumFin_congr R (fun l => ?_)
    exact R.mul_assoc (A i k) (B k l) (C l j)

private theorem matId_mul {R : CommRing} {n : Nat} (A : Mat R n) :
    matMul (matId R n) A = A := by
  funext i j
  exact sumFin_delta_left R n i (fun k => A k j)

private theorem matMul_id {R : CommRing} {n : Nat} (A : Mat R n) :
    matMul A (matId R n) = A := by
  funext i j
  exact sumFin_delta_right R n j (fun k => A i k)

private theorem matMul_add {R : CommRing} {n : Nat} (A B C : Mat R n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← sumFin_add]
  refine sumFin_congr R (fun k => ?_)
  exact R.left_distrib (A i k) (B k j) (C k j)

private theorem matAdd_mul {R : CommRing} {n : Nat} (A B C : Mat R n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← sumFin_add]
  refine sumFin_congr R (fun k => ?_)
  exact right_distrib R (A i k) (B i k) (C k j)

private theorem matZero_mul {R : CommRing} {n : Nat} (A : Mat R n) :
    matMul (matZero R n) A = matZero R n := by
  funext i j
  simp only [matMul, matZero]
  refine Eq.trans (b := sumFin R n (fun _ => R.zero)) ?_ ?_
  · exact sumFin_congr R (fun k => zero_mul R (A k j))
  · exact sumFin_zero R n

private theorem matMul_neg {R : CommRing} {n : Nat} (A B : Mat R n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg]
  rw [← sumFin_neg]
  exact sumFin_congr R (fun k => mul_neg R (A i k) (B k j))

private theorem matNeg_mul {R : CommRing} {n : Nat} (A B : Mat R n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg]
  rw [← sumFin_neg]
  exact sumFin_congr R (fun k => neg_mul R (A i k) (B k j))

private theorem matMul_mem_left {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (M A : Mat R n) (hM : ∀ i j, J.mem (M i j)) :
    ∀ i j, J.mem (matMul M A i j) := fun i j =>
  sumFin_mem J n _ (fun k => mul_mem_right J (A k j) (hM i k))

private theorem matMul_mem_right {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (A M : Mat R n) (hM : ∀ i j, J.mem (M i j)) :
    ∀ i j, J.mem (matMul A M i j) := fun i j =>
  sumFin_mem J n _ (fun k => J.mul_mem_left (A i k) (hM k j))

private theorem matMul_sq_zero {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (M N : Mat R n) (hM : ∀ i j, J.mem (M i j)) (hN : ∀ i j, J.mem (N i j)) :
    matMul M N = matZero R n := by
  funext i j
  simp only [matMul, matZero]
  refine Eq.trans (b := sumFin R n (fun _ => R.zero)) ?_ ?_
  · exact sumFin_congr R (fun k => J.sq_zero (hM i k) (hN k j))
  · exact sumFin_zero R n

private theorem lieActMat_zero {R : CommRing} (J : SqZeroIdeal R) (n : Nat) (A : Mat R n) :
    lieActMat (lieZero J n) A = A := by
  simp only [lieActMat, lieZero]
  change matAdd A (matMul (matZero R n) A) = A
  rw [matZero_mul, matAdd_zero]

private theorem lieActMat_add {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (m₁ m₂ : LieMat J n) (A : Mat R n) :
    lieActMat m₁ (lieActMat m₂ A) = lieActMat (lieAdd m₁ m₂) A := by
  simp only [lieActMat, lieAdd]
  rw [matMul_add, ← matMul_assoc,
      matMul_sq_zero m₁.mat m₂.mat m₁.entries_mem m₂.entries_mem,
      matZero_mul, matAdd_zero, matAdd_assoc, matAdd_comm (matMul m₂.mat A) (matMul m₁.mat A),
      ← matAdd_mul]

private theorem lieActMat_cong {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (m : LieMat J n) (A : Mat R n) :
    MatCong J (lieActMat m A) A := by
  intro i j
  simp only [lieActMat, matAdd]
  rw [R.add_comm (A i j) (matMul m.mat A i j), add_neg_cancel_right]
  exact matMul_mem_left m.mat A m.entries_mem i j

private theorem lieActMat_inv {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (m : LieMat J n) (A : GLMat R n) :
    ∃ inv' : Mat R n,
      matMul (lieActMat m A.mat) inv' = matId R n ∧
      matMul inv' (lieActMat m A.mat) = matId R n := by
  refine ⟨matMul A.inv (matAdd (matId R n) (matNeg m.mat)), ?_, ?_⟩
  · have hact : lieActMat m A.mat = matMul (matAdd (matId R n) m.mat) A.mat := by
      rw [matAdd_mul, matId_mul]; rfl
    rw [hact, matMul_assoc, ← matMul_assoc A.mat A.inv, A.mul_inv, matId_mul,
        matMul_add, matAdd_mul, matId_mul, matMul_id, matMul_neg, matAdd_mul, matId_mul,
        matMul_sq_zero m.mat m.mat m.entries_mem m.entries_mem]
    funext i j
    simp only [matAdd, matNeg, matZero]
    rw [add_zero, R.add_assoc, R.add_neg, add_zero]
  · have hact : lieActMat m A.mat = matMul (matAdd (matId R n) m.mat) A.mat := by
      rw [matAdd_mul, matId_mul]; rfl
    rw [hact, matMul_assoc, ← matMul_assoc (matAdd (matId R n) (matNeg m.mat))]
    have hid : matMul (matAdd (matId R n) (matNeg m.mat)) (matAdd (matId R n) m.mat) = matId R n := by
      rw [matMul_add, matAdd_mul, matId_mul, matNeg_mul, matMul_id,
          matAdd_mul, matId_mul, matNeg_mul,
          matMul_sq_zero m.mat m.mat m.entries_mem m.entries_mem]
      funext i j
      simp only [matAdd, matNeg, matZero]
      rw [neg_zero, add_zero, R.add_assoc, neg_add, add_zero]
    rw [hid, matId_mul, A.inv_mul]

private theorem adMat_mem {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (A : GLMat R n) (m : LieMat J n) :
    ∀ i j : Fin n, J.mem (adMat A m i j) :=
  matMul_mem_left (matMul A.mat m.mat) A.inv (matMul_mem_right A.mat m.mat m.entries_mem)

private theorem adMat_cong {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (A B : GLMat R n) (m : LieMat J n) (hAB : MatCong J A.mat B.mat) :
    adMat A m = adMat B m := by
  let D : Mat R n := matAdd A.mat (matNeg B.mat)
  have hD : ∀ i j, J.mem (D i j) := hAB
  have hA : A.mat = matAdd D B.mat := (matAdd_sub_cancel A.mat B.mat).symm
  let D' : Mat R n := matMul (matMul A.inv D) B.inv
  have hD' : ∀ i j, J.mem (D' i j) :=
    matMul_mem_left (matMul A.inv D) B.inv (matMul_mem_right A.inv D hD)
  have hD'_eq : D' = matAdd B.inv (matNeg A.inv) := by
    simp only [D', D]
    rw [matMul_add, matAdd_mul, matMul_neg, matNeg_mul,
        A.inv_mul, matId_mul, matMul_assoc A.inv B.mat, B.mul_inv, matMul_id]
  have hBinv : B.inv = matAdd D' A.inv := by
    rw [hD'_eq, matAdd_sub_cancel]
  have hAm : matMul A.mat m.mat = matMul B.mat m.mat := by
    rw [hA, matAdd_mul, matMul_sq_zero D m.mat hD m.entries_mem, matAdd_comm, matAdd_zero]
  have hBm_mem : ∀ i j, J.mem (matMul B.mat m.mat i j) :=
    matMul_mem_right B.mat m.mat m.entries_mem
  simp only [adMat]
  rw [hAm, hBinv, matMul_add, matMul_sq_zero (matMul B.mat m.mat) D' hBm_mem hD',
      matAdd_comm, matAdd_zero]

private theorem adMat_mul {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (A B : GLMat R n) (m : LieMat J n) (AB : GLMat R n) (hAB : AB.mat = matMul A.mat B.mat) :
    adMat AB m = matMul (matMul A.mat (adMat B m)) A.inv := by
  have hinv : AB.inv = matMul B.inv A.inv := by
    have hl : matMul (matMul B.inv A.inv) AB.mat = matId R n := by
      rw [hAB, matMul_assoc, ← matMul_assoc A.inv A.mat, A.inv_mul, matId_mul, B.inv_mul]
    calc AB.inv
      _ = matMul (matId R n) AB.inv := (matId_mul AB.inv).symm
      _ = matMul (matMul (matMul B.inv A.inv) AB.mat) AB.inv := by rw [hl]
      _ = matMul (matMul B.inv A.inv) (matMul AB.mat AB.inv) := matMul_assoc _ _ _
      _ = matMul (matMul B.inv A.inv) (matId R n) := by rw [AB.mul_inv]
      _ = matMul B.inv A.inv := matMul_id _
  simp only [adMat]
  rw [hAB, hinv, matMul_assoc A.mat B.mat, matMul_assoc A.mat (matMul B.mat m.mat),
      ← matMul_assoc (matMul B.mat m.mat) B.inv A.inv, ← matMul_assoc A.mat]

private theorem sga3_prop_0_8 {R : CommRing} {J : SqZeroIdeal R} {n : Nat}
    (E : Mat R n → Mat R n → LieMat J n)
    (hE : ∀ A₁ A₂ B₁ B₂, MatCong J A₁ A₂ → MatCong J B₁ B₂ → (E A₁ B₁).mat = (E A₂ B₂).mat)
    (A B : GLMat R n) (m m' : LieMat J n) :
    let P : Mat R n → Mat R n → Mat R n := fun X Y => matAdd (matMul X Y) (E X Y).mat
    P (lieActMat m A.mat) (lieActMat m' B.mat) =
      matAdd (P A.mat B.mat) (matMul (matAdd m.mat (adMat A m')) (P A.mat B.mat)) := by
  intro P
  have hEeq : (E (lieActMat m A.mat) (lieActMat m' B.mat)).mat = (E A.mat B.mat).mat :=
    hE _ _ _ _ (lieActMat_cong m A.mat) (lieActMat_cong m' B.mat)
  have hmA_mem : ∀ i j, J.mem (matMul m.mat A.mat i j) :=
    matMul_mem_left m.mat A.mat m.entries_mem
  have hm'B_mem : ∀ i j, J.mem (matMul m'.mat B.mat i j) :=
    matMul_mem_left m'.mat B.mat m'.entries_mem
  have hAm'B : matMul A.mat (matMul m'.mat B.mat) = matMul (adMat A m') (matMul A.mat B.mat) := by
    simp only [adMat]
    rw [matMul_assoc (matMul A.mat m'.mat) A.inv (matMul A.mat B.mat),
        ← matMul_assoc A.inv A.mat B.mat, A.inv_mul, matId_mul, matMul_assoc]
  have hXY : matMul (lieActMat m A.mat) (lieActMat m' B.mat) =
      matAdd (matMul A.mat B.mat) (matMul (matAdd m.mat (adMat A m')) (matMul A.mat B.mat)) := by
    simp only [lieActMat]
    rw [matMul_add, matAdd_mul, matAdd_mul,
        matMul_sq_zero (matMul m.mat A.mat) (matMul m'.mat B.mat) hmA_mem hm'B_mem,
        matAdd_zero, hAm'B, matMul_assoc m.mat A.mat B.mat,
        matAdd_mul m.mat (adMat A m') (matMul A.mat B.mat),
        matAdd_assoc, matAdd_comm (matMul m.mat (matMul A.mat B.mat))]
  have hmad_mem : ∀ i j, J.mem (matAdd m.mat (adMat A m') i j) := fun i j =>
    J.add_mem (m.entries_mem i j) (adMat_mem A m' i j)
  have hkill : matMul (matAdd m.mat (adMat A m')) (E A.mat B.mat).mat = matZero R n :=
    matMul_sq_zero _ _ hmad_mem (E A.mat B.mat).entries_mem
  simp only [P]
  rw [hEeq, hXY, matMul_add, hkill, matAdd_zero,
      matAdd_assoc (matMul A.mat B.mat) (matMul (matAdd m.mat (adMat A m')) (matMul A.mat B.mat)),
      matAdd_comm (matMul (matAdd m.mat (adMat A m')) (matMul A.mat B.mat)) (E A.mat B.mat).mat,
      ← matAdd_assoc]

/-! ### Part 2: Exact resolution of the OP's alpha_p example -/

private theorem rnsmul_mul_right (R : CommRing) (a b : R.Carrier) :
    ∀ (k : Nat), R.mul (rnsmul R k a) b = rnsmul R k (R.mul a b)
  | 0 => zero_mul R b
  | k + 1 => by
      simp only [rnsmul]
      rw [right_distrib, rnsmul_mul_right R a b k]

private theorem rnsmul_mul_left (R : CommRing) (a b : R.Carrier) (k : Nat) :
    R.mul a (rnsmul R k b) = rnsmul R k (R.mul a b) := by
  rw [R.mul_comm, rnsmul_mul_right, R.mul_comm]

private theorem rpow_add_sq_zero (R : CommRing) (x c : R.Carrier) (hc : R.mul c c = R.zero) :
    ∀ (k : Nat),
      rpow R (R.add x c) (k + 1) =
        R.add (rpow R x (k + 1)) (rnsmul R (k + 1) (R.mul (rpow R x k) c))
  | 0 => by
      simp only [rpow, rnsmul]
      rw [mul_one, mul_one, R.one_mul, add_zero]
  | k + 1 => by
      have ih := rpow_add_sq_zero R x c hc k
      change R.mul (R.add x c) (rpow R (R.add x c) (k + 1)) = _
      rw [ih, right_distrib, R.left_distrib, R.left_distrib]
      have hkill : R.mul c (rnsmul R (k + 1) (R.mul (rpow R x k) c)) = R.zero := by
        rw [rnsmul_mul_left]
        have hterm : R.mul c (R.mul (rpow R x k) c) = R.zero := by
          rw [← R.mul_assoc, R.mul_comm c (rpow R x k), R.mul_assoc, hc, mul_zero]
        rw [hterm]
        clear hterm ih
        induction (k + 1) with
        | zero => rfl
        | succ m hm => simp only [rnsmul]; rw [R.zero_add, hm]
      rw [hkill, add_zero, rnsmul_mul_left]
      have hterm1 : R.mul x (R.mul (rpow R x k) c) = R.mul (rpow R x (k + 1)) c := by
        rw [← R.mul_assoc]; rfl
      rw [hterm1, R.add_assoc, R.add_comm (rnsmul R (k + 1) (R.mul (rpow R x (k + 1)) c)),
          R.mul_comm c (rpow R x (k + 1))]
      rfl

private theorem alphaP_preserved (R : CommRing) (J : SqZeroIdeal R) (p : Nat)
    (hp : p ≥ 1) (hchar : rnsmul R p R.one = R.zero)
    (m : AlphaPDer J) (x : R.Carrier) (hx : IsAlphaP R p x) :
    IsAlphaP R p (alphaPAct m x) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hp)
  | succ k =>
      simp only [IsAlphaP, alphaPAct] at hx ⊢
      rw [rpow_add_sq_zero R x m.valT (J.sq_zero m.valT_mem m.valT_mem) k, hx, R.zero_add]
      have hzero : rnsmul R (k + 1) (R.mul (rpow R x k) m.valT) = R.zero := by
        have h1 := rnsmul_mul_right R R.one (R.mul (rpow R x k) m.valT) (k + 1)
        rw [hchar, zero_mul, R.one_mul] at h1
        exact h1.symm
      exact hzero

/-! ### Part 3 & 4: Dual numbers construction R[delta]/(delta^2), F_2[pi, eps]/(pi^2, eps^2), and Z[pi]/(pi^2) -/

private def dualRing (R : CommRing) : CommRing where
  Carrier := R.Carrier × R.Carrier
  zero := (R.zero, R.zero)
  one := (R.one, R.zero)
  add x y := (R.add x.1 y.1, R.add x.2 y.2)
  neg x := (R.neg x.1, R.neg x.2)
  mul x y := (R.mul x.1 y.1, R.add (R.mul x.1 y.2) (R.mul x.2 y.1))
  add_assoc := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩
    exact Prod.ext (R.add_assoc a₁ a₂ a₃) (R.add_assoc b₁ b₂ b₃)
  zero_add := by
    rintro ⟨a, b⟩
    exact Prod.ext (R.zero_add a) (R.zero_add b)
  add_neg := by
    rintro ⟨a, b⟩
    exact Prod.ext (R.add_neg a) (R.add_neg b)
  add_comm := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    exact Prod.ext (R.add_comm a₁ a₂) (R.add_comm b₁ b₂)
  mul_assoc := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩
    refine Prod.ext (R.mul_assoc a₁ a₂ a₃) ?_
    dsimp only
    rw [right_distrib, R.left_distrib, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.add_assoc]
  one_mul := by
    rintro ⟨a, b⟩
    refine Prod.ext (R.one_mul a) ?_
    dsimp only
    rw [R.one_mul, zero_mul, add_zero]
  mul_comm := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    refine Prod.ext (R.mul_comm a₁ a₂) ?_
    dsimp only
    rw [R.mul_comm a₁ b₂, R.mul_comm b₁ a₂, R.add_comm]
  left_distrib := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩
    refine Prod.ext (R.left_distrib a₁ a₂ a₃) ?_
    dsimp only
    rw [R.left_distrib, R.left_distrib]
    exact add_four R (R.mul a₁ b₂) (R.mul a₁ b₃) (R.mul b₁ a₂) (R.mul b₁ a₃)

private def dualIdeal (R : CommRing) : SqZeroIdeal (dualRing R) where
  mem x := x.1 = R.zero
  zero_mem := rfl
  add_mem := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ha hb
    dsimp only [dualRing] at ha hb ⊢
    rw [ha, hb, R.zero_add]
  neg_mem := by
    rintro ⟨a, b⟩ ha
    dsimp only [dualRing] at ha ⊢
    rw [ha, neg_zero]
  mul_mem_left := by
    rintro ⟨r₁, r₂⟩ ⟨a, b⟩ ha
    dsimp only [dualRing] at ha ⊢
    rw [ha, mul_zero]
  sq_zero := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ha hb
    dsimp only [dualRing] at ha hb ⊢
    refine Prod.ext ?_ ?_
    · dsimp only; rw [ha, zero_mul]
    · dsimp only; rw [ha, hb, zero_mul, mul_zero, R.zero_add]

private def F2Ring : CommRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg x := x
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private def ZRing : CommRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

private def matUnip : Mat (dualRing ZRing) 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ((1 : Int), (0 : Int))
    | 0, 1 => ((1 : Int), (0 : Int))
    | 1, 0 => ((0 : Int), (0 : Int))
    | _, _ => ((1 : Int), (0 : Int))

private def matUnipInv : Mat (dualRing ZRing) 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ((1 : Int), (0 : Int))
    | 0, 1 => ((-1 : Int), (0 : Int))
    | 1, 0 => ((0 : Int), (0 : Int))
    | _, _ => ((1 : Int), (0 : Int))

private def glUnip : GLMat (dualRing ZRing) 2 where
  mat := matUnip
  inv := matUnipInv
  mul_inv := by
    funext i j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => Fin.elim0 k) i) i
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) j
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) j
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
  inv_mul := by
    funext i j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => Fin.elim0 k) i) i
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) j
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) j
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide
      · simp only [matMul, matId, matUnip, matUnipInv, sumFin, dualRing, ZRing]; decide

private def glId2 : GLMat (dualRing ZRing) 2 where
  mat := matId (dualRing ZRing) 2
  inv := matId (dualRing ZRing) 2
  mul_inv := matId_mul (matId (dualRing ZRing) 2)
  inv_mul := matId_mul (matId (dualRing ZRing) 2)

private def lieLowerPi : LieMat (dualIdeal ZRing) 2 where
  mat := fun i j =>
    match i.val, j.val with
    | 1, 0 => ((0 : Int), (1 : Int))
    | _, _ => ((0 : Int), (0 : Int))
  entries_mem := by
    intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases i with
    | zero => rfl
    | succ i =>
        cases i with
        | zero => cases j <;> rfl
        | succ i => rfl

theorem OMA.solution : type_of% @OMA.S_mo_479717.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R J n
    exact ⟨lieActMat_zero J n, lieActMat_add, lieActMat_cong, lieActMat_inv,
      adMat_mem, adMat_cong, adMat_mul, sga3_prop_0_8⟩
  · intro R J p hp hchar
    refine ⟨alphaP_preserved R J p hp hchar, ?_, ?_⟩
    · intro m₁ m₂ x
      simp only [alphaPAct, alphaPDerAdd]
      rw [R.add_assoc, R.add_comm m₂.valT m₁.valT]
    · intro m m' x x'
      simp only [alphaPAct, alphaPDerAdd]
      exact add_four R x m.valT x' m'.valT
  · refine ⟨dualRing (dualRing F2Ring), dualIdeal (dualRing F2Ring),
      ((false, true), (false, false)), ((false, false), (false, false)),
      ⟨((false, false), (false, false)), rfl⟩,
      ⟨((false, false), (true, false)), rfl⟩,
      rfl, rfl, rfl, ?_⟩
    intro h
    cases h
  · refine ⟨dualRing ZRing, dualIdeal ZRing, glUnip, glId2,
      lieZero (dualIdeal ZRing) 2, lieLowerPi, ?_⟩
    intro h
    have h00 := congrFun (congrFun h ⟨0, Nat.zero_lt_succ 1⟩) ⟨0, Nat.zero_lt_succ 1⟩
    simp only [matMul, lieActMat, lieZero, lieAdd, lieLowerPi, glUnip, glId2,
      matUnip, matAdd, matId, sumFin, dualRing, ZRing] at h00
    exact absurd h00 (by decide)
