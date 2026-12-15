import OMAStatements.S_mo_278224
import Mathlib.Logic.Basic

namespace OMA.S_mo_278224

/-! ## Part 1: Finite Sum & Matrix Ring Algebra -/

private instance {m n : Nat} (A B : RectMat m n) : Decidable (matEq A B) :=
  inferInstanceAs (Decidable (∀ i j, A i j = B i j))

private theorem finSum_eq_foldl_add (n : Nat) (f : Fin n → Int) (init : Int) :
    Fin.foldl n (fun acc i => acc + f i) init = init + Fin.foldl n (fun acc i => acc + f i) 0 := by
  induction n generalizing init with
  | zero =>
    simp [Fin.foldl, Fin.foldl.loop]
  | succ k ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, Int.zero_add,
        ih (fun i => f i.succ) (init + f 0), ih (fun i => f i.succ) (f 0)]
    omega

private theorem finSum_zero_n (f : Fin 0 → Int) : finSum 0 f = 0 := rfl

private theorem finSum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f i.succ) := by
  unfold finSum
  rw [Fin.foldl_succ, Int.zero_add, finSum_eq_foldl_add]

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, h 0, ih (fun i => h i.succ)]

private theorem finSum_const_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih]; omega

private theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    omega

private theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    omega

private theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum_zero_n]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, Int.mul_add]

private theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum_zero_n]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, Int.add_mul]

private theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero_n]
    have h0 : (fun j : Fin n => finSum 0 (fun i => f i j)) = fun _ => 0 := rfl
    rw [h0, finSum_const_zero]
  | succ k ih =>
    rw [finSum_succ, ih]
    have h1 : finSum n (fun j => finSum (k + 1) (fun i => f i j)) =
        finSum n (fun j => f 0 j + finSum k (fun i => f i.succ j)) :=
      finSum_congr (fun j => finSum_succ k (fun i => f i j))
    rw [h1, finSum_add]

private theorem finSum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [finSum_succ]
    refine Fin.cases ?_ ?_ k
    · have h0 : finSum m (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then f i.succ else 0) =
          finSum m (fun _ => 0) :=
        finSum_congr (fun i => by simp [Fin.succ_ne_zero])
      rw [h0, finSum_const_zero]; simp
    · intro j
      have h0 : (if (0 : Fin (m + 1)) = j.succ then f 0 else 0) = 0 :=
        if_neg (Fin.succ_ne_zero j).symm
      rw [h0, Int.zero_add]
      have h1 : finSum m (fun i : Fin m => if i.succ = j.succ then f i.succ else 0) =
          finSum m (fun i : Fin m => if i = j then f i.succ else 0) :=
        finSum_congr (fun i => by
          by_cases h : i = j
          · subst h; simp
          · have hs : i.succ ≠ j.succ := fun he => h (Fin.succ_inj.mp he)
            simp [h, hs])
      rw [h1, ih j (fun i => f i.succ)]

private theorem finSum_ite_eq_right {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if k = i then f i else 0) = f k := by
  have h1 : finSum n (fun i => if k = i then f i else 0) =
      finSum n (fun i => if i = k then f i else 0) :=
    finSum_congr (fun i => by
      by_cases h : i = k
      · subst h; simp
      · have h' : k ≠ i := fun he => h he.symm
        rw [if_neg h', if_neg h])
  rw [h1]; exact finSum_ite_eq k f

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Int) :
    finSum m f = finSum n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finSum_add_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction a with
  | zero =>
    rw [finSum_zero_n, Int.zero_add, finSum_cast (Nat.zero_add b)]
    exact finSum_congr (fun j => by congr 1; apply Fin.ext; simp)
  | succ k ih =>
    have heq : k + 1 + b = (k + b) + 1 := by omega
    rw [finSum_cast heq, finSum_succ, finSum_succ, ih (fun r => f ⟨r.succ.val, by omega⟩)]
    have h1 : finSum k (fun i : Fin k => f ⟨(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k b)⟩ : Fin (k + b)).succ.val, by omega⟩) =
        finSum k (fun i : Fin k => f ⟨i.succ.val, by omega⟩) :=
      finSum_congr (fun _ => rfl)
    have h2 : finSum b (fun j : Fin b => f ⟨(⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + b)).succ.val, by omega⟩) =
        finSum b (fun j : Fin b => f ⟨k + 1 + j.val, by omega⟩) :=
      finSum_congr (fun j => by congr 1; apply Fin.ext; dsimp; omega)
    rw [h1, h2]
    have h0 : (⟨(0 : Fin ((k + b) + 1)).val, by omega⟩ : Fin (k + 1 + b)) =
        ⟨(0 : Fin (k + 1)).val, by omega⟩ := Fin.ext rfl
    rw [h0]; omega

private theorem finSum_mul_split (m n : Nat) (f : Fin (m * n) → Int) :
    finSum (m * n) f =
      finSum m (fun i => finSum n (fun j =>
        f ⟨i.val * n + j.val, by
          have hi := i.isLt; have hj := j.isLt
          have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega⟩)) := by
  induction m with
  | zero =>
    rw [finSum_zero_n, finSum_cast (Nat.zero_mul n)]; rfl
  | succ k ih =>
    have hmul : (k + 1) * n = n + k * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [finSum_cast hmul, finSum_add_split, finSum_succ, ih (fun r => f ⟨n + r.val, by omega⟩)]
    congr 1
    · exact finSum_congr (fun j => by congr 1; apply Fin.ext; simp)
    · exact finSum_congr (fun i => finSum_congr (fun j => by
        congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mul, Nat.one_mul]; omega))

/-! ## Matrix Equality & Ring Operations -/

private theorem matEq_refl {m n : Nat} (A : RectMat m n) : matEq A A :=
  fun _ _ => rfl

private theorem matEq_symm {m n : Nat} {A B : RectMat m n} (h : matEq A B) : matEq B A :=
  fun i j => (h i j).symm

private theorem matEq_trans {m n : Nat} {A B C : RectMat m n} (h1 : matEq A B) (h2 : matEq B C) :
    matEq A C :=
  fun i j => (h1 i j).trans (h2 i j)

private theorem matEq_add {m n : Nat} {A1 A2 B1 B2 : RectMat m n}
    (h1 : matEq A1 A2) (h2 : matEq B1 B2) : matEq (matAdd A1 B1) (matAdd A2 B2) :=
  fun i j => by unfold matAdd; rw [h1 i j, h2 i j]

private theorem matEq_sub {m n : Nat} {A1 A2 B1 B2 : RectMat m n}
    (h1 : matEq A1 A2) (h2 : matEq B1 B2) : matEq (matSub A1 B1) (matSub A2 B2) :=
  fun i j => by unfold matSub; rw [h1 i j, h2 i j]

private theorem matEq_scale {m n : Nat} (c : Int) {A B : RectMat m n} (h : matEq A B) :
    matEq (matScale c A) (matScale c B) :=
  fun i j => by unfold matScale; rw [h i j]

private theorem matEq_mul {m k n : Nat} {A1 A2 : RectMat m k} {B1 B2 : RectMat k n}
    (h1 : matEq A1 A2) (h2 : matEq B1 B2) : matEq (matMul A1 B1) (matMul A2 B2) :=
  fun i j => finSum_congr (fun r => by rw [h1 i r, h2 r j])

private theorem matEq_comm {n : Nat} {A1 A2 B1 B2 : Mat n}
    (h1 : matEq A1 A2) (h2 : matEq B1 B2) : matEq (matComm A1 B1) (matComm A2 B2) :=
  matEq_sub (matEq_mul h1 h2) (matEq_mul h2 h1)

private theorem matMul_assoc {m k p n : Nat}
    (A : RectMat m k) (B : RectMat k p) (C : RectMat p n) :
    matEq (matMul (matMul A B) C) (matMul A (matMul B C)) := by
  intro i j
  unfold matMul
  have hL : finSum p (fun s => finSum k (fun r => A i r * B r s) * C s j) =
      finSum p (fun s => finSum k (fun r => A i r * B r s * C s j)) :=
    finSum_congr (fun s => (finSum_mul_right k (fun r => A i r * B r s) (C s j)).symm)
  have hR : finSum k (fun r => A i r * finSum p (fun s => B r s * C s j)) =
      finSum k (fun r => finSum p (fun s => A i r * (B r s * C s j))) :=
    finSum_congr (fun r => (finSum_mul_left p (A i r) (fun s => B r s * C s j)).symm)
  rw [hL, hR, finSum_swap]
  exact finSum_congr (fun r => finSum_congr (fun s => Int.mul_assoc _ _ _))

private theorem matMul_add_left {m k n : Nat} (A B : RectMat m k) (C : RectMat k n) :
    matEq (matMul (matAdd A B) C) (matAdd (matMul A C) (matMul B C)) := by
  intro i j; unfold matMul matAdd
  rw [← finSum_add]
  exact finSum_congr (fun r => Int.add_mul _ _ _)

private theorem matMul_add_right {m k n : Nat} (A : RectMat m k) (B C : RectMat k n) :
    matEq (matMul A (matAdd B C)) (matAdd (matMul A B) (matMul A C)) := by
  intro i j; unfold matMul matAdd
  rw [← finSum_add]
  exact finSum_congr (fun r => Int.mul_add _ _ _)

private theorem matMul_sub_left {m k n : Nat} (A B : RectMat m k) (C : RectMat k n) :
    matEq (matMul (matSub A B) C) (matSub (matMul A C) (matMul B C)) := by
  intro i j; unfold matMul matSub
  rw [← finSum_sub]
  exact finSum_congr (fun r => Int.sub_mul _ _ _)

private theorem matMul_sub_right {m k n : Nat} (A : RectMat m k) (B C : RectMat k n) :
    matEq (matMul A (matSub B C)) (matSub (matMul A B) (matMul A C)) := by
  intro i j; unfold matMul matSub
  rw [← finSum_sub]
  exact finSum_congr (fun r => Int.mul_sub _ _ _)

private theorem matMul_scale_left {m k n : Nat} (c : Int) (A : RectMat m k) (B : RectMat k n) :
    matEq (matMul (matScale c A) B) (matScale c (matMul A B)) := by
  intro i j; unfold matMul matScale
  rw [← finSum_mul_left]
  exact finSum_congr (fun r => Int.mul_assoc _ _ _)

private theorem matMul_scale_right {m k n : Nat} (c : Int) (A : RectMat m k) (B : RectMat k n) :
    matEq (matMul A (matScale c B)) (matScale c (matMul A B)) := by
  intro i j; unfold matMul matScale
  rw [← finSum_mul_left]
  exact finSum_congr (fun r => by
    rw [← Int.mul_assoc, Int.mul_comm (A i r) c, Int.mul_assoc])

private theorem matMul_id_left {m n : Nat} (A : RectMat m n) :
    matEq (matMul (matId m) A) A := by
  intro i j; unfold matMul matId
  have h1 : finSum m (fun r => (if i = r then (1 : Int) else 0) * A r j) =
      finSum m (fun r => if i = r then A r j else 0) :=
    finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
  rw [h1]; exact finSum_ite_eq_right i (fun r => A r j)

private theorem matMul_id_right {m n : Nat} (A : RectMat m n) :
    matEq (matMul A (matId n)) A := by
  intro i j; unfold matMul matId
  have h1 : finSum n (fun r => A i r * (if r = j then (1 : Int) else 0)) =
      finSum n (fun r => if r = j then A i r else 0) :=
    finSum_congr (fun r => by by_cases h : r = j <;> simp [h])
  rw [h1]; exact finSum_ite_eq j (fun r => A i r)

private theorem matMul_kron {m n : Nat} (A C : Mat m) (B D : Mat n) :
    matEq (matMul (matKron A B) (matKron C D)) (matKron (matMul A C) (matMul B D)) := by
  intro p q
  unfold matMul matKron
  by_cases hn : 0 < n
  · simp only [hn, dif_pos]
    rw [finSum_mul_split m n, ← finSum_mul_right]
    refine finSum_congr (fun i => ?_)
    rw [← finSum_mul_left]
    refine finSum_congr (fun j => ?_)
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hfi : (⟨(i.val * n + j.val) / n, by
        have hi := i.isLt; have hj := j.isLt
        have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : i.val * n + j.val < m * n := by omega
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ h2)⟩ : Fin m) = i := Fin.ext hdiv
    have hfj : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    rw [hfi, hfj]
    rw [Int.mul_assoc, ← Int.mul_assoc (B _ _), Int.mul_comm (B _ _) (C _ _),
        Int.mul_assoc (C _ _), ← Int.mul_assoc]
  · simp only [hn, dif_neg, not_false_eq_true]
    have h0 : finSum (m * n) (fun _ => (0 : Int) * 0) = finSum (m * n) (fun _ => 0) :=
      finSum_congr (fun _ => rfl)
    rw [h0, finSum_const_zero]

private theorem matKron_add_left {m n : Nat} (A B : Mat m) (C : Mat n) :
    matEq (matKron (matAdd A B) C) (matAdd (matKron A C) (matKron B C)) := by
  intro p q; unfold matKron matAdd
  by_cases hn : 0 < n
  · simp only [hn, dif_pos, Int.add_mul]
  · simp only [hn, dif_neg, not_false_eq_true]; rfl

private theorem matKron_add_right {m n : Nat} (A : Mat m) (B C : Mat n) :
    matEq (matKron A (matAdd B C)) (matAdd (matKron A B) (matKron A C)) := by
  intro p q; unfold matKron matAdd
  by_cases hn : 0 < n
  · simp only [hn, dif_pos, Int.mul_add]
  · simp only [hn, dif_neg, not_false_eq_true]; rfl

private theorem matKron_sub_left {m n : Nat} (A B : Mat m) (C : Mat n) :
    matEq (matKron (matSub A B) C) (matSub (matKron A C) (matKron B C)) := by
  intro p q; unfold matKron matSub
  by_cases hn : 0 < n
  · simp only [hn, dif_pos, Int.sub_mul]
  · simp only [hn, dif_neg, not_false_eq_true]; rfl

private theorem matKron_sub_right {m n : Nat} (A : Mat m) (B C : Mat n) :
    matEq (matKron A (matSub B C)) (matSub (matKron A B) (matKron A C)) := by
  intro p q; unfold matKron matSub
  by_cases hn : 0 < n
  · simp only [hn, dif_pos, Int.mul_sub]
  · simp only [hn, dif_neg, not_false_eq_true]; rfl

private theorem matKron_scale_left {m n : Nat} (c : Int) (A : Mat m) (B : Mat n) :
    matEq (matKron (matScale c A) B) (matScale c (matKron A B)) := by
  intro p q; unfold matKron matScale
  by_cases hn : 0 < n
  · simp only [hn, dif_pos, Int.mul_assoc]
  · simp only [hn, dif_neg, not_false_eq_true]; omega

private theorem matKron_scale_right {m n : Nat} (c : Int) (A : Mat m) (B : Mat n) :
    matEq (matKron A (matScale c B)) (matScale c (matKron A B)) := by
  intro p q; unfold matKron matScale
  by_cases hn : 0 < n
  · simp only [hn, dif_pos]
    rw [← Int.mul_assoc, Int.mul_comm (A _ _) c, Int.mul_assoc]
  · simp only [hn, dif_neg, not_false_eq_true]; omega

private theorem matEq_kron {m n : Nat} {A1 A2 : Mat m} {B1 B2 : Mat n}
    (h1 : matEq A1 A2) (h2 : matEq B1 B2) : matEq (matKron A1 B1) (matKron A2 B2) := by
  intro p q; unfold matKron
  by_cases hn : 0 < n
  · simp only [hn, dif_pos]; rw [h1, h2]
  · simp only [hn, dif_neg, not_false_eq_true]

private theorem matEq_kronSum {m n : Nat} {A1 A2 : Mat m} {B1 B2 : Mat n}
    (h1 : matEq A1 A2) (h2 : matEq B1 B2) : matEq (matKronSum A1 B1) (matKronSum A2 B2) :=
  matEq_add (matEq_kron h1 (matEq_refl _)) (matEq_kron (matEq_refl _) h2)

private theorem matKronSum_scale {m n : Nat} (c : Int) (A : Mat m) (B : Mat n) :
    matEq (matKronSum (matScale c A) (matScale c B)) (matScale c (matKronSum A B)) := by
  intro p q
  have h1 := matKron_scale_left c A (matId n) p q
  have h2 := matKron_scale_right c (matId m) B p q
  unfold matKronSum matAdd
  rw [h1, h2]; unfold matScale; rw [Int.mul_add]

private theorem matKronSum_zero {m n : Nat} :
    matEq (matKronSum (matZero m m) (matZero n n)) (matZero (m * n) (m * n)) := by
  intro p q; unfold matKronSum matKron matAdd matZero
  by_cases hn : 0 < n <;> simp [hn]

private theorem matMul_kronSum {m n : Nat} (A1 B1 : Mat m) (A2 B2 : Mat n) :
    matEq (matMul (matKronSum A1 A2) (matKronSum B1 B2))
      (matAdd (matKronSum (matMul A1 B1) (matMul A2 B2))
              (matAdd (matKron A1 B2) (matKron B1 A2))) := by
  intro p q
  have h1 := matMul_add_left (matKron A1 (matId n)) (matKron (matId m) A2) (matKronSum B1 B2) p q
  have h2 := matMul_add_right (matKron A1 (matId n)) (matKron B1 (matId n)) (matKron (matId m) B2) p q
  have h3 := matMul_add_right (matKron (matId m) A2) (matKron B1 (matId n)) (matKron (matId m) B2) p q
  have hk1 := matMul_kron A1 B1 (matId n) (matId n) p q
  have hk2 := matMul_kron A1 (matId m) (matId n) B2 p q
  have hk3 := matMul_kron (matId m) B1 A2 (matId n) p q
  have hk4 := matMul_kron (matId m) (matId m) A2 B2 p q
  have hi1 := matEq_kron (matEq_refl (matMul A1 B1)) (matMul_id_left (matId n)) p q
  have hi2 := matEq_kron (matMul_id_right A1) (matMul_id_left B2) p q
  have hi3 := matEq_kron (matMul_id_left B1) (matMul_id_right A2) p q
  have hi4 := matEq_kron (matMul_id_left (matId m)) (matEq_refl (matMul A2 B2)) p q
  unfold matKronSum matAdd at h1 h2 h3 ⊢
  rw [h1, h2, h3, hk1, hk2, hk3, hk4, hi1, hi2, hi3, hi4]
  omega

private theorem matComm_kronSum {m n : Nat} (A1 B1 : Mat m) (A2 B2 : Mat n) :
    matEq (matComm (matKronSum A1 A2) (matKronSum B1 B2))
      (matKronSum (matComm A1 B1) (matComm A2 B2)) := by
  intro p q
  have h1 := matMul_kronSum A1 B1 A2 B2 p q
  have h2 := matMul_kronSum B1 A1 B2 A2 p q
  have hs1 := matKron_sub_left (matMul A1 B1) (matMul B1 A1) (matId n) p q
  have hs2 := matKron_sub_right (matId m) (matMul A2 B2) (matMul B2 A2) p q
  change matMul (matKronSum A1 A2) (matKronSum B1 B2) p q -
      matMul (matKronSum B1 B2) (matKronSum A1 A2) p q =
    matKron (matSub (matMul A1 B1) (matMul B1 A1)) (matId n) p q +
      matKron (matId m) (matSub (matMul A2 B2) (matMul B2 A2)) p q
  rw [h1, h2, hs1, hs2]
  simp only [matKronSum, matAdd, matSub]
  omega

private theorem matComm_kronSum_left {m n : Nat} (A1 C : Mat m) (A2 : Mat n) :
    matEq (matComm (matKronSum A1 A2) (matKron C (matId n)))
      (matKron (matComm A1 C) (matId n)) := by
  intro p q
  have hL := matMul_add_left (matKron A1 (matId n)) (matKron (matId m) A2) (matKron C (matId n)) p q
  have hR := matMul_add_right (matKron C (matId n)) (matKron A1 (matId n)) (matKron (matId m) A2) p q
  have hk1 := matMul_kron A1 C (matId n) (matId n) p q
  have hk2 := matMul_kron (matId m) C A2 (matId n) p q
  have hk3 := matMul_kron C A1 (matId n) (matId n) p q
  have hk4 := matMul_kron C (matId m) (matId n) A2 p q
  have hi1 := matEq_kron (matEq_refl (matMul A1 C)) (matMul_id_left (matId n)) p q
  have hi2 := matEq_kron (matMul_id_left C) (matMul_id_right A2) p q
  have hi3 := matEq_kron (matEq_refl (matMul C A1)) (matMul_id_left (matId n)) p q
  have hi4 := matEq_kron (matMul_id_right C) (matMul_id_left A2) p q
  have hs := matKron_sub_left (matMul A1 C) (matMul C A1) (matId n) p q
  change matMul (matAdd (matKron A1 (matId n)) (matKron (matId m) A2)) (matKron C (matId n)) p q -
      matMul (matKron C (matId n)) (matAdd (matKron A1 (matId n)) (matKron (matId m) A2)) p q =
    matKron (matSub (matMul A1 C) (matMul C A1)) (matId n) p q
  rw [hL, hR, hs]
  simp only [matAdd, matSub]
  rw [hk1, hk2, hk3, hk4, hi1, hi2, hi3, hi4]
  omega

private theorem matComm_kronSum_right {m n : Nat} (A1 : Mat m) (A2 D : Mat n) :
    matEq (matComm (matKronSum A1 A2) (matKron (matId m) D))
      (matKron (matId m) (matComm A2 D)) := by
  intro p q
  have hL := matMul_add_left (matKron A1 (matId n)) (matKron (matId m) A2) (matKron (matId m) D) p q
  have hR := matMul_add_right (matKron (matId m) D) (matKron A1 (matId n)) (matKron (matId m) A2) p q
  have hk1 := matMul_kron A1 (matId m) (matId n) D p q
  have hk2 := matMul_kron (matId m) (matId m) A2 D p q
  have hk3 := matMul_kron (matId m) A1 D (matId n) p q
  have hk4 := matMul_kron (matId m) (matId m) D A2 p q
  have hi1 := matEq_kron (matMul_id_right A1) (matMul_id_left D) p q
  have hi2 := matEq_kron (matMul_id_left (matId m)) (matEq_refl (matMul A2 D)) p q
  have hi3 := matEq_kron (matMul_id_left A1) (matMul_id_right D) p q
  have hi4 := matEq_kron (matMul_id_left (matId m)) (matEq_refl (matMul D A2)) p q
  have hs := matKron_sub_right (matId m) (matMul A2 D) (matMul D A2) p q
  change matMul (matAdd (matKron A1 (matId n)) (matKron (matId m) A2)) (matKron (matId m) D) p q -
      matMul (matKron (matId m) D) (matAdd (matKron A1 (matId n)) (matKron (matId m) A2)) p q =
    matKron (matId m) (matSub (matMul A2 D) (matMul D A2)) p q
  rw [hL, hR, hs]
  simp only [matAdd, matSub]
  rw [hk1, hk2, hk3, hk4, hi1, hi2, hi3, hi4]
  omega

/-! ## Part 2: General Tensor-Product Closure of `IsB2Rep` & Fast Tensor Casimir -/

private theorem isB2Rep_tensor (m n : Nat) (R1 : B2Rep m) (R2 : B2Rep n)
    (h1 : IsB2Rep R1) (h2 : IsB2Rep R2) : IsB2Rep (b2Tensor R1 R2) := by
  have hstep : ∀ (A1 B1 C1 : Mat m) (A2 B2 C2 : Mat n),
      matEq (matComm A1 B1) C1 → matEq (matComm A2 B2) C2 →
      matEq (matComm (matKronSum A1 A2) (matKronSum B1 B2)) (matKronSum C1 C2) :=
    fun _ _ _ _ _ _ p1 p2 => matEq_trans (matComm_kronSum _ _ _ _) (matEq_kronSum p1 p2)
  have hzero : ∀ (A1 B1 : Mat m) (A2 B2 : Mat n),
      matEq (matComm A1 B1) (matZero m m) → matEq (matComm A2 B2) (matZero n n) →
      matEq (matComm (matKronSum A1 A2) (matKronSum B1 B2)) (matZero (m * n) (m * n)) :=
    fun _ _ _ _ p1 p2 => matEq_trans (hstep _ _ _ _ _ _ p1 p2) matKronSum_zero
  have hsc : ∀ (c : Int) (A1 B1 : Mat m) (A2 B2 : Mat n),
      matEq (matComm A1 B1) (matScale c B1) → matEq (matComm A2 B2) (matScale c B2) →
      matEq (matComm (matKronSum A1 A2) (matKronSum B1 B2)) (matScale c (matKronSum B1 B2)) :=
    fun c _ _ _ _ p1 p2 => matEq_trans (hstep _ _ _ _ _ _ p1 p2) (matKronSum_scale c _ _)
  refine
    { h1_h2 := hzero _ _ _ _ h1.h1_h2 h2.h1_h2
      e1_f1 := hstep _ _ _ _ _ _ h1.e1_f1 h2.e1_f1
      e2_f2 := hstep _ _ _ _ _ _ h1.e2_f2 h2.e2_f2
      e1_f2 := hzero _ _ _ _ h1.e1_f2 h2.e1_f2
      e2_f1 := hzero _ _ _ _ h1.e2_f1 h2.e2_f1
      h1_e1 := hsc 2 _ _ _ _ h1.h1_e1 h2.h1_e1
      h1_f1 := hsc (-2) _ _ _ _ h1.h1_f1 h2.h1_f1
      h1_e2 := hsc (-2) _ _ _ _ h1.h1_e2 h2.h1_e2
      h1_f2 := hsc 2 _ _ _ _ h1.h1_f2 h2.h1_f2
      h2_e2 := hsc 2 _ _ _ _ h1.h2_e2 h2.h2_e2
      h2_f2 := hsc (-2) _ _ _ _ h1.h2_f2 h2.h2_f2
      h2_e1 := hsc (-1) _ _ _ _ h1.h2_e1 h2.h2_e1
      h2_f1 := hstep _ _ _ _ _ _ h1.h2_f1 h2.h2_f1
      serre_e12 := ?_
      serre_f12 := ?_
      serre_e21 := ?_
      serre_f21 := ?_ }
  · refine matEq_trans (matEq_comm (matEq_refl _) (matEq_comm (matEq_refl _) (matComm_kronSum _ _ _ _))) ?_
    refine matEq_trans (matEq_comm (matEq_refl _) (matComm_kronSum _ _ _ _)) ?_
    exact hzero _ _ _ _ h1.serre_e12 h2.serre_e12
  · refine matEq_trans (matEq_comm (matEq_refl _) (matEq_comm (matEq_refl _) (matComm_kronSum _ _ _ _))) ?_
    refine matEq_trans (matEq_comm (matEq_refl _) (matComm_kronSum _ _ _ _)) ?_
    exact hzero _ _ _ _ h1.serre_f12 h2.serre_f12
  · refine matEq_trans (matEq_comm (matEq_refl _) (matComm_kronSum _ _ _ _)) ?_
    exact hzero _ _ _ _ h1.serre_e21 h2.serre_e21
  · refine matEq_trans (matEq_comm (matEq_refl _) (matComm_kronSum _ _ _ _)) ?_
    exact hzero _ _ _ _ h1.serre_f21 h2.serre_f21

/-- Fast O(1)-per-entry cross-Casimir term for `b2Casimir2 (b2Tensor R1 R2)`. -/
private def b2CrossCasimir2 {m n : Nat} (R1 : B2Rep m) (R2 : B2Rep n) : Mat (m * n) :=
  let e3_1 := matComm R1.e1 R1.e2
  let f3_1 := matComm R1.f2 R1.f1
  let e4_1 := matComm R1.e1 e3_1
  let f4_1 := matComm f3_1 R1.f1
  let e3_2 := matComm R2.e1 R2.e2
  let f3_2 := matComm R2.f2 R2.f1
  let e4_2 := matComm R2.e1 e3_2
  let f4_2 := matComm f3_2 R2.f1
  fun p q =>
    4 * (matKron R1.h1 R2.h1 p q + matKron R1.h1 R2.h2 p q +
         matKron R1.h2 R2.h1 p q + 2 * matKron R1.h2 R2.h2 p q) +
    4 * (matKron R1.e1 R2.f1 p q + matKron R1.f1 R2.e1 p q) +
    8 * (matKron R1.e2 R2.f2 p q + matKron R1.f2 R2.e2 p q) +
    4 * (matKron e3_1 f3_2 p q + matKron f3_1 e3_2 p q) +
    2 * (matKron e4_1 f4_2 p q + matKron f4_1 e4_2 p q)

private theorem b2Casimir2_tensor {m n : Nat} (R1 : B2Rep m) (R2 : B2Rep n) :
    matEq (b2Casimir2 (b2Tensor R1 R2))
      (matAdd (matKronSum (b2Casimir2 R1) (b2Casimir2 R2)) (b2CrossCasimir2 R1 R2)) := by
  intro p q
  let e3_1 := matComm R1.e1 R1.e2
  let f3_1 := matComm R1.f2 R1.f1
  let e4_1 := matComm R1.e1 e3_1
  let f4_1 := matComm f3_1 R1.f1
  let e3_2 := matComm R2.e1 R2.e2
  let f3_2 := matComm R2.f2 R2.f1
  let e4_2 := matComm R2.e1 e3_2
  let f4_2 := matComm f3_2 R2.f1
  have he3 : matEq (matComm (b2Tensor R1 R2).e1 (b2Tensor R1 R2).e2) (matKronSum e3_1 e3_2) :=
    matComm_kronSum R1.e1 R1.e2 R2.e1 R2.e2
  have hf3 : matEq (matComm (b2Tensor R1 R2).f2 (b2Tensor R1 R2).f1) (matKronSum f3_1 f3_2) :=
    matComm_kronSum R1.f2 R1.f1 R2.f2 R2.f1
  have he4 : matEq (matComm (b2Tensor R1 R2).e1 (matComm (b2Tensor R1 R2).e1 (b2Tensor R1 R2).e2))
      (matKronSum e4_1 e4_2) :=
    matEq_trans (matEq_comm (matEq_refl _) he3) (matComm_kronSum R1.e1 e3_1 R2.e1 e3_2)
  have hf4 : matEq (matComm (matComm (b2Tensor R1 R2).f2 (b2Tensor R1 R2).f1) (b2Tensor R1 R2).f1)
      (matKronSum f4_1 f4_2) :=
    matEq_trans (matEq_comm hf3 (matEq_refl _)) (matComm_kronSum f3_1 R1.f1 f3_2 R2.f1)
  have hmul_sym : ∀ (A1 B1 : Mat m) (A2 B2 : Mat n),
      matMul (matKronSum A1 A2) (matKronSum B1 B2) p q +
        matMul (matKronSum B1 B2) (matKronSum A1 A2) p q =
      matKron (matAdd (matMul A1 B1) (matMul B1 A1)) (matId n) p q +
        matKron (matId m) (matAdd (matMul A2 B2) (matMul B2 A2)) p q +
        2 * (matKron A1 B2 p q + matKron B1 A2 p q) := by
    intro A1 B1 A2 B2
    have h1 := matMul_kronSum A1 B1 A2 B2 p q
    have h2 := matMul_kronSum B1 A1 B2 A2 p q
    have ha1 := matKron_add_left (matMul A1 B1) (matMul B1 A1) (matId n) p q
    have ha2 := matKron_add_right (matId m) (matMul A2 B2) (matMul B2 A2) p q
    unfold matKronSum matAdd at h1 h2 ha1 ha2 ⊢
    rw [h1, h2, ha1, ha2]
    omega
  have h11 := matMul_kronSum R1.h1 R1.h1 R2.h1 R2.h1 p q
  have h12 := matMul_kronSum R1.h1 R1.h2 R2.h1 R2.h2 p q
  have h22 := matMul_kronSum R1.h2 R1.h2 R2.h2 R2.h2 p q
  have hr1 := hmul_sym R1.e1 R1.f1 R2.e1 R2.f1
  have hr2 := hmul_sym R1.e2 R1.f2 R2.e2 R2.f2
  have hr3 := hmul_sym e3_1 f3_1 e3_2 f3_2
  have hr4 := hmul_sym e4_1 f4_1 e4_2 f4_2
  have hm_e3f3 := matEq_mul he3 hf3 p q
  have hm_f3e3 := matEq_mul hf3 he3 p q
  have hm_e4f4 := matEq_mul he4 hf4 p q
  have hm_f4e4 := matEq_mul hf4 he4 p q
  -- Expand LHS and RHS entrywise
  change 2 * (matMul (matKronSum R1.h1 R2.h1) (matKronSum R1.h1 R2.h1) p q +
      (2 * matMul (matKronSum R1.h1 R2.h1) (matKronSum R1.h2 R2.h2) p q +
       2 * matMul (matKronSum R1.h2 R2.h2) (matKronSum R1.h2 R2.h2) p q)) +
    (2 * (matMul (matKronSum R1.e1 R2.e1) (matKronSum R1.f1 R2.f1) p q +
          matMul (matKronSum R1.f1 R2.f1) (matKronSum R1.e1 R2.e1) p q) +
     (4 * (matMul (matKronSum R1.e2 R2.e2) (matKronSum R1.f2 R2.f2) p q +
           matMul (matKronSum R1.f2 R2.f2) (matKronSum R1.e2 R2.e2) p q) +
      (2 * (matMul (matComm (b2Tensor R1 R2).e1 (b2Tensor R1 R2).e2)
                   (matComm (b2Tensor R1 R2).f2 (b2Tensor R1 R2).f1) p q +
            matMul (matComm (b2Tensor R1 R2).f2 (b2Tensor R1 R2).f1)
                   (matComm (b2Tensor R1 R2).e1 (b2Tensor R1 R2).e2) p q) +
       (matMul (matComm (b2Tensor R1 R2).e1 (matComm (b2Tensor R1 R2).e1 (b2Tensor R1 R2).e2))
               (matComm (matComm (b2Tensor R1 R2).f2 (b2Tensor R1 R2).f1) (b2Tensor R1 R2).f1) p q +
        matMul (matComm (matComm (b2Tensor R1 R2).f2 (b2Tensor R1 R2).f1) (b2Tensor R1 R2).f1)
               (matComm (b2Tensor R1 R2).e1 (matComm (b2Tensor R1 R2).e1 (b2Tensor R1 R2).e2)) p q)))) =
    (matKron (b2Casimir2 R1) (matId n) p q + matKron (matId m) (b2Casimir2 R2) p q) +
      b2CrossCasimir2 R1 R2 p q
  rw [hm_e3f3, hm_f3e3, hm_e4f4, hm_f4e4, h11, h12, h22, hr1, hr2, hr3, hr4]
  have hK1 : matKron (b2Casimir2 R1) (matId n) p q =
      2 * (matKron (matMul R1.h1 R1.h1) (matId n) p q +
           2 * matKron (matMul R1.h1 R1.h2) (matId n) p q +
           2 * matKron (matMul R1.h2 R1.h2) (matId n) p q) +
      2 * matKron (matAdd (matMul R1.e1 R1.f1) (matMul R1.f1 R1.e1)) (matId n) p q +
      4 * matKron (matAdd (matMul R1.e2 R1.f2) (matMul R1.f2 R1.e2)) (matId n) p q +
      2 * matKron (matAdd (matMul e3_1 f3_1) (matMul f3_1 e3_1)) (matId n) p q +
      matKron (matAdd (matMul e4_1 f4_1) (matMul f4_1 e4_1)) (matId n) p q := by
    unfold b2Casimir2 matKron matAdd matScale
    by_cases hn : 0 < n
    · simp only [hn, dif_pos, Int.add_mul, Int.mul_assoc]
      dsimp only [e3_1, f3_1, e4_1, f4_1]; omega
    · simp only [hn, dif_neg, not_false_eq_true]; rfl
  have hK2 : matKron (matId m) (b2Casimir2 R2) p q =
      2 * (matKron (matId m) (matMul R2.h1 R2.h1) p q +
           2 * matKron (matId m) (matMul R2.h1 R2.h2) p q +
           2 * matKron (matId m) (matMul R2.h2 R2.h2) p q) +
      2 * matKron (matId m) (matAdd (matMul R2.e1 R2.f1) (matMul R2.f1 R2.e1)) p q +
      4 * matKron (matId m) (matAdd (matMul R2.e2 R2.f2) (matMul R2.f2 R2.e2)) p q +
      2 * matKron (matId m) (matAdd (matMul e3_2 f3_2) (matMul f3_2 e3_2)) p q +
      matKron (matId m) (matAdd (matMul e4_2 f4_2) (matMul f4_2 e4_2)) p q := by
    unfold b2Casimir2 matKron matAdd matScale
    by_cases hn : 0 < n
    · simp only [hn, dif_pos, Int.mul_add]
      have hcomm : ∀ (a c x : Int), a * (c * x) = c * (a * x) := fun a c x => by
        rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
      simp only [hcomm]; dsimp only [e3_2, f3_2, e4_2, f4_2]; omega
    · simp only [hn, dif_neg, not_false_eq_true]; rfl
  rw [hK1, hK2]
  unfold matKronSum matAdd b2CrossCasimir2
  dsimp only [e3_1, f3_1, e4_1, f4_1, e3_2, f3_2, e4_2, f4_2]
  omega

/-! ## Part 3: Concrete Verification of Pillars 1, 2, 3, 4 -/

private theorem sp4Rep_isB2 : IsB2Rep sp4Rep := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem so5VecRep_isB2 : IsB2Rep so5VecRep := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem so5AdjRep_isB2 : IsB2Rep so5AdjRep := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem sp4_casimir : matEq (b2Casimir2 sp4Rep) (matScale 10 (matId 4)) := by decide
private theorem so5Vec_casimir : matEq (b2Casimir2 so5VecRep) (matScale 16 (matId 5)) := by decide
private theorem so5Adj_casimir : matEq (b2Casimir2 so5AdjRep) (matScale 24 (matId 10)) := by decide

private theorem adj_weight0_dim2 (v : Fin 10 → Int) :
    (∀ i, matVec so5AdjRep.h1 v i = 0 ∧ matVec so5AdjRep.h2 v i = 0) ↔
    ∃ a b : Int, ∀ i, v i = a * basisVec (4 : Fin 10) i + b * basisVec (5 : Fin 10) i := by
  have hdiag : ∀ (M : Mat 10) (u : Fin 10 → Int) (i : Fin 10),
      (∀ j, j ≠ i → M i j = 0) → matVec M u i = M i i * u i := by
    intro M u i hM
    unfold matVec
    have h1 : finSum 10 (fun j => M i j * u j) = finSum 10 (fun j => if j = i then M i j * u j else 0) :=
      finSum_congr (fun j => by
        by_cases h : j = i
        · rw [if_pos h]
        · rw [if_neg h, hM j h, Int.zero_mul])
    rw [h1]; exact finSum_ite_eq i (fun j => M i j * u j)
  have hh1 : ∀ i : Fin 10, matVec so5AdjRep.h1 v i = so5AdjRep.h1 i i * v i :=
    fun i => hdiag so5AdjRep.h1 v i (fun j hj => by unfold so5AdjRep; exact if_neg hj.symm)
  have hh2 : ∀ i : Fin 10, matVec so5AdjRep.h2 v i = so5AdjRep.h2 i i * v i :=
    fun i => hdiag so5AdjRep.h2 v i (fun j hj => by unfold so5AdjRep; exact if_neg hj.symm)
  have hnz : ∀ j : Fin 10, j ≠ 4 → j ≠ 5 → so5AdjRep.h1 j j ≠ 0 ∨ so5AdjRep.h2 j j ≠ 0 := by decide
  have hz4 : so5AdjRep.h1 4 4 = 0 ∧ so5AdjRep.h2 4 4 = 0 := by decide
  have hz5 : so5AdjRep.h1 5 5 = 0 ∧ so5AdjRep.h2 5 5 = 0 := by decide
  constructor
  · intro hv
    refine ⟨v 4, v 5, fun i => ?_⟩
    have hi := hv i
    rw [hh1 i, hh2 i] at hi
    by_cases h4 : i = 4
    · subst h4; simp [basisVec]
    · by_cases h5 : i = 5
      · subst h5; simp [basisVec]
      · have hv0 : v i = 0 := by
          rcases hnz i h4 h5 with h1nz | h2nz
          · exact (Int.mul_eq_zero.mp hi.1).resolve_left h1nz
          · exact (Int.mul_eq_zero.mp hi.2).resolve_left h2nz
        simp [basisVec, h4, h5, hv0]
  · rintro ⟨a, b, hv⟩ i
    rw [hh1 i, hh2 i, hv i]
    by_cases h4 : i = 4
    · subst h4; simp [hz4.1, hz4.2]
    · by_cases h5 : i = 5
      · subst h5; simp [hz5.1, hz5.2]
      · simp [basisVec, h4, h5]

private theorem sp4_weight_mult_free :
    ∀ i j : Fin 4, (sp4Rep.h1 i i = sp4Rep.h1 j j ∧ sp4Rep.h2 i i = sp4Rep.h2 j j) → i = j := by
  decide

private theorem so5Vec_weight_mult_free :
    ∀ i j : Fin 5, (so5VecRep.h1 i i = so5VecRep.h1 j j ∧ so5VecRep.h2 i i = so5VecRep.h2 j j) → i = j := by
  decide

private theorem sp4_so4 : IsSO4Subalgebra (so4Subalgebra sp4Rep) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem so5Vec_so4 : IsSO4Subalgebra (so4Subalgebra so5VecRep) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem so5Adj_so4 : IsSO4Subalgebra (so4Subalgebra so5AdjRep) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgSpinAdj_inj_intertwiner :
    IsB2Intertwiner so5AdjRep (b2Tensor sp4Rep sp4Rep) (matTrans cgSpinAdj) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgSpinAdj_proj_intertwiner :
    IsB2Intertwiner (b2Tensor sp4Rep sp4Rep) so5AdjRep
      (matMul (diagMat (fun r => 4 / cgSpinAdjNorm r)) cgSpinAdj) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgSpinVec_inj_intertwiner :
    IsB2Intertwiner so5VecRep (b2Tensor sp4Rep sp4Rep) (matTrans cgSpinVec) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgSpinVec_proj_intertwiner :
    IsB2Intertwiner (b2Tensor sp4Rep sp4Rep) so5VecRep
      (matMul (diagMat (fun r => 4 / cgSpinVecNorm r)) cgSpinVec) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgSpinTriv_intertwiner :
    IsB2Intertwiner (b2Tensor sp4Rep sp4Rep) trivRep cgSpinTriv := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgAdjInVec2_intertwiner :
    IsB2Intertwiner so5AdjRep (b2Tensor so5VecRep so5VecRep) cgAdjInVec2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem cgVecTriv_intertwiner :
    IsB2Intertwiner (b2Tensor so5VecRep so5VecRep) trivRep cgVecTriv := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## O(1) Closed-Form Non-Simple Root Matrices for Fast Kernel Evaluation -/

private def e3_4 : Mat 4 := fun i j =>
  if (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 3) then 1 else 0
private def f3_4 : Mat 4 := fun i j =>
  if (i.val == 2 && j.val == 0) || (i.val == 3 && j.val == 1) then 1 else 0
private def e4_4 : Mat 4 := fun i j => if i.val == 0 && j.val == 3 then 2 else 0
private def f4_4 : Mat 4 := fun i j => if i.val == 3 && j.val == 0 then 2 else 0

private def e3_5 : Mat 5 := fun i j =>
  if i.val == 0 && j.val == 2 then 2 else if i.val == 2 && j.val == 4 then 1 else 0
private def f3_5 : Mat 5 := fun i j =>
  if i.val == 2 && j.val == 0 then 1 else if i.val == 4 && j.val == 2 then 2 else 0
private def e4_5 : Mat 5 := fun i j =>
  if (i.val == 0 && j.val == 3) || (i.val == 1 && j.val == 4) then -2 else 0
private def f4_5 : Mat 5 := fun i j =>
  if (i.val == 3 && j.val == 0) || (i.val == 4 && j.val == 1) then -2 else 0

private def b2CrossCasimir2Fast {m n : Nat} (R1 : B2Rep m) (R2 : B2Rep n)
    (e3_1 f3_1 e4_1 f4_1 : Mat m) (e3_2 f3_2 e4_2 f4_2 : Mat n) : Mat (m * n) :=
  fun p q =>
    4 * (matKron R1.h1 R2.h1 p q + matKron R1.h1 R2.h2 p q +
         matKron R1.h2 R2.h1 p q + 2 * matKron R1.h2 R2.h2 p q) +
    4 * (matKron R1.e1 R2.f1 p q + matKron R1.f1 R2.e1 p q) +
    8 * (matKron R1.e2 R2.f2 p q + matKron R1.f2 R2.e2 p q) +
    4 * (matKron e3_1 f3_2 p q + matKron f3_1 e3_2 p q) +
    2 * (matKron e4_1 f4_2 p q + matKron f4_1 e4_2 p q)

private theorem b2CrossCasimir2_eq_fast {m n : Nat} (R1 : B2Rep m) (R2 : B2Rep n)
    (e3_1 f3_1 e4_1 f4_1 : Mat m) (e3_2 f3_2 e4_2 f4_2 : Mat n)
    (he3_1 : matEq (matComm R1.e1 R1.e2) e3_1)
    (hf3_1 : matEq (matComm R1.f2 R1.f1) f3_1)
    (he4_1 : matEq (matComm R1.e1 (matComm R1.e1 R1.e2)) e4_1)
    (hf4_1 : matEq (matComm (matComm R1.f2 R1.f1) R1.f1) f4_1)
    (he3_2 : matEq (matComm R2.e1 R2.e2) e3_2)
    (hf3_2 : matEq (matComm R2.f2 R2.f1) f3_2)
    (he4_2 : matEq (matComm R2.e1 (matComm R2.e1 R2.e2)) e4_2)
    (hf4_2 : matEq (matComm (matComm R2.f2 R2.f1) R2.f1) f4_2) :
    matEq (b2CrossCasimir2 R1 R2)
      (b2CrossCasimir2Fast R1 R2 e3_1 f3_1 e4_1 f4_1 e3_2 f3_2 e4_2 f4_2) := by
  intro p q
  unfold b2CrossCasimir2 b2CrossCasimir2Fast
  rw [matEq_kron he3_1 hf3_2 p q, matEq_kron hf3_1 he3_2 p q,
      matEq_kron he4_1 hf4_2 p q, matEq_kron hf4_1 he4_2 p q]

private theorem vec2_casimir_on_adj :
    matEq (matMul (b2Casimir2 (b2Tensor so5VecRep so5VecRep)) cgAdjInVec2)
      (matScale 24 cgAdjInVec2) := by
  have he3_5 : matEq (matComm so5VecRep.e1 so5VecRep.e2) e3_5 := by decide
  have hf3_5 : matEq (matComm so5VecRep.f2 so5VecRep.f1) f3_5 := by decide
  have he4_5 : matEq (matComm so5VecRep.e1 (matComm so5VecRep.e1 so5VecRep.e2)) e4_5 := by decide
  have hf4_5 : matEq (matComm (matComm so5VecRep.f2 so5VecRep.f1) so5VecRep.f1) f4_5 := by decide
  have hfast : matEq (b2Casimir2 (b2Tensor so5VecRep so5VecRep))
      (matAdd (matScale 32 (matId 25))
        (b2CrossCasimir2Fast so5VecRep so5VecRep e3_5 f3_5 e4_5 f4_5 e3_5 f3_5 e4_5 f4_5)) := by
    refine matEq_trans (b2Casimir2_tensor so5VecRep so5VecRep) ?_
    refine matEq_add ?_ (b2CrossCasimir2_eq_fast _ _ _ _ _ _ _ _ _ _ he3_5 hf3_5 he4_5 hf4_5 he3_5 hf3_5 he4_5 hf4_5)
    intro p q
    have h1 := matEq_kron so5Vec_casimir (matEq_refl (matId 5)) p q
    have h2 := matEq_kron (matEq_refl (matId 5)) so5Vec_casimir p q
    unfold matKronSum matAdd
    rw [h1, h2]
    have h16 : matEq (matKron (matScale 16 (matId 5)) (matId 5)) (matScale 16 (matId 25)) := by decide
    have h16' : matEq (matKron (matId 5) (matScale 16 (matId 5))) (matScale 16 (matId 25)) := by decide
    rw [h16 p q, h16' p q]
    unfold matScale; omega
  refine matEq_trans (matEq_mul hfast (matEq_refl _)) ?_
  decide

/-! ## Part 4: Pillar 5 (Fast `projV11` & Constructive Outer Multiplicity >= 2) -/

private def projV11Tab : Mat 20 := fun p q =>
  match p.val, q.val with
  | 0, 0 => 20 | 1, 1 => 20 | 2, 2 => 12 | 2, 5 => 8 | 2, 8 => 8
  | 3, 3 => 12 | 3, 9 => 8 | 3, 12 => -8 | 4, 4 => 20 | 5, 2 => 8
  | 5, 5 => 12 | 5, 8 => -8 | 6, 6 => 20 | 7, 7 => 12 | 7, 10 => 8
  | 7, 16 => -8 | 8, 2 => 4 | 8, 5 => -4 | 8, 8 => 16 | 9, 3 => 4
  | 9, 9 => 16 | 9, 12 => 4 | 10, 7 => 4 | 10, 10 => 16 | 10, 16 => 4
  | 11, 11 => 16 | 11, 14 => -4 | 11, 17 => 4 | 12, 3 => -8 | 12, 9 => 8
  | 12, 12 => 12 | 13, 13 => 20 | 14, 11 => -8 | 14, 14 => 12 | 14, 17 => 8
  | 15, 15 => 20 | 16, 7 => -8 | 16, 10 => 8 | 16, 16 => 12 | 17, 11 => 8
  | 17, 14 => 8 | 17, 17 => 12 | 18, 18 => 20 | 19, 19 => 20
  | _, _ => 0

private def projV11Fast : Mat 20 :=
  matAdd (matScale 16 (matId 20))
    (b2CrossCasimir2Fast so5VecRep sp4Rep e3_5 f3_5 e4_5 f4_5 e3_4 f3_4 e4_4 f4_4)

private theorem projV11_eq_fast : matEq projV11 projV11Tab := by
  have he3_5 : matEq (matComm so5VecRep.e1 so5VecRep.e2) e3_5 := by decide
  have hf3_5 : matEq (matComm so5VecRep.f2 so5VecRep.f1) f3_5 := by decide
  have he4_5 : matEq (matComm so5VecRep.e1 (matComm so5VecRep.e1 so5VecRep.e2)) e4_5 := by decide
  have hf4_5 : matEq (matComm (matComm so5VecRep.f2 so5VecRep.f1) so5VecRep.f1) f4_5 := by decide
  have he3_4 : matEq (matComm sp4Rep.e1 sp4Rep.e2) e3_4 := by decide
  have hf3_4 : matEq (matComm sp4Rep.f2 sp4Rep.f1) f3_4 := by decide
  have he4_4 : matEq (matComm sp4Rep.e1 (matComm sp4Rep.e1 sp4Rep.e2)) e4_4 := by decide
  have hf4_4 : matEq (matComm (matComm sp4Rep.f2 sp4Rep.f1) sp4Rep.f1) f4_4 := by decide
  have hcross := b2CrossCasimir2_eq_fast so5VecRep sp4Rep e3_5 f3_5 e4_5 f4_5 e3_4 f3_4 e4_4 f4_4
    he3_5 hf3_5 he4_5 hf4_5 he3_4 hf3_4 he4_4 hf4_4
  have htab : matEq projV11Fast projV11Tab := by decide
  refine matEq_trans ?_ htab
  intro p q
  have hc := b2Casimir2_tensor so5VecRep sp4Rep p q
  have h1 := matEq_kron so5Vec_casimir (matEq_refl (matId 4)) p q
  have h2 := matEq_kron (matEq_refl (matId 5)) sp4_casimir p q
  have hs1 : matEq (matKron (matScale 16 (matId 5)) (matId 4)) (matScale 16 (matId 20)) := by decide
  have hs2 : matEq (matKron (matId 5) (matScale 10 (matId 4))) (matScale 10 (matId 20)) := by decide
  unfold projV11 projV11Fast matSub
  rw [hc]
  simp only [matKronSum, matAdd]
  rw [hcross p q, h1, h2, hs1 p q, hs2 p q]
  simp only [matScale]
  omega

private theorem projV11_sq : matEq (matMul projV11 projV11) (matScale 20 projV11) := by
  refine matEq_trans (matEq_mul projV11_eq_fast projV11_eq_fast) ?_
  refine matEq_trans ?_ (matEq_scale 20 (matEq_symm projV11_eq_fast))
  decide

private theorem projV11_tr : matTr projV11 = 320 := by
  have htr : matTr projV11 = matTr projV11Tab :=
    finSum_congr (fun i => projV11_eq_fast i i)
  rw [htr]; decide

private theorem projV11_intertwiner :
    IsB2Intertwiner (b2Tensor so5VecRep sp4Rep) (b2Tensor so5VecRep sp4Rep) projV11 := by
  have hstep : ∀ X : Mat 20,
      matEq (matMul projV11Tab X) (matMul X projV11Tab) →
      matEq (matMul projV11 X) (matMul X projV11) := fun X h =>
    matEq_trans (matEq_mul projV11_eq_fast (matEq_refl X))
      (matEq_trans h (matEq_mul (matEq_refl X) (matEq_symm projV11_eq_fast)))
  refine ⟨hstep _ (by decide), hstep _ (by decide), hstep _ (by decide),
          hstep _ (by decide), hstep _ (by decide), hstep _ (by decide)⟩

private theorem b2AdjActionX2_comm_gen {n : Nat} (R : B2Rep n)
    (X : Mat n) (M : Mat 10)
    (hbasis : ∀ k : Fin 10, ∀ i j : Fin n,
      matComm X (b2AdjBasisX2 R k) i j = finSum 10 (fun r => M r k * b2AdjBasisX2 R r i j))
    (v : Fin 10 → Int) :
    matEq (matComm X (b2AdjActionX2 R v)) (b2AdjActionX2 R (matVec M v)) := by
  intro i j
  unfold matComm matSub matMul b2AdjActionX2 matVec
  have hL1 : finSum n (fun r => X i r * finSum 10 (fun k => v k * b2AdjBasisX2 R k r j)) =
      finSum 10 (fun k => v k * finSum n (fun r => X i r * b2AdjBasisX2 R k r j)) := by
    rw [finSum_congr (fun r => (finSum_mul_left 10 (X i r) _).symm), finSum_swap]
    refine finSum_congr (fun k => ?_)
    rw [← finSum_mul_left]
    exact finSum_congr (fun r => by
      rw [← Int.mul_assoc, Int.mul_comm (X i r) (v k), Int.mul_assoc])
  have hL2 : finSum n (fun r => finSum 10 (fun k => v k * b2AdjBasisX2 R k i r) * X r j) =
      finSum 10 (fun k => v k * finSum n (fun r => b2AdjBasisX2 R k i r * X r j)) := by
    rw [finSum_congr (fun r => (finSum_mul_right 10 _ (X r j)).symm), finSum_swap]
    refine finSum_congr (fun k => ?_)
    rw [← finSum_mul_left]
    exact finSum_congr (fun r => Int.mul_assoc _ _ _)
  rw [hL1, hL2, ← finSum_sub]
  have hmid : finSum 10 (fun k =>
      v k * finSum n (fun r => X i r * b2AdjBasisX2 R k r j) -
      v k * finSum n (fun r => b2AdjBasisX2 R k i r * X r j)) =
      finSum 10 (fun k => v k * finSum 10 (fun r => M r k * b2AdjBasisX2 R r i j)) := by
    refine finSum_congr (fun k => ?_)
    rw [← Int.mul_sub]
    have hb := hbasis k i j
    unfold matComm matSub matMul at hb
    rw [hb]
  rw [hmid]
  rw [finSum_congr (fun k => (finSum_mul_left 10 (v k) _).symm), finSum_swap]
  refine finSum_congr (fun r => ?_)
  rw [← finSum_mul_right]
  exact finSum_congr (fun k => by
    rw [← Int.mul_assoc, Int.mul_comm (v k) (M r k), Int.mul_assoc])

private theorem comm_sandwich {n : Nat} (X Q A B : Mat n)
    (hQ : matEq (matMul Q X) (matMul X Q))
    (hA : matEq (matComm X A) B) :
    matEq (matComm X (matMul (matMul Q A) Q)) (matMul (matMul Q B) Q) := by
  intro i j
  have h1 : matMul X (matMul (matMul Q A) Q) i j = matMul (matMul Q (matMul X A)) Q i j := by
    calc matMul X (matMul (matMul Q A) Q) i j
        = matMul (matMul X (matMul Q A)) Q i j := (matMul_assoc X (matMul Q A) Q i j).symm
      _ = matMul (matMul (matMul X Q) A) Q i j := matEq_mul (matEq_symm (matMul_assoc X Q A)) (matEq_refl Q) i j
      _ = matMul (matMul (matMul Q X) A) Q i j := matEq_mul (matEq_mul (matEq_symm hQ) (matEq_refl A)) (matEq_refl Q) i j
      _ = matMul (matMul Q (matMul X A)) Q i j := matEq_mul (matMul_assoc Q X A) (matEq_refl Q) i j
  have h2 : matMul (matMul (matMul Q A) Q) X i j = matMul (matMul Q (matMul A X)) Q i j := by
    calc matMul (matMul (matMul Q A) Q) X i j
        = matMul (matMul Q A) (matMul Q X) i j := matMul_assoc (matMul Q A) Q X i j
      _ = matMul (matMul Q A) (matMul X Q) i j := matEq_mul (matEq_refl _) hQ i j
      _ = matMul (matMul (matMul Q A) X) Q i j := (matMul_assoc (matMul Q A) X Q i j).symm
      _ = matMul (matMul Q (matMul A X)) Q i j := matEq_mul (matMul_assoc Q A X) (matEq_refl Q) i j
  have h3 := matMul_sub_left (matMul Q (matMul X A)) (matMul Q (matMul A X)) Q i j
  have h4 := matEq_mul (matMul_sub_right Q (matMul X A) (matMul A X)) (matEq_refl Q) i j
  have h5 := matEq_mul (matEq_mul (matEq_refl Q) hA) (matEq_refl Q) i j
  unfold matComm matSub at h3 h4 h5 ⊢
  rw [h1, h2, ← h3, ← h4, h5]

private theorem outerMultMap1_intertwiner :
    IsAdjIntertwiner (b2Tensor so5VecRep sp4Rep) outerMultMap1 := by
  have hQ := projV11_intertwiner
  have he1 : ∀ k : Fin 10, ∀ i j : Fin 5,
      matComm so5VecRep.e1 (b2AdjBasisX2 so5VecRep k) i j =
      finSum 10 (fun r => so5AdjRep.e1 r k * b2AdjBasisX2 so5VecRep r i j) := by decide
  have hf1 : ∀ k : Fin 10, ∀ i j : Fin 5,
      matComm so5VecRep.f1 (b2AdjBasisX2 so5VecRep k) i j =
      finSum 10 (fun r => so5AdjRep.f1 r k * b2AdjBasisX2 so5VecRep r i j) := by decide
  have hh1 : ∀ k : Fin 10, ∀ i j : Fin 5,
      matComm so5VecRep.h1 (b2AdjBasisX2 so5VecRep k) i j =
      finSum 10 (fun r => so5AdjRep.h1 r k * b2AdjBasisX2 so5VecRep r i j) := by decide
  have he2 : ∀ k : Fin 10, ∀ i j : Fin 5,
      matComm so5VecRep.e2 (b2AdjBasisX2 so5VecRep k) i j =
      finSum 10 (fun r => so5AdjRep.e2 r k * b2AdjBasisX2 so5VecRep r i j) := by decide
  have hf2 : ∀ k : Fin 10, ∀ i j : Fin 5,
      matComm so5VecRep.f2 (b2AdjBasisX2 so5VecRep k) i j =
      finSum 10 (fun r => so5AdjRep.f2 r k * b2AdjBasisX2 so5VecRep r i j) := by decide
  have hh2 : ∀ k : Fin 10, ∀ i j : Fin 5,
      matComm so5VecRep.h2 (b2AdjBasisX2 so5VecRep k) i j =
      finSum 10 (fun r => so5AdjRep.h2 r k * b2AdjBasisX2 so5VecRep r i j) := by decide
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comm_sandwich _ projV11 _ _ hQ.comm_e1
      (matEq_trans (matComm_kronSum_left _ _ _) (matEq_kron (b2AdjActionX2_comm_gen so5VecRep _ _ he1 v) (matEq_refl _)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_f1
      (matEq_trans (matComm_kronSum_left _ _ _) (matEq_kron (b2AdjActionX2_comm_gen so5VecRep _ _ hf1 v) (matEq_refl _)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_h1
      (matEq_trans (matComm_kronSum_left _ _ _) (matEq_kron (b2AdjActionX2_comm_gen so5VecRep _ _ hh1 v) (matEq_refl _)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_e2
      (matEq_trans (matComm_kronSum_left _ _ _) (matEq_kron (b2AdjActionX2_comm_gen so5VecRep _ _ he2 v) (matEq_refl _)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_f2
      (matEq_trans (matComm_kronSum_left _ _ _) (matEq_kron (b2AdjActionX2_comm_gen so5VecRep _ _ hf2 v) (matEq_refl _)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_h2
      (matEq_trans (matComm_kronSum_left _ _ _) (matEq_kron (b2AdjActionX2_comm_gen so5VecRep _ _ hh2 v) (matEq_refl _)))

private theorem outerMultMap2_intertwiner :
    IsAdjIntertwiner (b2Tensor so5VecRep sp4Rep) outerMultMap2 := by
  have hQ := projV11_intertwiner
  have he1 : ∀ k : Fin 10, ∀ i j : Fin 4,
      matComm sp4Rep.e1 (b2AdjBasisX2 sp4Rep k) i j =
      finSum 10 (fun r => so5AdjRep.e1 r k * b2AdjBasisX2 sp4Rep r i j) := by decide
  have hf1 : ∀ k : Fin 10, ∀ i j : Fin 4,
      matComm sp4Rep.f1 (b2AdjBasisX2 sp4Rep k) i j =
      finSum 10 (fun r => so5AdjRep.f1 r k * b2AdjBasisX2 sp4Rep r i j) := by decide
  have hh1 : ∀ k : Fin 10, ∀ i j : Fin 4,
      matComm sp4Rep.h1 (b2AdjBasisX2 sp4Rep k) i j =
      finSum 10 (fun r => so5AdjRep.h1 r k * b2AdjBasisX2 sp4Rep r i j) := by decide
  have he2 : ∀ k : Fin 10, ∀ i j : Fin 4,
      matComm sp4Rep.e2 (b2AdjBasisX2 sp4Rep k) i j =
      finSum 10 (fun r => so5AdjRep.e2 r k * b2AdjBasisX2 sp4Rep r i j) := by decide
  have hf2 : ∀ k : Fin 10, ∀ i j : Fin 4,
      matComm sp4Rep.f2 (b2AdjBasisX2 sp4Rep k) i j =
      finSum 10 (fun r => so5AdjRep.f2 r k * b2AdjBasisX2 sp4Rep r i j) := by decide
  have hh2 : ∀ k : Fin 10, ∀ i j : Fin 4,
      matComm sp4Rep.h2 (b2AdjBasisX2 sp4Rep k) i j =
      finSum 10 (fun r => so5AdjRep.h2 r k * b2AdjBasisX2 sp4Rep r i j) := by decide
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comm_sandwich _ projV11 _ _ hQ.comm_e1
      (matEq_trans (matComm_kronSum_right _ _ _) (matEq_kron (matEq_refl _) (b2AdjActionX2_comm_gen sp4Rep _ _ he1 v)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_f1
      (matEq_trans (matComm_kronSum_right _ _ _) (matEq_kron (matEq_refl _) (b2AdjActionX2_comm_gen sp4Rep _ _ hf1 v)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_h1
      (matEq_trans (matComm_kronSum_right _ _ _) (matEq_kron (matEq_refl _) (b2AdjActionX2_comm_gen sp4Rep _ _ hh1 v)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_e2
      (matEq_trans (matComm_kronSum_right _ _ _) (matEq_kron (matEq_refl _) (b2AdjActionX2_comm_gen sp4Rep _ _ he2 v)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_f2
      (matEq_trans (matComm_kronSum_right _ _ _) (matEq_kron (matEq_refl _) (b2AdjActionX2_comm_gen sp4Rep _ _ hf2 v)))
  · exact comm_sandwich _ projV11 _ _ hQ.comm_h2
      (matEq_trans (matComm_kronSum_right _ _ _) (matEq_kron (matEq_refl _) (b2AdjActionX2_comm_gen sp4Rep _ _ hh2 v)))

private theorem outerMult_in_V11 (v : Fin 10 → Int) :
    matEq (matMul projV11 (outerMultMap1 v)) (matScale 20 (outerMultMap1 v)) ∧
    matEq (matMul (outerMultMap1 v) projV11) (matScale 20 (outerMultMap1 v)) ∧
    matEq (matMul projV11 (outerMultMap2 v)) (matScale 20 (outerMultMap2 v)) ∧
    matEq (matMul (outerMultMap2 v) projV11) (matScale 20 (outerMultMap2 v)) := by
  have hL : ∀ A : Mat 20,
      matEq (matMul projV11 (matMul (matMul projV11 A) projV11))
        (matScale 20 (matMul (matMul projV11 A) projV11)) := fun A => by
    refine matEq_trans (matEq_symm (matMul_assoc projV11 (matMul projV11 A) projV11)) ?_
    refine matEq_trans (matEq_mul (matEq_symm (matMul_assoc projV11 projV11 A)) (matEq_refl projV11)) ?_
    refine matEq_trans (matEq_mul (matEq_mul projV11_sq (matEq_refl A)) (matEq_refl projV11)) ?_
    refine matEq_trans (matEq_mul (matMul_scale_left 20 projV11 A) (matEq_refl projV11)) ?_
    exact matMul_scale_left 20 (matMul projV11 A) projV11
  have hR : ∀ A : Mat 20,
      matEq (matMul (matMul (matMul projV11 A) projV11) projV11)
        (matScale 20 (matMul (matMul projV11 A) projV11)) := fun A => by
    refine matEq_trans (matMul_assoc (matMul projV11 A) projV11 projV11) ?_
    refine matEq_trans (matEq_mul (matEq_refl _) projV11_sq) ?_
    exact matMul_scale_right 20 (matMul projV11 A) projV11
  exact ⟨hL _, hR _, hL _, hR _⟩

private theorem outerMult_lin_indep (c1 c2 : Int)
    (h : ∀ v : Fin 10 → Int, ∀ i j : Fin 20,
      c1 * outerMultMap1 v i j + c2 * outerMultMap2 v i j = 0) :
    c1 = 0 ∧ c2 = 0 := by
  let vH1 : Fin 10 → Int := fun k => if k.val == 4 then 1 else if k.val == 5 then -1 else 0
  let M1 : Mat 20 := matKron (b2AdjActionX2 so5VecRep vH1) (matId 4)
  let M2 : Mat 20 := matKron (matId 5) (b2AdjActionX2 sp4Rep vH1)
  have h1_00 : outerMultMap1 vH1 0 0 = 0 := by
    have heq := matEq_mul (matEq_mul projV11_eq_fast (matEq_refl M1)) projV11_eq_fast 0 0
    rw [outerMultMap1, heq]; decide
  have h2_00 : outerMultMap2 vH1 0 0 = 800 := by
    have heq := matEq_mul (matEq_mul projV11_eq_fast (matEq_refl M2)) projV11_eq_fast 0 0
    rw [outerMultMap2, heq]; decide
  have h1_44 : outerMultMap1 vH1 4 4 = 1600 := by
    have heq := matEq_mul (matEq_mul projV11_eq_fast (matEq_refl M1)) projV11_eq_fast 4 4
    rw [outerMultMap1, heq]; decide
  have h2_44 : outerMultMap2 vH1 4 4 = 800 := by
    have heq := matEq_mul (matEq_mul projV11_eq_fast (matEq_refl M2)) projV11_eq_fast 4 4
    rw [outerMultMap2, heq]; decide
  have e00 := h vH1 0 0
  have e44 := h vH1 4 4
  rw [h1_00, h2_00] at e00
  rw [h1_44, h2_44] at e44
  omega

end OMA.S_mo_278224

theorem OMA.solution : type_of% @OMA.S_mo_278224.main := by
  exact
    ⟨OMA.S_mo_278224.isB2Rep_tensor,
     OMA.S_mo_278224.sp4Rep_isB2,
     OMA.S_mo_278224.so5VecRep_isB2,
     OMA.S_mo_278224.so5AdjRep_isB2,
     OMA.S_mo_278224.sp4_casimir,
     OMA.S_mo_278224.so5Vec_casimir,
     OMA.S_mo_278224.so5Adj_casimir,
     OMA.S_mo_278224.adj_weight0_dim2,
     OMA.S_mo_278224.sp4_weight_mult_free,
     OMA.S_mo_278224.so5Vec_weight_mult_free,
     OMA.S_mo_278224.sp4_so4,
     OMA.S_mo_278224.so5Vec_so4,
     OMA.S_mo_278224.so5Adj_so4,
     by decide, by decide, by decide, by decide, by decide, by decide,
     OMA.S_mo_278224.cgSpinAdj_inj_intertwiner,
     OMA.S_mo_278224.cgSpinAdj_proj_intertwiner,
     OMA.S_mo_278224.cgSpinVec_inj_intertwiner,
     OMA.S_mo_278224.cgSpinVec_proj_intertwiner,
     OMA.S_mo_278224.cgSpinTriv_intertwiner,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     OMA.S_mo_278224.cgAdjInVec2_intertwiner,
     OMA.S_mo_278224.cgVecTriv_intertwiner,
     by decide,
     OMA.S_mo_278224.vec2_casimir_on_adj,
     OMA.S_mo_278224.projV11_sq,
     OMA.S_mo_278224.projV11_tr,
     OMA.S_mo_278224.projV11_intertwiner,
     OMA.S_mo_278224.outerMultMap1_intertwiner,
     OMA.S_mo_278224.outerMultMap2_intertwiner,
     OMA.S_mo_278224.outerMult_in_V11,
     OMA.S_mo_278224.outerMult_lin_indep⟩
