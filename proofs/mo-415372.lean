import OMAStatements.S_mo_415372
import Mathlib.Init

open OMA.S_mo_415372

/-!
# Proof of `mo-415372`: Stability and Simplicity of the Tangent Sheaf of the Grassmannian

Constructive, `Classical.choice`-free first-principles proof of `OMA.S_mo_415372.main`.
-/

/-! ## Section 1: Field Arithmetic & `sumFin` Lemmas -/

private theorem add_zero (K : CharNeTwoField) (a : K.Carrier) :
    K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : CharNeTwoField) (a : K.Carrier) :
    K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem mul_one (K : CharNeTwoField) (a : K.Carrier) :
    K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : CharNeTwoField) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem add_left_cancel (K : CharNeTwoField) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun x => K.add (K.neg a) x) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem mul_zero (K : CharNeTwoField) (a : K.Carrier) :
    K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_left_cancel K h

private theorem zero_mul (K : CharNeTwoField) (a : K.Carrier) :
    K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_neg_one (K : CharNeTwoField) (a : K.Carrier) :
    K.mul (K.neg K.one) a = K.neg a := by
  have h : K.add a (K.mul (K.neg K.one) a) = K.add a (K.neg a) := by
    calc K.add a (K.mul (K.neg K.one) a)
        = K.add (K.mul K.one a) (K.mul (K.neg K.one) a) := by rw [K.one_mul]
      _ = K.mul (K.add K.one (K.neg K.one)) a := (right_distrib K K.one (K.neg K.one) a).symm
      _ = K.mul K.zero a := by rw [K.add_neg]
      _ = K.zero := zero_mul K a
      _ = K.add a (K.neg a) := (K.add_neg a).symm
  exact add_left_cancel K h

private theorem add_self_eq_self_imp_zero (K : CharNeTwoField) {x : K.Carrier}
    (h : K.add x x = x) : x = K.zero := by
  have h1 : K.add x x = K.add x K.zero := by rw [h, add_zero]
  exact add_left_cancel K h1

private theorem mul_two_eq_self_imp_zero (K : CharNeTwoField) {x : K.Carrier}
    (h : K.mul (K.add K.one K.one) x = x) : x = K.zero := by
  rw [right_distrib, K.one_mul] at h
  exact add_self_eq_self_imp_zero K h

private theorem idempotent_zero_or_one (K : CharNeTwoField) {c : K.Carrier}
    (h : K.mul c c = c) : c = K.zero ∨ c = K.one := by
  let _ := K.decEq
  if hc : c = K.zero then
    exact Or.inl hc
  else
    right
    have h1 := congrArg (fun x => K.mul x (K.inv c)) h
    rw [K.mul_assoc, K.mul_inv_cancel c hc, mul_one] at h1
    exact h1

private theorem sumFin_zero (K : CharNeTwoField) {n : Nat} :
    sumFin K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ r ih =>
    dsimp only [sumFin]
    rw [ih, K.zero_add]

private theorem sumFin_single (K : CharNeTwoField) {n : Nat} (p : Fin n)
    (f : Fin n → K.Carrier) (hf : ∀ t : Fin n, t.val ≠ p.val → f t = K.zero) :
    sumFin K f = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ r ih =>
    dsimp only [sumFin]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p.isLt) with hlt | heq
    · have hlast : f ⟨r, Nat.lt_succ_self r⟩ = K.zero := hf ⟨r, Nat.lt_succ_self r⟩ (by dsimp only; omega)
      rw [hlast, add_zero]
      exact ih ⟨p.val, hlt⟩ (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
        (fun t ht => hf ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ht)
    · have hprev : (fun t : Fin r => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) = fun _ => K.zero := by
        funext t
        exact hf ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ (by dsimp only; have := t.isLt; omega)
      rw [hprev, sumFin_zero, K.zero_add]
      have hp : ⟨r, Nat.lt_succ_self r⟩ = p := Fin.ext heq.symm
      rw [hp]

/-! ## Section 2: Concrete Matrix Units, Diagonal Scaling & Transposition Matrices -/

private def matUnit (K : CharNeTwoField) {m k : Nat} (p : Fin m) (q : Fin k) : Mat K m k :=
  fun i j => if i.val = p.val ∧ j.val = q.val then K.one else K.zero

private theorem matMul_id_left (K : CharNeTwoField) {m k : Nat} (M : Mat K m k) :
    matMul K (matId K m) M = M := by
  funext i j
  dsimp only [matMul, matId]
  rw [sumFin_single K i]
  · simp only [↓reduceIte, K.one_mul]
  · intro t ht
    have hne : ¬ (i.val = t.val) := fun h => ht h.symm
    simp only [hne, ↓reduceIte, zero_mul]

private theorem matMul_id_right (K : CharNeTwoField) {m k : Nat} (M : Mat K m k) :
    matMul K M (matId K k) = M := by
  funext i j
  dsimp only [matMul, matId]
  rw [sumFin_single K j]
  · simp only [↓reduceIte, mul_one]
  · intro t ht
    simp only [ht, ↓reduceIte, mul_zero]

private def diagScale (K : CharNeTwoField) (r : Nat) (p : Fin r) (α : K.Carrier) : Mat K r r :=
  fun i j => if i.val = j.val then (if i.val = p.val then α else K.one) else K.zero

private theorem matMul_diagScale_left (K : CharNeTwoField) {m k : Nat}
    (p : Fin m) (α : K.Carrier) (M : Mat K m k) (i : Fin m) (j : Fin k) :
    matMul K (diagScale K m p α) M i j =
      if i.val = p.val then K.mul α (M i j) else M i j := by
  dsimp only [matMul, diagScale]
  rw [sumFin_single K i]
  · simp only [↓reduceIte]
    split
    · rfl
    · exact K.one_mul (M i j)
  · intro t ht
    have hne : ¬ (i.val = t.val) := fun h => ht h.symm
    simp only [hne, ↓reduceIte, zero_mul]

private theorem matMul_diagScale_right (K : CharNeTwoField) {m k : Nat}
    (q : Fin k) (α : K.Carrier) (M : Mat K m k) (i : Fin m) (j : Fin k) :
    matMul K M (diagScale K k q α) i j =
      if j.val = q.val then K.mul (M i j) α else M i j := by
  dsimp only [matMul, diagScale]
  rw [sumFin_single K j]
  · simp only [↓reduceIte]
    split
    · rfl
    · exact mul_one K (M i j)
  · intro t ht
    simp only [ht, ↓reduceIte, mul_zero]

private theorem diagScale_mul_inv (K : CharNeTwoField) {r : Nat} (p : Fin r)
    (α : K.Carrier) (hα : α ≠ K.zero) :
    matMul K (diagScale K r p α) (diagScale K r p (K.inv α)) = matId K r := by
  funext i j
  rw [matMul_diagScale_left]
  dsimp only [diagScale, matId]
  split
  · split
    · exact K.mul_inv_cancel α hα
    · exact mul_zero K α
  · split
    · rfl
    · rfl

private theorem diagScale_inv_mul (K : CharNeTwoField) {r : Nat} (p : Fin r)
    (α : K.Carrier) (hα : α ≠ K.zero) :
    matMul K (diagScale K r p (K.inv α)) (diagScale K r p α) = matId K r := by
  funext i j
  rw [matMul_diagScale_left]
  dsimp only [diagScale, matId]
  split
  · split
    · rw [K.mul_comm]; exact K.mul_inv_cancel α hα
    · exact mul_zero K (K.inv α)
  · split
    · rfl
    · rfl

private def swapFin {r : Nat} (p1 p2 i : Fin r) : Fin r :=
  if i.val = p1.val then p2 else if i.val = p2.val then p1 else i

private theorem swapFin_involutive {r : Nat} (p1 p2 i : Fin r) :
    swapFin p1 p2 (swapFin p1 p2 i) = i := by
  dsimp only [swapFin]
  split
  · rename_i h1
    split
    · rename_i h2
      exact Fin.ext (h2.trans h1.symm)
    · simp only [↓reduceIte]
      exact Fin.ext h1.symm
  · rename_i h1
    split
    · rename_i h2
      simp only [↓reduceIte]
      exact Fin.ext h2.symm
    · rfl

private theorem swapFin_eq_iff {r : Nat} (p1 p2 i j : Fin r) :
    (swapFin p1 p2 i).val = j.val ↔ i.val = (swapFin p1 p2 j).val := by
  constructor
  · intro h
    have heq : swapFin p1 p2 i = j := Fin.ext h
    have h2 := congrArg (fun x => (swapFin p1 p2 x).val) heq
    rw [swapFin_involutive] at h2
    exact h2
  · intro h
    have heq : i = swapFin p1 p2 j := Fin.ext h
    have h2 := congrArg (fun x => (swapFin p1 p2 x).val) heq
    rw [swapFin_involutive] at h2
    exact h2

private def swapMat (K : CharNeTwoField) (r : Nat) (p1 p2 : Fin r) : Mat K r r :=
  fun i j => if j.val = (swapFin p1 p2 i).val then K.one else K.zero

private theorem matMul_swapMat_left (K : CharNeTwoField) {m k : Nat}
    (p1 p2 : Fin m) (M : Mat K m k) (i : Fin m) (j : Fin k) :
    matMul K (swapMat K m p1 p2) M i j = M (swapFin p1 p2 i) j := by
  dsimp only [matMul, swapMat]
  rw [sumFin_single K (swapFin p1 p2 i)]
  · simp only [↓reduceIte, K.one_mul]
  · intro t ht
    simp only [ht, ↓reduceIte, zero_mul]

private theorem matMul_swapMat_right (K : CharNeTwoField) {m k : Nat}
    (q1 q2 : Fin k) (M : Mat K m k) (i : Fin m) (j : Fin k) :
    matMul K M (swapMat K k q1 q2) i j = M i (swapFin q1 q2 j) := by
  dsimp only [matMul, swapMat]
  rw [sumFin_single K (swapFin q1 q2 j)]
  · have heq : j.val = (swapFin q1 q2 (swapFin q1 q2 j)).val := by
      rw [swapFin_involutive]
    simp only [heq, ↓reduceIte, mul_one]
  · intro t ht
    have hne : ¬ (j.val = (swapFin q1 q2 t).val) := by
      intro h
      exact ht ((swapFin_eq_iff q1 q2 t j).mp h.symm)
    simp only [hne, ↓reduceIte, mul_zero]

private theorem swapMat_mul_self (K : CharNeTwoField) {r : Nat} (p1 p2 : Fin r) :
    matMul K (swapMat K r p1 p2) (swapMat K r p1 p2) = matId K r := by
  funext i j
  rw [matMul_swapMat_left]
  dsimp only [swapMat, matId]
  rw [swapFin_involutive]
  by_cases hij : i.val = j.val
  · simp only [hij, ↓reduceIte]
  · have hji : ¬ (j.val = i.val) := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte]

/-! ## Section 3: Matrix Unit Basis Decomposition -/

private def matSumRow (K : CharNeTwoField) {m k : Nat} (M : Mat K m k) (p : Fin m) :
    (c : Nat) → c ≤ k → Mat K m k
  | 0, _ => matZero K m k
  | c + 1, hc =>
    matAdd K (matSumRow K M p c (Nat.le_of_succ_le hc))
      (matSmul K (M p ⟨c, hc⟩) (matUnit K p ⟨c, hc⟩))

private theorem matSumRow_apply (K : CharNeTwoField) {m k : Nat} (M : Mat K m k) (p : Fin m)
    (c : Nat) (hc : c ≤ k) (i : Fin m) (j : Fin k) :
    matSumRow K M p c hc i j =
      if i.val = p.val ∧ j.val < c then M p j else K.zero := by
  induction c with
  | zero =>
    dsimp only [matSumRow, matZero]
    have hlt : ¬ (i.val = p.val ∧ j.val < 0) := by omega
    simp only [hlt, ↓reduceIte]
  | succ c ih =>
    dsimp only [matSumRow, matAdd, matSmul, matUnit]
    rw [ih (Nat.le_of_succ_le hc)]
    by_cases hip : i.val = p.val
    · by_cases hjc : j.val < c
      · have hlt1 : i.val = p.val ∧ j.val < c := ⟨hip, hjc⟩
        have hlt2 : i.val = p.val ∧ j.val < c + 1 := ⟨hip, by omega⟩
        have hnot : ¬ (i.val = p.val ∧ j.val = c) := by omega
        rw [if_pos hlt1, if_neg hnot, if_pos hlt2, mul_zero, add_zero]
      · by_cases hjeq : j.val = c
        · have hnot1 : ¬ (i.val = p.val ∧ j.val < c) := fun h => hjc h.2
          have hcond : i.val = p.val ∧ j.val = c := ⟨hip, hjeq⟩
          have hlt2 : i.val = p.val ∧ j.val < c + 1 := ⟨hip, by omega⟩
          rw [if_neg hnot1, if_pos hcond, if_pos hlt2, mul_one, K.zero_add]
          have hfin : (⟨c, hc⟩ : Fin k) = j := Fin.ext hjeq.symm
          rw [hfin]
        · have hnot1 : ¬ (i.val = p.val ∧ j.val < c) := fun h => hjc h.2
          have hnot2 : ¬ (i.val = p.val ∧ j.val = c) := fun h => hjeq h.2
          have hnot3 : ¬ (i.val = p.val ∧ j.val < c + 1) := by omega
          rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, mul_zero, K.zero_add]
    · have hnot1 : ¬ (i.val = p.val ∧ j.val < c) := fun h => hip h.1
      have hnot2 : ¬ (i.val = p.val ∧ j.val = c) := fun h => hip h.1
      have hnot3 : ¬ (i.val = p.val ∧ j.val < c + 1) := fun h => hip h.1
      rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, mul_zero, K.zero_add]

private def matSumAll (K : CharNeTwoField) {m k : Nat} (M : Mat K m k) :
    (r : Nat) → r ≤ m → Mat K m k
  | 0, _ => matZero K m k
  | r + 1, hr =>
    matAdd K (matSumAll K M r (Nat.le_of_succ_le hr))
      (matSumRow K M ⟨r, hr⟩ k (Nat.le_refl k))

private theorem matSumAll_apply (K : CharNeTwoField) {m k : Nat} (M : Mat K m k)
    (r : Nat) (hr : r ≤ m) (i : Fin m) (j : Fin k) :
    matSumAll K M r hr i j =
      if i.val < r then M i j else K.zero := by
  induction r with
  | zero =>
    dsimp only [matSumAll, matZero]
    have hlt : ¬ (i.val < 0) := by omega
    simp only [hlt, ↓reduceIte]
  | succ r ih =>
    dsimp only [matSumAll, matAdd]
    rw [ih (Nat.le_of_succ_le hr), matSumRow_apply]
    by_cases hir : i.val < r
    · have hine : ¬ (i.val = r ∧ j.val < k) := by omega
      have hir1 : i.val < r + 1 := by omega
      simp only [hir, hine, hir1, ↓reduceIte, add_zero]
    · by_cases hieq : i.val = r
      · have hcond : i.val = r ∧ j.val < k := ⟨hieq, j.isLt⟩
        have hir1 : i.val < r + 1 := by omega
        rw [if_neg hir, if_pos hcond, if_pos hir1, K.zero_add]
        have hfin : (⟨r, hr⟩ : Fin m) = i := Fin.ext hieq.symm
        rw [hfin]
      · have hnot1 : ¬ (i.val = r ∧ j.val < k) := fun h => hieq h.1
        have hnot2 : ¬ (i.val < r + 1) := by omega
        simp only [hir, hnot1, hnot2, ↓reduceIte, K.zero_add]

private theorem matSumAll_eq (K : CharNeTwoField) {m k : Nat} (M : Mat K m k) :
    matSumAll K M m (Nat.le_refl m) = M := by
  funext i j
  rw [matSumAll_apply]
  simp only [i.isLt, ↓reduceIte]

private theorem linear_map_zero (K : CharNeTwoField) {m k : Nat}
    {Φ : Mat K m k → Mat K m k} (hlin : IsLinearMap K Φ) :
    Φ (matZero K m k) = matZero K m k := by
  have hz : matZero K m k = matSmul K K.zero (matZero K m k) := by
    funext i j; dsimp only [matZero, matSmul]; exact (zero_mul K K.zero).symm
  calc Φ (matZero K m k)
      = Φ (matSmul K K.zero (matZero K m k)) := by rw [← hz]
    _ = matSmul K K.zero (Φ (matZero K m k)) := hlin.2 K.zero (matZero K m k)
    _ = matZero K m k := by funext i j; dsimp only [matSmul, matZero]; exact zero_mul K _

private theorem linear_eq_smul_of_units (K : CharNeTwoField) {m k : Nat}
    {Φ : Mat K m k → Mat K m k} (hlin : IsLinearMap K Φ) (c : K.Carrier)
    (hunits : ∀ (p : Fin m) (q : Fin k), Φ (matUnit K p q) = matSmul K c (matUnit K p q))
    (M : Mat K m k) : Φ M = matSmul K c M := by
  have hsmul_add : ∀ A B : Mat K m k,
      matAdd K (matSmul K c A) (matSmul K c B) = matSmul K c (matAdd K A B) := by
    intro A B; funext i j; dsimp only [matAdd, matSmul]; exact (K.left_distrib c _ _).symm
  have hsmul_zero : matZero K m k = matSmul K c (matZero K m k) := by
    funext i j; dsimp only [matZero, matSmul]; exact (mul_zero K c).symm
  have hrow : ∀ (p : Fin m) (col : Nat) (hcol : col ≤ k),
      Φ (matSumRow K M p col hcol) = matSmul K c (matSumRow K M p col hcol) := by
    intro p col hcol
    induction col with
    | zero =>
      dsimp only [matSumRow]
      rw [linear_map_zero K hlin, ← hsmul_zero]
    | succ col ih =>
      dsimp only [matSumRow]
      rw [hlin.1, ih (Nat.le_of_succ_le hcol), hlin.2, hunits]
      have hcomm : matSmul K (M p ⟨col, hcol⟩) (matSmul K c (matUnit K p ⟨col, hcol⟩)) =
          matSmul K c (matSmul K (M p ⟨col, hcol⟩) (matUnit K p ⟨col, hcol⟩)) := by
        funext i j; dsimp only [matSmul]
        rw [← K.mul_assoc, K.mul_comm (M p ⟨col, hcol⟩) c, K.mul_assoc]
      rw [hcomm, hsmul_add]
  have hall : ∀ (row : Nat) (hrow_le : row ≤ m),
      Φ (matSumAll K M row hrow_le) = matSmul K c (matSumAll K M row hrow_le) := by
    intro row hrow_le
    induction row with
    | zero =>
      dsimp only [matSumAll]
      rw [linear_map_zero K hlin, ← hsmul_zero]
    | succ row ih =>
      dsimp only [matSumAll]
      rw [hlin.1, ih (Nat.le_of_succ_le hrow_le), hrow, hsmul_add]
  have hM := hall m (Nat.le_refl m)
  rw [matSumAll_eq] at hM
  exact hM

private theorem subspace_all_of_units (K : CharNeTwoField) {m k : Nat}
    {W : Mat K m k → Prop} (hW : IsInvariantSubspace K W)
    (hunits : ∀ (p : Fin m) (q : Fin k), W (matUnit K p q))
    (M : Mat K m k) : W M := by
  have hrow : ∀ (p : Fin m) (col : Nat) (hcol : col ≤ k), W (matSumRow K M p col hcol) := by
    intro p col hcol
    induction col with
    | zero => exact hW.1
    | succ col ih =>
      dsimp only [matSumRow]
      exact hW.2.1 _ _ (ih (Nat.le_of_succ_le hcol)) (hW.2.2.1 _ _ (hunits p ⟨col, hcol⟩))
  have hall : ∀ (row : Nat) (hrow_le : row ≤ m), W (matSumAll K M row hrow_le) := by
    intro row hrow_le
    induction row with
    | zero => exact hW.1
    | succ row ih =>
      dsimp only [matSumAll]
      exact hW.2.1 _ _ (ih (Nat.le_of_succ_le hrow_le)) (hrow ⟨row, hrow_le⟩ k (Nat.le_refl k))
  have hM := hall m (Nat.le_refl m)
  rw [matSumAll_eq] at hM
  exact hM

/-! ## Section 4: Part 1 — Simplicity, Indecomposability & Irreducibility of `M_{m × k}(K)` -/

private theorem levi_left (K : CharNeTwoField) {m k : Nat}
    {Φ : Mat K m k → Mat K m k} (hlevi : IsLeviEquivariant K Φ)
    (D Dinv : Mat K m m) (h1 : matMul K D Dinv = matId K m) (h2 : matMul K Dinv D = matId K m)
    (M : Mat K m k) : Φ (matMul K D M) = matMul K D (Φ M) := by
  have h := hlevi D Dinv (matId K k) (matId K k) h1 h2
    (matMul_id_left K (matId K k)) (matMul_id_left K (matId K k)) M
  rw [matMul_id_right, matMul_id_right] at h
  exact h

private theorem levi_right (K : CharNeTwoField) {m k : Nat}
    {Φ : Mat K m k → Mat K m k} (hlevi : IsLeviEquivariant K Φ)
    (A Ainv : Mat K k k) (h1 : matMul K A Ainv = matId K k) (h2 : matMul K Ainv A = matId K k)
    (M : Mat K m k) : Φ (matMul K M Ainv) = matMul K (Φ M) Ainv := by
  have h := hlevi (matId K m) (matId K m) A Ainv
    (matMul_id_left K (matId K m)) (matMul_id_left K (matId K m)) h1 h2 M
  rw [matMul_id_left, matMul_id_left] at h
  exact h

private theorem diagScale_left_unit (K : CharNeTwoField) {m k : Nat}
    (p : Fin m) (q : Fin k) (α : K.Carrier) :
    matMul K (diagScale K m p α) (matUnit K p q) = matSmul K α (matUnit K p q) := by
  funext i j
  rw [matMul_diagScale_left]
  dsimp only [matUnit, matSmul]
  split
  · rfl
  · rename_i hip
    have hnot : ¬ (i.val = p.val ∧ j.val = q.val) := fun h => hip h.1
    simp only [hnot, ↓reduceIte, mul_zero]

private theorem diagScale_right_unit (K : CharNeTwoField) {m k : Nat}
    (p : Fin m) (q : Fin k) (α : K.Carrier) :
    matMul K (matUnit K p q) (diagScale K k q α) = matSmul K α (matUnit K p q) := by
  funext i j
  rw [matMul_diagScale_right]
  dsimp only [matUnit, matSmul]
  split
  · rw [K.mul_comm]
  · rename_i hjq
    have hnot : ¬ (i.val = p.val ∧ j.val = q.val) := fun h => hjq h.2
    simp only [hnot, ↓reduceIte, mul_zero]

private theorem swapMat_left_unit (K : CharNeTwoField) {m k : Nat}
    (p1 p2 : Fin m) (q : Fin k) :
    matMul K (swapMat K m p1 p2) (matUnit K p1 q) = matUnit K p2 q := by
  funext i j
  rw [matMul_swapMat_left]
  dsimp only [matUnit]
  have hiff : (swapFin p1 p2 i).val = p1.val ↔ i.val = p2.val := by
    have h := swapFin_eq_iff p1 p2 i p1
    have hs : swapFin p1 p2 p1 = p2 := by dsimp only [swapFin]; simp only [↓reduceIte]
    rw [hs] at h
    exact h
  by_cases h : i.val = p2.val ∧ j.val = q.val
  · have h' : (swapFin p1 p2 i).val = p1.val ∧ j.val = q.val := ⟨hiff.mpr h.1, h.2⟩
    rw [if_pos h', if_pos h]
  · have h' : ¬ ((swapFin p1 p2 i).val = p1.val ∧ j.val = q.val) :=
      fun hc => h ⟨hiff.mp hc.1, hc.2⟩
    rw [if_neg h', if_neg h]

private theorem swapMat_right_unit (K : CharNeTwoField) {m k : Nat}
    (p : Fin m) (q1 q2 : Fin k) :
    matMul K (matUnit K p q1) (swapMat K k q1 q2) = matUnit K p q2 := by
  funext i j
  rw [matMul_swapMat_right]
  dsimp only [matUnit]
  have hiff : (swapFin q1 q2 j).val = q1.val ↔ j.val = q2.val := by
    have h := swapFin_eq_iff q1 q2 j q1
    have hs : swapFin q1 q2 q1 = q2 := by dsimp only [swapFin]; simp only [↓reduceIte]
    rw [hs] at h
    exact h
  by_cases h : i.val = p.val ∧ j.val = q2.val
  · have h' : i.val = p.val ∧ (swapFin q1 q2 j).val = q1.val := ⟨h.1, hiff.mpr h.2⟩
    rw [if_pos h', if_pos h]
  · have h' : ¬ (i.val = p.val ∧ (swapFin q1 q2 j).val = q1.val) :=
      fun hc => h ⟨hc.1, hiff.mp hc.2⟩
    rw [if_neg h', if_neg h]

private theorem phi_unit_is_scalar (K : CharNeTwoField) {m k : Nat}
    {Φ : Mat K m k → Mat K m k} (hlin : IsLinearMap K Φ) (hlevi : IsLeviEquivariant K Φ)
    (p : Fin m) (q : Fin k) :
    Φ (matUnit K p q) = matSmul K (Φ (matUnit K p q) p q) (matUnit K p q) := by
  let two := K.add K.one K.one
  have htwo : two ≠ K.zero := K.two_ne_zero
  have hleft := levi_left K hlevi (diagScale K m p two) (diagScale K m p (K.inv two))
    (diagScale_mul_inv K p two htwo) (diagScale_inv_mul K p two htwo) (matUnit K p q)
  rw [diagScale_left_unit, hlin.2] at hleft
  have hright := levi_right K hlevi (diagScale K k q (K.inv two)) (diagScale K k q two)
    (diagScale_inv_mul K q two htwo) (diagScale_mul_inv K q two htwo) (matUnit K p q)
  rw [diagScale_right_unit, hlin.2] at hright
  funext i j
  dsimp only [matSmul, matUnit]
  by_cases hip : i.val = p.val
  · by_cases hjq : j.val = q.val
    · have hcond : i.val = p.val ∧ j.val = q.val := ⟨hip, hjq⟩
      rw [if_pos hcond, mul_one]
      have hi : i = p := Fin.ext hip
      have hj : j = q := Fin.ext hjq
      rw [hi, hj]
    · have hnot : ¬ (i.val = p.val ∧ j.val = q.val) := fun h => hjq h.2
      simp only [hnot, ↓reduceIte, mul_zero]
      have hrij := congrFun (congrFun hright i) j
      rw [matMul_diagScale_right] at hrij
      simp only [hjq, ↓reduceIte, matSmul] at hrij
      exact mul_two_eq_self_imp_zero K hrij
  · have hnot : ¬ (i.val = p.val ∧ j.val = q.val) := fun h => hip h.1
    simp only [hnot, ↓reduceIte, mul_zero]
    have hlij := congrFun (congrFun hleft i) j
    rw [matMul_diagScale_left] at hlij
    simp only [hip, ↓reduceIte, matSmul] at hlij
    exact mul_two_eq_self_imp_zero K hlij

private theorem phi_unit_coeff_eq (K : CharNeTwoField) {m k : Nat}
    {Φ : Mat K m k → Mat K m k} (hlevi : IsLeviEquivariant K Φ)
    (p0 p : Fin m) (q0 q : Fin k) :
    Φ (matUnit K p q) p q = Φ (matUnit K p0 q0) p0 q0 := by
  have hrow := levi_left K hlevi (swapMat K m p0 p) (swapMat K m p0 p)
    (swapMat_mul_self K p0 p) (swapMat_mul_self K p0 p) (matUnit K p0 q0)
  rw [swapMat_left_unit] at hrow
  have hrow_pq := congrFun (congrFun hrow p) q0
  rw [matMul_swapMat_left] at hrow_pq
  have hsp : swapFin p0 p p = p0 := by
    dsimp only [swapFin]
    by_cases h : p.val = p0.val
    · simp only [h, ↓reduceIte]; exact Fin.ext h
    · simp only [h, ↓reduceIte]
  rw [hsp] at hrow_pq
  have hcol := levi_right K hlevi (swapMat K k q0 q) (swapMat K k q0 q)
    (swapMat_mul_self K q0 q) (swapMat_mul_self K q0 q) (matUnit K p q0)
  rw [swapMat_right_unit] at hcol
  have hcol_pq := congrFun (congrFun hcol p) q
  rw [matMul_swapMat_right] at hcol_pq
  have hsq : swapFin q0 q q = q0 := by
    dsimp only [swapFin]
    by_cases h : q.val = q0.val
    · simp only [h, ↓reduceIte]; exact Fin.ext h
    · simp only [h, ↓reduceIte]
  rw [hsq] at hcol_pq
  exact hcol_pq.trans hrow_pq

private theorem schur_simplicity (K : CharNeTwoField) {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (Φ : Mat K m k → Mat K m k) (hlin : IsLinearMap K Φ) (hlevi : IsLeviEquivariant K Φ) :
    ∃ c : K.Carrier, (∀ M, Φ M = matSmul K c M) ∧
      (∀ c' : K.Carrier, (∀ M, Φ M = matSmul K c' M) → c' = c) := by
  let p0 : Fin m := ⟨0, by omega⟩
  let q0 : Fin k := ⟨0, by omega⟩
  let c := Φ (matUnit K p0 q0) p0 q0
  have hunits : ∀ (p : Fin m) (q : Fin k), Φ (matUnit K p q) = matSmul K c (matUnit K p q) := by
    intro p q
    rw [phi_unit_is_scalar K hlin hlevi p q, phi_unit_coeff_eq K hlevi p0 p q0 q]
  have hall : ∀ M, Φ M = matSmul K c M := linear_eq_smul_of_units K hlin c hunits
  refine ⟨c, hall, ?_⟩
  intro c' hc'
  have h1 := congrFun (congrFun (hc' (matUnit K p0 q0)) p0) q0
  dsimp only [matSmul, matUnit] at h1
  simp only [and_self, ↓reduceIte, mul_one] at h1
  exact h1.symm

private theorem levi_idempotent_dichotomy (K : CharNeTwoField) {m k : Nat}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (Φ : Mat K m k → Mat K m k)
    (hlin : IsLinearMap K Φ) (hlevi : IsLeviEquivariant K Φ)
    (hidem : ∀ M, Φ (Φ M) = Φ M) :
    (∀ M, Φ M = matZero K m k) ∨ (∀ M, Φ M = M) := by
  rcases schur_simplicity K hm hk Φ hlin hlevi with ⟨c, hc, _⟩
  let p0 : Fin m := ⟨0, by omega⟩
  let q0 : Fin k := ⟨0, by omega⟩
  have hid := congrFun (congrFun (hidem (matUnit K p0 q0)) p0) q0
  rw [hc, hc] at hid
  dsimp only [matSmul, matUnit] at hid
  simp only [and_self, ↓reduceIte, mul_one] at hid
  rcases idempotent_zero_or_one K hid with hc0 | hc1
  · left
    intro M
    rw [hc M, hc0]
    funext i j; dsimp only [matSmul, matZero]; exact zero_mul K _
  · right
    intro M
    rw [hc M, hc1]
    funext i j; dsimp only [matSmul]; exact K.one_mul _

private theorem exists_of_not_forall_fin {n : Nat} (P : Fin n → Prop) [DecidablePred P]
    (h : ¬ ∀ i : Fin n, P i) : ∃ i : Fin n, ¬ P i := by
  induction n with
  | zero =>
    exfalso
    exact h (fun i => Fin.elim0 i)
  | succ r ih =>
    if hr : P ⟨r, Nat.lt_succ_self r⟩ then
      have hprev : ¬ ∀ i : Fin r, P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
        intro hall
        apply h
        intro i
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
        · exact hall ⟨i.val, hlt⟩
        · have hi : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext heq
          rw [hi]
          exact hr
      let ⟨i, hi⟩ := ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    else
      exact ⟨⟨r, Nat.lt_succ_self r⟩, hr⟩

private theorem exists_nonzero_entry (K : CharNeTwoField) {m k : Nat} (M : Mat K m k)
    (hne : M ≠ matZero K m k) : ∃ (p : Fin m) (q : Fin k), M p q ≠ K.zero := by
  let _ := K.decEq
  have hnot_all : ¬ ∀ (p : Fin m), ∀ (q : Fin k), M p q = K.zero := by
    intro hall
    apply hne
    funext p q
    exact hall p q
  have _ : ∀ p : Fin m, Decidable (∀ q : Fin k, M p q = K.zero) := fun p =>
    Nat.decidableBallLT k (fun q hq => M p ⟨q, hq⟩ = K.zero) |> fun inst =>
      match inst with
      | isTrue h => isTrue (fun q => h q.val q.isLt)
      | isFalse h => isFalse (fun hall => h (fun q hq => hall ⟨q, hq⟩))
  rcases exists_of_not_forall_fin (fun p : Fin m => ∀ q : Fin k, M p q = K.zero) hnot_all with ⟨p, hp⟩
  rcases exists_of_not_forall_fin (fun q : Fin k => M p q = K.zero) hp with ⟨q, hq⟩
  exact ⟨p, q, hq⟩

private theorem subspace_left (K : CharNeTwoField) {m k : Nat}
    {W : Mat K m k → Prop} (hW : IsInvariantSubspace K W)
    (D Dinv : Mat K m m) (h1 : matMul K D Dinv = matId K m) (h2 : matMul K Dinv D = matId K m)
    {M : Mat K m k} (hM : W M) : W (matMul K D M) := by
  have h := hW.2.2.2 D Dinv (matId K k) (matId K k) h1 h2
    (matMul_id_left K (matId K k)) (matMul_id_left K (matId K k)) M hM
  rw [matMul_id_right] at h
  exact h

private theorem subspace_right (K : CharNeTwoField) {m k : Nat}
    {W : Mat K m k → Prop} (hW : IsInvariantSubspace K W)
    (A Ainv : Mat K k k) (h1 : matMul K A Ainv = matId K k) (h2 : matMul K Ainv A = matId K k)
    {M : Mat K m k} (hM : W M) : W (matMul K M Ainv) := by
  have h := hW.2.2.2 (matId K m) (matId K m) A Ainv
    (matMul_id_left K (matId K m)) (matMul_id_left K (matId K m)) h1 h2 M hM
  rw [matMul_id_left] at h
  exact h

private theorem subspace_irreducible (K : CharNeTwoField) {m k : Nat}
    (W : Mat K m k → Prop) (hW : IsInvariantSubspace K W)
    (hnonz : ∃ M, W M ∧ M ≠ matZero K m k) : ∀ N, W N := by
  rcases hnonz with ⟨M, hWM, hMne⟩
  rcases exists_nonzero_entry K M hMne with ⟨p0, q0, hnz⟩
  let two := K.add K.one K.one
  have htwo : two ≠ K.zero := K.two_ne_zero
  -- Project M onto row p0: M1 = (D_{p0}(2) * M) + (-1) * M
  let M1 := matAdd K (matMul K (diagScale K m p0 two) M) (matSmul K (K.neg K.one) M)
  have hWM1 : W M1 :=
    hW.2.1 _ _
      (subspace_left K hW (diagScale K m p0 two) (diagScale K m p0 (K.inv two))
        (diagScale_mul_inv K p0 two htwo) (diagScale_inv_mul K p0 two htwo) hWM)
      (hW.2.2.1 (K.neg K.one) M hWM)
  have hM1_eq : ∀ (i : Fin m) (j : Fin k), M1 i j = if i.val = p0.val then M i j else K.zero := by
    intro i j
    dsimp only [M1, matAdd, matSmul]
    rw [matMul_diagScale_left, mul_neg_one]
    split
    · dsimp only [two]
      rw [right_distrib, K.one_mul, K.add_assoc, K.add_neg, add_zero]
    · exact K.add_neg (M i j)
  -- Project M1 onto column q0: M2 = (M1 * D_{q0}(2)) + (-1) * M1 = (M p0 q0) • E_{p0, q0}
  let M2 := matAdd K (matMul K M1 (diagScale K k q0 two)) (matSmul K (K.neg K.one) M1)
  have hWM2 : W M2 :=
    hW.2.1 _ _
      (subspace_right K hW (diagScale K k q0 (K.inv two)) (diagScale K k q0 two)
        (diagScale_inv_mul K q0 two htwo) (diagScale_mul_inv K q0 two htwo) hWM1)
      (hW.2.2.1 (K.neg K.one) M1 hWM1)
  have hM2_eq : M2 = matSmul K (M p0 q0) (matUnit K p0 q0) := by
    funext i j
    dsimp only [M2, matAdd, matSmul, matUnit]
    rw [matMul_diagScale_right, mul_neg_one]
    by_cases hjq : j.val = q0.val
    · rw [if_pos hjq]
      dsimp only [two]
      rw [K.left_distrib, mul_one, K.add_assoc, K.add_neg, add_zero, hM1_eq]
      by_cases hip : i.val = p0.val
      · have hcond : i.val = p0.val ∧ j.val = q0.val := ⟨hip, hjq⟩
        rw [if_pos hip, if_pos hcond, mul_one]
        have hi : i = p0 := Fin.ext hip
        have hj : j = q0 := Fin.ext hjq
        rw [hi, hj]
      · have hnot : ¬ (i.val = p0.val ∧ j.val = q0.val) := fun h => hip h.1
        rw [if_neg hip, if_neg hnot, mul_zero]
    · have hnot : ¬ (i.val = p0.val ∧ j.val = q0.val) := fun h => hjq h.2
      rw [if_neg hjq, if_neg hnot, mul_zero]
      exact K.add_neg (M1 i j)
  -- Scale by (M p0 q0)⁻¹ to obtain E_{p0, q0} ∈ W
  have hW_u0 : W (matUnit K p0 q0) := by
    have hsc : W (matSmul K (K.inv (M p0 q0)) M2) := hW.2.2.1 (K.inv (M p0 q0)) M2 hWM2
    have heq : matSmul K (K.inv (M p0 q0)) M2 = matUnit K p0 q0 := by
      rw [hM2_eq]
      funext i j
      dsimp only [matSmul]
      rw [← K.mul_assoc, K.mul_comm (K.inv (M p0 q0)), K.mul_inv_cancel (M p0 q0) hnz, K.one_mul]
    rw [heq] at hsc
    exact hsc
  -- Transport E_{p0, q0} to every E_{p, q} via row and column transpositions
  have hunits : ∀ (p : Fin m) (q : Fin k), W (matUnit K p q) := by
    intro p q
    have h1 : W (matUnit K p q0) := by
      have h := subspace_left K hW (swapMat K m p0 p) (swapMat K m p0 p)
        (swapMat_mul_self K p0 p) (swapMat_mul_self K p0 p) hW_u0
      rw [swapMat_left_unit] at h
      exact h
    have h2 := subspace_right K hW (swapMat K k q0 q) (swapMat K k q0 q)
      (swapMat_mul_self K q0 q) (swapMat_mul_self K q0 q) h1
    rw [swapMat_right_unit] at h2
    exact h2
  exact subspace_all_of_units K hW hunits

/-! ## Section 5: Parts 2, 3 & 4 — Plücker Invariants, Chern-Class Analysis & `F_3` Witness -/

private theorem chern_p2_no_split (a b : Int) : ¬ (a + b = 3 ∧ a * b = 3) := by
  intro ⟨hsum, hprod⟩
  have hb : b = 3 - a := by omega
  rw [hb] at hprod
  have hquad : (2 * a - 3) * (2 * a - 3) = -3 := by
    have h1 : (2 * a - 3) * (2 * a - 3) = 4 * (a * a) - 12 * a + 9 := by
      have e1 : (2 * a - 3) * (2 * a - 3) = 2 * a * (2 * a - 3) - 3 * (2 * a - 3) :=
        Int.sub_mul (2 * a) 3 (2 * a - 3)
      have e2 : 2 * a * (2 * a - 3) = 2 * a * (2 * a) - 2 * a * 3 :=
        Int.mul_sub (2 * a) (2 * a) 3
      have e3 : 3 * (2 * a - 3) = 3 * (2 * a) - 3 * 3 := Int.mul_sub 3 (2 * a) 3
      have e4 : 2 * a * (2 * a) = 4 * (a * a) := by
        calc 2 * a * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
          _ = 2 * (2 * a * a) := by rw [Int.mul_comm a (2 * a)]
          _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
          _ = (2 * 2) * (a * a) := (Int.mul_assoc 2 2 (a * a)).symm
          _ = 4 * (a * a) := rfl
      omega
    have h2 : a * (3 - a) = a * 3 - a * a := Int.mul_sub a 3 a
    omega
  have hnonneg : 0 ≤ (2 * a - 3) * (2 * a - 3) := by
    by_cases h : 0 ≤ 2 * a - 3
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -(2 * a - 3) := by omega
      have hsq : (-(2 * a - 3)) * (-(2 * a - 3)) = (2 * a - 3) * (2 * a - 3) := Int.neg_mul_neg _ _
      rw [← hsq]
      exact Int.mul_nonneg hneg hneg
  omega

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by omega)⟩
private def f3Inv (a : Fin 3) : Fin 3 := a

private def f3Field : CharNeTwoField where
  Carrier := Fin 3
  decEq := inferInstance
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := f3Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  two_ne_zero := by decide
  mul_inv_cancel := by decide

/-! ## Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_415372.main := by
  refine ⟨?_, ?_, ?_, ⟨f3Field, trivial⟩⟩
  · intro K m k hm hk
    refine ⟨schur_simplicity K hm hk, levi_idempotent_dichotomy K hm hk,
      subspace_irreducible K, ?_⟩
    intro ⟨W, hW, hnonz, ⟨N, hnotW⟩⟩
    exact hnotW (subspace_irreducible K W hW hnonz N)
  · intro k n hk hkn
    refine ⟨?_, ?_, ?_⟩
    · unfold grassmannRank
      have hnk : 1 ≤ n - k := by omega
      exact Nat.mul_le_mul hk hnk
    · unfold grassmannDeg
      omega
    · unfold grassmannRank
      have hsub : n - (n - k) = k := by omega
      rw [hsub, Nat.mul_comm]
  · exact ⟨chern_p2_no_split, ⟨2, 2, 2, by omega, by omega, by omega⟩⟩
