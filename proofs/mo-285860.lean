import OMAStatements.S_mo_285860

namespace OMA.P_mo_285860

open OMA.S_mo_285860

private lemma tensorAct_matUnit {n : ℕ} {k : Type} [Field k]
    (a b c d : Fin n) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    tensorAct (matUnit k a b) (matUnit k c d) T p =
      if p.1 = a ∧ p.2 = c then T (b, d) else 0 := by
  simp only [tensorAct, matUnit]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single d]
    · by_cases h1 : p.1 = a
      · by_cases h2 : p.2 = c
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    · intro q _ hq
      simp [hq]
    · intro hd
      exact False.elim (hd (Finset.mem_univ d))
  · intro l _ hl
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hl]
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))

private lemma glSplitCasimir_eq_swap (n : ℕ) (k : Type) [Field k] :
    glSplitCasimir n k = swapOp2 n k := by
  funext T p
  simp only [glSplitCasimir, swapOp2, tensorAct_matUnit]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hp2
      exact False.elim (hp2 (Finset.mem_univ p.2))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm ha]
  · intro hp1
    exact False.elim (hp1 (Finset.mem_univ p.1))

private lemma slSplitCasimir_eq (n : ℕ) (k : Type) [Field k] :
    slSplitCasimir n k = op2Sub (swapOp2 n k) (op2Smul ((n : k)⁻¹) (idOp2 n k)) := by
  simp only [slSplitCasimir, glSplitCasimir_eq_swap]

private lemma matMul_matUnit {n : ℕ} {k : Type} [Field k] (a b c d i j : Fin n) :
    matMul (matUnit k a b) (matUnit k c d) i j =
      if i = a ∧ b = c ∧ j = d then 1 else 0 := by
  simp only [matMul, matUnit]
  rw [Finset.sum_eq_single b]
  · by_cases hi : i = a
    · by_cases hbc : b = c
      · by_cases hj : j = d
        · simp [hi, hbc, hj]
        · simp [hi, hbc, hj]
      · simp [hi, hbc]
    · simp [hi]
  · intro l _ hl
    simp [hl]
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))

private lemma slQuadCasimir_eq (n : ℕ) (k : Type) [Field k] (hn : (n : k) ≠ 0) (i j : Fin n) :
    slQuadCasimir n k i j = (((n : k) * (n : k) - 1) * (n : k)⁻¹) * matId n k i j := by
  simp only [slQuadCasimir, matMul_matUnit, matId]
  have hsum : (∑ a : Fin n, ∑ b : Fin n, if i = a ∧ True ∧ j = a then (1 : k) else 0) =
      if i = j then (n : k) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hji : ¬ (j = i) := fun h => hij h.symm
        simp [hij, hji]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm ha]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hsum]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, mul_one]
    have hmul : (n : k) * (n : k)⁻¹ = 1 := mul_inv_cancel₀ hn
    calc (n : k) - (n : k)⁻¹
        = (n : k) * ((n : k) * (n : k)⁻¹) - 1 * (n : k)⁻¹ := by rw [hmul, mul_one, one_mul]
      _ = ((n : k) * (n : k) - 1) * (n : k)⁻¹ := by rw [sub_mul, mul_assoc]
  · simp [hij]

private lemma tensorAct_matId_right {n : ℕ} {k : Type} [Field k]
    (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    tensorAct X (matId n k) T p = ∑ a : Fin n, X p.1 a * T (a, p.2) := by
  simp only [tensorAct, matId]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hp2
    exact False.elim (hp2 (Finset.mem_univ p.2))

private lemma tensorAct_matId_left {n : ℕ} {k : Type} [Field k]
    (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    tensorAct (matId n k) X T p = ∑ b : Fin n, X p.2 b * T (p.1, b) := by
  simp only [tensorAct, matId]
  rw [Finset.sum_eq_single p.1]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm ha]
  · intro hp1
    exact False.elim (hp1 (Finset.mem_univ p.1))

private lemma swap_comm_diagAct {n : ℕ} {k : Type} [Field k]
    (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    swapOp2 n k (diagAct X T) p = diagAct X (swapOp2 n k T) p := by
  simp only [swapOp2, diagAct, op2Add, tensorAct_matId_right, tensorAct_matId_left]
  rw [add_comm]

private lemma slSplitCasimir_comm_diagAct {n : ℕ} {k : Type} [Field k]
    (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    op2Comm (slSplitCasimir n k) (diagAct X) T p = 0 := by
  rw [slSplitCasimir_eq]
  simp only [op2Comm, op2Sub, op2Smul, idOp2, diagAct, op2Add,
    tensorAct_matId_right, tensorAct_matId_left, swapOp2]
  have hlin1 : (∑ a : Fin n, X p.1 a * (T (p.2, a) - (n : k)⁻¹ * T (a, p.2))) =
      (∑ a : Fin n, X p.1 a * T (p.2, a)) - (n : k)⁻¹ * (∑ a : Fin n, X p.1 a * T (a, p.2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_sub, mul_left_comm]
  have hlin2 : (∑ b : Fin n, X p.2 b * (T (b, p.1) - (n : k)⁻¹ * T (p.1, b))) =
      (∑ b : Fin n, X p.2 b * T (b, p.1)) - (n : k)⁻¹ * (∑ b : Fin n, X p.2 b * T (p.1, b)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub, mul_left_comm]
  rw [hlin1, hlin2, mul_add]
  set A := ∑ a : Fin n, X p.1 a * T (a, p.2)
  set B := ∑ b : Fin n, X p.2 b * T (p.1, b)
  set C := ∑ a : Fin n, X p.1 a * T (p.2, a)
  set D := ∑ b : Fin n, X p.2 b * T (b, p.1)
  set c := (n : k)⁻¹
  have hEq : D + C - (c * A + c * B) = C - c * A + (D - c * B) := by
    rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_comm D C, add_add_add_comm C D (-(c * A)) (-(c * B))]
  rw [hEq, sub_self]

private lemma yangR_eq (n : ℕ) (k : Type) [Field k] (u : k) :
    yangR n k u = op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) := by
  funext T p
  rw [yangR, slSplitCasimir_eq]
  simp only [op2Add, op2Sub, op2Smul, idOp2, swapOp2, sub_add_cancel]

private lemma yangRPoly_eq (n : ℕ) (k : Type) [Field k] (u : k) :
    yangRPoly n k u = op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k) := by
  funext T p
  rw [yangRPoly, slSplitCasimir_eq]
  simp only [op2Add, op2Sub, op2Smul, idOp2, swapOp2]
  rw [add_mul, add_assoc, add_comm ((n : k)⁻¹ * T p), sub_add_cancel]

private lemma yangR_comm_diagAct {n : ℕ} {k : Type} [Field k]
    (u : k) (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    op2Comm (yangR n k u) (diagAct X) T p = 0 := by
  rw [yangR_eq]
  simp only [op2Comm, op2Add, op2Smul, idOp2, diagAct, tensorAct_matId_right,
    tensorAct_matId_left, swapOp2]
  have hlin1 : (∑ a : Fin n, X p.1 a * (T (a, p.2) + u⁻¹ * T (p.2, a))) =
      (∑ a : Fin n, X p.1 a * T (a, p.2)) + u⁻¹ * (∑ a : Fin n, X p.1 a * T (p.2, a)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_add, mul_left_comm]
  have hlin2 : (∑ b : Fin n, X p.2 b * (T (p.1, b) + u⁻¹ * T (b, p.1))) =
      (∑ b : Fin n, X p.2 b * T (p.1, b)) + u⁻¹ * (∑ b : Fin n, X p.2 b * T (b, p.1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, mul_left_comm]
  rw [hlin1, hlin2, mul_add]
  set A := ∑ a : Fin n, X p.1 a * T (a, p.2)
  set B := ∑ b : Fin n, X p.2 b * T (p.1, b)
  set C := ∑ a : Fin n, X p.1 a * T (p.2, a)
  set D := ∑ b : Fin n, X p.2 b * T (b, p.1)
  calc (A + B + (u⁻¹ * D + u⁻¹ * C)) - (A + u⁻¹ * C + (B + u⁻¹ * D))
      = (A + B + u⁻¹ * D + u⁻¹ * C) - (A + B + u⁻¹ * D + u⁻¹ * C) := by
          simp only [add_assoc, add_left_comm, add_comm]
    _ = 0 := sub_self _

private lemma yangRPoly_ybe {n : ℕ} {k : Type} [Field k]
    (u v : k) (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    embed12 (yangRPoly n k (u - v))
      (embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T)) p =
    embed23 (yangRPoly n k v)
      (embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T)) p := by
  rw [yangRPoly_eq, yangRPoly_eq, yangRPoly_eq]
  rcases p with ⟨i, j, l⟩
  simp only [embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
  set t123 := T (i, j, l)
  set t132 := T (i, l, j)
  set t213 := T (j, i, l)
  set t231 := T (j, l, i)
  set t312 := T (l, i, j)
  set t321 := T (l, j, i)
  have h1 : (u - v) * (u * (v * t123 + t132) + (v * t321 + t312)) +
      (u * (v * t213 + t231) + (v * t312 + t321)) =
      (u - v) * u * v * t123 + (u - v) * u * t132 + u * v * t213 + u * t231 +
      ((u - v) + v) * t312 + ((u - v) * v + 1) * t321 := by
    simp only [mul_add, add_mul, mul_assoc, one_mul, add_assoc, add_left_comm, add_comm]
  have h2 : v * (u * ((u - v) * t123 + t213) + ((u - v) * t321 + t231)) +
      (u * ((u - v) * t132 + t312) + ((u - v) * t231 + t321)) =
      (u - v) * u * v * t123 + (u - v) * u * t132 + u * v * t213 + (v + (u - v)) * t231 +
      u * t312 + ((u - v) * v + 1) * t321 := by
    simp only [mul_add, add_mul, mul_assoc, one_mul]
    have c1 : v * (u * ((u - v) * t123)) = (u - v) * (u * (v * t123)) := by
      simp only [mul_left_comm]
    have c2 : u * ((u - v) * t132) = (u - v) * (u * t132) := by
      simp only [mul_left_comm]
    have c3 : v * (u * t213) = u * (v * t213) := by
      simp only [mul_left_comm]
    have c4 : v * ((u - v) * t321) = (u - v) * (v * t321) := by
      simp only [mul_left_comm]
    rw [c1, c2, c3, c4]
    simp only [add_assoc, add_left_comm, add_comm]
  rw [h1, h2, sub_add_cancel, add_sub_cancel]

private lemma yangR_ybe {n : ℕ} {k : Type} [Field k]
    (u v : k) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    embed12 (yangR n k (u - v))
      (embed13 (yangR n k u) (embed23 (yangR n k v) T)) p =
    embed23 (yangR n k v)
      (embed13 (yangR n k u) (embed12 (yangR n k (u - v)) T)) p := by
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hrel : ∀ (w : k), w ≠ 0 → ∀ (F : Fin n × Fin n → k) (q : Fin n × Fin n),
      yangR n k w F q = w⁻¹ * yangRPoly n k w F q := fun w hw F q => by
    rw [yangR_eq, yangRPoly_eq]
    simp only [op2Add, op2Smul, idOp2, swapOp2]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hlin12 : ∀ (w c : k) (F : Fin n × Fin n × Fin n → k) (q : Fin n × Fin n × Fin n),
      embed12 (yangRPoly n k w) (fun r => c * F r) q = c * embed12 (yangRPoly n k w) F q := by
    intro w c F q
    rw [yangRPoly_eq]
    simp only [embed12, op2Add, op2Smul, idOp2, swapOp2, mul_add, mul_left_comm]
  have hlin13 : ∀ (w c : k) (F : Fin n × Fin n × Fin n → k) (q : Fin n × Fin n × Fin n),
      embed13 (yangRPoly n k w) (fun r => c * F r) q = c * embed13 (yangRPoly n k w) F q := by
    intro w c F q
    rw [yangRPoly_eq]
    simp only [embed13, op2Add, op2Smul, idOp2, swapOp2, mul_add, mul_left_comm]
  have hlin23 : ∀ (w c : k) (F : Fin n × Fin n × Fin n → k) (q : Fin n × Fin n × Fin n),
      embed23 (yangRPoly n k w) (fun r => c * F r) q = c * embed23 (yangRPoly n k w) F q := by
    intro w c F q
    rw [yangRPoly_eq]
    simp only [embed23, op2Add, op2Smul, idOp2, swapOp2, mul_add, mul_left_comm]
  have hlhs : embed12 (yangR n k (u - v))
      (embed13 (yangR n k u) (embed23 (yangR n k v) T)) p =
      (u - v)⁻¹ * (u⁻¹ * (v⁻¹ *
        embed12 (yangRPoly n k (u - v))
          (embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T)) p)) := by
    have e23 : embed23 (yangR n k v) T = fun r => v⁻¹ * embed23 (yangRPoly n k v) T r := by
      funext r; exact hrel v hv _ _
    have e13 : embed13 (yangR n k u) (embed23 (yangR n k v) T) =
        fun r => u⁻¹ * (v⁻¹ * embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T) r) := by
      funext r
      rw [e23]
      change yangR n k u _ _ = _
      rw [hrel u hu]
      exact congrArg (u⁻¹ * ·) (hlin13 u v⁻¹ (embed23 (yangRPoly n k v) T) r)
    rw [e13]
    change yangR n k (u - v) _ _ = _
    rw [hrel (u - v) huv0]
    have h1 := hlin12 (u - v) u⁻¹
      (fun r => v⁻¹ * embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T) r) p
    have h2 := hlin12 (u - v) v⁻¹
      (embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T)) p
    exact congrArg ((u - v)⁻¹ * ·) (h1.trans (congrArg (u⁻¹ * ·) h2))
  have hrhs : embed23 (yangR n k v)
      (embed13 (yangR n k u) (embed12 (yangR n k (u - v)) T)) p =
      v⁻¹ * (u⁻¹ * ((u - v)⁻¹ *
        embed23 (yangRPoly n k v)
          (embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T)) p)) := by
    have e12 : embed12 (yangR n k (u - v)) T =
        fun r => (u - v)⁻¹ * embed12 (yangRPoly n k (u - v)) T r := by
      funext r; exact hrel (u - v) huv0 _ _
    have e13 : embed13 (yangR n k u) (embed12 (yangR n k (u - v)) T) =
        fun r => u⁻¹ * ((u - v)⁻¹ * embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T) r) := by
      funext r
      rw [e12]
      change yangR n k u _ _ = _
      rw [hrel u hu]
      exact congrArg (u⁻¹ * ·) (hlin13 u (u - v)⁻¹ (embed12 (yangRPoly n k (u - v)) T) r)
    rw [e13]
    change yangR n k v _ _ = _
    rw [hrel v hv]
    have h1 := hlin23 v u⁻¹
      (fun r => (u - v)⁻¹ * embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T) r) p
    have h2 := hlin23 v (u - v)⁻¹
      (embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T)) p
    exact congrArg (v⁻¹ * ·) (h1.trans (congrArg (u⁻¹ * ·) h2))
  rw [hlhs, hrhs, yangRPoly_ybe u v T p]
  simp only [mul_left_comm]

private lemma yangR_unitarity {n : ℕ} {k : Type} [Field k]
    (u : k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    yangR n k u (yangR n k (-u) T) p = (1 - u⁻¹ * u⁻¹) * T p := by
  rw [yangR_eq, yangR_eq]
  simp only [op2Add, op2Smul, idOp2, swapOp2, inv_neg, neg_mul, mul_add, mul_neg, sub_mul, one_mul]
  rw [← mul_assoc]
  set a := T p
  set b := T (p.2, p.1)
  calc a + -(u⁻¹ * b) + (u⁻¹ * b + -(u⁻¹ * u⁻¹ * a))
      = a + (-(u⁻¹ * b) + u⁻¹ * b) + -(u⁻¹ * u⁻¹ * a) := by simp only [add_assoc]
    _ = a + -(u⁻¹ * u⁻¹ * a) := by rw [neg_add_cancel, add_zero]
    _ = a - u⁻¹ * u⁻¹ * a := (sub_eq_add_neg _ _).symm

private lemma slSplitCasimir_comm_12_13 {n : ℕ} {k : Type} [Field k]
    (T : Fin n × Fin n × Fin n → k) (i j l : Fin n) :
    op3Comm (embed12 (slSplitCasimir n k)) (embed13 (slSplitCasimir n k)) T (i, j, l) =
      T (l, i, j) - T (j, l, i) := by
  rw [slSplitCasimir_eq]
  simp only [op3Comm, embed12, embed13, op2Sub, op2Smul, idOp2, swapOp2]
  set c := (n : k)⁻¹
  simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, mul_neg]
  calc T (l, i, j) + -(c * T (j, i, l)) + (-(c * T (l, j, i)) + c * (c * T (i, j, l))) +
        (-T (j, l, i) + c * T (l, j, i) + (c * T (j, i, l) + -(c * (c * T (i, j, l)))))
      = T (l, i, j) + -T (j, l, i) +
        (-(c * T (j, i, l)) + c * T (j, i, l)) +
        (-(c * T (l, j, i)) + c * T (l, j, i)) +
        (c * (c * T (i, j, l)) + -(c * (c * T (i, j, l)))) := by
          simp only [add_assoc, add_left_comm, add_comm]
    _ = T (l, i, j) + -T (j, l, i) := by
          simp only [neg_add_cancel, add_neg_cancel, add_zero]

private lemma slSplitCasimir_comm_12_23 {n : ℕ} {k : Type} [Field k]
    (T : Fin n × Fin n × Fin n → k) (i j l : Fin n) :
    op3Comm (embed12 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k)) T (i, j, l) =
      T (j, l, i) - T (l, i, j) := by
  rw [slSplitCasimir_eq]
  simp only [op3Comm, embed12, embed23, op2Sub, op2Smul, idOp2, swapOp2]
  set c := (n : k)⁻¹
  simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, mul_neg]
  calc T (j, l, i) + -(c * T (j, i, l)) + (-(c * T (i, l, j)) + c * (c * T (i, j, l))) +
        (-T (l, i, j) + c * T (i, l, j) + (c * T (j, i, l) + -(c * (c * T (i, j, l)))))
      = T (j, l, i) + -T (l, i, j) +
        (-(c * T (j, i, l)) + c * T (j, i, l)) +
        (-(c * T (i, l, j)) + c * T (i, l, j)) +
        (c * (c * T (i, j, l)) + -(c * (c * T (i, j, l)))) := by
          simp only [add_assoc, add_left_comm, add_comm]
    _ = T (j, l, i) + -T (l, i, j) := by
          simp only [neg_add_cancel, add_neg_cancel, add_zero]

private lemma slSplitCasimir_comm_13_23 {n : ℕ} {k : Type} [Field k]
    (T : Fin n × Fin n × Fin n → k) (i j l : Fin n) :
    op3Comm (embed13 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k)) T (i, j, l) =
      T (l, i, j) - T (j, l, i) := by
  rw [slSplitCasimir_eq]
  simp only [op3Comm, embed13, embed23, op2Sub, op2Smul, idOp2, swapOp2]
  set c := (n : k)⁻¹
  simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, mul_neg]
  calc T (l, i, j) + -(c * T (l, j, i)) + (-(c * T (i, l, j)) + c * (c * T (i, j, l))) +
        (-T (j, l, i) + c * T (i, l, j) + (c * T (l, j, i) + -(c * (c * T (i, j, l)))))
      = T (l, i, j) + -T (j, l, i) +
        (-(c * T (l, j, i)) + c * T (l, j, i)) +
        (-(c * T (i, l, j)) + c * T (i, l, j)) +
        (c * (c * T (i, j, l)) + -(c * (c * T (i, j, l)))) := by
          simp only [add_assoc, add_left_comm, add_comm]
    _ = T (l, i, j) + -T (j, l, i) := by
          simp only [neg_add_cancel, add_neg_cancel, add_zero]

private lemma slSplitCasimir_add {n : ℕ} {k : Type} [Field k]
    (F G : Fin n × Fin n → k) (q : Fin n × Fin n) :
    slSplitCasimir n k (fun r => F r + G r) q = slSplitCasimir n k F q + slSplitCasimir n k G q := by
  rw [slSplitCasimir_eq]
  simp only [op2Sub, op2Smul, idOp2, swapOp2, mul_add, sub_eq_add_neg, neg_add]
  simp only [add_assoc, add_left_comm, add_comm]

private lemma slSplitCasimir_ibr {n : ℕ} {k : Type} [Field k]
    (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    op3Comm (embed12 (slSplitCasimir n k))
      (op3Add (embed13 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k))) T p = 0 ∧
    op3Comm (op3Add (embed12 (slSplitCasimir n k)) (embed13 (slSplitCasimir n k)))
      (embed23 (slSplitCasimir n k)) T p = 0 := by
  rcases p with ⟨i, j, l⟩
  constructor
  · have h : op3Comm (embed12 (slSplitCasimir n k))
        (op3Add (embed13 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k))) T (i, j, l) =
        op3Comm (embed12 (slSplitCasimir n k)) (embed13 (slSplitCasimir n k)) T (i, j, l) +
        op3Comm (embed12 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k)) T (i, j, l) := by
      simp only [op3Comm, op3Add, embed12, slSplitCasimir_add, sub_eq_add_neg, neg_add]
      simp only [add_assoc, add_left_comm, add_comm]
    rw [h, slSplitCasimir_comm_12_13, slSplitCasimir_comm_12_23, sub_add_sub_cancel, sub_self]
  · have h : op3Comm (op3Add (embed12 (slSplitCasimir n k)) (embed13 (slSplitCasimir n k)))
        (embed23 (slSplitCasimir n k)) T (i, j, l) =
        op3Comm (embed12 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k)) T (i, j, l) +
        op3Comm (embed13 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k)) T (i, j, l) := by
      simp only [op3Comm, op3Add, embed23, slSplitCasimir_add, sub_eq_add_neg, neg_add]
      simp only [add_assoc, add_left_comm]
    rw [h, slSplitCasimir_comm_12_23, slSplitCasimir_comm_13_23, sub_add_sub_cancel, sub_self]

private lemma slSplitCasimir_lin {n : ℕ} {k : Type} [Field k]
    (c : k) (F : Fin n × Fin n → k) (q : Fin n × Fin n) :
    slSplitCasimir n k (fun r => c * F r) q = c * slSplitCasimir n k F q := by
  rw [slSplitCasimir_eq]
  simp only [op2Sub, op2Smul, idOp2, swapOp2, mul_sub, mul_left_comm]

private lemma classicalR_cybe {n : ℕ} {k : Type} [Field k]
    (u v : k) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    op3Comm (embed12 (classicalR n k (u - v))) (embed13 (classicalR n k u)) T p +
    op3Comm (embed12 (classicalR n k (u - v))) (embed23 (classicalR n k v)) T p +
    op3Comm (embed13 (classicalR n k u)) (embed23 (classicalR n k v)) T p = 0 := by
  rcases p with ⟨i, j, l⟩
  have h12_13 : op3Comm (embed12 (classicalR n k (u - v))) (embed13 (classicalR n k u)) T (i, j, l) =
      (u - v)⁻¹ * u⁻¹ * (T (l, i, j) - T (j, l, i)) := by
    rw [← slSplitCasimir_comm_12_13 T i j l]
    simp only [op3Comm, embed12, embed13, classicalR, op2Smul, slSplitCasimir_lin]
    rw [mul_sub, mul_assoc, mul_assoc, mul_left_comm u⁻¹ (u - v)⁻¹]
  have h12_23 : op3Comm (embed12 (classicalR n k (u - v))) (embed23 (classicalR n k v)) T (i, j, l) =
      (u - v)⁻¹ * v⁻¹ * (T (j, l, i) - T (l, i, j)) := by
    rw [← slSplitCasimir_comm_12_23 T i j l]
    simp only [op3Comm, embed12, embed23, classicalR, op2Smul, slSplitCasimir_lin]
    rw [mul_sub, mul_assoc, mul_assoc, mul_left_comm v⁻¹ (u - v)⁻¹]
  have h13_23 : op3Comm (embed13 (classicalR n k u)) (embed23 (classicalR n k v)) T (i, j, l) =
      u⁻¹ * v⁻¹ * (T (l, i, j) - T (j, l, i)) := by
    rw [← slSplitCasimir_comm_13_23 T i j l]
    simp only [op3Comm, embed13, embed23, classicalR, op2Smul, slSplitCasimir_lin]
    rw [mul_sub, mul_assoc, mul_assoc, mul_left_comm v⁻¹ u⁻¹]
  rw [h12_13, h12_23, h13_23]
  have hneg : T (j, l, i) - T (l, i, j) = -(T (l, i, j) - T (j, l, i)) := (neg_sub _ _).symm
  rw [hneg, mul_neg]
  have hfrac : (u - v)⁻¹ * u⁻¹ + -((u - v)⁻¹ * v⁻¹) + u⁻¹ * v⁻¹ = 0 := by
    have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
    have h1 : (u - v)⁻¹ * u⁻¹ - (u - v)⁻¹ * v⁻¹ + u⁻¹ * v⁻¹ =
        (u - v)⁻¹ * u⁻¹ * v⁻¹ * (v - u + (u - v)) := by
      have hv1 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
      have hu1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
      have huv1 : (u - v) * (u - v)⁻¹ = 1 := mul_inv_cancel₀ huv0
      calc (u - v)⁻¹ * u⁻¹ - (u - v)⁻¹ * v⁻¹ + u⁻¹ * v⁻¹
          = (u - v)⁻¹ * u⁻¹ * (v * v⁻¹) - (u - v)⁻¹ * v⁻¹ * (u * u⁻¹) +
            u⁻¹ * v⁻¹ * ((u - v) * (u - v)⁻¹) := by rw [hv1, hu1, huv1, mul_one, mul_one, mul_one]
        _ = (u - v)⁻¹ * u⁻¹ * v⁻¹ * v - (u - v)⁻¹ * u⁻¹ * v⁻¹ * u +
            (u - v)⁻¹ * u⁻¹ * v⁻¹ * (u - v) := by
              congr 1
              · congr 1 <;> simp only [mul_assoc, mul_left_comm, mul_comm]
              · simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (u - v)⁻¹ * u⁻¹ * v⁻¹ * (v - u + (u - v)) := by rw [← mul_sub, ← mul_add]
    have h0 : v - u + (u - v) = 0 := by rw [sub_add_sub_cancel, sub_self]
    rw [← sub_eq_add_neg, h1, h0, mul_zero]
  calc (u - v)⁻¹ * u⁻¹ * (T (l, i, j) - T (j, l, i)) +
        -((u - v)⁻¹ * v⁻¹ * (T (l, i, j) - T (j, l, i))) +
        u⁻¹ * v⁻¹ * (T (l, i, j) - T (j, l, i))
      = ((u - v)⁻¹ * u⁻¹ + -((u - v)⁻¹ * v⁻¹) + u⁻¹ * v⁻¹) * (T (l, i, j) - T (j, l, i)) := by
          rw [add_mul, add_mul, neg_mul]
    _ = 0 * (T (l, i, j) - T (j, l, i)) := by rw [hfrac]
    _ = 0 := zero_mul _

private lemma sl2Chevalley_split (k : Type) [Field k] (hk2 : (2 : k) ≠ 0) :
    sl2ChevalleySplitCasimir k = slSplitCasimir 2 k := by
  rw [slSplitCasimir_eq]
  funext T p
  rcases p with ⟨i, j⟩
  have h2 : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ hk2]
  have h2sub : (2 : k)⁻¹ = 1 - (2 : k)⁻¹ := eq_sub_of_add_eq h2
  have hcast : ((2 : ℕ) : k) = (2 : k) := Nat.cast_ofNat
  simp only [sl2ChevalleySplitCasimir, sl2E, sl2F, sl2H, op2Add, op2Sub, op2Smul, idOp2, swapOp2,
    tensorAct, Fin.sum_univ_two, matUnit, hcast]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [Fin.mk_zero, Fin.isValue, and_true, ↓reduceIte,
      Fin.zero_ne_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false,
      sub_zero, zero_mul, mul_zero, one_mul, add_zero, zero_add]
    calc (2 : k)⁻¹ * T (0, 0) = (1 - (2 : k)⁻¹) * T (0, 0) := by rw [← h2sub]
      _ = T (0, 0) - (2 : k)⁻¹ * T (0, 0) := by rw [sub_mul, one_mul]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    simp [sub_eq_add_neg]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    simp [sub_eq_add_neg]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [Fin.mk_one, Fin.isValue, and_true, ↓reduceIte,
      Fin.zero_ne_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false,
      zero_sub, zero_mul, mul_zero, one_mul, neg_mul, mul_neg, neg_neg, neg_zero,
      add_zero, zero_add]
    calc (2 : k)⁻¹ * T (1, 1) = (1 - (2 : k)⁻¹) * T (1, 1) := by rw [← h2sub]
      _ = T (1, 1) - (2 : k)⁻¹ * T (1, 1) := by rw [sub_mul, one_mul]

private lemma sl2Chevalley_quad (k : Type) [Field k] (hk2 : (2 : k) ≠ 0) (i j : Fin 2) :
    sl2ChevalleyQuadCasimir k i j = ((3 : k) * (2 : k)⁻¹) * matId 2 k i j := by
  simp only [sl2ChevalleyQuadCasimir, sl2E, sl2F, sl2H, matMul, matUnit, matId, Fin.sum_univ_two]
  have h3 : (1 : k) + (2 : k)⁻¹ = (3 : k) * (2 : k)⁻¹ := by
    have h2 : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ hk2
    have h21 : (2 : k) + 1 = (3 : k) := by
      rw [show (2 : k) = ((2 : ℕ) : k) from Nat.cast_ofNat.symm,
          show (1 : k) = ((1 : ℕ) : k) from Nat.cast_one.symm,
          ← Nat.cast_add]
      exact Nat.cast_ofNat
    calc (1 : k) + (2 : k)⁻¹ = (2 : k) * (2 : k)⁻¹ + 1 * (2 : k)⁻¹ := by rw [h2, one_mul]
      _ = ((2 : k) + 1) * (2 : k)⁻¹ := (add_mul _ _ _).symm
      _ = (3 : k) * (2 : k)⁻¹ := by rw [h21]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [h3]
  | ⟨0, _⟩, ⟨1, _⟩ => simp
  | ⟨1, _⟩, ⟨0, _⟩ => simp
  | ⟨1, _⟩, ⟨1, _⟩ => simp [h3]

end OMA.P_mo_285860

open OMA.P_mo_285860 OMA.S_mo_285860 in
theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  refine ⟨?_, ?_⟩
  · intro n k _
    exact ⟨glSplitCasimir_eq_swap n k, slSplitCasimir_eq n k, slQuadCasimir_eq n k,
      slSplitCasimir_comm_diagAct, yangR_comm_diagAct,
      fun u => ⟨yangR_eq n k u, yangRPoly_eq n k u⟩,
      yangRPoly_ybe, yangR_ybe, yangR_unitarity, slSplitCasimir_ibr, classicalR_cybe⟩
  · intro k _ hk2
    exact ⟨sl2Chevalley_split k hk2, sl2Chevalley_quad k hk2⟩
