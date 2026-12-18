import OMAStatements.S_mo_186198

/-!
# Proof of mo-186198
First-principles constructive proof of `OMA.S_mo_186198.main`.
-/

namespace OMA.S_mo_186198

-- Basic intSum and Poly2 helpers

private theorem intSum_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ t : Nat, t < n → f t = g t) : intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]

private theorem intSum_zero {n : Nat} {f : Nat → Int}
    (h : ∀ t : Nat, t < n → f t = 0) : intSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]
    omega

private theorem intSum_split (n k : Nat) (f : Nat → Int) :
    intSum (n + k) f = intSum n f + intSum k (fun t => f (n + t)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, intSum]
    omega
  | succ m ih =>
    change intSum (n + m) f + f (n + m) = intSum n f + (intSum m (fun t => f (n + t)) + f (n + m))
    rw [ih]
    omega

private theorem intSum_single {n k : Nat} {f : Nat → Int}
    (hk : k < n) (h0 : ∀ t : Nat, t < n → t ≠ k → f t = 0) :
    intSum n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [intSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt =>
      rw [ih hlt (fun t ht hne => h0 t (Nat.lt_succ_of_lt ht) hne)]
      rw [h0 m (Nat.lt_succ_self m) (Nat.ne_of_gt hlt)]
      omega
    | inr heq =>
      subst heq
      rw [intSum_zero (fun t ht => h0 t (Nat.lt_succ_of_lt ht) (Nat.ne_of_lt ht))]
      omega

private theorem mulXpow_injective {a : Nat} {p q : Poly2}
    (h : mulXpow a p = mulXpow a q) : p = q := by
  funext i j
  have hij := congrFun (congrFun h (i + a)) j
  simp only [mulXpow, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hij
  exact hij

-- Part 1: Algebraic Hartogs Theorem on A^2 \ {0}

private theorem algebraic_hartogs (p q : Poly2) (a b : Nat)
    (hp : IsPoly2 p) (_hq : IsPoly2 q) (heq : mulYpow b p = mulXpow a q) :
    ∃ h : Poly2, IsPoly2 h ∧ mulXpow a h = p ∧ mulYpow b h = q ∧
      ∀ h' : Poly2, mulXpow a h' = p → mulYpow b h' = q → h' = h := by
  let h : Poly2 := fun i j => p (i + a) j
  have hh_poly : IsPoly2 h := by
    rcases hp with ⟨d, hd⟩
    refine ⟨d, fun i j hij => ?_⟩
    dsimp only [h]
    apply hd
    cases hij with
    | inl hi => exact Or.inl (Nat.le_trans hi (Nat.le_add_right i a))
    | inr hj => exact Or.inr hj
  have hxp : mulXpow a h = p := by
    funext i j
    dsimp only [mulXpow, h]
    if hi : a ≤ i then
      simp only [hi, ↓reduceIte, Nat.sub_add_cancel hi]
    else
      simp only [hi, ↓reduceIte]
      have h1 := congrFun (congrFun heq i) (j + b)
      simp only [mulYpow, mulXpow, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, hi] at h1
      exact h1.symm
  have hyq : mulYpow b h = q := by
    funext i j
    have h1 := congrFun (congrFun heq (i + a)) j
    simp only [mulYpow, mulXpow, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h1
    exact h1
  refine ⟨h, hh_poly, hxp, hyq, ?_⟩
  intro h' hx' _
  exact mulXpow_injective (hx'.trans hxp.symm)

-- Part 2: Vector bundle triviality on X = A^2 ∪_{A^2 \ {0}} A^2

private theorem mulXpow_polyZero (a : Nat) : mulXpow a polyZero = polyZero := by
  funext i j
  simp only [mulXpow, polyZero, ite_self]

private theorem mulXpow_polyAdd (a : Nat) (p q : Poly2) :
    polyAdd (mulXpow a p) (mulXpow a q) = mulXpow a (polyAdd p q) := by
  funext i j
  dsimp only [polyAdd, mulXpow]
  if hi : a ≤ i then
    simp only [hi, ↓reduceIte]
  else
    simp only [hi, ↓reduceIte]
    omega

private theorem polyMul_mulXpow (a c : Nat) (p q : Poly2) :
    polyMul (mulXpow a p) (mulXpow c q) = mulXpow (a + c) (polyMul p q) := by
  funext i j
  dsimp only [polyMul, mulXpow]
  if hi : a + c ≤ i then
    simp only [hi, ↓reduceIte]
    have hdecomp : i + 1 = (a + (i - (a + c) + 1)) + c := by omega
    rw [hdecomp, intSum_split (a + (i - (a + c) + 1)) c, intSum_split a (i - (a + c) + 1)]
    have hpre : intSum a (fun u =>
        intSum (j + 1) (fun v =>
          (if a ≤ u then p (u - a) v else 0) *
          (if c ≤ i - u then q (i - u - c) (j - v) else 0))) = 0 := by
      apply intSum_zero
      intro u hu
      have hna : ¬ a ≤ u := by omega
      apply intSum_zero
      intro v _
      simp only [hna, ↓reduceIte, Int.zero_mul]
    have hpost : intSum c (fun t =>
        intSum (j + 1) (fun v =>
          (if a ≤ a + (i - (a + c) + 1) + t then p (a + (i - (a + c) + 1) + t - a) v else 0) *
          (if c ≤ i - (a + (i - (a + c) + 1) + t) then q (i - (a + (i - (a + c) + 1) + t) - c) (j - v) else 0))) = 0 := by
      apply intSum_zero
      intro t _
      have hnc : ¬ c ≤ i - (a + (i - (a + c) + 1) + t) := by omega
      apply intSum_zero
      intro v _
      simp only [hnc, ↓reduceIte, Int.mul_zero]
    have hmid : intSum (i - (a + c) + 1) (fun t =>
        intSum (j + 1) (fun v =>
          (if a ≤ a + t then p (a + t - a) v else 0) *
          (if c ≤ i - (a + t) then q (i - (a + t) - c) (j - v) else 0))) =
        intSum (i - (a + c) + 1) (fun u =>
          intSum (j + 1) (fun v => p u v * q (i - (a + c) - u) (j - v))) := by
      apply intSum_congr
      intro t ht
      have h1 : a ≤ a + t := Nat.le_add_right a t
      have h2 : c ≤ i - (a + t) := by omega
      have h3 : a + t - a = t := Nat.add_sub_cancel_left a t
      have h4 : i - (a + t) - c = i - (a + c) - t := by omega
      apply intSum_congr
      intro v _
      simp only [h1, h2, h3, h4, ↓reduceIte]
    rw [hpre, hmid, hpost, Int.zero_add, Int.add_zero]
  else
    simp only [hi, ↓reduceIte]
    apply intSum_zero
    intro u _
    apply intSum_zero
    intro v _
    if hua : a ≤ u then
      have hnc : ¬ c ≤ i - u := by omega
      simp only [hnc, ↓reduceIte, Int.mul_zero]
    else
      simp only [hua, ↓reduceIte, Int.zero_mul]

private theorem polySumRange_mulXpow (k a : Nat) (f : Nat → Poly2) :
    polySumRange k (fun t => mulXpow a (f t)) = mulXpow a (polySumRange k f) := by
  induction k with
  | zero => exact (mulXpow_polyZero a).symm
  | succ m ih =>
    simp only [polySumRange]
    rw [ih, mulXpow_polyAdd]

private theorem polyMatMul_mulXpow {m k n : Nat} (a c : Nat)
    (A : Fin m → Fin k → Poly2) (B : Fin k → Fin n → Poly2) :
    polyMatMul (fun i t => mulXpow a (A i t)) (fun t j => mulXpow c (B t j)) =
      fun i j => mulXpow (a + c) (polyMatMul A B i j) := by
  funext i j
  unfold polyMatMul
  have hfun : (fun t => if ht : t < k then polyMul (mulXpow a (A i ⟨t, ht⟩)) (mulXpow c (B ⟨t, ht⟩ j)) else polyZero) =
      (fun t => mulXpow (a + c) (if ht : t < k then polyMul (A i ⟨t, ht⟩) (B ⟨t, ht⟩ j) else polyZero)) := by
    funext t
    by_cases ht : t < k
    · simp only [ht, ↓reduceDIte, polyMul_mulXpow]
    · simp only [ht, ↓reduceDIte, mulXpow_polyZero]
  rw [hfun, polySumRange_mulXpow]

private theorem bundle_triviality (r : Nat) (B : GluedBundle r) :
    ∃ (H Hinv : Fin r → Fin r → Poly2),
      (∀ i j, IsPoly2 (H i j) ∧ IsPoly2 (Hinv i j)) ∧
      (∀ i j, mulXpow B.ax (H i j) = B.Gx i j ∧ mulYpow B.by_ (H i j) = B.Gy i j) ∧
      (∀ i j, mulXpow B.invAx (Hinv i j) = B.invGx i j ∧ mulYpow B.invBy (Hinv i j) = B.invGy i j) ∧
      polyMatMul H Hinv = polyMatId r ∧
      polyMatMul Hinv H = polyMatId r := by
  let H : Fin r → Fin r → Poly2 := fun i j x y => B.Gx i j (x + B.ax) y
  let Hinv : Fin r → Fin r → Poly2 := fun i j x y => B.invGx i j (x + B.invAx) y
  have hH : ∀ i j, IsPoly2 (H i j) ∧ mulXpow B.ax (H i j) = B.Gx i j ∧ mulYpow B.by_ (H i j) = B.Gy i j := by
    intro i j
    rcases algebraic_hartogs (B.Gx i j) (B.Gy i j) B.ax B.by_
      (B.Gx_poly i j) (B.Gy_poly i j) (B.agree i j) with ⟨h, hpoly, hx, hy, _⟩
    have heq : H i j = h := by
      funext u v
      dsimp only [H]
      have h1 := congrFun (congrFun hx (u + B.ax)) v
      simp only [mulXpow, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h1
      exact h1.symm
    rw [heq]
    exact ⟨hpoly, hx, hy⟩
  have hHinv : ∀ i j, IsPoly2 (Hinv i j) ∧ mulXpow B.invAx (Hinv i j) = B.invGx i j ∧
      mulYpow B.invBy (Hinv i j) = B.invGy i j := by
    intro i j
    rcases algebraic_hartogs (B.invGx i j) (B.invGy i j) B.invAx B.invBy
      (B.invGx_poly i j) (B.invGy_poly i j) (B.invAgree i j) with ⟨h, hpoly, hx, hy, _⟩
    have heq : Hinv i j = h := by
      funext u v
      dsimp only [Hinv]
      have h1 := congrFun (congrFun hx (u + B.invAx)) v
      simp only [mulXpow, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h1
      exact h1.symm
    rw [heq]
    exact ⟨hpoly, hx, hy⟩
  have hGx : B.Gx = fun i j => mulXpow B.ax (H i j) := by
    funext i j
    exact (hH i j).2.1.symm
  have hinvGx : B.invGx = fun i j => mulXpow B.invAx (Hinv i j) := by
    funext i j
    exact (hHinv i j).2.1.symm
  have hmulInv : polyMatMul H Hinv = polyMatId r := by
    have h1 := B.mulInv
    rw [hGx, hinvGx, polyMatMul_mulXpow] at h1
    funext i j
    exact mulXpow_injective (congrFun (congrFun h1 i) j)
  have hinvMul : polyMatMul Hinv H = polyMatId r := by
    have h1 := B.invMul
    rw [hGx, hinvGx, polyMatMul_mulXpow] at h1
    funext i j
    exact mulXpow_injective (congrFun (congrFun h1 i) j)
  exact ⟨H, Hinv,
    fun i j => ⟨(hH i j).1, (hHinv i j).1⟩,
    fun i j => (hH i j).2,
    fun i j => (hHinv i j).2,
    hmulInv, hinvMul⟩

-- Part 3: Strictly perfect fiber-complex symmetry on X

private theorem strictly_perfect_fiber_symmetry (L : Nat) (F : StrictlyPerfectComplex L) :
    F.d0 = F.d1 ∧
    fiberAt0_1 F = fiberAt0_2 F ∧
    ∀ {α : Type} (Φ : (∀ k : Fin L, Fin (F.rk k.succ) → Fin (F.rk k.castSucc) → Int) → α),
      Φ (fiberAt0_1 F) = Φ (fiberAt0_2 F) := by
  have hd : F.d0 = F.d1 := by
    funext k i j
    rcases F.glue k i j with ⟨a, ha⟩
    exact mulXpow_injective ha
  have hf : fiberAt0_1 F = fiberAt0_2 F := by
    funext k i j
    unfold fiberAt0_1 fiberAt0_2
    rw [hd]
  exact ⟨hd, hf, fun Φ => congrArg Φ hf⟩

-- Part 4: Koszul complex K^•(x, y) and contractions on D(x) and D(y)

private theorem polyMul_zero_left (p : Poly2) : polyMul polyZero p = polyZero := by
  funext i j
  dsimp only [polyMul, polyZero]
  apply intSum_zero
  intro u _
  apply intSum_zero
  intro v _
  exact Int.zero_mul _

private theorem polyMul_zero_right (p : Poly2) : polyMul p polyZero = polyZero := by
  funext i j
  dsimp only [polyMul, polyZero]
  apply intSum_zero
  intro u _
  apply intSum_zero
  intro v _
  exact Int.mul_zero _

private theorem polyMul_one_left (p : Poly2) : polyMul polyOne p = p := by
  funext i j
  dsimp only [polyMul, polyOne]
  rw [intSum_single (Nat.zero_lt_succ i)]
  · rw [intSum_single (Nat.zero_lt_succ j)]
    · simp only [and_self, ↓reduceIte, Int.one_mul, Nat.sub_zero]
    · intro v _ hne
      simp only [hne, and_false, ↓reduceIte, Int.zero_mul]
  · intro u _ hne
    apply intSum_zero
    intro v _
    simp only [hne, false_and, ↓reduceIte, Int.zero_mul]

private theorem polyMul_one_right (p : Poly2) : polyMul p polyOne = p := by
  funext i j
  dsimp only [polyMul, polyOne]
  rw [intSum_single (Nat.lt_succ_self i)]
  · rw [intSum_single (Nat.lt_succ_self j)]
    · simp only [Nat.sub_self, and_self, ↓reduceIte, Int.mul_one]
    · intro v hv hne
      have hne0 : j - v ≠ 0 := by omega
      simp only [hne0, and_false, ↓reduceIte, Int.mul_zero]
  · intro u hu hne
    apply intSum_zero
    intro v _
    have hne0 : i - u ≠ 0 := by omega
    simp only [hne0, false_and, ↓reduceIte, Int.mul_zero]

private theorem polyMul_x_left (p : Poly2) : polyMul polyX p = mulXpow 1 p := by
  funext i j
  dsimp only [polyMul, polyX, mulXpow]
  if hi : 1 ≤ i then
    simp only [hi, ↓reduceIte]
    rw [intSum_single (show 1 < i + 1 by omega)]
    · rw [intSum_single (Nat.zero_lt_succ j)]
      · simp only [and_self, ↓reduceIte, Int.one_mul, Nat.sub_zero]
      · intro v _ hne
        simp only [hne, and_false, ↓reduceIte, Int.zero_mul]
    · intro u _ hne
      apply intSum_zero
      intro v _
      simp only [hne, false_and, ↓reduceIte, Int.zero_mul]
  else
    simp only [hi, ↓reduceIte]
    apply intSum_zero
    intro u hu
    apply intSum_zero
    intro v _
    have hu0 : u ≠ 1 := by omega
    simp only [hu0, false_and, ↓reduceIte, Int.zero_mul]

private theorem polyMul_y_left (p : Poly2) : polyMul polyY p = mulYpow 1 p := by
  funext i j
  dsimp only [polyMul, polyY, mulYpow]
  if hj : 1 ≤ j then
    simp only [hj, ↓reduceIte]
    rw [intSum_single (Nat.zero_lt_succ i)]
    · rw [intSum_single (show 1 < j + 1 by omega)]
      · simp only [and_self, ↓reduceIte, Int.one_mul, Nat.sub_zero]
      · intro v _ hne
        simp only [hne, and_false, ↓reduceIte, Int.zero_mul]
    · intro u _ hne
      apply intSum_zero
      intro v _
      simp only [hne, false_and, ↓reduceIte, Int.zero_mul]
  else
    simp only [hj, ↓reduceIte]
    apply intSum_zero
    intro u _
    apply intSum_zero
    intro v hv
    have hv0 : v ≠ 1 := by omega
    simp only [hv0, and_false, ↓reduceIte, Int.zero_mul]

private theorem polyMul_neg_right (p q : Poly2) :
    polyMul p (polyNeg q) = polyNeg (polyMul p q) := by
  funext i j
  dsimp only [polyMul, polyNeg]
  have hneg_sum : ∀ (n : Nat) (f : Nat → Int), intSum n (fun t => -f t) = -intSum n f := by
    intro n f
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [intSum]
      rw [ih]
      omega
  have hinner : (fun u => intSum (j + 1) (fun v => p u v * -q (i - u) (j - v))) =
      (fun u => -intSum (j + 1) (fun v => p u v * q (i - u) (j - v))) := by
    funext u
    rw [← hneg_sum]
    apply intSum_congr
    intro v _
    exact Int.mul_neg _ _
  rw [hinner, hneg_sum]

private theorem polyMul_neg_left (p q : Poly2) :
    polyMul (polyNeg p) q = polyNeg (polyMul p q) := by
  funext i j
  dsimp only [polyMul, polyNeg]
  have hneg_sum : ∀ (n : Nat) (f : Nat → Int), intSum n (fun t => -f t) = -intSum n f := by
    intro n f
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [intSum]
      rw [ih]
      omega
  have hinner : (fun u => intSum (j + 1) (fun v => -p u v * q (i - u) (j - v))) =
      (fun u => -intSum (j + 1) (fun v => p u v * q (i - u) (j - v))) := by
    funext u
    rw [← hneg_sum]
    apply intSum_congr
    intro v _
    exact Int.neg_mul _ _
  rw [hinner, hneg_sum]

private theorem polyAdd_zero_left (p : Poly2) : polyAdd polyZero p = p := by
  funext i j
  dsimp only [polyAdd, polyZero]
  omega

private theorem polyAdd_zero_right (p : Poly2) : polyAdd p polyZero = p := by
  funext i j
  dsimp only [polyAdd, polyZero]
  omega

private theorem polyAdd_neg_self (p : Poly2) : polyAdd (polyNeg p) p = polyZero := by
  funext i j
  dsimp only [polyAdd, polyNeg, polyZero]
  omega

private theorem polyAdd_self_neg (p : Poly2) : polyAdd p (polyNeg p) = polyZero := by
  funext i j
  dsimp only [polyAdd, polyNeg, polyZero]
  omega

private theorem polyNeg_neg (p : Poly2) : polyNeg (polyNeg p) = p := by
  funext i j
  dsimp only [polyNeg]
  omega

private theorem mulYpow_polyZero (b : Nat) : mulYpow b polyZero = polyZero := by
  funext i j
  simp only [mulYpow, polyZero, ite_self]

private theorem mulXpow_mulYpow_comm (p : Poly2) :
    mulXpow 1 (mulYpow 1 p) = mulYpow 1 (mulXpow 1 p) := by
  funext i j
  dsimp only [mulXpow, mulYpow]
  by_cases hi : 1 ≤ i <;> by_cases hj : 1 ≤ j <;> simp only [hi, hj, ↓reduceIte]

private theorem polyX_eq_mulXpow_one : polyX = mulXpow 1 polyOne := by
  funext i j
  dsimp only [polyX, mulXpow, polyOne]
  by_cases hi : 1 ≤ i
  · simp only [hi, ↓reduceIte]
    have hiff : (i = 1 ∧ j = 0) ↔ (i - 1 = 0 ∧ j = 0) := by omega
    by_cases h1 : i = 1 ∧ j = 0
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
  · have h1 : ¬ (i = 1 ∧ j = 0) := by omega
    simp only [hi, h1, ↓reduceIte]

private theorem polyY_eq_mulYpow_one : polyY = mulYpow 1 polyOne := by
  funext i j
  dsimp only [polyY, mulYpow, polyOne]
  by_cases hj : 1 ≤ j
  · simp only [hj, ↓reduceIte]
    have hiff : (i = 0 ∧ j = 1) ↔ (i = 0 ∧ j - 1 = 0) := by omega
    by_cases h1 : i = 0 ∧ j = 1
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
  · have h1 : ¬ (i = 0 ∧ j = 1) := by omega
    simp only [hj, h1, ↓reduceIte]

private theorem mulXpow_polyY_eq_mulYpow_polyX : mulXpow 1 polyY = mulYpow 1 polyX := by
  rw [polyX_eq_mulXpow_one, polyY_eq_mulYpow_one, mulXpow_mulYpow_comm]

private theorem koszul_properties :
    polyMatMul koszulD1 koszulD2 = (fun _ _ => polyZero) ∧
    polyMatMul koszulD1 koszulHx0 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
    (fun i j => polyAdd (polyMatMul koszulHx0 koszulD1 i j) (polyMatMul koszulD2 koszulHx1 i j)) =
      (fun i j => mulXpow 1 (polyMatId 2 i j)) ∧
    polyMatMul koszulHx1 koszulD2 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
    polyMatMul koszulD1 koszulHy0 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
    (fun i j => polyAdd (polyMatMul koszulHy0 koszulD1 i j) (polyMatMul koszulD2 koszulHy1 i j)) =
      (fun i j => mulYpow 1 (polyMatId 2 i j)) ∧
    polyMatMul koszulHy1 koszulD2 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
    (∀ i j, eval0 (koszulD2 i j) = 0) ∧
    (∀ i j, eval0 (koszulD1 i j) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [polyMatMul, polySumRange, koszulD1, koszulD2,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceDIte,
      polyAdd_zero_left, polyMul_neg_right, polyMul_x_left, polyMul_y_left,
      mulXpow_polyY_eq_mulYpow_polyX, polyAdd_neg_self]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [polyMatMul, polySumRange, koszulD1, koszulHx0, polyMatId,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceDIte, ↓reduceIte,
      polyAdd_zero_left, polyMul_zero_right, polyAdd_zero_right,
      polyMul_one_right, polyX_eq_mulXpow_one]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHx0, koszulHx1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte, ↓reduceIte,
        polyAdd_zero_left, polyMul_zero_right, polyAdd_zero_right,
        polyMul_one_left, polyX_eq_mulXpow_one]
    | 0, 1 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHx0, koszulHx1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte,
        (show (⟨0, hi⟩ : Fin 2) ≠ ⟨1, hj⟩ from fun h => Nat.noConfusion (congrArg Fin.val h)), ↓reduceIte,
        polyAdd_zero_left, polyMul_one_left, polyMul_one_right,
        polyAdd_self_neg, mulXpow_polyZero]
    | 1, 0 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHx0, koszulHx1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte,
        (show (⟨1, hi⟩ : Fin 2) ≠ ⟨0, hj⟩ from fun h => Nat.noConfusion (congrArg Fin.val h)), ↓reduceIte,
        polyAdd_zero_left, polyMul_zero_left, polyMul_zero_right, mulXpow_polyZero]
    | 1, 1 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHx0, koszulHx1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte, ↓reduceIte,
        polyAdd_zero_left, polyMul_zero_left, polyMul_one_right, polyX_eq_mulXpow_one]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [polyMatMul, polySumRange, koszulHx1, koszulD2, polyMatId,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceDIte, ↓reduceIte,
      polyAdd_zero_left, polyMul_zero_left, polyMul_one_left, polyX_eq_mulXpow_one]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [polyMatMul, polySumRange, koszulD1, koszulHy0, polyMatId,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceDIte, ↓reduceIte,
      polyAdd_zero_left, polyMul_zero_right, polyMul_one_right, polyY_eq_mulYpow_one]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHy0, koszulHy1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte, ↓reduceIte,
        polyAdd_zero_left, polyMul_zero_left, polyMul_neg_right, polyMul_one_right,
        polyNeg_neg, polyY_eq_mulYpow_one]
    | 0, 1 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHy0, koszulHy1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte,
        (show (⟨0, hi⟩ : Fin 2) ≠ ⟨1, hj⟩ from fun h => Nat.noConfusion (congrArg Fin.val h)), ↓reduceIte,
        polyAdd_zero_left, polyMul_zero_left, polyMul_zero_right, mulYpow_polyZero]
    | 1, 0 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHy0, koszulHy1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte,
        (show (⟨1, hi⟩ : Fin 2) ≠ ⟨0, hj⟩ from fun h => Nat.noConfusion (congrArg Fin.val h)), ↓reduceIte,
        polyAdd_zero_left, polyMul_one_left, polyMul_neg_right, polyMul_one_right,
        polyAdd_self_neg, mulYpow_polyZero]
    | 1, 1 =>
      simp only [polyMatMul, polySumRange, koszulD1, koszulD2, koszulHy0, koszulHy1, polyMatId,
        show 0 < 1 by decide, ↓reduceDIte, ↓reduceIte,
        polyAdd_zero_left, polyMul_one_left, polyMul_zero_right, polyAdd_zero_right,
        polyY_eq_mulYpow_one]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [polyMatMul, polySumRange, koszulHy1, koszulD2, polyMatId,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceDIte, ↓reduceIte,
      polyAdd_zero_left, polyMul_zero_left, polyAdd_zero_right,
      polyMul_neg_left, polyMul_neg_right, polyNeg_neg, polyMul_one_left, polyY_eq_mulYpow_one]
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 1, 0 => rfl
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl

-- Part 5: Negative answer to the numerical-obstruction question

private def globalKoszul : StrictlyPerfectComplex 2 where
  rk := fun k => match k.val with
    | 0 => 1
    | 1 => 2
    | _ => 1
  d0 := fun k => match k with
    | ⟨0, _⟩ => koszulD2
    | ⟨1, _⟩ => koszulD1
  d1 := fun k => match k with
    | ⟨0, _⟩ => koszulD2
    | ⟨1, _⟩ => koszulD1
  glue := fun _ _ _ => ⟨0, rfl⟩
  comp0 := fun k hk i j => by
    match k with
    | ⟨0, _⟩ => exact congrFun (congrFun koszul_properties.1 i) j
    | ⟨1, _⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 2) hk)
  comp1 := fun k hk i j => by
    match k with
    | ⟨0, _⟩ => exact congrFun (congrFun koszul_properties.1 i) j
    | ⟨1, _⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 2) hk)

private theorem no_numerical_obstruction
    (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    (hzero : ∀ {m n : Nat} (M : Fin m → Fin n → Int), (∀ i j, M i j = 0) → matRank M = 0) :
    ((1 : Int) - 2 + 1 = (0 : Int) - 0 + 0) ∧
    ¬ RealizesFiberBetti matRank (1, 2, 1) (0, 0, 0) ∧
    RealizesFiberBetti matRank (1, 2, 1) (1, 2, 1) ∧
    ¬ RealizesFiberBetti matRank (2, 4, 2) (0, 0, 0) ∧
    (1 + 1, 2 + 2, 1 + 1) = (2 + 0, 4 + 0, 2 + 0) := by
  refine ⟨by decide, ?_, ?_, ?_, rfl⟩
  · rintro ⟨F, h1, h2⟩
    have hsym := (strictly_perfect_fiber_symmetry 2 F).2.1
    rw [hsym] at h1
    have heq : (1, 2, 1) = (0, 0, 0) := h1.symm.trans h2
    exact absurd (congrArg Prod.fst heq) (by decide)
  · refine ⟨globalKoszul, ?_, ?_⟩
    · dsimp only
      have hz0 : matRank (fiberAt0_1 globalKoszul ⟨0, by decide⟩) = 0 :=
        hzero _ (fun i j => koszul_properties.2.2.2.2.2.2.2.1 i j)
      have hz1 : matRank (fiberAt0_1 globalKoszul ⟨1, by decide⟩) = 0 :=
        hzero _ (fun i j => koszul_properties.2.2.2.2.2.2.2.2 i j)
      rw [hz0, hz1]
      rfl
    · dsimp only
      have hz0 : matRank (fiberAt0_2 globalKoszul ⟨0, by decide⟩) = 0 :=
        hzero _ (fun i j => koszul_properties.2.2.2.2.2.2.2.1 i j)
      have hz1 : matRank (fiberAt0_2 globalKoszul ⟨1, by decide⟩) = 0 :=
        hzero _ (fun i j => koszul_properties.2.2.2.2.2.2.2.2 i j)
      rw [hz0, hz1]
      rfl
  · rintro ⟨F, h1, h2⟩
    have hsym := (strictly_perfect_fiber_symmetry 2 F).2.1
    rw [hsym] at h1
    have heq : (2, 4, 2) = (0, 0, 0) := h1.symm.trans h2
    exact absurd (congrArg Prod.fst heq) (by decide)

end OMA.S_mo_186198

theorem OMA.solution : type_of% @OMA.S_mo_186198.main := by
  refine ⟨OMA.S_mo_186198.algebraic_hartogs,
          OMA.S_mo_186198.bundle_triviality,
          OMA.S_mo_186198.strictly_perfect_fiber_symmetry,
          OMA.S_mo_186198.koszul_properties,
          OMA.S_mo_186198.no_numerical_obstruction⟩
