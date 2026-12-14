import OMAStatements.S_mo_433333

namespace OMA.S_mo_433333

/-! ### Section 1: Integer Sums and Polynomial Ring `ℤ[T]` -/

private lemma intSum_congr {n : Nat} {F G : Nat → Int} (h : ∀ j, j < n → F j = G j) :
    intSum n F = intSum n G := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private lemma intSum_zero {n : Nat} {F : Nat → Int} (h : ∀ j, j < n → F j = 0) :
    intSum n F = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m), Int.add_zero]

private lemma intSum_add {n : Nat} (F G : Nat → Int) :
    intSum n (fun j => F j + G j) = intSum n F + intSum n G := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum, ih]
    omega

private lemma intSum_mul_left (c : Int) (n : Nat) (F : Nat → Int) :
    c * intSum n F = intSum n (fun j => c * F j) := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum, Int.mul_add, ih]

private lemma intSum_mul_right (n : Nat) (F : Nat → Int) (c : Int) :
    intSum n F * c = intSum n (fun j => F j * c) := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum, Int.add_mul, ih]

private lemma intSum_add_right (n m : Nat) (F : Nat → Int) :
    intSum (n + m) F = intSum n F + intSum m (fun j => F (n + j)) := by
  induction m with
  | zero => simp [intSum]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [intSum, ih, Int.add_assoc]

private lemma intSum_reverse (n : Nat) (F : Nat → Int) :
    intSum n F = intSum n (fun j => F (n - 1 - j)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit : intSum (m + 1) (fun j => F (m - j)) =
        intSum 1 (fun j => F (m - j)) + intSum m (fun j => F (m - (1 + j))) := by
      have h := intSum_add_right 1 m (fun j => F (m - j))
      rw [Nat.add_comm 1 m] at h
      exact h
    simp only [Nat.add_sub_cancel]
    rw [hsplit]
    have h1 : intSum 1 (fun j => F (m - j)) = F m := by simp [intSum]
    rw [h1, Int.add_comm]
    simp only [intSum]
    congr 1
    rw [ih]
    apply intSum_congr
    intro j hj
    congr 1
    omega

private lemma intSum_single {n j0 : Nat} {F : Nat → Int}
    (hj0 : j0 < n) (h0 : ∀ j, j < n → j ≠ j0 → F j = 0) :
    intSum n F = F j0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj0)
  | succ m ih =>
    simp only [intSum]
    by_cases heq : j0 = m
    · subst heq
      rw [intSum_zero (fun j hj => h0 j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)), Int.zero_add]
    · have hlt : j0 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj0) heq
      rw [ih hlt (fun j hj hne => h0 j (Nat.lt_succ_of_lt hj) hne),
        h0 m (Nat.lt_succ_self m) (Ne.symm heq), Int.add_zero]

private lemma intSum_pair_cancel :
    ∀ (n : Nat) (F : Nat → Nat → Int),
      (∀ a b : Nat, a < b → b < n → F a (b - 1) + F b a = 0) →
      intSum n (fun i => intSum (n - 1) (fun j => F i j)) = 0
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, F, h => by
    change intSum (n + 2) (fun i => intSum (n + 1) (fun j => F i j)) = 0
    have hsplit_outer :
        intSum (n + 2) (fun i => intSum (n + 1) (fun j => F i j)) =
        intSum (n + 1) (fun i => intSum (n + 1) (fun j => F i j)) +
        intSum (n + 1) (fun j => F (n + 1) j) := rfl
    rw [hsplit_outer]
    have hsplit_inner :
        intSum (n + 1) (fun i => intSum (n + 1) (fun j => F i j)) =
        intSum (n + 1) (fun i => intSum n (fun j => F i j)) +
        intSum (n + 1) (fun i => F i n) := by
      rw [← intSum_add]
      rfl
    rw [hsplit_inner]
    have hih : intSum (n + 1) (fun i => intSum n (fun j => F i j)) = 0 :=
      intSum_pair_cancel (n + 1) F (fun a b hab hbn => h a b hab (Nat.lt_succ_of_lt hbn))
    rw [hih, Int.zero_add, ← intSum_add]
    apply intSum_zero
    intro i hi
    exact h i (n + 1) hi (Nat.lt_succ_self (n + 1))

private lemma polyEq_refl (p : Poly) : polyEq p p := fun _ => rfl
private lemma polyEq_symm {p q : Poly} (h : polyEq p q) : polyEq q p := fun k => (h k).symm
private lemma polyEq_trans {p q r : Poly} (h1 : polyEq p q) (h2 : polyEq q r) : polyEq p r :=
  fun k => (h1 k).trans (h2 k)

private lemma polyCoeff_nil (k : Nat) : polyCoeff [] k = 0 := rfl
private lemma polyCoeff_cons_zero (a : Int) (p : Poly) : polyCoeff (a :: p) 0 = a := rfl
private lemma polyCoeff_cons_succ (a : Int) (p : Poly) (k : Nat) :
    polyCoeff (a :: p) (k + 1) = polyCoeff p k := rfl

private lemma polyCoeff_one (k : Nat) : polyCoeff polyOne k = if k = 0 then 1 else 0 := by
  cases k <;> rfl

private lemma polyCoeff_shift_zero (p : Poly) : polyCoeff (polyShift p) 0 = 0 := rfl
private lemma polyCoeff_shift_succ (p : Poly) (k : Nat) :
    polyCoeff (polyShift p) (k + 1) = polyCoeff p k := rfl

private lemma polyCoeff_add (p q : Poly) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil => simp [polyAdd, polyCoeff_nil]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff_nil]
    | cons b qs =>
      cases k with
      | zero => rfl
      | succ k' => exact ih qs k'

private lemma polyCoeff_scale (c : Int) (p : Poly) (k : Nat) :
    polyCoeff (polyScale c p) k = c * polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyScale, polyCoeff_nil]
  | cons a ps ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private lemma polyCoeff_monomial (m k : Nat) :
    polyCoeff (polyMonomial m) k = if k = m then 1 else 0 := by
  induction m generalizing k with
  | zero =>
    cases k <;> rfl
  | succ m' ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change polyCoeff (polyMonomial m') k' = if k' + 1 = m' + 1 then 1 else 0
      rw [ih k']
      by_cases h : k' = m'
      · subst h; simp
      · simp [h]

private lemma polyCoeff_mul (p q : Poly) (k : Nat) :
    polyCoeff (polyMul p q) k = intSum (k + 1) (fun j => polyCoeff p j * polyCoeff q (k - j)) := by
  induction p generalizing k with
  | nil =>
    rw [polyMul, polyCoeff_nil]
    symm
    apply intSum_zero
    intro j _
    simp [polyCoeff_nil]
  | cons a ps ih =>
    simp only [polyMul, polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      simp [polyCoeff_shift_zero, intSum, polyCoeff_cons_zero]
    | succ k' =>
      rw [polyCoeff_shift_succ, ih k']
      have hsplit : intSum (k' + 2) (fun j => polyCoeff (a :: ps) j * polyCoeff q (k' + 1 - j)) =
          intSum 1 (fun j => polyCoeff (a :: ps) j * polyCoeff q (k' + 1 - j)) +
          intSum (k' + 1) (fun j => polyCoeff (a :: ps) (1 + j) * polyCoeff q (k' + 1 - (1 + j))) := by
        have h := intSum_add_right 1 (k' + 1) (fun j => polyCoeff (a :: ps) j * polyCoeff q (k' + 1 - j))
        rw [Nat.add_comm 1 (k' + 1)] at h
        exact h
      rw [hsplit]
      have h0 : intSum 1 (fun j => polyCoeff (a :: ps) j * polyCoeff q (k' + 1 - j)) =
          a * polyCoeff q (k' + 1) := by
        simp [intSum, polyCoeff_cons_zero]
      rw [h0]
      congr 1
      apply intSum_congr
      intro j _
      have h1 : 1 + j = j + 1 := Nat.add_comm 1 j
      have h2 : k' + 1 - (j + 1) = k' - j := by omega
      rw [h1, polyCoeff_cons_succ, h2]

private lemma polyAdd_comm (p q : Poly) : polyEq (polyAdd p q) (polyAdd q p) := by
  intro k
  simp only [polyCoeff_add, Int.add_comm]

private lemma polyAdd_assoc (p q r : Poly) :
    polyEq (polyAdd (polyAdd p q) r) (polyAdd p (polyAdd q r)) := by
  intro k
  simp only [polyCoeff_add, Int.add_assoc]

private lemma polyAdd_congr {p1 p2 q1 q2 : Poly} (hp : polyEq p1 p2) (hq : polyEq q1 q2) :
    polyEq (polyAdd p1 q1) (polyAdd p2 q2) := by
  intro k
  simp only [polyCoeff_add, hp k, hq k]

private lemma polyMul_comm (p q : Poly) : polyEq (polyMul p q) (polyMul q p) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul, intSum_reverse (k + 1)]
  apply intSum_congr
  intro j hj
  have h1 : k + 1 - 1 - j = k - j := by omega
  have h2 : k - (k - j) = j := by omega
  rw [h1, h2, Int.mul_comm]

private lemma polyMul_congr {p1 p2 q1 q2 : Poly} (hp : polyEq p1 p2) (hq : polyEq q1 q2) :
    polyEq (polyMul p1 q1) (polyMul p2 q2) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply intSum_congr
  intro j _
  rw [hp j, hq (k - j)]

private lemma polyMul_one_left (p : Poly) : polyEq (polyMul polyOne p) p := by
  intro k
  rw [polyCoeff_mul]
  rw [intSum_single (j0 := 0) (Nat.zero_lt_succ k)]
  · simp [polyCoeff_one]
  · intro j _ hne
    simp [polyCoeff_one, hne]

private lemma polyMul_one_right (p : Poly) : polyEq (polyMul p polyOne) p :=
  polyEq_trans (polyMul_comm p polyOne) (polyMul_one_left p)

private lemma polyMul_add_right (p q r : Poly) :
    polyEq (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← intSum_add]
  apply intSum_congr
  intro j _
  rw [polyCoeff_add, Int.mul_add]

private lemma polyMul_add_left (p q r : Poly) :
    polyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) :=
  polyEq_trans (polyMul_comm _ r)
    (polyEq_trans (polyMul_add_right r p q)
      (polyAdd_congr (polyMul_comm r p) (polyMul_comm r q)))

private lemma polyMul_shift_left (p q : Poly) :
    polyEq (polyMul (polyShift p) q) (polyShift (polyMul p q)) := by
  intro k
  simp only [polyShift, polyMul, polyCoeff_add, polyCoeff_scale]
  rw [Int.zero_mul, Int.zero_add]

private lemma polyMul_scale_left (c : Int) (p q : Poly) :
    polyEq (polyMul (polyScale c p) q) (polyScale c (polyMul p q)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, intSum_mul_left]
  apply intSum_congr
  intro j _
  rw [polyCoeff_scale, Int.mul_assoc]

private lemma polyMul_assoc (p q r : Poly) :
    polyEq (polyMul (polyMul p q) r) (polyMul p (polyMul q r)) := by
  induction p with
  | nil =>
    intro k
    simp [polyMul, polyCoeff_nil]
  | cons a ps ih =>
    have hL : polyEq (polyMul (polyMul (a :: ps) q) r)
        (polyAdd (polyMul (polyScale a q) r) (polyMul (polyShift (polyMul ps q)) r)) := by
      exact polyMul_add_left (polyScale a q) (polyShift (polyMul ps q)) r
    have h1 : polyEq (polyMul (polyScale a q) r) (polyScale a (polyMul q r)) :=
      polyMul_scale_left a q r
    have h2 : polyEq (polyMul (polyShift (polyMul ps q)) r) (polyShift (polyMul ps (polyMul q r))) :=
      polyEq_trans (polyMul_shift_left (polyMul ps q) r) (fun k => by
        cases k with
        | zero => rfl
        | succ k' => exact ih k')
    exact polyEq_trans hL (polyAdd_congr h1 h2)

/-- Cancellation in `ℤ[T]` for any polynomial `w` with constant term `1`. -/
private lemma polyMul_cancel_const_one {a b w : Poly}
    (hw0 : polyCoeff w 0 = 1) (heq : polyEq (polyMul a w) (polyMul b w)) :
    polyEq a b := by
  intro k
  have hstrong : ∀ m : Nat, ∀ j : Nat, j < m → polyCoeff a j = polyCoeff b j := by
    intro m
    induction m with
    | zero => intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
    | succ r ih =>
      intro j hj
      by_cases hlt : j < r
      · exact ih j hlt
      · have hjr : j = r := by omega
        subst hjr
        have hcoeff := heq j
        rw [polyCoeff_mul, polyCoeff_mul] at hcoeff
        simp only [intSum, Nat.sub_self, hw0, Int.mul_one] at hcoeff
        have hpref :
            intSum j (fun i => polyCoeff a i * polyCoeff w (j - i)) =
            intSum j (fun i => polyCoeff b i * polyCoeff w (j - i)) := by
          apply intSum_congr
          intro i hi
          rw [ih i hi]
        rw [hpref] at hcoeff
        omega
  exact hstrong (k + 1) k (Nat.lt_succ_self k)

private lemma polyEval_add (p q : Poly) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b qs =>
      simp only [polyAdd, polyEval, ih qs, Int.mul_add]
      omega

private lemma polyEval_scale (c : Int) (p : Poly) (x : Int) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a ps ih =>
    change c * a + x * polyEval (polyScale c ps) x = c * (a + x * polyEval ps x)
    rw [ih, Int.mul_add, ← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

private lemma polyEval_shift (p : Poly) (x : Int) :
    polyEval (polyShift p) x = x * polyEval p x := by
  simp [polyShift, polyEval]

private lemma polyEval_mul (p q : Poly) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a ps ih =>
    simp only [polyMul, polyEval, polyEval_add, polyEval_scale, polyEval_shift, ih]
    rw [Int.add_mul, Int.mul_assoc]

private lemma polyEval_zero_of_all_zero (p : Poly) (h : ∀ k, polyCoeff p k = 0) (x : Int) :
    polyEval p x = 0 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    have ha : a = 0 := h 0
    have hps : ∀ k, polyCoeff ps k = 0 := fun k => h (k + 1)
    simp [polyEval, ha, ih hps]

private lemma polyEval_congr {p q : Poly} (h : polyEq p q) (x : Int) :
    polyEval p x = polyEval q x := by
  induction p generalizing q with
  | nil =>
    exact (polyEval_zero_of_all_zero q (fun k => (h k).symm) x).symm
  | cons a ps ih =>
    cases q with
    | nil =>
      exact polyEval_zero_of_all_zero (a :: ps) h x
    | cons b qs =>
      have hab : a = b := h 0
      have htail : polyEq ps qs := fun k => h (k + 1)
      simp only [polyEval, hab, ih htail]

private lemma polyEval_monomial_neg_one (k : Nat) :
    polyEval (polyMonomial k) (-1) = orientSign k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : polyMonomial (m + 1) = polyShift (polyMonomial m) := rfl
    rw [h1, polyEval_shift, ih]
    unfold orientSign
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]

/-! ### Section 2: Oriented Faces, `removeAt`, and Theorem (1) `∂_q ∘ ∂_q = 0` -/

private lemma removeAt_length {α : Type} (L : List α) (i : Nat) (hi : i < L.length) :
    (removeAt L i).length = L.length - 1 := by
  induction L generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons x xs ih =>
    cases i with
    | zero => simp [removeAt]
    | succ i' =>
      simp only [removeAt, List.length_cons]
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      rw [ih i' hi']
      omega

private lemma isFace_tail {N : Nat} {a : Fin N} {xs : List (Fin N)} (h : IsFace (a :: xs)) :
    IsFace xs := by
  cases xs with
  | nil => trivial
  | cons b rest => exact h.2

private lemma isFace_head_lt_all {N : Nat} {a : Fin N} {xs : List (Fin N)}
    (h : IsFace (a :: xs)) : ∀ x ∈ xs, a.val < x.val := by
  induction xs generalizing a with
  | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
  | cons b rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 x hx')

private lemma mem_removeAt_imp {α : Type} {L : List α} {i : Nat} {x : α}
    (hx : x ∈ removeAt L i) : x ∈ L := by
  induction L generalizing i with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a xs ih =>
    cases i with
    | zero => exact List.mem_cons_of_mem a hx
    | succ i' =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hx')

private lemma isFace_cons_of_lt {N : Nat} {a : Fin N} {xs : List (Fin N)}
    (hlt : ∀ x ∈ xs, a.val < x.val) (hxs : IsFace xs) : IsFace (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons b rest => exact ⟨hlt b List.mem_cons_self, hxs⟩

private lemma isFace_removeAt {N : Nat} (X : List (Fin N)) (i : Nat) (h : IsFace X) :
    IsFace (removeAt X i) := by
  induction X generalizing i with
  | nil => trivial
  | cons a xs ih =>
    cases i with
    | zero => exact isFace_tail h
    | succ i' =>
      simp only [removeAt]
      exact isFace_cons_of_lt (fun x hx => isFace_head_lt_all h x (mem_removeAt_imp hx))
        (ih i' (isFace_tail h))

private lemma removeAt_inj_of_isFace {N : Nat} (X : List (Fin N)) (h : IsFace X)
    {i j : Nat} (hi : i < X.length) (hj : j < X.length)
    (heq : removeAt X i = removeAt X j) : i = j := by
  induction X generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [removeAt] at heq
        cases xs with
        | nil => simp at hj
        | cons b rest =>
          have hab : b = a := List.cons.inj heq |>.1
          have hlt : a.val < b.val := h.1
          rw [hab] at hlt
          exact False.elim (Nat.lt_irrefl _ hlt)
    | succ i' =>
      cases j with
      | zero =>
        simp only [removeAt] at heq
        cases xs with
        | nil => simp at hi
        | cons b rest =>
          have hab : a = b := List.cons.inj heq |>.1
          have hlt : a.val < b.val := h.1
          rw [hab] at hlt
          exact False.elim (Nat.lt_irrefl _ hlt)
      | succ j' =>
        simp only [removeAt] at heq
        have htail := (List.cons.inj heq).2
        exact congrArg Nat.succ (ih (isFace_tail h) (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) htail)

private lemma removeAt_removeAt_lt {α : Type} (X : List α) {a b : Nat}
    (hab : a < b) :
    removeAt (removeAt X a) (b - 1) = removeAt (removeAt X b) a := by
  induction X generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | zero =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl 0 hab)
      | succ b' => rfl
    | succ a' =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero _ hab)
      | succ b' =>
        have hab' : a' < b' := Nat.lt_of_succ_lt_succ hab
        have hbpos : 0 < b' := Nat.lt_of_le_of_lt (Nat.zero_le a') hab'
        have hbsub : b' + 1 - 1 = (b' - 1) + 1 := by omega
        simp only [removeAt, hbsub]
        exact congrArg (x :: ·) (ih hab')

private lemma orientSign_pred_mul (a b : Nat) (hb : 0 < b) :
    orientSign a * orientSign (b - 1) + orientSign b * orientSign a = 0 := by
  unfold orientSign
  by_cases ha : a % 2 = 0 <;> by_cases hbm : b % 2 = 0
  · have h1 : (b - 1) % 2 ≠ 0 := by omega
    simp [ha, hbm, h1]
  · have h1 : (b - 1) % 2 = 0 := by omega
    simp [ha, hbm, h1]
  · have h1 : (b - 1) % 2 ≠ 0 := by omega
    simp [ha, hbm, h1]
  · have h1 : (b - 1) % 2 = 0 := by omega
    simp [ha, hbm, h1]

/-- Theorem (1): General Salvetti chain complex identity `∂_q ∘ ∂_q = 0` for all `q ∈ ℤ`. -/
private lemma salvettiBoundarySq_eq_zero {N : Nat}
    (W : List (Fin N) → Poly) (Q : List (Fin N) → List (Fin N) → Poly) (q : Int)
    (hW0 : ∀ X : List (Fin N), IsFace X → polyCoeff (W X) 0 = 1)
    (hfac : ∀ (X : List (Fin N)) (i : Nat), IsFace X → i < X.length →
      polyEq (W X) (polyMul (Q X (removeAt X i)) (W (removeAt X i))))
    (X Z : List (Fin N)) (hX : IsFace X) :
    salvettiBoundarySq Q q X Z = 0 := by
  unfold salvettiBoundarySq salvettiBoundary
  let F : Nat → Nat → Int := fun i j =>
    orientSign i * polyEval (Q X (removeAt X i)) q *
      (if removeAt (removeAt X i) j = Z then
        orientSign j * polyEval (Q (removeAt X i) Z) q
       else 0)
  have hrew : intSum X.length (fun i =>
      orientSign i * polyEval (Q X (removeAt X i)) q *
        intSum (removeAt X i).length (fun j =>
          if removeAt (removeAt X i) j = Z then
            orientSign j * polyEval (Q (removeAt X i) Z) q else 0)) =
      intSum X.length (fun i => intSum (X.length - 1) (fun j => F i j)) := by
    apply intSum_congr
    intro i hi
    rw [removeAt_length X i hi, intSum_mul_left]
  rw [hrew]
  apply intSum_pair_cancel X.length F
  intro a b hab hb
  have ha : a < X.length := Nat.lt_trans hab hb
  have hcomm : removeAt (removeAt X a) (b - 1) = removeAt (removeAt X b) a :=
    removeAt_removeAt_lt X hab
  dsimp only [F]
  rw [hcomm]
  by_cases hZ : removeAt (removeAt X b) a = Z
  · simp only [hZ, ↓reduceIte]
    have hYa : IsFace (removeAt X a) := isFace_removeAt X a hX
    have hYb : IsFace (removeAt X b) := isFace_removeAt X b hX
    have hZface : IsFace Z := by
      rw [← hZ]
      exact isFace_removeAt (removeAt X b) a hYb
    have hb1_lt : b - 1 < (removeAt X a).length := by
      rw [removeAt_length X a ha]; omega
    have ha_lt : a < (removeAt X b).length := by
      rw [removeAt_length X b hb]; omega
    have h1 := hfac X a hX ha
    have h2 := hfac (removeAt X a) (b - 1) hYa hb1_lt
    rw [hcomm, hZ] at h2
    have h3 := hfac X b hX hb
    have h4 := hfac (removeAt X b) a hYb ha_lt
    rw [hZ] at h4
    have hL : polyEq (W X) (polyMul (polyMul (Q X (removeAt X a)) (Q (removeAt X a) Z)) (W Z)) :=
      polyEq_trans h1 (polyEq_trans (polyMul_congr (polyEq_refl _) h2) (polyEq_symm (polyMul_assoc _ _ _)))
    have hR : polyEq (W X) (polyMul (polyMul (Q X (removeAt X b)) (Q (removeAt X b) Z)) (W Z)) :=
      polyEq_trans h3 (polyEq_trans (polyMul_congr (polyEq_refl _) h4) (polyEq_symm (polyMul_assoc _ _ _)))
    have hQeq : polyEq (polyMul (Q X (removeAt X a)) (Q (removeAt X a) Z))
        (polyMul (Q X (removeAt X b)) (Q (removeAt X b) Z)) :=
      polyMul_cancel_const_one (hW0 Z hZface) (polyEq_trans (polyEq_symm hL) hR)
    have hEval : polyEval (Q X (removeAt X a)) q * polyEval (Q (removeAt X a) Z) q =
        polyEval (Q X (removeAt X b)) q * polyEval (Q (removeAt X b) Z) q := by
      rw [← polyEval_mul, ← polyEval_mul]
      exact polyEval_congr hQeq q
    let c : Int := polyEval (Q X (removeAt X b)) q * polyEval (Q (removeAt X b) Z) q
    have hterm1 : orientSign a * polyEval (Q X (removeAt X a)) q *
        (orientSign (b - 1) * polyEval (Q (removeAt X a) Z) q) =
        (orientSign a * orientSign (b - 1)) * c := by
      calc orientSign a * polyEval (Q X (removeAt X a)) q *
            (orientSign (b - 1) * polyEval (Q (removeAt X a) Z) q)
          = (orientSign a * orientSign (b - 1)) *
            (polyEval (Q X (removeAt X a)) q * polyEval (Q (removeAt X a) Z) q) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (polyEval (Q X (removeAt X a)) q),
              Int.mul_comm (polyEval (Q X (removeAt X a)) q) (orientSign (b - 1)),
              Int.mul_assoc (orientSign (b - 1)), ← Int.mul_assoc]
        _ = (orientSign a * orientSign (b - 1)) * c := by rw [hEval]
    have hterm2 : orientSign b * polyEval (Q X (removeAt X b)) q *
        (orientSign a * polyEval (Q (removeAt X b) Z) q) =
        (orientSign b * orientSign a) * c := by
      rw [Int.mul_assoc, ← Int.mul_assoc (polyEval (Q X (removeAt X b)) q),
        Int.mul_comm (polyEval (Q X (removeAt X b)) q) (orientSign a),
        Int.mul_assoc (orientSign a), ← Int.mul_assoc]
    rw [hterm1, hterm2, ← Int.add_mul, orientSign_pred_mul a b (Nat.lt_of_le_of_lt (Nat.zero_le a) hab),
      Int.zero_mul]
  · simp [hZ]

/-! ### Section 3: Theorem (2) — 2-Skeleton Dihedral Poincaré Formula and `H_1` -/

private lemma polyCoeff_qInt (m k : Nat) :
    polyCoeff (qInt m) k = if k < m then 1 else 0 := by
  induction m generalizing k with
  | zero => simp [qInt, polyCoeff_nil]
  | succ m' ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change polyCoeff (qInt m') k' = if k' + 1 < m' + 1 then 1 else 0
      rw [ih k']
      by_cases h : k' < m'
      · have h' : k' + 1 < m' + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ (k' + 1 < m' + 1) := by omega
        simp [h, h']

private lemma polyEval_qInt_neg_one (m : Nat) :
    polyEval (qInt m) (-1) = if m % 2 = 0 then 0 else 1 := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    change 1 + (-1) * polyEval (qInt m') (-1) = if (m' + 1) % 2 = 0 then 0 else 1
    rw [ih]
    by_cases h : m' % 2 = 0
    · have h1 : (m' + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (m' + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma polyCoeff_intSumPoly (n : Nat) (F : Nat → Poly) (k : Nat) :
    polyCoeff (dihedralPoincare.intSumPoly n F) k = intSum n (fun j => polyCoeff (F j) k) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [dihedralPoincare.intSumPoly, polyCoeff_add, intSum, ih]

private lemma polyMul_qInt_two (p : Poly) :
    polyEq (polyMul (qInt 2) p) (polyAdd p (polyShift p)) := by
  intro k
  simp only [qInt, List.replicate, polyMul, polyCoeff_add, polyCoeff_scale, Int.one_mul]
  cases k with
  | zero => simp [polyCoeff_shift_zero]
  | succ k' =>
    simp only [polyCoeff_shift_succ, polyCoeff_add, polyCoeff_scale, Int.one_mul]
    cases k' with
    | zero => simp [polyCoeff_shift_zero]
    | succ k'' => simp [polyCoeff_shift_succ, polyCoeff_nil]

private lemma dihedralPoincare_eq (m : Nat) :
    polyEq (dihedralPoincare m) (polyMul (qInt 2) (qInt m)) := by
  refine polyEq_trans ?_ (polyEq_symm (polyMul_qInt_two (qInt m)))
  intro k
  simp only [dihedralPoincare, polyCoeff_add, polyCoeff_intSumPoly]
  congr 1
  · rw [polyCoeff_qInt]
    by_cases hkm : k < m
    · simp only [hkm, ↓reduceIte]
      rw [intSum_single hkm]
      · simp [dihedralLen, polyCoeff_monomial]
      · intro j _ hne
        simp [dihedralLen, polyCoeff_monomial, Ne.symm hne]
    · simp only [hkm, ↓reduceIte]
      apply intSum_zero
      intro j hj
      have hne : k ≠ j := by omega
      simp [dihedralLen, polyCoeff_monomial, hne]
  · cases k with
    | zero =>
      rw [polyCoeff_shift_zero]
      apply intSum_zero
      intro j _
      simp [dihedralLen, polyCoeff_monomial]
    | succ k' =>
      rw [polyCoeff_shift_succ, polyCoeff_qInt]
      by_cases hkm : k' < m
      · simp only [hkm, ↓reduceIte]
        rw [intSum_single hkm]
        · simp [dihedralLen, polyCoeff_monomial]
        · intro j _ hne
          simp [dihedralLen, polyCoeff_monomial, Ne.symm hne]
      · simp only [hkm, ↓reduceIte]
        apply intSum_zero
        intro j hj
        have hne : k' ≠ j := by omega
        simp [dihedralLen, polyCoeff_monomial, hne]

private lemma skel2_boundary_vertex {N : Nat} (G : CoxeterGraph N) (v : Fin N) (Y : List (Fin N)) :
    salvettiBoundary (skel2Quot G) (-1) [v] Y = 0 := by
  simp only [salvettiBoundary, List.length_cons, List.length_nil, intSum, Int.zero_add, removeAt]
  by_cases hY : [] = Y
  · subst hY
    simp [skel2Quot, polyEval_qInt_neg_one]
  · simp [hY]

private lemma skel2_boundary_edge {N : Nat} (G : CoxeterGraph N) (u v : Fin N)
    (huv : u.val < v.val) (Y : List (Fin N)) :
    salvettiBoundary (skel2Quot G) (-1) [u, v] Y =
      (if G.m u v % 2 = 0 then 0 else 1) *
        ((if Y = [v] then 1 else 0) - (if Y = [u] then 1 else 0)) := by
  have hne : u ≠ v := fun h => by rw [h] at huv; exact Nat.lt_irrefl _ huv
  simp only [salvettiBoundary, List.length_cons, List.length_nil, intSum, Int.zero_add,
    removeAt, orientSign]
  by_cases hYv : Y = [v]
  · subst hYv
    have hvu : [u] ≠ [v] := fun h => hne (List.cons.inj h).1
    simp [hvu, hne.symm, skel2Quot, polyEval_qInt_neg_one]
  · by_cases hYu : Y = [u]
    · subst hYu
      have huv' : [v] ≠ [u] := fun h => hne (List.cons.inj h).1.symm
      simp [huv', hne, skel2Quot, polyEval_qInt_neg_one]
    · have h1 : [v] ≠ Y := Ne.symm hYv
      have h2 : [u] ≠ Y := Ne.symm hYu
      simp [h1, h2, hYv, hYu]

private lemma skel2_h1_cochains {N : Nat} (G : CoxeterGraph N) (f : Fin N → Int) :
    (∀ u v : Fin N, u.val < v.val → 2 ≤ G.m u v →
      f v * salvettiBoundary (skel2Quot G) (-1) [u, v] [v] +
      f u * salvettiBoundary (skel2Quot G) (-1) [u, v] [u] = 0) ↔
    (∀ u v : Fin N, OddReach G u v → f u = f v) := by
  constructor
  · intro hcoc u v hreach
    induction hreach with
    | refl _ => rfl
    | @step u' v' _ hedge _ ih =>
      rcases hedge with ⟨hne, hm2, hmod⟩
      have hval_ne : u'.val ≠ v'.val := fun h => hne (Fin.ext h)
      have huv_eq : f u' = f v' := by
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hc := hcoc u' v' hlt hm2
          rw [skel2_boundary_edge G u' v' hlt [v'], skel2_boundary_edge G u' v' hlt [u']] at hc
          have hvu : [v'] ≠ [u'] := fun h => hne (List.cons.inj h).1.symm
          have huv' : [u'] ≠ [v'] := fun h => hne (List.cons.inj h).1
          have hne0 : G.m u' v' % 2 ≠ 0 := by omega
          simp [hne0, hvu, huv'] at hc
          omega
        · have hm2' : 2 ≤ G.m v' u' := by rw [G.symm]; exact hm2
          have hmod' : G.m v' u' % 2 = 1 := by rw [G.symm]; exact hmod
          have hc := hcoc v' u' hgt hm2'
          rw [skel2_boundary_edge G v' u' hgt [u'], skel2_boundary_edge G v' u' hgt [v']] at hc
          have hvu : [v'] ≠ [u'] := fun h => hne (List.cons.inj h).1.symm
          have huv' : [u'] ≠ [v'] := fun h => hne (List.cons.inj h).1
          have hne0 : G.m v' u' % 2 ≠ 0 := by omega
          simp [hne0, hvu, huv'] at hc
          omega
      exact huv_eq.trans ih
  · intro hconst u v hlt hm2
    rw [skel2_boundary_edge G u v hlt [v], skel2_boundary_edge G u v hlt [u]]
    have hne : u ≠ v := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hvu : [v] ≠ [u] := fun h => hne (List.cons.inj h).1.symm
    have huv' : [u] ≠ [v] := fun h => hne (List.cons.inj h).1
    by_cases hmod : G.m u v % 2 = 0
    · simp [hmod]
    · have hmod1 : G.m u v % 2 = 1 := by omega
      have hfeq : f u = f v := hconst u v (OddReach.step ⟨hne, hm2, hmod1⟩ (OddReach.refl v))
      simp [hmod, hvu, huv', hfeq]
      omega

/-! ### Section 4: Theorem (3) — Right-Angled Artin Groups (RAAGs) -/

private lemma hypercubePoincare_eq (k : Nat) :
    polyEq (hypercubePoincare k) (polyPow (qInt 2) k) := by
  induction k with
  | zero => exact polyEq_refl _
  | succ m ih =>
    change polyEq (polyAdd (hypercubePoincare m) (polyShift (hypercubePoincare m)))
      (polyMul (qInt 2) (polyPow (qInt 2) m))
    refine polyEq_trans ?_ (polyEq_symm (polyMul_qInt_two (polyPow (qInt 2) m)))
    apply polyAdd_congr ih
    intro j
    cases j with
    | zero => rfl
    | succ j' => exact ih j'

private lemma raag_factor {N : Nat} (X : List (Fin N)) (i : Nat) (hi : i < X.length) :
    polyEq (raagPoincare X) (polyMul (raagQuot X (removeAt X i)) (raagPoincare (removeAt X i))) := by
  unfold raagPoincare raagQuot
  have hlen : X.length = (removeAt X i).length + 1 := by
    rw [removeAt_length X i hi]; omega
  rw [hlen]
  exact polyEq_trans (hypercubePoincare_eq _)
    (polyMul_congr (polyEq_refl _) (polyEq_symm (hypercubePoincare_eq _)))

private lemma raag_boundary_zero {N : Nat} (X Y : List (Fin N)) :
    salvettiBoundary raagQuot (-1) X Y = 0 := by
  unfold salvettiBoundary
  apply intSum_zero
  intro i _
  by_cases h : removeAt X i = Y
  · simp [h, raagQuot, polyEval_qInt_neg_one]
  · simp [h]

/-! ### Section 5: Theorem (4) — Type `A_N` (`q`-Binomial Formula & `B_4` 2-Torsion) -/

private lemma polyCoeff_qFact_zero (n : Nat) : polyCoeff (qFact n) 0 = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [qFact, polyCoeff_mul, intSum, Int.zero_add, Nat.sub_self, polyCoeff_qInt,
      Nat.zero_lt_succ, ↓reduceIte, ih, Int.one_mul]

private lemma qBinom_gt (n k : Nat) (h : n < k) : polyEq (qBinom n k) [] := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ k' => exact polyEq_refl _
  | succ m ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      have h1 : m < k' + 1 := by omega
      have h2 : m < k' := Nat.lt_of_succ_lt_succ h
      intro j
      simp only [qBinom, polyCoeff_add]
      have hA : polyCoeff (polyMul (polyMonomial (k' + 1)) (qBinom m (k' + 1))) j = 0 := by
        rw [polyCoeff_mul]
        apply intSum_zero
        intro i _
        rw [ih (k' + 1) h1 (j - i), polyCoeff_nil, Int.mul_zero]
      rw [hA, ih k' h2 j, polyCoeff_nil, Int.add_zero]

private lemma qBinom_self (n : Nat) : polyEq (qBinom n n) polyOne := by
  induction n with
  | zero => exact polyEq_refl _
  | succ m ih =>
    intro j
    simp only [qBinom, polyCoeff_add]
    have hA : polyCoeff (polyMul (polyMonomial (m + 1)) (qBinom m (m + 1))) j = 0 := by
      rw [polyCoeff_mul]
      apply intSum_zero
      intro i _
      rw [qBinom_gt m (m + 1) (Nat.lt_succ_self m) (j - i), polyCoeff_nil, Int.mul_zero]
    rw [hA, Int.zero_add, ih j]

private lemma qInt_split (a b : Nat) :
    polyEq (qInt (a + b)) (polyAdd (qInt a) (polyMul (polyMonomial a) (qInt b))) := by
  intro k
  rw [polyCoeff_qInt, polyCoeff_add, polyCoeff_qInt, polyCoeff_mul]
  by_cases hka : k < a
  · have hkab : k < a + b := by omega
    have h0 : intSum (k + 1) (fun j => polyCoeff (polyMonomial a) j * polyCoeff (qInt b) (k - j)) = 0 := by
      apply intSum_zero
      intro j hj
      have hne : j ≠ a := by omega
      simp [polyCoeff_monomial, hne]
    simp [hka, hkab, h0]
  · have ha_lt : a < k + 1 := by omega
    rw [intSum_single ha_lt]
    · simp only [polyCoeff_monomial, ↓reduceIte, Int.one_mul, polyCoeff_qInt]
      by_cases hkb : k - a < b
      · have hkab : k < a + b := by omega
        simp [hka, hkb, hkab]
      · have hkab : ¬ (k < a + b) := by omega
        simp [hka, hkb, hkab]
    · intro j _ hne
      simp [polyCoeff_monomial, hne]

private lemma qBinom_fact (n k : Nat) (hk : k ≤ n) :
    polyEq (qFact n) (polyMul (qBinom n k) (polyMul (qFact k) (qFact (n - k)))) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact polyEq_trans (polyEq_symm (polyMul_one_left _))
      (polyMul_congr (polyEq_refl _) (polyEq_symm (polyMul_one_left _)))
  | succ m ih =>
    cases k with
    | zero =>
      simp only [qBinom, Nat.sub_zero]
      exact polyEq_trans (polyEq_symm (polyMul_one_left _))
        (polyMul_congr (polyEq_refl _) (polyEq_symm (polyMul_one_left _)))
    | succ k' =>
      by_cases heq : k' = m
      · subst heq
        simp only [Nat.sub_self, qFact]
        have hself := qBinom_self (k' + 1)
        exact polyEq_trans (polyEq_symm (polyMul_one_left _))
          (polyMul_congr (polyEq_symm hself) (polyEq_symm (polyMul_one_right _)))
      · have hk'le : k' ≤ m := by omega
        have hk1le : k' + 1 ≤ m := by omega
        have hsub : m + 1 - (k' + 1) = m - k' := by omega
        have hsub' : m - k' = (m - (k' + 1)) + 1 := by omega
        rw [hsub]
        have hsplit : polyEq (qInt (m + 1))
            (polyAdd (qInt (k' + 1)) (polyMul (polyMonomial (k' + 1)) (qInt (m - k')))) := by
          have hadd : m + 1 = (k' + 1) + (m - k') := by omega
          rw [hadd]
          exact qInt_split (k' + 1) (m - k')
        have hstep : polyEq (qFact (m + 1))
            (polyAdd (polyMul (qInt (k' + 1)) (qFact m))
              (polyMul (polyMul (polyMonomial (k' + 1)) (qInt (m - k'))) (qFact m))) :=
          polyEq_trans (polyMul_congr hsplit (polyEq_refl (qFact m)))
            (polyMul_add_left _ _ _)
        -- Term 1: [k'+1]_T * [m]_T! = qBinom m k' * [k'+1]_T! * [m-k']_T!
        have hT1 : polyEq (polyMul (qInt (k' + 1)) (qFact m))
            (polyMul (qBinom m k') (polyMul (qFact (k' + 1)) (qFact (m - k')))) := by
          have hih1 := ih k' hk'le
          refine polyEq_trans (polyMul_congr (polyEq_refl _) hih1) ?_
          -- [k'+1] * (B * (F_k' * F_{m-k'})) = B * (([k'+1] * F_k') * F_{m-k'})
          have hA := polyEq_symm (polyMul_assoc (qInt (k' + 1)) (qBinom m k') (polyMul (qFact k') (qFact (m - k'))))
          have hB := polyMul_congr (polyMul_comm (qInt (k' + 1)) (qBinom m k'))
            (polyEq_refl (polyMul (qFact k') (qFact (m - k'))))
          have hC := polyMul_assoc (qBinom m k') (qInt (k' + 1)) (polyMul (qFact k') (qFact (m - k')))
          have hD := polyMul_congr (polyEq_refl (qBinom m k'))
            (polyEq_symm (polyMul_assoc (qInt (k' + 1)) (qFact k') (qFact (m - k'))))
          exact polyEq_trans hA (polyEq_trans hB (polyEq_trans hC hD))
        -- Term 2: (T^{k'+1} * [m-k']_T) * [m]_T! = (T^{k'+1} * qBinom m (k'+1)) * ([k'+1]_T! * [m-k']_T!)
        have hT2 : polyEq (polyMul (polyMul (polyMonomial (k' + 1)) (qInt (m - k'))) (qFact m))
            (polyMul (polyMul (polyMonomial (k' + 1)) (qBinom m (k' + 1)))
              (polyMul (qFact (k' + 1)) (qFact (m - k')))) := by
          have hih2 := ih (k' + 1) hk1le
          have hfact_sub : polyEq (polyMul (qInt (m - k')) (qFact (m - (k' + 1)))) (qFact (m - k')) := by
            rw [hsub']; exact polyEq_refl _
          refine polyEq_trans (polyMul_assoc (polyMonomial (k' + 1)) (qInt (m - k')) (qFact m)) ?_
          refine polyEq_trans (polyMul_congr (polyEq_refl _) (polyMul_congr (polyEq_refl _) hih2)) ?_
          refine polyEq_trans ?_ (polyEq_symm (polyMul_assoc (polyMonomial (k' + 1)) (qBinom m (k' + 1)) _))
          apply polyMul_congr (polyEq_refl (polyMonomial (k' + 1)))
          -- [m-k'] * (B2 * (F_{k'+1} * F_{m-k'-1})) = B2 * (F_{k'+1} * ([m-k'] * F_{m-k'-1}))
          have hA := polyEq_symm (polyMul_assoc (qInt (m - k')) (qBinom m (k' + 1)) (polyMul (qFact (k' + 1)) (qFact (m - (k' + 1)))))
          have hB := polyMul_congr (polyMul_comm (qInt (m - k')) (qBinom m (k' + 1)))
            (polyEq_refl (polyMul (qFact (k' + 1)) (qFact (m - (k' + 1)))))
          have hC := polyMul_assoc (qBinom m (k' + 1)) (qInt (m - k')) (polyMul (qFact (k' + 1)) (qFact (m - (k' + 1))))
          have hD : polyEq (polyMul (qInt (m - k')) (polyMul (qFact (k' + 1)) (qFact (m - (k' + 1)))))
              (polyMul (qFact (k' + 1)) (qFact (m - k'))) := by
            have h1 := polyEq_symm (polyMul_assoc (qInt (m - k')) (qFact (k' + 1)) (qFact (m - (k' + 1))))
            have h2 := polyMul_congr (polyMul_comm (qInt (m - k')) (qFact (k' + 1)))
              (polyEq_refl (qFact (m - (k' + 1))))
            have h3 := polyMul_assoc (qFact (k' + 1)) (qInt (m - k')) (qFact (m - (k' + 1)))
            have h4 := polyMul_congr (polyEq_refl (qFact (k' + 1))) hfact_sub
            exact polyEq_trans h1 (polyEq_trans h2 (polyEq_trans h3 h4))
          exact polyEq_trans hA (polyEq_trans hB (polyEq_trans hC (polyMul_congr (polyEq_refl _) hD)))
        refine polyEq_trans hstep (polyEq_trans (polyAdd_congr hT1 hT2) ?_)
        refine polyEq_trans (polyAdd_comm _ _) ?_
        exact polyEq_symm (polyMul_add_left _ _ _)

private lemma polyFold_mul_append (L1 L2 : List Nat) :
    polyEq ((L1 ++ L2).foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)
      (polyMul (L1.foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)
               (L2.foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)) := by
  induction L1 with
  | nil => exact polyEq_symm (polyMul_one_left _)
  | cons r rs ih =>
    simp only [List.cons_append, List.foldr_cons]
    exact polyEq_trans (polyMul_congr (polyEq_refl _) ih) (polyEq_symm (polyMul_assoc _ _ _))

private lemma anRunsAux_nonempty (p c : Nat) (L : List Nat) :
    ∃ r rs, anRunsAux p c L = r :: rs := by
  induction L generalizing p c with
  | nil => exact ⟨c, [], rfl⟩
  | cons x xs ih =>
    simp only [anRunsAux]
    split
    · exact ih x (c + 1)
    · exact ⟨c, anRunsAux x 1 xs, rfl⟩

private lemma anRunsAux_shift (p : Nat) (c : Nat) (L : List Nat) :
    anRunsAux p (c + 1) L =
      match anRunsAux p 1 L with
      | [] => [c + 1]
      | r :: rs => (c + r) :: rs := by
  induction L generalizing p c with
  | nil => simp [anRunsAux]
  | cons x xs ih =>
    simp only [anRunsAux]
    by_cases h : x = p + 1
    · subst h
      simp only [↓reduceIte]
      have h1 := ih (p + 1) (c + 1)
      have h2 := ih (p + 1) 1
      rw [h1, h2]
      rcases anRunsAux_nonempty (p + 1) 1 xs with ⟨r, rs, hne⟩
      rw [hne]
      simp only
      congr 1
      omega
    · simp [h]

/-- Dropping `countUp post x` consecutive successors from `post` exposes the remaining runs. -/
private lemma anRunsAux_countUp (x : Nat) (post : List Nat) :
    anRunsAux x 1 post =
      (countUp post x + 1) ::
        match post.drop (countUp post x) with
        | [] => []
        | y :: ys => anRunsAux y 1 ys := by
  induction post generalizing x with
  | nil => simp [anRunsAux, countUp]
  | cons y ys ih =>
    simp only [anRunsAux, countUp]
    by_cases h : y = x + 1
    · simp only [h, ↓reduceIte]
      rw [anRunsAux_shift, ih (x + 1)]
      have hdrop : ((x + 1) :: ys).drop (1 + countUp ys (x + 1)) = ys.drop (countUp ys (x + 1)) := by
        rw [Nat.add_comm 1]; rfl
      rw [hdrop]
      simp only [Nat.add_comm]
    · simp [h]

/-- Same decomposition starting from `post` itself (when `x` is removed). -/
private lemma anRuns_post_countUp (x : Nat) (post : List Nat) :
    (match post with | [] => [] | y :: ys => anRunsAux y 1 ys) =
      (if countUp post x = 0 then [] else [countUp post x]) ++
        match post.drop (countUp post x) with
        | [] => []
        | y :: ys => anRunsAux y 1 ys := by
  cases post with
  | nil => simp [countUp]
  | cons y ys =>
    simp only [countUp]
    by_cases h : y = x + 1
    · simp only [h, ↓reduceIte]
      have hne : 1 + countUp ys (x + 1) ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hdrop : ((x + 1) :: ys).drop (1 + countUp ys (x + 1)) = ys.drop (countUp ys (x + 1)) := by
        rw [Nat.add_comm 1]; rfl
      rw [hdrop, anRunsAux_countUp (x + 1) ys, Nat.add_comm 1]
      rfl
    · simp [h]

private lemma anRunsAux_prefix_invariant (p : Nat) (revRest : List Nat) (pre : List Nat)
    (hpre_lt : ∀ y ∈ pre, y < 1000000000 ∨ True) :
    let c := 1 + countDown revRest p
    ∃ (prefixRuns : List Nat) (lastVal lastLen : Nat),
      (∀ tail : List Nat,
        anRunsAux p c (pre ++ tail) = prefixRuns ++ anRunsAux lastVal lastLen tail) ∧
      (∀ x : Nat,
        countDown (pre.reverse ++ p :: revRest) x = if lastVal + 1 = x then lastLen else 0) ∧
      (lastVal = p ∨ lastVal ∈ pre) := by
  induction pre generalizing p revRest with
  | nil =>
    refine ⟨[], p, 1 + countDown revRest p, fun _ => rfl, fun x => ?_, Or.inl rfl⟩
    simp [countDown]
  | cons y ys ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    by_cases hy : y = p + 1
    · subst hy
      have hc' : 1 + countDown (p :: revRest) (p + 1) = (1 + countDown revRest p) + 1 := by
        simp only [countDown, ↓reduceIte]
        omega
      rcases ih (p + 1) (p :: revRest) (fun z _ => Or.inr trivial) with ⟨pr, lv, ll, hrun, hcd, hlv⟩
      refine ⟨pr, lv, ll, fun tail => ?_, hcd, ?_⟩
      · simp only [List.cons_append, anRunsAux, ↓reduceIte]
        rw [← hc']
        exact hrun tail
      · rcases hlv with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem (p + 1) hmem)
    · have hne : p + 1 ≠ y := Ne.symm hy
      have hc' : 1 + countDown (p :: revRest) y = 1 := by
        simp [countDown, hne]
      rcases ih y (p :: revRest) (fun z _ => Or.inr trivial) with ⟨pr, lv, ll, hrun, hcd, hlv⟩
      refine ⟨(1 + countDown revRest p) :: pr, lv, ll, fun tail => ?_, hcd, ?_⟩
      · simp only [List.cons_append, anRunsAux, hy, ↓reduceIte]
        congr 1
        rw [← hc']
        exact hrun tail
      · rcases hlv with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem y hmem)

private lemma polyFold_b_opt (b : Nat) (rest : List Nat) :
    polyEq (((if b = 0 then [] else [b]) ++ rest).foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)
      (polyMul (qFact (b + 1)) (rest.foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)) := by
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte, List.nil_append]
    have hq1 : polyEq (qFact 1) polyOne := by
      intro k; cases k <;> rfl
    exact polyEq_symm (polyEq_trans (polyMul_congr hq1 (polyEq_refl _)) (polyMul_one_left _))
  · simp only [hb, ↓reduceIte, List.singleton_append, List.foldr_cons]
    exact polyEq_refl _

private lemma isFace_split_vals {N : Nat} (X : List (Fin N)) (hX : IsFace X)
    (i : Nat) (hi : i < X.length) :
    ∃ x : Fin N,
      X[i]? = some x ∧
      X.map Fin.val = (X.take i).map Fin.val ++ x.val :: (X.drop (i + 1)).map Fin.val ∧
      (removeAt X i).map Fin.val = (X.take i).map Fin.val ++ (X.drop (i + 1)).map Fin.val ∧
      (∀ y ∈ (X.take i).map Fin.val, y < x.val) ∧
      (∀ z ∈ (X.drop (i + 1)).map Fin.val, x.val < z) := by
  induction X generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a xs ih =>
    cases i with
    | zero =>
      refine ⟨a, rfl, rfl, rfl, fun y hy => False.elim (List.not_mem_nil hy), fun z hz => ?_⟩
      rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      exact isFace_head_lt_all hX w hw
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      rcases ih (isFace_tail hX) i' hi' with ⟨x, hget, hmap, hrem, hpre, hpost⟩
      refine ⟨x, hget, ?_, ?_, ?_, hpost⟩
      · simp only [List.map_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        exact congrArg (a.val :: ·) hmap
      · simp only [removeAt, List.map_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        exact congrArg (a.val :: ·) hrem
      · intro y hy
        simp only [List.take_succ_cons, List.map_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have hx_mem : x ∈ xs := List.mem_of_getElem? hget
          exact isFace_head_lt_all hX x hx_mem
        · exact hpre y hy'

private lemma anQuot_at_removeAt {N : Nat} (X : List (Fin N)) (hX : IsFace X)
    (i : Nat) (hi : i < X.length) :
    anQuot X (removeAt X i) = anQuotAt X i := by
  unfold anQuot
  have hgen : ∀ (L : List (Fin N)) (k : Nat),
      k + L.length = X.length → k ≤ i →
      anQuot.findIdx X (removeAt X i) L k = anQuotAt X i := by
    intro L
    induction L with
    | nil => intro k hlen hki; simp at hlen; omega
    | cons _ rest ih =>
      intro k hlen hki
      simp only [anQuot.findIdx]
      by_cases hki_eq : k = i
      · subst hki_eq; simp
      · have hne : removeAt X k ≠ removeAt X i := fun heq =>
          hki_eq (removeAt_inj_of_isFace X hX (by simp at hlen; omega) hi heq)
        simp only [hne, ↓reduceIte]
        exact ih (k + 1) (by simp at hlen; omega) (by omega)
  exact hgen X 0 (Nat.zero_add _) (Nat.zero_le i)

private lemma anPoincare_split_lists (pre post : List Nat) (x : Nat)
    (hpre_lt : ∀ y ∈ pre, y < x) (hpost_gt : ∀ z ∈ post, x < z) :
    polyEq
      ((match pre ++ x :: post with | [] => [] | u :: us => anRunsAux u 1 us).foldr
        (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)
      (polyMul (qBinom (countDown pre.reverse x + countUp post x + 2)
        (countDown pre.reverse x + 1))
        ((match pre ++ post with | [] => [] | u :: us => anRunsAux u 1 us).foldr
          (fun r acc => polyMul (qFact (r + 1)) acc) polyOne)) := by
  let b := countUp post x
  let restRuns := match post.drop b with | [] => [] | y :: ys => anRunsAux y 1 ys
  let restProd := restRuns.foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne
  have hq1 : polyEq (qFact 1) polyOne := by
    intro k; cases k <;> rfl
  cases pre with
  | nil =>
    simp only [List.nil_append, List.reverse_nil, countDown, Nat.zero_add]
    rw [anRunsAux_countUp x post, anRuns_post_countUp x post]
    simp only [List.foldr_cons]
    have hR := polyFold_b_opt b restRuns
    have hqb := qBinom_fact (b + 2) 1 (by omega)
    have hsub : b + 2 - 1 = b + 1 := by omega
    rw [hsub] at hqb
    have hqb' : polyEq (qFact (b + 2)) (polyMul (qBinom (b + 2) 1) (qFact (b + 1))) :=
      polyEq_trans hqb (polyMul_congr (polyEq_refl _)
        (polyEq_trans (polyMul_congr hq1 (polyEq_refl _)) (polyMul_one_left _)))
    have h1 : polyEq (polyMul (qFact (b + 1 + 1)) restProd)
        (polyMul (polyMul (qBinom (b + 2) 1) (qFact (b + 1))) restProd) :=
      polyMul_congr hqb' (polyEq_refl restProd)
    exact polyEq_trans h1
      (polyEq_trans (polyMul_assoc _ _ _) (polyMul_congr (polyEq_refl _) (polyEq_symm hR)))
  | cons p pre' =>
    have hp_lt : p < x := hpre_lt p List.mem_cons_self
    have hpre'_lt : ∀ y ∈ pre', y < x := fun y hy => hpre_lt y (List.mem_cons_of_mem p hy)
    rcases anRunsAux_prefix_invariant p [] pre' (fun _ _ => Or.inr trivial) with
      ⟨pr, lv, ll, hrun, hcd, hlv⟩
    have hlv_lt : lv < x := by
      rcases hlv with rfl | hmem
      · exact hp_lt
      · exact hpre'_lt lv hmem
    have ha_eq : countDown (p :: pre').reverse x = if lv + 1 = x then ll else 0 := by
      rw [List.reverse_cons]
      exact hcd x
    have hpost_run : anRunsAux lv ll post =
        ll :: ((if b = 0 then [] else [b]) ++ restRuns) := by
      cases hpost_eq : post with
      | nil =>
        have hb0 : b = 0 := by dsimp only [b]; rw [hpost_eq]; rfl
        simp [anRunsAux, hb0, restRuns, hpost_eq]
      | cons y ys =>
        have hxy : x < y := hpost_gt y (by rw [hpost_eq]; exact List.mem_cons_self)
        have hne : y ≠ lv + 1 := by omega
        simp only [anRunsAux, hne, ↓reduceIte]
        congr 1
        have h := anRuns_post_countUp x post
        rw [hpost_eq] at h
        simpa [b, restRuns, hpost_eq] using h
    simp only [List.cons_append]
    have hLrun : anRunsAux p 1 (pre' ++ x :: post) = pr ++ anRunsAux lv ll (x :: post) :=
      hrun (x :: post)
    have hRrun : anRunsAux p 1 (pre' ++ post) = pr ++ anRunsAux lv ll post :=
      hrun post
    rw [hLrun, hRrun, hpost_run, ha_eq]
    let prProd := pr.foldr (fun r acc => polyMul (qFact (r + 1)) acc) polyOne
    have hfoldL := polyFold_mul_append pr (anRunsAux lv ll (x :: post))
    have hfoldR := polyFold_mul_append pr (ll :: ((if b = 0 then [] else [b]) ++ restRuns))
    refine polyEq_trans hfoldL (polyEq_trans ?_
      (polyMul_congr (polyEq_refl _) (polyEq_symm hfoldR)))
    let Q := qBinom ((if lv + 1 = x then ll else 0) + b + 2) ((if lv + 1 = x then ll else 0) + 1)
    let rhsTail := (ll :: ((if b = 0 then [] else [b]) ++ restRuns)).foldr
      (fun r acc => polyMul (qFact (r + 1)) acc) polyOne
    have hcomm_pr : polyEq (polyMul prProd (polyMul Q rhsTail)) (polyMul Q (polyMul prProd rhsTail)) :=
      polyEq_trans (polyEq_symm (polyMul_assoc prProd Q rhsTail))
        (polyEq_trans (polyMul_congr (polyMul_comm prProd Q) (polyEq_refl rhsTail))
          (polyMul_assoc Q prProd rhsTail))
    refine polyEq_trans ?_ hcomm_pr
    apply polyMul_congr (polyEq_refl prProd)
    by_cases hlvx : lv + 1 = x
    · subst hlvx
      dsimp only [Q, rhsTail]
      simp only [↓reduceIte, anRunsAux, List.foldr_cons]
      rw [anRunsAux_shift, anRunsAux_countUp (lv + 1) post]
      simp only [List.foldr_cons]
      have hqb := qBinom_fact (ll + b + 2) (ll + 1) (by omega)
      have hsub : ll + b + 2 - (ll + 1) = b + 1 := by omega
      rw [hsub] at hqb
      have hadd_eq : ll + (b + 1) + 1 = ll + b + 2 := by omega
      rw [hadd_eq]
      have hR := polyFold_b_opt b restRuns
      refine polyEq_trans (polyMul_congr hqb (polyEq_refl restProd)) ?_
      refine polyEq_trans (polyMul_assoc _ _ _) ?_
      apply polyMul_congr (polyEq_refl _)
      refine polyEq_trans (polyMul_assoc _ _ _) ?_
      exact polyMul_congr (polyEq_refl _) (polyEq_symm hR)
    · have hx_ne : x ≠ lv + 1 := Ne.symm hlvx
      dsimp only [Q, rhsTail]
      simp only [hlvx, hx_ne, ↓reduceIte, Nat.zero_add, anRunsAux, List.foldr_cons]
      rw [anRunsAux_countUp x post]
      simp only [List.foldr_cons]
      have hR := polyFold_b_opt b restRuns
      have hqb := qBinom_fact (b + 2) 1 (by omega)
      have hsub : b + 2 - 1 = b + 1 := by omega
      rw [hsub] at hqb
      have hqb' : polyEq (qFact (b + 2)) (polyMul (qBinom (b + 2) 1) (qFact (b + 1))) :=
        polyEq_trans hqb (polyMul_congr (polyEq_refl _)
          (polyEq_trans (polyMul_congr hq1 (polyEq_refl _)) (polyMul_one_left _)))
      have h1 : polyEq (polyMul (qFact (ll + 1)) (polyMul (qFact (b + 1 + 1)) restProd))
          (polyMul (qFact (ll + 1)) (polyMul (qBinom (b + 2) 1) (polyMul (qFact (b + 1)) restProd))) :=
        polyMul_congr (polyEq_refl _)
          (polyEq_trans (polyMul_congr hqb' (polyEq_refl _)) (polyMul_assoc _ _ _))
      refine polyEq_trans h1 ?_
      refine polyEq_trans (polyEq_symm (polyMul_assoc _ _ _)) ?_
      refine polyEq_trans (polyMul_congr (polyMul_comm _ _) (polyEq_refl _)) ?_
      refine polyEq_trans (polyMul_assoc _ _ _) ?_
      exact polyMul_congr (polyEq_refl _) (polyMul_congr (polyEq_refl _) (polyEq_symm hR))

private lemma anPoincare_factor {N : Nat} (X : List (Fin N)) (hX : IsFace X)
    (i : Nat) (hi : i < X.length) :
    polyEq (anPoincare X) (polyMul (anQuot X (removeAt X i)) (anPoincare (removeAt X i))) := by
  rw [anQuot_at_removeAt X hX i hi]
  rcases isFace_split_vals X hX i hi with ⟨x, hget, hmapX, hmapRem, hpre_lt, hpost_gt⟩
  unfold anPoincare anQuotAt anRuns
  rw [hget, hmapX, hmapRem]
  exact anPoincare_split_lists ((X.take i).map Fin.val) ((X.drop (i + 1)).map Fin.val) x.val
    hpre_lt hpost_gt

private lemma anPoincare_const_one {N : Nat} (X : List (Fin N)) :
    polyCoeff (anPoincare X) 0 = 1 := by
  unfold anPoincare
  induction (anRuns X) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldr_cons, polyCoeff_mul, intSum, Int.zero_add, Nat.sub_self,
      polyCoeff_qFact_zero, ih, Int.one_mul]


private lemma polyEval_qBinom_neg_one (n k : Nat) (hk : k ≤ n) :
    polyEval (qBinom n k) (-1) =
      if n % 2 = 0 ∧ k % 2 = 1 then 0 else (chooseNat (n / 2) (k / 2) : Int) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp [qBinom, polyEval, polyOne, chooseNat]
    | succ k' =>
      by_cases heq : k' = m
      · subst heq
        rw [polyEval_congr (qBinom_self (k' + 1)) (-1)]
        have hch : chooseNat ((k' + 1) / 2) ((k' + 1) / 2) = 1 := by
          have hself : ∀ r : Nat, chooseNat r r = 1 := by
            intro r
            induction r with
            | zero => rfl
            | succ r' ihr =>
              have hgt : ∀ a b : Nat, a < b → chooseNat a b = 0 := by
                intro a
                induction a with
                | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
                | succ a' iha =>
                  intro b hb
                  cases b with
                  | zero => omega
                  | succ b' =>
                    simp only [chooseNat, iha (b' + 1) (by omega), iha b' (by omega), Nat.add_zero]
              simp only [chooseNat, hgt r' (r' + 1) (Nat.lt_succ_self r'), Nat.zero_add, ihr]
          exact hself _
        have hnot : ¬ ((k' + 1) % 2 = 0 ∧ (k' + 1) % 2 = 1) := by omega
        simp [hnot, hch, polyOne, polyEval]
      · have hk'le : k' ≤ m := by omega
        have hk1le : k' + 1 ≤ m := by omega
        simp only [qBinom, polyEval_add, polyEval_mul, polyEval_monomial_neg_one]
        rw [ih (k' + 1) hk1le, ih k' hk'le]
        unfold orientSign
        by_cases hm : m % 2 = 0 <;> by_cases hk' : k' % 2 = 0
        · -- m even, k' even => m+1 odd, k'+1 odd
          have h1 : (k' + 1) % 2 = 1 := by omega
          have h2 : (m + 1) % 2 = 1 := by omega
          have h3 : (m + 1) / 2 = m / 2 := by omega
          have h4 : (k' + 1) / 2 = k' / 2 := by omega
          simp [hm, hk', h1, h2, h3, h4]
        · -- m even, k' odd => m+1 odd, k'+1 even
          have h1 : (k' + 1) % 2 = 0 := by omega
          have h2 : (m + 1) % 2 = 1 := by omega
          have h3 : (m + 1) / 2 = m / 2 := by omega
          have h4 : k' % 2 = 1 := by omega
          simp [hm, h1, h2, h3, h4]
        · -- m odd, k' even => m+1 even, k'+1 odd => result 0!
          have h1 : (k' + 1) % 2 = 1 := by omega
          have h2 : (m + 1) % 2 = 0 := by omega
          have h3 : (k' + 1) / 2 = k' / 2 := by omega
          simp [hm, hk', h1, h2, h3]
          omega
        · -- m odd, k' odd => m+1 even, k'+1 even => Pascal!
          have h1 : (k' + 1) % 2 = 0 := by omega
          have h2 : (m + 1) % 2 = 0 := by omega
          have h3 : (m + 1) / 2 = m / 2 + 1 := by omega
          have h4 : (k' + 1) / 2 = k' / 2 + 1 := by omega
          simp [hm, h1, h2, h3, h4, chooseNat, Int.natCast_add]


private lemma b4_boundary_3cell :
    let v0 : Fin 3 := ⟨0, by decide⟩
    let v1 : Fin 3 := ⟨1, by decide⟩
    let v2 : Fin 3 := ⟨2, by decide⟩
    (∀ Y : List (Fin 3),
      salvettiBoundary anQuot (-1) [v0, v1, v2] Y = if Y = [v0, v2] then -2 else 0) ∧
    (∀ Y : List (Fin 3),
      salvettiBoundary anQuot (-1) [v0, v2] Y = 0) := by
  let v0 : Fin 3 := ⟨0, by decide⟩
  let v1 : Fin 3 := ⟨1, by decide⟩
  let v2 : Fin 3 := ⟨2, by decide⟩
  constructor
  · intro Y
    by_cases hY1 : Y = [v0, v2]
    · subst hY1; decide
    · by_cases hY0 : Y = [v1, v2]
      · subst hY0; decide
      · by_cases hY2 : Y = [v0, v1]
        · subst hY2; decide
        · rw [if_neg hY1]
          unfold salvettiBoundary
          apply intSum_zero
          intro i hi
          match i with
          | 0 => exact if_neg (Ne.symm hY0)
          | 1 => exact if_neg (Ne.symm hY1)
          | 2 => exact if_neg (Ne.symm hY2)
          | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega)
  · intro Y
    by_cases hY0 : Y = [v2]
    · subst hY0; decide
    · by_cases hY1 : Y = [v0]
      · subst hY1; decide
      · unfold salvettiBoundary
        apply intSum_zero
        intro i hi
        match i with
        | 0 => exact if_neg (Ne.symm hY0)
        | 1 => exact if_neg (Ne.symm hY1)
        | _ + 2 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega)

end OMA.S_mo_433333

theorem OMA.solution : type_of% @OMA.S_mo_433333.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N W Q q hW0 hfac X Z hX
    exact OMA.S_mo_433333.salvettiBoundarySq_eq_zero W Q q hW0 hfac X Z hX
  · intro N G
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m _
      exact OMA.S_mo_433333.dihedralPoincare_eq m
    · intro u v _ _
      constructor
      · exact OMA.S_mo_433333.polyEq_trans
          (OMA.S_mo_433333.dihedralPoincare_eq (G.m u v))
          (OMA.S_mo_433333.polyMul_comm _ _)
      · exact OMA.S_mo_433333.polyEq_trans
          (OMA.S_mo_433333.dihedralPoincare_eq (G.m u v))
          (OMA.S_mo_433333.polyMul_comm _ _)
    · exact OMA.S_mo_433333.skel2_boundary_vertex G
    · intro u v huv _ heven Y
      rw [OMA.S_mo_433333.skel2_boundary_edge G u v huv Y]
      simp [heven]
    · intro u v huv _ hodd Y
      rw [OMA.S_mo_433333.skel2_boundary_edge G u v huv Y]
      have hne0 : G.m u v % 2 ≠ 0 := by omega
      simp [hne0]
    · exact OMA.S_mo_433333.skel2_h1_cochains G
  · intro N G hraag
    refine ⟨OMA.S_mo_433333.hypercubePoincare_eq, ?_, OMA.S_mo_433333.raag_factor,
      OMA.S_mo_433333.raag_boundary_zero⟩
    intro u v huv hm2
    have hne : u ≠ v := fun h => by rw [h] at huv; exact Nat.lt_irrefl _ huv
    have hm_eq : G.m u v = 2 := by
      rcases hraag u v hne with h0 | h2
      · omega
      · exact h2
    constructor
    · simp only [OMA.S_mo_433333.skel2Poincare, OMA.S_mo_433333.raagPoincare,
        List.length_cons, List.length_nil, hm_eq]
      exact OMA.S_mo_433333.polyEq_trans (OMA.S_mo_433333.dihedralPoincare_eq 2)
        (OMA.S_mo_433333.polyEq_trans
          (OMA.S_mo_433333.polyMul_congr (OMA.S_mo_433333.polyEq_refl _)
            (OMA.S_mo_433333.polyEq_symm (OMA.S_mo_433333.polyMul_one_right _)))
          (OMA.S_mo_433333.polyEq_symm (OMA.S_mo_433333.hypercubePoincare_eq 2)))
    · simp only [OMA.S_mo_433333.skel2Quot, OMA.S_mo_433333.raagQuot, hm_eq]
      exact OMA.S_mo_433333.polyEq_refl _
  · refine ⟨OMA.S_mo_433333.qBinom_fact, ?_, ?_, OMA.S_mo_433333.polyEval_qBinom_neg_one,
      OMA.S_mo_433333.b4_boundary_3cell⟩
    · intro N X i hX hi
      exact OMA.S_mo_433333.anPoincare_factor X hX i hi
    · intro N q X Z hX
      exact OMA.S_mo_433333.salvettiBoundarySq_eq_zero OMA.S_mo_433333.anPoincare
        OMA.S_mo_433333.anQuot q
        (fun Y _ => OMA.S_mo_433333.anPoincare_const_one Y)
        (fun Y i hY hi => OMA.S_mo_433333.anPoincare_factor Y hY i hi)
        X Z hX
