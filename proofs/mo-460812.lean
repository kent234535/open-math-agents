import OMAStatements.S_mo_460812

open OMA.S_mo_460812

/-! ### Part A: Constructive Rational Ring Algebra (`Q`) -/

private theorem qEq_refl (x : Q) : qEq x x := rfl

private theorem qEq_symm {x y : Q} (h : qEq x y) : qEq y x := h.symm

private theorem qEq_trans {x y z : Q} (h1 : qEq x y) (h2 : qEq y z) : qEq x z := by
  unfold qEq at h1 h2 ⊢
  have hy : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  have hmul : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hy hmul

private theorem qAdd_congr {x₁ x₂ y₁ y₂ : Q} (hx : qEq x₁ x₂) (hy : qEq y₁ y₂) :
    qEq (qAdd x₁ y₁) (qAdd x₂ y₂) := by
  unfold qEq at hx hy ⊢; unfold qAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : x₁.num * (y₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int)) =
      x₂.num * (y₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
    calc x₁.num * (y₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int))
        = (x₁.num * (x₂.den : Int)) * ((y₁.den : Int) * (y₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (y₁.den : Int), ← Int.mul_assoc]
      _ = (x₂.num * (x₁.den : Int)) * ((y₁.den : Int) * (y₂.den : Int)) := by rw [hx]
      _ = x₂.num * (y₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
            rw [Int.mul_assoc x₂.num, Int.mul_left_comm (x₁.den : Int) (y₁.den : Int),
                Int.mul_comm (x₁.den : Int) (y₂.den : Int), Int.mul_left_comm (y₁.den : Int) (y₂.den : Int),
                Int.mul_comm (y₁.den : Int) (x₁.den : Int), ← Int.mul_assoc x₂.num]
  have h2 : y₁.num * (x₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int)) =
      y₂.num * (x₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
    calc y₁.num * (x₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int))
        = (y₁.num * (y₂.den : Int)) * ((x₁.den : Int) * (x₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (x₂.den : Int) (y₂.den : Int),
                Int.mul_left_comm (x₁.den : Int), ← Int.mul_assoc]
      _ = (y₂.num * (y₁.den : Int)) * ((x₁.den : Int) * (x₂.den : Int)) := by rw [hy]
      _ = y₂.num * (x₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (x₁.den : Int) (x₂.den : Int),
                Int.mul_left_comm (y₁.den : Int), Int.mul_comm (y₁.den : Int) (x₁.den : Int), ← Int.mul_assoc]
  rw [h1, h2]

private theorem qNeg_congr {x y : Q} (h : qEq x y) : qEq (qNeg x) (qNeg y) := by
  unfold qEq at h ⊢; unfold qNeg
  rw [Int.neg_mul, Int.neg_mul, h]

private theorem qSub_congr {x₁ x₂ y₁ y₂ : Q} (hx : qEq x₁ x₂) (hy : qEq y₁ y₂) :
    qEq (qSub x₁ y₁) (qSub x₂ y₂) :=
  qAdd_congr hx (qNeg_congr hy)

private theorem qMul_congr {x₁ x₂ y₁ y₂ : Q} (hx : qEq x₁ x₂) (hy : qEq y₁ y₂) :
    qEq (qMul x₁ y₁) (qMul x₂ y₂) := by
  unfold qEq at hx hy ⊢; unfold qMul
  simp only [Int.natCast_mul]
  calc x₁.num * y₁.num * ((x₂.den : Int) * (y₂.den : Int))
      = (x₁.num * (x₂.den : Int)) * (y₁.num * (y₂.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm y₁.num, ← Int.mul_assoc]
    _ = (x₂.num * (x₁.den : Int)) * (y₂.num * (y₁.den : Int)) := by rw [hx, hy]
    _ = x₂.num * y₂.num * ((x₁.den : Int) * (y₁.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (x₁.den : Int), ← Int.mul_assoc]

private theorem qAdd_comm (x y : Q) : qEq (qAdd x y) (qAdd y x) := by
  unfold qEq qAdd; simp only [Int.natCast_mul]; rw [Int.add_comm, Int.mul_comm (x.den : Int)]

private theorem qAdd_assoc (x y z : Q) : qEq (qAdd (qAdd x y) z) (qAdd x (qAdd y z)) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : x.num * (y.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
      x.num * ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
    rw [Int.mul_assoc x.num, Int.mul_assoc (x.den : Int)]
  have h2 : y.num * (x.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
      y.num * (z.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
    rw [Int.mul_right_comm y.num (x.den : Int) (z.den : Int), Int.mul_assoc (x.den : Int)]
  have h3 : z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
      z.num * (y.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
    rw [Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc z.num]
    congr 1
    rw [Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
  rw [h1, h2, h3, Int.add_assoc]

private theorem qAdd_zero (x : Q) : qEq (qAdd x qZero) x := by
  unfold qEq qAdd qZero qInt; simp

private theorem qZero_add (x : Q) : qEq (qAdd qZero x) x :=
  qEq_trans (qAdd_comm qZero x) (qAdd_zero x)

private theorem qAdd_neg_cancel (x : Q) : qEq (qAdd x (qNeg x)) qZero := by
  unfold qEq qAdd qNeg qZero qInt; simp [Int.neg_mul]; omega

private theorem qNeg_add_cancel (x : Q) : qEq (qAdd (qNeg x) x) qZero :=
  qEq_trans (qAdd_comm (qNeg x) x) (qAdd_neg_cancel x)

private theorem qSub_self (x : Q) : qEq (qSub x x) qZero := qAdd_neg_cancel x

private theorem qSub_zero (x : Q) : qEq (qSub x qZero) x := by
  unfold qEq qSub qAdd qNeg qZero qInt; simp

private theorem qNeg_zero : qEq (qNeg qZero) qZero := by
  unfold qEq qNeg qZero qInt; decide

private theorem qNeg_neg (x : Q) : qEq (qNeg (qNeg x)) x := by
  unfold qEq qNeg; simp

private theorem qNeg_add (x y : Q) : qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := by
  unfold qEq qNeg qAdd; simp [Int.neg_add, Int.neg_mul]

private theorem qMul_comm (x y : Q) : qEq (qMul x y) (qMul y x) := by
  unfold qEq qMul; simp only [Int.natCast_mul]; rw [Int.mul_comm x.num, Int.mul_comm (x.den : Int)]

private theorem qMul_assoc (x y z : Q) : qEq (qMul (qMul x y) z) (qMul x (qMul y z)) := by
  unfold qEq qMul; simp only [Int.natCast_mul]; rw [Int.mul_assoc x.num, Int.mul_assoc (x.den : Int)]

private theorem qMul_one (x : Q) : qEq (qMul x qOne) x := by
  unfold qEq qMul qOne qInt; simp

private theorem qOne_mul (x : Q) : qEq (qMul qOne x) x :=
  qEq_trans (qMul_comm qOne x) (qMul_one x)

private theorem qMul_zero (x : Q) : qEq (qMul x qZero) qZero := by
  unfold qEq qMul qZero qInt; simp

private theorem qZero_mul (x : Q) : qEq (qMul qZero x) qZero :=
  qEq_trans (qMul_comm qZero x) (qMul_zero x)

private theorem qMul_add (x y z : Q) : qEq (qMul x (qAdd y z)) (qAdd (qMul x y) (qMul x z)) := by
  unfold qEq qMul qAdd
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
      x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    calc x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = (x.num * y.num) * ((z.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num y.num, Int.mul_assoc (x.num * y.num)]
      _ = (x.num * y.num) * (((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            congr 1
            calc (z.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
                = ((x.den : Int) * (z.den : Int)) * ((z.den : Int) * ((x.den : Int) * (y.den : Int))) := by
                    rw [Int.mul_comm ((x.den : Int) * (y.den : Int)), ← Int.mul_assoc,
                        Int.mul_comm (z.den : Int) ((x.den : Int) * (z.den : Int)), Int.mul_assoc]
              _ = ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
                    congr 1; rw [Int.mul_comm (z.den : Int), Int.mul_assoc]
      _ = x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  have h2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
      x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    calc x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = (x.num * z.num) * ((y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num z.num, Int.mul_assoc (x.num * z.num)]
      _ = (x.num * z.num) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            congr 1
            calc (y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
                = ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * ((x.den : Int) * (z.den : Int))) := by
                    rw [← Int.mul_assoc, Int.mul_comm (y.den : Int) ((x.den : Int) * (y.den : Int)), Int.mul_assoc]
              _ = ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
                    congr 1; rw [Int.mul_left_comm]
      _ = x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  rw [h1, h2]

private theorem qAdd_mul (x y z : Q) : qEq (qMul (qAdd x y) z) (qAdd (qMul x z) (qMul y z)) :=
  qEq_trans (qMul_comm _ _) (qEq_trans (qMul_add _ _ _) (qAdd_congr (qMul_comm _ _) (qMul_comm _ _)))

private theorem qMul_neg (x y : Q) : qEq (qMul x (qNeg y)) (qNeg (qMul x y)) := by
  unfold qEq qMul qNeg; simp [Int.mul_neg]

private theorem qNeg_mul (x y : Q) : qEq (qMul (qNeg x) y) (qNeg (qMul x y)) := by
  unfold qEq qMul qNeg; simp [Int.neg_mul]

private theorem qMul_sub (x y z : Q) : qEq (qMul x (qSub y z)) (qSub (qMul x y) (qMul x z)) :=
  qEq_trans (qMul_add x y (qNeg z)) (qAdd_congr (qEq_refl _) (qMul_neg x z))

private theorem qHalf_add_qHalf : qEq (qAdd qHalf qHalf) qOne := by decide

private theorem qAdd_eq_zero_iff {x y : Q} : qEq (qAdd x y) qZero ↔ qEq x (qNeg y) := by
  constructor
  · intro h
    have h1 := qAdd_congr h (qEq_refl (qNeg y))
    have h2 := qEq_trans (qEq_symm (qAdd_assoc x y (qNeg y)))
      (qEq_trans h1 (qZero_add (qNeg y)))
    exact qEq_trans (qEq_symm (qAdd_zero x))
      (qEq_trans (qAdd_congr (qEq_refl x) (qEq_symm (qAdd_neg_cancel y))) h2)
  · intro h
    exact qEq_trans (qAdd_congr h (qEq_refl y)) (qNeg_add_cancel y)

private theorem qSub_eq_zero_iff {x y : Q} : qEq (qSub x y) qZero ↔ qEq x y := by
  constructor
  · intro h; exact qEq_trans (qAdd_eq_zero_iff.mp h) (qNeg_neg y)
  · intro h; exact qEq_trans (qSub_congr h (qEq_refl y)) (qSub_self y)

private theorem qEq_of_add_right {x y z : Q} (h : qEq (qAdd x z) (qAdd y z)) : qEq x y := by
  have h1 := qAdd_congr h (qEq_refl (qNeg z))
  have hx := qEq_trans (qAdd_assoc x z (qNeg z))
    (qEq_trans (qAdd_congr (qEq_refl x) (qAdd_neg_cancel z)) (qAdd_zero x))
  have hy := qEq_trans (qAdd_assoc y z (qNeg z))
    (qEq_trans (qAdd_congr (qEq_refl y) (qAdd_neg_cancel z)) (qAdd_zero y))
  exact qEq_trans (qEq_symm hx) (qEq_trans h1 hy)

private theorem signQ_even (k : Nat) (h : k % 2 = 0) : signQ k = qOne := by
  unfold signQ; simp [h]

private theorem signQ_odd (k : Nat) (h : k % 2 = 1) : signQ k = qInt (-1) := by
  unfold signQ; simp [h]

private theorem signQ_add (a b : Nat) : qEq (signQ (a + b)) (qMul (signQ a) (signQ b)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    rw [signQ_even a ha, signQ_even b hb, signQ_even (a + b) hab]; decide
  · have hab : (a + b) % 2 = 1 := by omega
    rw [signQ_even a ha, signQ_odd b hb, signQ_odd (a + b) hab]; decide
  · have hab : (a + b) % 2 = 1 := by omega
    rw [signQ_odd a ha, signQ_even b hb, signQ_odd (a + b) hab]; decide
  · have hab : (a + b) % 2 = 0 := by omega
    rw [signQ_odd a ha, signQ_odd b hb, signQ_even (a + b) hab]; decide

private theorem signQ_mul_self (a : Nat) : qEq (qMul (signQ a) (signQ a)) qOne := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [signQ_even a ha]; decide
  · rw [signQ_odd a ha]; decide

private theorem signQ_succ (a : Nat) : qEq (signQ (a + 1)) (qNeg (signQ a)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have h1 : (a + 1) % 2 = 1 := by omega
    rw [signQ_even a ha, signQ_odd (a + 1) h1]; decide
  · have h1 : (a + 1) % 2 = 0 := by omega
    rw [signQ_odd a ha, signQ_even (a + 1) h1]; decide

private theorem signQ_neg_of_diff_one {a b c d : Nat}
    (h : a + b + 1 = c + d ∨ a + b = c + d + 1) :
    qEq (qMul (signQ a) (signQ b)) (qNeg (qMul (signQ c) (signQ d))) := by
  refine qEq_trans (qEq_symm (signQ_add a b)) (qEq_trans ?_ (qNeg_congr (signQ_add c d)))
  rcases h with h | h
  · have h1 : qEq (signQ (c + d)) (qNeg (signQ (a + b))) := by rw [← h]; exact signQ_succ (a + b)
    exact qEq_trans (qEq_symm (qNeg_neg _)) (qNeg_congr (qEq_symm h1))
  · rw [h]; exact signQ_succ (c + d)

/-! ### Part B: `formEq`, `finSum`, and `maskSum` Algebra -/

private theorem formEq_refl {n : Nat} (α : Form n) : formEq α α := fun _ => qEq_refl _
private theorem formEq_symm {n : Nat} {α β : Form n} (h : formEq α β) : formEq β α := fun I => qEq_symm (h I)
private theorem formEq_trans {n : Nat} {α β γ : Form n} (h1 : formEq α β) (h2 : formEq β γ) :
    formEq α γ := fun I => qEq_trans (h1 I) (h2 I)

private theorem formAdd_congr {n : Nat} {α₁ α₂ β₁ β₂ : Form n}
    (hα : formEq α₁ α₂) (hβ : formEq β₁ β₂) : formEq (formAdd α₁ β₁) (formAdd α₂ β₂) :=
  fun I => qAdd_congr (hα I) (hβ I)

private theorem formScale_congr {n : Nat} {c₁ c₂ : Q} {α₁ α₂ : Form n}
    (hc : qEq c₁ c₂) (hα : formEq α₁ α₂) : formEq (formScale c₁ α₁) (formScale c₂ α₂) :=
  fun I => qMul_congr hc (hα I)

private theorem finSum_congr : {n : Nat} → {f g : Fin n → Q} →
    (∀ i, qEq (f i) (g i)) → qEq (finSum f) (finSum g)
  | 0, _, _, _ => qEq_refl _
  | _ + 1, _, _, h => qAdd_congr (h 0) (finSum_congr (fun i => h i.succ))

private theorem finSum_zero : {n : Nat} → qEq (finSum (n := n) (fun _ => qZero)) qZero
  | 0 => qEq_refl _
  | _ + 1 => qEq_trans (qAdd_congr (qEq_refl _) finSum_zero) (qAdd_zero qZero)

private theorem finSum_add : {n : Nat} → (f g : Fin n → Q) →
    qEq (finSum (fun i => qAdd (f i) (g i))) (qAdd (finSum f) (finSum g))
  | 0, _, _ => qEq_symm (qAdd_zero qZero)
  | _ + 1, f, g => by
    unfold finSum
    have ih := finSum_add (fun i => f i.succ) (fun i => g i.succ)
    refine qEq_trans (qAdd_congr (qEq_refl _) ih) ?_
    refine qEq_trans (qAdd_assoc (f 0) (g 0) _) ?_
    refine qEq_trans (qAdd_congr (qEq_refl _)
      (qEq_trans (qEq_symm (qAdd_assoc (g 0) _ _))
        (qEq_trans (qAdd_congr (qAdd_comm (g 0) _) (qEq_refl _))
          (qAdd_assoc _ (g 0) _)))) ?_
    exact qEq_symm (qAdd_assoc (f 0) _ _)

private theorem finSum_neg : {n : Nat} → (f : Fin n → Q) →
    qEq (finSum (fun i => qNeg (f i))) (qNeg (finSum f))
  | 0, _ => qEq_symm qNeg_zero
  | _ + 1, f => by
    unfold finSum
    exact qEq_trans (qAdd_congr (qEq_refl _) (finSum_neg (fun i => f i.succ)))
      (qEq_symm (qNeg_add _ _))

private theorem finSum_sub {n : Nat} (f g : Fin n → Q) :
    qEq (finSum (fun i => qSub (f i) (g i))) (qSub (finSum f) (finSum g)) :=
  qEq_trans (finSum_add f (fun i => qNeg (g i))) (qAdd_congr (qEq_refl _) (finSum_neg g))

private theorem finSum_scale_left : {n : Nat} → (c : Q) → (f : Fin n → Q) →
    qEq (finSum (fun i => qMul c (f i))) (qMul c (finSum f))
  | 0, c, _ => qEq_symm (qMul_zero c)
  | _ + 1, c, f => by
    unfold finSum
    exact qEq_trans (qAdd_congr (qEq_refl _) (finSum_scale_left c (fun i => f i.succ)))
      (qEq_symm (qMul_add c _ _))

private theorem finSum_scale_right {n : Nat} (f : Fin n → Q) (c : Q) :
    qEq (finSum (fun i => qMul (f i) c)) (qMul (finSum f) c) :=
  qEq_trans (finSum_congr (fun i => qMul_comm (f i) c))
    (qEq_trans (finSum_scale_left c f) (qMul_comm c (finSum f)))

private theorem finSum_swap : {n m : Nat} → (f : Fin n → Fin m → Q) →
    qEq (finSum (fun i => finSum (fun j => f i j))) (finSum (fun j => finSum (fun i => f i j)))
  | 0, _, _ => qEq_symm finSum_zero
  | _ + 1, _, f => by
    change qEq (qAdd (finSum (fun j => f 0 j)) (finSum (fun i => finSum (fun j => f i.succ j))))
      (finSum (fun j => qAdd (f 0 j) (finSum (fun i => f i.succ j))))
    exact qEq_trans (qAdd_congr (qEq_refl _) (finSum_swap (fun i j => f i.succ j)))
      (qEq_symm (finSum_add (fun j => f 0 j) (fun j => finSum (fun i => f i.succ j))))

private theorem finSum_single : {n : Nat} → (a : Fin n) → (f : Fin n → Q) →
    (∀ i, i ≠ a → qEq (f i) qZero) → qEq (finSum f) (f a)
  | 0, a, _, _ => Fin.elim0 a
  | _ + 1, a, f, h => by
    revert h; refine Fin.cases ?_ ?_ a
    · intro h; unfold finSum
      have hz : qEq (finSum (fun i => f i.succ)) qZero :=
        qEq_trans (finSum_congr (fun i => h i.succ (Fin.succ_ne_zero i))) finSum_zero
      exact qEq_trans (qAdd_congr (qEq_refl _) hz) (qAdd_zero _)
    · intro a' h
      unfold finSum
      have h0 : qEq (f 0) qZero := h 0 (Fin.succ_ne_zero a').symm
      have ih := finSum_single a' (fun i => f i.succ)
        (fun i hne => h i.succ (fun heq => hne (Fin.succ_inj.mp heq)))
      exact qEq_trans (qAdd_congr h0 ih) (qZero_add _)

/-! ### Part C: Mask Combinatorics & `maskSum` -/

private theorem finAll_true_iff : {n : Nat} → {f : Fin n → Bool} →
    finAll f = true ↔ ∀ i, f i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, f => by
    unfold finAll
    rw [Bool.and_eq_true, finAll_true_iff]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i
    · intro h; exact ⟨h 0, fun i => h i.succ⟩

private theorem maskEq_true_iff {n : Nat} (I J : Mask n) : maskEq I J = true ↔ I = J := by
  unfold maskEq
  rw [finAll_true_iff]
  constructor
  · intro h; funext i; exact beq_iff_eq.mp (h i)
  · intro h i; subst h; simp

private theorem maskEq_refl {n : Nat} (I : Mask n) : maskEq I I = true :=
  (maskEq_true_iff I I).mpr rfl

private theorem maskDisjoint_true_iff {n : Nat} (I J : Mask n) :
    maskDisjoint I J = true ↔ ∀ i, ¬ (I i = true ∧ J i = true) := by
  unfold maskDisjoint
  rw [finAll_true_iff]
  constructor
  · intro h i ⟨hI, hJ⟩; have := h i; simp [hI, hJ] at this
  · intro h i; cases hI : I i <;> cases hJ : J i <;> simp
    exact h i ⟨hI, hJ⟩

private theorem finCount_congr : {n : Nat} → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → finCount f = finCount g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    unfold finCount; rw [h 0, finCount_congr (fun i => h i.succ)]

private theorem finCount_add_disjoint : {n : Nat} → (f g : Fin n → Bool) →
    (∀ i, ¬ (f i = true ∧ g i = true)) →
    finCount (fun i => f i || g i) = finCount f + finCount g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    unfold finCount
    have ih := finCount_add_disjoint (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    rw [ih]
    have h0 := h 0
    cases hf : f 0 <;> cases hg : g 0 <;> simp [hf, hg] at h0 ⊢ <;> omega

private theorem finCount_split : {n : Nat} → (f p : Fin n → Bool) →
    finCount f = finCount (fun i => p i && f i) + finCount (fun i => !(p i) && f i)
  | 0, _, _ => rfl
  | _ + 1, f, p => by
    unfold finCount
    have ih := finCount_split (fun i => f i.succ) (fun i => p i.succ)
    cases hp : p 0 <;> cases hf : f 0 <;> simp [hp, hf] <;> omega

private theorem finCount_false : {n : Nat} → finCount (n := n) (fun _ => false) = 0
  | 0 => rfl
  | _ + 1 => by unfold finCount; simp [finCount_false]

private theorem finCount_single : {n : Nat} → (a : Fin n) → (f : Fin n → Bool) →
    (∀ i, i ≠ a → f i = false) → finCount f = if f a then 1 else 0
  | 0, a, _, _ => Fin.elim0 a
  | _ + 1, a, f, h => by
    revert h; refine Fin.cases ?_ ?_ a
    · intro h; unfold finCount
      have hz : finCount (fun i => f i.succ) = 0 :=
        (finCount_congr (fun i => h i.succ (Fin.succ_ne_zero i))).trans finCount_false
      rw [hz]; omega
    · intro a' h
      unfold finCount
      have h0 : f 0 = false := h 0 (Fin.succ_ne_zero a').symm
      have ih := finCount_single a' (fun i => f i.succ)
        (fun i hne => h i.succ (fun heq => hne (Fin.succ_inj.mp heq)))
      simp [h0, ih]

private theorem finNatSum_congr : {n : Nat} → {f g : Fin n → Nat} →
    (∀ i, f i = g i) → finNatSum f = finNatSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by unfold finNatSum; rw [h 0, finNatSum_congr (fun i => h i.succ)]

private theorem finNatSum_zero : {n : Nat} → finNatSum (n := n) (fun _ => 0) = 0
  | 0 => rfl
  | _ + 1 => by unfold finNatSum; rw [finNatSum_zero]

private theorem finNatSum_add : {n : Nat} → (f g : Fin n → Nat) →
    finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold finNatSum
    have ih := finNatSum_add (fun i => f i.succ) (fun i => g i.succ)
    dsimp only at ih ⊢; omega

private theorem finNatSum_single : {n : Nat} → (a : Fin n) → (f : Fin n → Nat) →
    (∀ i, i ≠ a → f i = 0) → finNatSum f = f a
  | 0, a, _, _ => Fin.elim0 a
  | _ + 1, a, f, h => by
    revert h; refine Fin.cases ?_ ?_ a
    · intro h; unfold finNatSum
      have hz : finNatSum (fun i => f i.succ) = 0 :=
        (finNatSum_congr (fun i => h i.succ (Fin.succ_ne_zero i))).trans finNatSum_zero
      rw [hz]; omega
    · intro a' h
      unfold finNatSum
      have h0 : f 0 = 0 := h 0 (Fin.succ_ne_zero a').symm
      have ih := finNatSum_single a' (fun i => f i.succ)
        (fun i hne => h i.succ (fun heq => hne (Fin.succ_inj.mp heq)))
      omega

private theorem maskCountBelow_set_same {n : Nat} (K : Mask n) (a : Fin n) :
    maskCountBelow (maskSet K a) a = maskCountBelow K a := by
  unfold maskCountBelow maskSet
  apply finCount_congr; intro j
  by_cases hja : j = a
  · subst hja; simp
  · simp [hja]

private theorem maskCountBelow_clear_same {n : Nat} (K : Mask n) (a : Fin n) :
    maskCountBelow (maskClear K a) a = maskCountBelow K a := by
  unfold maskCountBelow maskClear
  apply finCount_congr; intro j
  by_cases hja : j = a
  · subst hja; simp
  · simp [hja]

private theorem maskCountBelow_set_of_false {n : Nat} (K : Mask n) (a b : Fin n)
    (hb : K b = false) :
    maskCountBelow (maskSet K b) a =
      maskCountBelow K a + if b.val < a.val then 1 else 0 := by
  unfold maskCountBelow
  have hdisj : ∀ j : Fin n,
      ¬ ((decide (j.val < a.val) && K j) = true ∧ (decide (j.val < a.val) && decide (j = b)) = true) := by
    intro j ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rw [h2.2, hb] at h1; exact Bool.noConfusion h1.2
  have heq : ∀ j : Fin n,
      (decide (j.val < a.val) && maskSet K b j) =
      ((decide (j.val < a.val) && K j) || (decide (j.val < a.val) && decide (j = b))) := by
    intro j; unfold maskSet
    by_cases hjb : j = b
    · subst hjb; cases decide (j.val < a.val) <;> simp [hb]
    · simp [hjb]
  rw [finCount_congr heq, finCount_add_disjoint _ _ hdisj]
  have hs := finCount_single b (fun j => decide (j.val < a.val) && decide (j = b))
    (fun j hne => by simp [hne])
  rw [hs]; simp

private theorem maskCountBelow_clear_of_true {n : Nat} (K : Mask n) (a b : Fin n)
    (hb : K b = true) :
    maskCountBelow K a =
      maskCountBelow (maskClear K b) a + if b.val < a.val then 1 else 0 := by
  have h1 : maskSet (maskClear K b) b = K := by
    funext j; unfold maskSet maskClear
    by_cases hjb : j = b
    · subst hjb; simp [hb]
    · simp [hjb]
  have h2 : maskClear K b b = false := by unfold maskClear; simp
  have h3 := maskCountBelow_set_of_false (maskClear K b) a b h2
  rw [h1] at h3; exact h3

private theorem maskSet_clear_same {n : Nat} (K : Mask n) (a : Fin n) (ha : K a = true) :
    maskSet (maskClear K a) a = K := by
  funext j; unfold maskSet maskClear
  by_cases hja : j = a
  · subst hja; simp [ha]
  · simp [hja]

private theorem maskClear_set_same {n : Nat} (K : Mask n) (a : Fin n) (ha : K a = false) :
    maskClear (maskSet K a) a = K := by
  funext j; unfold maskSet maskClear
  by_cases hja : j = a
  · subst hja; simp [ha]
  · simp [hja]

private theorem maskSet_set_comm {n : Nat} (K : Mask n) (a b : Fin n) :
    maskSet (maskSet K a) b = maskSet (maskSet K b) a := by
  funext j; unfold maskSet
  by_cases hjb : j = b <;> by_cases hja : j = a <;> simp [hja, hjb]

private theorem maskClear_clear_comm {n : Nat} (K : Mask n) (a b : Fin n) :
    maskClear (maskClear K a) b = maskClear (maskClear K b) a := by
  funext j; unfold maskClear
  by_cases hjb : j = b <;> by_cases hja : j = a <;> simp [hja, hjb]

private theorem maskSet_clear_comm {n : Nat} (K : Mask n) (a b : Fin n) (hne : a ≠ b) :
    maskSet (maskClear K b) a = maskClear (maskSet K a) b := by
  funext j; unfold maskSet maskClear
  by_cases hja : j = a
  · subst hja; simp [hne]
  · by_cases hjb : j = b <;> simp [hja, hjb, Ne.symm hne]

/-! ### Part D: CCR / Clifford Anticommutation Relations for `wedgeGen` and `iota` -/

private theorem wedgeGen_congr {n : Nat} (a : Fin n) {α β : Form n} (h : formEq α β) :
    formEq (wedgeGen a α) (wedgeGen a β) := by
  intro K; unfold wedgeGen
  split
  · exact qMul_congr (qEq_refl _) (h _)
  · exact qEq_refl _

private theorem iota_congr {n : Nat} (a : Fin n) {α β : Form n} (h : formEq α β) :
    formEq (iota a α) (iota a β) := by
  intro K; unfold iota
  split
  · exact qEq_refl _
  · exact qMul_congr (qEq_refl _) (h _)

private theorem wedgeGen_zero {n : Nat} (a : Fin n) : formEq (wedgeGen a (formZero (n := n))) formZero := by
  intro K; unfold wedgeGen formZero
  split
  · exact qMul_zero _
  · exact qEq_refl _

private theorem iota_zero {n : Nat} (a : Fin n) : formEq (iota a (formZero (n := n))) formZero := by
  intro K; unfold iota formZero
  split
  · exact qEq_refl _
  · exact qMul_zero _

private theorem wedgeGen_add {n : Nat} (a : Fin n) (α β : Form n) :
    formEq (wedgeGen a (formAdd α β)) (formAdd (wedgeGen a α) (wedgeGen a β)) := by
  intro K; unfold wedgeGen formAdd
  cases hKa : K a <;> simp only [hKa, Bool.false_eq_true, ↓reduceIte]
  · exact qEq_symm (qAdd_zero qZero)
  · exact qMul_add _ _ _

private theorem iota_add {n : Nat} (a : Fin n) (α β : Form n) :
    formEq (iota a (formAdd α β)) (formAdd (iota a α) (iota a β)) := by
  intro K; unfold iota formAdd
  cases hKa : K a <;> simp only [hKa, Bool.false_eq_true, ↓reduceIte]
  · exact qMul_add _ _ _
  · exact qEq_symm (qAdd_zero qZero)

private theorem wedgeGen_scale {n : Nat} (a : Fin n) (c : Q) (α : Form n) :
    formEq (wedgeGen a (formScale c α)) (formScale c (wedgeGen a α)) := by
  intro K; unfold wedgeGen formScale
  cases hKa : K a <;> simp only [hKa, Bool.false_eq_true, ↓reduceIte]
  · exact qEq_symm (qMul_zero c)
  · exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))

private theorem iota_scale {n : Nat} (a : Fin n) (c : Q) (α : Form n) :
    formEq (iota a (formScale c α)) (formScale c (iota a α)) := by
  intro K; unfold iota formScale
  cases hKa : K a <;> simp only [hKa, Bool.false_eq_true, ↓reduceIte]
  · exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
  · exact qEq_symm (qMul_zero c)

private theorem wedgeGen_finSum {n m : Nat} (a : Fin n) (f : Fin m → Form n) (K : Mask n) :
    qEq (wedgeGen a (fun J => finSum (fun i => f i J)) K)
        (finSum (fun i => wedgeGen a (f i) K)) := by
  unfold wedgeGen
  split
  · exact qEq_symm (finSum_scale_left _ _)
  · exact qEq_symm finSum_zero

private theorem iota_finSum {n m : Nat} (a : Fin n) (f : Fin m → Form n) (K : Mask n) :
    qEq (iota a (fun J => finSum (fun i => f i J)) K)
        (finSum (fun i => iota a (f i) K)) := by
  unfold iota
  split
  · exact qEq_symm finSum_zero
  · exact qEq_symm (finSum_scale_left _ _)

private theorem wedgeGen_anticomm {n : Nat} (a b : Fin n) (α : Form n) :
    formEq (formAdd (wedgeGen a (wedgeGen b α)) (wedgeGen b (wedgeGen a α))) formZero := by
  intro K; unfold formAdd wedgeGen formZero
  by_cases hab : a = b
  · subst hab
    cases hKa : K a
    · simp; exact qAdd_zero qZero
    · have hcl : maskClear K a a = false := by unfold maskClear; simp
      simp only [hcl, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_zero _)) (qAdd_zero qZero)
  · cases hKa : K a <;> cases hKb : K b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact qAdd_zero qZero
    · have hcl : maskClear K b a = false := by unfold maskClear; simp [hab, hKa]
      simp only [hcl, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero qZero)
    · have hcl : maskClear K a b = false := by unfold maskClear; simp [Ne.symm hab, hKb]
      simp only [hcl, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qMul_zero _) (qEq_refl _)) (qAdd_zero qZero)
    · have hcl1 : maskClear K a b = true := by unfold maskClear; simp [Ne.symm hab, hKb]
      have hcl2 : maskClear K b a = true := by unfold maskClear; simp [hab, hKa]
      simp only [hcl1, hcl2, ↓reduceIte]
      rw [maskClear_clear_comm K a b]
      have hc1 := maskCountBelow_clear_of_true K b a hKa
      have hc2 := maskCountBelow_clear_of_true K a b hKb
      have hval : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
      have hsum : (maskCountBelow K a + maskCountBelow (maskClear K a) b) + 1 =
          maskCountBelow K b + maskCountBelow (maskClear K b) a ∨
          maskCountBelow K a + maskCountBelow (maskClear K a) b =
          (maskCountBelow K b + maskCountBelow (maskClear K b) a) + 1 := by
        by_cases hlt : a.val < b.val
        · have hnot : ¬ b.val < a.val := by omega
          simp [hlt, hnot] at hc1 hc2; omega
        · have hlt2 : b.val < a.val := by omega
          simp [hlt, hlt2] at hc1 hc2; omega
      have hneg := signQ_neg_of_diff_one hsum
      refine qEq_trans (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))) ?_
      refine qEq_trans (qEq_symm (qAdd_mul _ _ _)) ?_
      exact qEq_trans (qMul_congr (qAdd_eq_zero_iff.mpr hneg) (qEq_refl _)) (qZero_mul _)

private theorem iota_anticomm {n : Nat} (a b : Fin n) (α : Form n) :
    formEq (formAdd (iota a (iota b α)) (iota b (iota a α))) formZero := by
  intro K; unfold formAdd iota formZero
  by_cases hab : a = b
  · subst hab
    cases hKa : K a
    · have hst : maskSet K a a = true := by unfold maskSet; simp
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_zero _)) (qAdd_zero qZero)
    · simp only [↓reduceIte]; exact qAdd_zero qZero
  · cases hKa : K a <;> cases hKb : K b
    · have hst1 : maskSet K a b = false := by unfold maskSet; simp [Ne.symm hab, hKb]
      have hst2 : maskSet K b a = false := by unfold maskSet; simp [hab, hKa]
      simp only [hst1, hst2, Bool.false_eq_true, ↓reduceIte]
      rw [maskSet_set_comm K a b]
      have hc1 := maskCountBelow_set_of_false K b a hKa
      have hc2 := maskCountBelow_set_of_false K a b hKb
      have hval : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
      have hsum : (maskCountBelow K a + maskCountBelow (maskSet K a) b) + 1 =
          maskCountBelow K b + maskCountBelow (maskSet K b) a ∨
          maskCountBelow K a + maskCountBelow (maskSet K a) b =
          (maskCountBelow K b + maskCountBelow (maskSet K b) a) + 1 := by
        by_cases hlt : a.val < b.val
        · have hnot : ¬ b.val < a.val := by omega
          simp [hlt, hnot] at hc1 hc2; omega
        · have hlt2 : b.val < a.val := by omega
          simp [hlt, hlt2] at hc1 hc2; omega
      have hneg := signQ_neg_of_diff_one hsum
      refine qEq_trans (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))) ?_
      refine qEq_trans (qEq_symm (qAdd_mul _ _ _)) ?_
      exact qEq_trans (qMul_congr (qAdd_eq_zero_iff.mpr hneg) (qEq_refl _)) (qZero_mul _)
    · have hst : maskSet K a b = true := by unfold maskSet; simp [Ne.symm hab, hKb]
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qMul_zero _) (qEq_refl _)) (qAdd_zero qZero)
    · have hst : maskSet K b a = true := by unfold maskSet; simp [hab, hKa]
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero qZero)
    · simp; exact qAdd_zero qZero

private theorem iota_wedgeGen_comm {n : Nat} (a b : Fin n) (α : Form n) :
    formEq (formAdd (iota a (wedgeGen b α)) (wedgeGen b (iota a α)))
           (if a = b then α else formZero) := by
  intro K; unfold formAdd iota wedgeGen
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    cases hKa : K a
    · have hst : maskSet K a a = true := by unfold maskSet; simp
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      rw [maskCountBelow_set_same, maskClear_set_same K a hKa]
      exact qEq_trans (qAdd_zero _)
        (qEq_trans (qEq_symm (qMul_assoc _ _ _))
          (qEq_trans (qMul_congr (signQ_mul_self _) (qEq_refl _)) (qOne_mul _)))
    · have hcl : maskClear K a a = false := by unfold maskClear; simp
      simp only [hcl, Bool.false_eq_true, ↓reduceIte]
      rw [maskCountBelow_clear_same, maskSet_clear_same K a hKa]
      exact qEq_trans (qZero_add _)
        (qEq_trans (qEq_symm (qMul_assoc _ _ _))
          (qEq_trans (qMul_congr (signQ_mul_self _) (qEq_refl _)) (qOne_mul _)))
  · simp only [hab, ↓reduceIte]; unfold formZero
    cases hKa : K a <;> cases hKb : K b
    · have hst : maskSet K a b = false := by unfold maskSet; simp [Ne.symm hab, hKb]
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qMul_zero _) (qEq_refl _)) (qAdd_zero qZero)
    · have hst : maskSet K a b = true := by unfold maskSet; simp [Ne.symm hab, hKb]
      have hcl : maskClear K b a = false := by unfold maskClear; simp [hab, hKa]
      simp only [hst, hcl, Bool.false_eq_true, ↓reduceIte]
      rw [maskSet_clear_comm K a b hab]
      have hc1 := maskCountBelow_set_of_false K b a hKa
      have hc2 := maskCountBelow_clear_of_true K a b hKb
      have hval : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
      have hsum : (maskCountBelow K a + maskCountBelow (maskSet K a) b) + 1 =
          maskCountBelow K b + maskCountBelow (maskClear K b) a ∨
          maskCountBelow K a + maskCountBelow (maskSet K a) b =
          (maskCountBelow K b + maskCountBelow (maskClear K b) a) + 1 := by
        by_cases hlt : a.val < b.val
        · have hnot : ¬ b.val < a.val := by omega
          simp [hlt, hnot] at hc1 hc2; omega
        · have hlt2 : b.val < a.val := by omega
          simp [hlt, hlt2] at hc1 hc2; omega
      have hneg := signQ_neg_of_diff_one hsum
      refine qEq_trans (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))) ?_
      refine qEq_trans (qEq_symm (qAdd_mul _ _ _)) ?_
      exact qEq_trans (qMul_congr (qAdd_eq_zero_iff.mpr hneg) (qEq_refl _)) (qZero_mul _)
    · simp; exact qAdd_zero qZero
    · have hcl : maskClear K b a = true := by unfold maskClear; simp [hab, hKa]
      simp only [hcl, ↓reduceIte]
      exact qEq_trans (qAdd_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero qZero)

/-! ### Part E: Wedge Product Linearity, `wedgeGen_wedge`, and `iota_wedge` -/

private theorem foldr_qAdd_congr {α : Type} : (l : List α) → {f g : α → Q} →
    (∀ x, qEq (f x) (g x)) →
    qEq (l.foldr (fun x acc => qAdd (f x) acc) qZero)
        (l.foldr (fun x acc => qAdd (g x) acc) qZero)
  | [], _, _, _ => qEq_refl _
  | _ :: xs, _, _, h => qAdd_congr (h _) (foldr_qAdd_congr xs h)

private theorem foldr_qAdd_zero {α : Type} : (l : List α) →
    qEq (l.foldr (fun _ acc => qAdd qZero acc) qZero) qZero
  | [] => qEq_refl _
  | _ :: xs => qEq_trans (qAdd_congr (qEq_refl _) (foldr_qAdd_zero xs)) (qAdd_zero qZero)

private theorem foldr_qAdd_add {α : Type} : (l : List α) → (f g : α → Q) →
    qEq (l.foldr (fun x acc => qAdd (qAdd (f x) (g x)) acc) qZero)
        (qAdd (l.foldr (fun x acc => qAdd (f x) acc) qZero)
              (l.foldr (fun x acc => qAdd (g x) acc) qZero))
  | [], _, _ => qEq_symm (qAdd_zero qZero)
  | x :: xs, f, g => by
    simp only [List.foldr_cons]
    refine qEq_trans (qAdd_congr (qEq_refl _) (foldr_qAdd_add xs f g)) ?_
    refine qEq_trans (qAdd_assoc (f x) (g x) _) ?_
    refine qEq_trans (qAdd_congr (qEq_refl _)
      (qEq_trans (qEq_symm (qAdd_assoc (g x) _ _))
        (qEq_trans (qAdd_congr (qAdd_comm (g x) _) (qEq_refl _))
          (qAdd_assoc _ (g x) _)))) ?_
    exact qEq_symm (qAdd_assoc (f x) _ _)

private theorem foldr_qAdd_scale_left {α : Type} : (l : List α) → (c : Q) → (f : α → Q) →
    qEq (l.foldr (fun x acc => qAdd (qMul c (f x)) acc) qZero)
        (qMul c (l.foldr (fun x acc => qAdd (f x) acc) qZero))
  | [], c, _ => qEq_symm (qMul_zero c)
  | _ :: xs, c, f => by
    simp only [List.foldr_cons]
    exact qEq_trans (qAdd_congr (qEq_refl _) (foldr_qAdd_scale_left xs c f)) (qEq_symm (qMul_add c _ _))

private theorem foldr_qAdd_append {α : Type} : (l₁ l₂ : List α) → (f : α → Q) →
    qEq ((l₁ ++ l₂).foldr (fun x acc => qAdd (f x) acc) qZero)
        (qAdd (l₁.foldr (fun x acc => qAdd (f x) acc) qZero)
              (l₂.foldr (fun x acc => qAdd (f x) acc) qZero))
  | [], _, _ => qEq_symm (qZero_add _)
  | x :: xs, l₂, f => by
    simp only [List.cons_append, List.foldr_cons]
    exact qEq_trans (qAdd_congr (qEq_refl _) (foldr_qAdd_append xs l₂ f))
      (qEq_symm (qAdd_assoc _ _ _))

private theorem foldr_qAdd_map {α β : Type} : (l : List α) → (g : α → β) → (f : β → Q) →
    qEq ((l.map g).foldr (fun y acc => qAdd (f y) acc) qZero)
        (l.foldr (fun x acc => qAdd (f (g x)) acc) qZero)
  | [], _, _ => qEq_refl _
  | _ :: xs, g, f => by
    simp only [List.map_cons, List.foldr_cons]
    exact qAdd_congr (qEq_refl _) (foldr_qAdd_map xs g f)

private theorem maskSum_congr {n : Nat} {f g : Mask n → Q} (h : ∀ I, qEq (f I) (g I)) :
    qEq (maskSum f) (maskSum g) :=
  foldr_qAdd_congr (allMasks n) h

private theorem maskSum_zero {n : Nat} : qEq (maskSum (n := n) (fun _ => qZero)) qZero :=
  foldr_qAdd_zero (allMasks n)

private theorem maskSum_add {n : Nat} (f g : Mask n → Q) :
    qEq (maskSum (fun I => qAdd (f I) (g I))) (qAdd (maskSum f) (maskSum g)) :=
  foldr_qAdd_add (allMasks n) f g

private theorem maskSum_scale_left {n : Nat} (c : Q) (f : Mask n → Q) :
    qEq (maskSum (fun I => qMul c (f I))) (qMul c (maskSum f)) :=
  foldr_qAdd_scale_left (allMasks n) c f

private theorem maskSum_single : {n : Nat} → (A : Mask n) → (f : Mask n → Q) →
    (∀ I, I ≠ A → qEq (f I) qZero) → qEq (maskSum f) (f A)
  | 0, A, f, _ => by
    unfold maskSum allMasks
    simp only [List.foldr_cons, List.foldr_nil]
    have hA : (fun i : Fin 0 => Fin.elim0 i) = A := by funext i; exact Fin.elim0 i
    rw [hA]; exact qAdd_zero _
  | n + 1, A, f, h => by
    unfold maskSum allMasks
    refine qEq_trans (foldr_qAdd_append _ _ f) ?_
    refine qEq_trans (qAdd_congr (foldr_qAdd_map _ _ f) (foldr_qAdd_map _ _ f)) ?_
    let A' : Mask n := fun i => A i.succ
    have hA_eq : ∀ b, A 0 = b → (fun i => Fin.cases b A' i) = A := by
      intro b hb; funext i
      refine Fin.cases ?_ ?_ i
      · exact hb.symm
      · intro j; rfl
    cases hA0 : A 0
    · have h1 : qEq (maskSum (fun I => f (fun i => Fin.cases false I i))) (f A) := by
        have hs := maskSum_single A' (fun I => f (fun i => Fin.cases false I i)) (by
          intro I hne
          apply h
          intro heq; apply hne; funext j
          have := congrFun heq j.succ; exact this)
        rw [hA_eq false hA0] at hs; exact hs
      have h2 : qEq (maskSum (fun I => f (fun i => Fin.cases true I i))) qZero :=
        qEq_trans (maskSum_congr (fun I => h _ (by
          intro heq; have := congrFun heq 0; simp [hA0] at this))) maskSum_zero
      exact qEq_trans (qAdd_congr h1 h2) (qAdd_zero _)
    · have h1 : qEq (maskSum (fun I => f (fun i => Fin.cases false I i))) qZero :=
        qEq_trans (maskSum_congr (fun I => h _ (by
          intro heq; have := congrFun heq 0; simp [hA0] at this))) maskSum_zero
      have h2 : qEq (maskSum (fun I => f (fun i => Fin.cases true I i))) (f A) := by
        have hs := maskSum_single A' (fun I => f (fun i => Fin.cases true I i)) (by
          intro I hne
          apply h
          intro heq; apply hne; funext j
          have := congrFun heq j.succ; exact this)
        rw [hA_eq true hA0] at hs; exact hs
      exact qEq_trans (qAdd_congr h1 h2) (qZero_add _)

private theorem finNatSum_ite_eq_finCount : {n : Nat} → (f : Fin n → Bool) →
    finNatSum (fun j => if f j then 1 else 0) = finCount f
  | 0, _ => rfl
  | _ + 1, f => by
    unfold finNatSum finCount
    rw [finNatSum_ite_eq_finCount (fun i => f i.succ)]

private theorem maskInvCount_set_left' {n : Nat} (I J : Mask n) (a : Fin n)
    (hIa : I a = false) :
    maskInvCount (maskSet I a) J = maskInvCount I J + maskCountBelow J a := by
  unfold maskInvCount maskCountBelow
  have hterm : ∀ j : Fin n,
      (if J j then finCount (fun i => decide (j.val < i.val) && maskSet I a i) else 0) =
      (if J j then finCount (fun i => decide (j.val < i.val) && I i) else 0) +
      (if decide (j.val < a.val) && J j then 1 else 0) := by
    intro j
    cases hJj : J j
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      have hdisj : ∀ i : Fin n,
          ¬ ((decide (j.val < i.val) && I i) = true ∧ (decide (j.val < i.val) && decide (i = a)) = true) := by
        intro i ⟨h1, h2⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        rw [h2.2, hIa] at h1; exact Bool.noConfusion h1.2
      have heq : ∀ i : Fin n,
          (decide (j.val < i.val) && maskSet I a i) =
          ((decide (j.val < i.val) && I i) || (decide (j.val < i.val) && decide (i = a))) := by
        intro i; unfold maskSet
        by_cases hia : i = a
        · subst hia; cases decide (j.val < i.val) <;> simp [hIa]
        · simp [hia]
      rw [finCount_congr heq, finCount_add_disjoint _ _ hdisj]
      rw [finCount_single a (fun i => decide (j.val < i.val) && decide (i = a))
        (fun i hne => by simp [hne])]
      simp
  rw [finNatSum_congr hterm, finNatSum_add, finNatSum_ite_eq_finCount]

private theorem maskInvCount_set_right {n : Nat} (I J : Mask n) (a : Fin n)
    (hIa : I a = false) (hJa : J a = false) :
    maskInvCount I (maskSet J a) + maskCountBelow I a = maskInvCount I J + maskDeg I := by
  unfold maskInvCount maskCountBelow maskDeg
  have hterm : ∀ j : Fin n,
      (if maskSet J a j then finCount (fun i => decide (j.val < i.val) && I i) else 0) =
      (if J j then finCount (fun i => decide (j.val < i.val) && I i) else 0) +
      (if j = a then finCount (fun i => decide (a.val < i.val) && I i) else 0) := by
    intro j; unfold maskSet
    by_cases hja : j = a
    · subst hja; simp [hJa]
    · simp [hja]
  rw [finNatSum_congr hterm, finNatSum_add]
  rw [finNatSum_single a (fun j => if j = a then finCount (fun i => decide (a.val < i.val) && I i) else 0)
    (fun j hne => by simp [hne])]
  simp only [↓reduceIte]
  have hsplit := finCount_split I (fun i => decide (i.val < a.val))
  have hge : finCount (fun i => !(decide (i.val < a.val)) && I i) =
      finCount (fun i => decide (a.val < i.val) && I i) := by
    apply finCount_congr; intro i
    by_cases hia : i = a
    · subst hia; simp [hIa]
    · have hne : i.val ≠ a.val := fun heq => hia (Fin.ext heq)
      by_cases hlt : i.val < a.val
      · have hgt : ¬ a.val < i.val := by omega
        simp [hlt, hgt]
      · have hgt : a.val < i.val := by omega
        simp [hlt, hgt]
  rw [hge] at hsplit; omega

private theorem maskCountBelow_union_disjoint {n : Nat} (I J : Mask n) (a : Fin n)
    (hdisj : maskDisjoint I J = true) :
    maskCountBelow (maskUnion I J) a = maskCountBelow I a + maskCountBelow J a := by
  unfold maskCountBelow maskUnion
  have hd := (maskDisjoint_true_iff I J).mp hdisj
  have heq : ∀ j : Fin n, (decide (j.val < a.val) && (I j || J j)) =
      ((decide (j.val < a.val) && I j) || (decide (j.val < a.val) && J j)) := by
    intro j; cases decide (j.val < a.val) <;> simp
  rw [finCount_congr heq]
  apply finCount_add_disjoint
  intro j ⟨h1, h2⟩
  simp only [Bool.and_eq_true] at h1 h2
  exact hd j ⟨h1.2, h2.2⟩

private theorem wedge_congr {n : Nat} {α₁ α₂ β₁ β₂ : Form n}
    (hα : formEq α₁ α₂) (hβ : formEq β₁ β₂) : formEq (wedge α₁ β₁) (wedge α₂ β₂) := by
  intro K; unfold wedge
  apply maskSum_congr; intro I
  apply maskSum_congr; intro J
  split
  · exact qMul_congr (qEq_refl _) (qMul_congr (hα I) (hβ J))
  · exact qEq_refl _

private theorem wedge_add_left' {n : Nat} (α₁ α₂ β : Form n) :
    formEq (wedge (formAdd α₁ α₂) β) (formAdd (wedge α₁ β) (wedge α₂ β)) := by
  intro K; unfold wedge formAdd
  refine qEq_trans (maskSum_congr (fun I => qEq_trans (maskSum_congr (fun J => ?_)) (maskSum_add _ _))) (maskSum_add _ _)
  split
  · exact qEq_trans (qMul_congr (qEq_refl _) (qAdd_mul _ _ _)) (qMul_add _ _ _)
  · exact qEq_symm (qAdd_zero qZero)

private theorem wedge_add_right {n : Nat} (α β₁ β₂ : Form n) :
    formEq (wedge α (formAdd β₁ β₂)) (formAdd (wedge α β₁) (wedge α β₂)) := by
  intro K; unfold wedge formAdd
  refine qEq_trans (maskSum_congr (fun I => qEq_trans (maskSum_congr (fun J => ?_)) (maskSum_add _ _))) (maskSum_add _ _)
  split
  · exact qEq_trans (qMul_congr (qEq_refl _) (qMul_add _ _ _)) (qMul_add _ _ _)
  · exact qEq_symm (qAdd_zero qZero)

private theorem wedge_zero_left {n : Nat} (β : Form n) : formEq (wedge formZero β) formZero := by
  intro K; unfold wedge formZero
  refine qEq_trans (maskSum_congr (fun I => qEq_trans (maskSum_congr (fun J => ?_)) maskSum_zero)) maskSum_zero
  split
  · exact qEq_trans (qMul_congr (qEq_refl _) (qZero_mul _)) (qMul_zero _)
  · exact qEq_refl _

private theorem wedge_zero_right {n : Nat} (α : Form n) : formEq (wedge α formZero) formZero := by
  intro K; unfold wedge formZero
  refine qEq_trans (maskSum_congr (fun I => qEq_trans (maskSum_congr (fun J => ?_)) maskSum_zero)) maskSum_zero
  split
  · exact qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)
  · exact qEq_refl _

private theorem wedge_scale_left {n : Nat} (c : Q) (α β : Form n) :
    formEq (wedge (formScale c α) β) (formScale c (wedge α β)) := by
  intro K; unfold wedge formScale
  refine qEq_trans (maskSum_congr (fun I => qEq_trans (maskSum_congr (fun J => ?_)) (maskSum_scale_left c _))) (maskSum_scale_left c _)
  split
  · exact qEq_trans (qMul_congr (qEq_refl _) (qMul_assoc _ _ _))
      (qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _)))
  · exact qEq_symm (qMul_zero c)

private theorem wedge_scale_right {n : Nat} (c : Q) (α β : Form n) :
    formEq (wedge α (formScale c β)) (formScale c (wedge α β)) := by
  intro K; unfold wedge formScale
  refine qEq_trans (maskSum_congr (fun I => qEq_trans (maskSum_congr (fun J => ?_)) (maskSum_scale_left c _))) (maskSum_scale_left c _)
  split
  · exact qEq_trans (qMul_congr (qEq_refl _)
      (qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))))
      (qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _)))
  · exact qEq_symm (qMul_zero c)

private theorem wedge_finSum_left {n m : Nat} (f : Fin m → Form n) (β : Form n) :
    formEq (wedge (fun I => finSum (fun k => f k I)) β)
           (fun K => finSum (fun k => wedge (f k) β K)) := by
  induction m with
  | zero => exact wedge_zero_left β
  | succ k ihk =>
    intro K
    have h1 := wedge_add_left' (f 0) (fun I => finSum (fun i => f i.succ I)) β K
    exact qEq_trans h1 (qAdd_congr (qEq_refl _) (ihk (fun i => f i.succ) K))

private theorem wedge_finSum_right {n m : Nat} (α : Form n) (f : Fin m → Form n) :
    formEq (wedge α (fun J => finSum (fun k => f k J)))
           (fun K => finSum (fun k => wedge α (f k) K)) := by
  induction m with
  | zero => exact wedge_zero_right α
  | succ k ihk =>
    intro K
    have h1 := wedge_add_right α (f 0) (fun J => finSum (fun i => f i.succ J)) K
    exact qEq_trans h1 (qAdd_congr (qEq_refl _) (ihk (fun i => f i.succ) K))

private theorem wedge_basis {n : Nat} (I J : Mask n) :
    formEq (wedge (formBasis I) (formBasis J))
           (if maskDisjoint I J then formScale (signQ (maskInvCount I J)) (formBasis (maskUnion I J)) else formZero) := by
  intro K; unfold wedge
  have h1 := maskSum_single I (fun I' => maskSum (fun J' =>
    if maskDisjoint I' J' && maskEq (maskUnion I' J') K then
      qMul (signQ (maskInvCount I' J')) (qMul (formBasis I I') (formBasis J J'))
    else qZero)) (by
    intro I' hne
    refine qEq_trans (maskSum_congr (fun J' => ?_)) maskSum_zero
    split
    · have hf : maskEq I I' = false := by
        cases h : maskEq I I'
        · rfl
        · exact absurd ((maskEq_true_iff I I').mp h).symm hne
      unfold formBasis; simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qMul_congr (qEq_refl _) (qZero_mul _)) (qMul_zero _)
    · exact qEq_refl _)
  refine qEq_trans h1 ?_
  have h2 := maskSum_single J (fun J' =>
    if maskDisjoint I J' && maskEq (maskUnion I J') K then
      qMul (signQ (maskInvCount I J')) (qMul (formBasis I I) (formBasis J J'))
    else qZero) (by
    intro J' hne
    split
    · have hf : maskEq J J' = false := by
        cases h : maskEq J J'
        · rfl
        · exact absurd ((maskEq_true_iff J J').mp h).symm hne
      unfold formBasis; simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)
    · exact qEq_refl _)
  refine qEq_trans h2 ?_
  unfold formBasis formScale formZero
  rw [maskEq_refl I, maskEq_refl J]
  cases hdj : maskDisjoint I J <;> cases hku : maskEq (maskUnion I J) K <;> simp [hku]
  · exact qEq_symm (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qMul_one qOne)) (qEq_refl _)

private theorem form_decomp {n : Nat} (α : Form n) (K : Mask n) :
    qEq (α K) (maskSum (fun I => qMul (α I) (formBasis I K))) := by
  refine qEq_symm (qEq_trans (maskSum_single K (fun I => qMul (α I) (formBasis I K)) (by
    intro I hne
    have hf : maskEq I K = false := by
      cases h : maskEq I K
      · rfl
      · exact absurd ((maskEq_true_iff I K).mp h) hne
    unfold formBasis; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact qMul_zero _)) ?_)
  unfold formBasis; rw [maskEq_refl K]; exact qMul_one _

private theorem wedgeGen_basis {n : Nat} (a : Fin n) (I : Mask n) :
    formEq (wedgeGen a (formBasis I))
           (if I a then formZero else formScale (signQ (maskCountBelow I a)) (formBasis (maskSet I a))) := by
  intro K; unfold wedgeGen formBasis formZero formScale
  cases hIa : I a <;> cases hKa : K a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : maskEq (maskSet I a) K = false := by
      cases h : maskEq (maskSet I a) K
      · rfl
      · have heq := (maskEq_true_iff _ _).mp h
        have := congrFun heq a; unfold maskSet at this; simp [hKa] at this
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact qEq_symm (qMul_zero _)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hEq : K = maskSet I a
    · subst hEq
      have h1 : maskEq I (maskClear (maskSet I a) a) = true := by
        rw [maskClear_set_same I a hIa]; exact maskEq_refl I
      have h2 : maskEq (maskSet I a) (maskSet I a) = true := maskEq_refl _
      rw [h1, h2, maskCountBelow_set_same]
    · have h1 : maskEq I (maskClear K a) = false := by
        cases h : maskEq I (maskClear K a)
        · rfl
        · have heq := (maskEq_true_iff I (maskClear K a)).mp h
          exact absurd (by rw [heq, maskSet_clear_same K a hKa]) hEq
      have h2 : maskEq (maskSet I a) K = false := by
        cases h : maskEq (maskSet I a) K
        · rfl
        · exact absurd ((maskEq_true_iff (maskSet I a) K).mp h).symm hEq
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qMul_zero _) (qEq_symm (qMul_zero _))
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    have h1 : maskEq I (maskClear K a) = false := by
      cases h : maskEq I (maskClear K a)
      · rfl
      · have heq := (maskEq_true_iff I (maskClear K a)).mp h
        have := congrFun heq a; unfold maskClear at this; simp [hIa] at this
    simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact qMul_zero _

private theorem iota_basis {n : Nat} (a : Fin n) (M : Mask n) :
    formEq (iota a (formBasis M))
           (if M a then formScale (signQ (maskCountBelow M a)) (formBasis (maskClear M a)) else formZero) := by
  intro K; unfold iota formBasis formScale formZero
  cases hMa : M a <;> cases hKa : K a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hf : maskEq M (maskSet K a) = false := by
      cases h : maskEq M (maskSet K a)
      · rfl
      · have heq := (maskEq_true_iff _ _).mp h
        have := congrFun heq a; unfold maskSet at this; simp [hMa] at this
    simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact qMul_zero _
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hEq : K = maskClear M a
    · subst hEq
      have h1 : maskEq M (maskSet (maskClear M a) a) = true := by
        rw [maskSet_clear_same M a hMa]; exact maskEq_refl M
      have h2 : maskEq (maskClear M a) (maskClear M a) = true := maskEq_refl _
      rw [h1, h2, maskCountBelow_clear_same]
    · have h1 : maskEq M (maskSet K a) = false := by
        cases h : maskEq M (maskSet K a)
        · rfl
        · have heq := (maskEq_true_iff _ _).mp h
          exact absurd (by rw [heq, maskClear_set_same K a hKa]) hEq
      have h2 : maskEq (maskClear M a) K = false := by
        cases h : maskEq (maskClear M a) K
        · rfl
        · exact absurd ((maskEq_true_iff _ _).mp h).symm hEq
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact qEq_trans (qMul_zero _) (qEq_symm (qMul_zero _))
  · simp only [↓reduceIte]
    have h2 : maskEq (maskClear M a) K = false := by
      cases h : maskEq (maskClear M a) K
      · rfl
      · have heq := (maskEq_true_iff _ _).mp h
        have := congrFun heq a; unfold maskClear at this; simp [hKa] at this
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact qEq_symm (qMul_zero _)

private theorem signQ_eq_of_mod_eq {a b : Nat} (h : a % 2 = b % 2) : qEq (signQ a) (signQ b) := by
  unfold signQ; simp [h]

private theorem wedgeGen_wedge_basis {n : Nat} (a : Fin n) (I J : Mask n) :
    formEq (wedgeGen a (wedge (formBasis I) (formBasis J)))
           (wedge (wedgeGen a (formBasis I)) (formBasis J)) := by
  have hL : formEq (wedgeGen a (wedge (formBasis I) (formBasis J)))
      (if maskDisjoint I J then formScale (signQ (maskInvCount I J)) (wedgeGen a (formBasis (maskUnion I J))) else formZero) := by
    refine formEq_trans (wedgeGen_congr a (wedge_basis I J)) ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact wedgeGen_zero a
    · simp only [↓reduceIte]; exact wedgeGen_scale a _ _
  refine formEq_trans hL (formEq_symm (formEq_trans (wedge_congr (wedgeGen_basis a I) (formEq_refl _)) ?_))
  cases hIa : I a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine formEq_trans (wedge_scale_left _ _ _) (formEq_trans (formScale_congr (qEq_refl _) (wedge_basis (maskSet I a) J)) ?_)
    cases hJa : J a
    · have hdj_iff : maskDisjoint (maskSet I a) J = maskDisjoint I J := by
        cases h1 : maskDisjoint (maskSet I a) J <;> cases h2 : maskDisjoint I J <;> try rfl
        · exfalso
          have hd2 := (maskDisjoint_true_iff I J).mp h2
          have hd1 : maskDisjoint (maskSet I a) J = true := (maskDisjoint_true_iff _ _).mpr (by
            intro i ⟨hA, hB⟩; unfold maskSet at hA
            by_cases hia : i = a
            · subst hia; rw [hJa] at hB; exact Bool.noConfusion hB
            · simp [hia] at hA; exact hd2 i ⟨hA, hB⟩)
          rw [h1] at hd1; exact Bool.noConfusion hd1
        · exfalso
          have hd1 := (maskDisjoint_true_iff _ _).mp h1
          have hd2 : maskDisjoint I J = true := (maskDisjoint_true_iff _ _).mpr (by
            intro i ⟨hA, hB⟩
            apply hd1 i; refine ⟨?_, hB⟩; unfold maskSet
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia, hA])
          rw [h2] at hd2; exact Bool.noConfusion hd2
      rw [hdj_iff]
      cases hdj : maskDisjoint I J
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro K; unfold formScale formZero; exact qMul_zero _
      · simp only [↓reduceIte]
        have hu : maskUnion (maskSet I a) J = maskSet (maskUnion I J) a := by
          funext i; unfold maskUnion maskSet
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        have hUa : maskUnion I J a = false := by unfold maskUnion; simp [hIa, hJa]
        refine formEq_symm (formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_basis a (maskUnion I J))) ?_)
        simp only [hUa, Bool.false_eq_true, ↓reduceIte]
        rw [hu, maskInvCount_set_left' I J a hIa, maskCountBelow_union_disjoint I J a hdj]
        intro K; unfold formScale
        refine qEq_trans (qEq_symm (qMul_assoc _ _ _)) (qEq_trans ?_ (qMul_assoc _ _ _))
        apply qMul_congr _ (qEq_refl _)
        refine qEq_trans (qEq_symm (signQ_add _ _)) (qEq_trans (signQ_eq_of_mod_eq (by omega)) (signQ_add _ _))
    · have hdj1 : maskDisjoint (maskSet I a) J = false := by
        cases h : maskDisjoint (maskSet I a) J
        · rfl
        · exfalso; exact (maskDisjoint_true_iff _ _).mp h a ⟨by unfold maskSet; simp, hJa⟩
      simp only [hdj1, Bool.false_eq_true, ↓reduceIte]
      cases hdj : maskDisjoint I J
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro K; unfold formScale formZero; exact qMul_zero _
      · simp only [↓reduceIte]
        have hUa : maskUnion I J a = true := by unfold maskUnion; simp [hJa]
        refine formEq_symm (formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_basis a (maskUnion I J))) ?_)
        simp only [hUa, ↓reduceIte]
        intro K; unfold formScale formZero; exact qEq_trans (qMul_zero _) (qEq_symm (qMul_zero _))
  · simp only [↓reduceIte]
    refine formEq_trans (wedge_zero_left _) ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact formEq_refl _
    · simp only [↓reduceIte]
      have hUa : maskUnion I J a = true := by unfold maskUnion; simp [hIa]
      refine formEq_symm (formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_basis a (maskUnion I J))) ?_)
      simp only [hUa, ↓reduceIte]
      intro K; unfold formScale formZero; exact qMul_zero _

private theorem wedge_wedgeGen_basis {n : Nat} (a : Fin n) (I J : Mask n) :
    formEq (wedge (formBasis I) (wedgeGen a (formBasis J)))
           (formScale (signQ (maskDeg I)) (wedgeGen a (wedge (formBasis I) (formBasis J)))) := by
  have hR : formEq (formScale (signQ (maskDeg I)) (wedgeGen a (wedge (formBasis I) (formBasis J))))
      (if maskDisjoint I J then formScale (qMul (signQ (maskDeg I)) (signQ (maskInvCount I J))) (wedgeGen a (formBasis (maskUnion I J))) else formZero) := by
    refine formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_congr a (wedge_basis I J))) ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_zero a)) ?_
      intro K; unfold formScale formZero; exact qMul_zero _
    · simp only [↓reduceIte]
      refine formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_scale a _ _)) ?_
      intro K; unfold formScale; exact qEq_symm (qMul_assoc _ _ _)
  refine formEq_trans (wedge_congr (formEq_refl _) (wedgeGen_basis a J)) (formEq_trans ?_ (formEq_symm hR))
  cases hJa : J a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine formEq_trans (wedge_scale_right _ _ _) (formEq_trans (formScale_congr (qEq_refl _) (wedge_basis I (maskSet J a))) ?_)
    cases hIa : I a
    · have hdj_iff : maskDisjoint I (maskSet J a) = maskDisjoint I J := by
        cases h1 : maskDisjoint I (maskSet J a) <;> cases h2 : maskDisjoint I J <;> try rfl
        · exfalso
          have hd2 := (maskDisjoint_true_iff I J).mp h2
          have hd1 : maskDisjoint I (maskSet J a) = true := (maskDisjoint_true_iff _ _).mpr (by
            intro i ⟨hA, hB⟩; unfold maskSet at hB
            by_cases hia : i = a
            · subst hia; rw [hIa] at hA; exact Bool.noConfusion hA
            · simp [hia] at hB; exact hd2 i ⟨hA, hB⟩)
          rw [h1] at hd1; exact Bool.noConfusion hd1
        · exfalso
          have hd1 := (maskDisjoint_true_iff _ _).mp h1
          have hd2 : maskDisjoint I J = true := (maskDisjoint_true_iff _ _).mpr (by
            intro i ⟨hA, hB⟩
            apply hd1 i; refine ⟨hA, ?_⟩; unfold maskSet
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia, hB])
          rw [h2] at hd2; exact Bool.noConfusion hd2
      rw [hdj_iff]
      cases hdj : maskDisjoint I J
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro K; unfold formScale formZero; exact qMul_zero _
      · simp only [↓reduceIte]
        have hu : maskUnion I (maskSet J a) = maskSet (maskUnion I J) a := by
          funext i; unfold maskUnion maskSet
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        have hUa : maskUnion I J a = false := by unfold maskUnion; simp [hIa, hJa]
        refine formEq_symm (formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_basis a (maskUnion I J))) ?_)
        simp only [hUa, Bool.false_eq_true, ↓reduceIte]
        rw [hu]
        have hinv := maskInvCount_set_right I J a hIa hJa
        have hcb := maskCountBelow_union_disjoint I J a hdj
        intro K; unfold formScale
        refine qEq_trans (qEq_symm (qMul_assoc _ _ _)) (qEq_trans ?_ (qMul_assoc _ _ _))
        apply qMul_congr _ (qEq_refl _)
        refine qEq_trans (qMul_congr (qEq_symm (signQ_add _ _)) (qEq_refl _)) ?_
        refine qEq_trans (qEq_symm (signQ_add _ _)) (qEq_trans (signQ_eq_of_mod_eq (by rw [hcb]; omega)) (signQ_add _ _))
    · have hdj1 : maskDisjoint I (maskSet J a) = false := by
        cases h : maskDisjoint I (maskSet J a)
        · rfl
        · exfalso; exact (maskDisjoint_true_iff _ _).mp h a ⟨hIa, by unfold maskSet; simp⟩
      simp only [hdj1, Bool.false_eq_true, ↓reduceIte]
      cases hdj : maskDisjoint I J
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro K; unfold formScale formZero; exact qMul_zero _
      · simp only [↓reduceIte]
        have hUa : maskUnion I J a = true := by unfold maskUnion; simp [hIa]
        refine formEq_symm (formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_basis a (maskUnion I J))) ?_)
        simp only [hUa, ↓reduceIte]
        intro K; unfold formScale formZero; exact qEq_trans (qMul_zero _) (qEq_symm (qMul_zero _))
  · simp only [↓reduceIte]
    refine formEq_trans (wedge_zero_right _) ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact formEq_refl _
    · simp only [↓reduceIte]
      have hUa : maskUnion I J a = true := by unfold maskUnion; simp [hJa]
      refine formEq_symm (formEq_trans (formScale_congr (qEq_refl _) (wedgeGen_basis a (maskUnion I J))) ?_)
      simp only [hUa, ↓reduceIte]
      intro K; unfold formScale formZero; exact qMul_zero _

private theorem iota_wedge_basis {n : Nat} (a : Fin n) (I J : Mask n) :
    formEq (iota a (wedge (formBasis I) (formBasis J)))
           (formAdd (wedge (iota a (formBasis I)) (formBasis J))
                    (formScale (signQ (maskDeg I)) (wedge (formBasis I) (iota a (formBasis J))))) := by
  refine formEq_trans (iota_congr a (wedge_basis I J))
    (formEq_symm (formEq_trans (formAdd_congr (wedge_congr (iota_basis a I) (formEq_refl _))
      (formScale_congr (qEq_refl _) (wedge_congr (formEq_refl _) (iota_basis a J)))) ?_))
  cases hIa : I a <;> cases hJa : J a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hL : formEq (formAdd (wedge formZero (formBasis J)) (formScale (signQ (maskDeg I)) (wedge (formBasis I) formZero))) formZero := by
      intro K; unfold formAdd formScale
      exact qEq_trans (qAdd_congr (wedge_zero_left _ K) (qEq_trans (qMul_congr (qEq_refl _) (wedge_zero_right _ K)) (qMul_zero _))) (qAdd_zero qZero)
    refine formEq_trans hL ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact formEq_symm (iota_zero a)
    · simp only [↓reduceIte]
      have hUa : maskUnion I J a = false := by unfold maskUnion; simp [hIa, hJa]
      refine formEq_symm (formEq_trans (iota_scale a _ _) (formEq_trans (formScale_congr (qEq_refl _) (iota_basis a (maskUnion I J))) ?_))
      simp only [hUa, Bool.false_eq_true, ↓reduceIte]
      intro K; unfold formScale formZero; exact qMul_zero _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdj_iff : maskDisjoint I (maskClear J a) = maskDisjoint I J := by
      cases h1 : maskDisjoint I (maskClear J a) <;> cases h2 : maskDisjoint I J <;> try rfl
      · exfalso
        have hd2 := (maskDisjoint_true_iff I J).mp h2
        have hd1 : maskDisjoint I (maskClear J a) = true := (maskDisjoint_true_iff _ _).mpr (by
          intro i ⟨hA, hB⟩; unfold maskClear at hB
          by_cases hia : i = a
          · subst hia; simp at hB
          · simp [hia] at hB; exact hd2 i ⟨hA, hB⟩)
        rw [h1] at hd1; exact Bool.noConfusion hd1
      · exfalso
        have hd1 := (maskDisjoint_true_iff _ _).mp h1
        have hd2 : maskDisjoint I J = true := (maskDisjoint_true_iff _ _).mpr (by
          intro i ⟨hA, hB⟩
          by_cases hia : i = a
          · subst hia; rw [hIa] at hA; exact Bool.noConfusion hA
          · exact hd1 i ⟨hA, by unfold maskClear; simp [hia, hB]⟩)
        rw [h2] at hd2; exact Bool.noConfusion hd2
    have h1 : formEq (formAdd (wedge formZero (formBasis J))
        (formScale (signQ (maskDeg I)) (wedge (formBasis I) (formScale (signQ (maskCountBelow J a)) (formBasis (maskClear J a))))))
        (if maskDisjoint I J then
          formScale (qMul (signQ (maskDeg I)) (qMul (signQ (maskCountBelow J a)) (signQ (maskInvCount I (maskClear J a)))))
            (formBasis (maskUnion I (maskClear J a))) else formZero) := by
      refine formEq_trans (formAdd_congr (wedge_zero_left _)
        (formEq_trans (formScale_congr (qEq_refl _) (wedge_scale_right _ _ _))
          (formScale_congr (qEq_refl _) (formScale_congr (qEq_refl _) (wedge_basis I (maskClear J a)))))) ?_
      rw [hdj_iff]
      cases hdj : maskDisjoint I J
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro K; unfold formAdd formScale formZero
        exact qEq_trans (qZero_add _) (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _))
      · simp only [↓reduceIte]
        intro K; unfold formAdd formScale
        exact qEq_trans (qZero_add _)
          (qEq_trans (qMul_congr (qEq_refl _) (qEq_symm (qMul_assoc _ _ _))) (qEq_symm (qMul_assoc _ _ _)))
    refine formEq_trans h1 ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact formEq_symm (iota_zero a)
    · simp only [↓reduceIte]
      have hUa : maskUnion I J a = true := by unfold maskUnion; simp [hJa]
      have hu : maskUnion I (maskClear J a) = maskClear (maskUnion I J) a := by
        funext i; unfold maskUnion maskClear
        by_cases hia : i = a
        · subst hia; simp [hIa]
        · simp [hia]
      refine formEq_symm (formEq_trans (iota_scale a _ _) (formEq_trans (formScale_congr (qEq_refl _) (iota_basis a (maskUnion I J))) ?_))
      simp only [hUa, ↓reduceIte]
      rw [hu]
      have hinv := maskInvCount_set_right I (maskClear J a) a hIa (by unfold maskClear; simp)
      rw [maskSet_clear_same J a hJa] at hinv
      have hcb := maskCountBelow_union_disjoint I J a hdj
      intro K; unfold formScale
      refine qEq_trans (qEq_symm (qMul_assoc _ _ _)) ?_
      apply qMul_congr _ (qEq_refl _)
      refine qEq_trans (qEq_symm (signQ_add _ _)) ?_
      refine qEq_trans (signQ_eq_of_mod_eq (b := maskDeg I + (maskCountBelow J a + maskInvCount I (maskClear J a))) (by rw [hcb]; omega)) ?_
      exact qEq_trans (signQ_add _ _) (qMul_congr (qEq_refl _) (signQ_add _ _))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdj_iff : maskDisjoint (maskClear I a) J = maskDisjoint I J := by
      cases h1 : maskDisjoint (maskClear I a) J <;> cases h2 : maskDisjoint I J <;> try rfl
      · exfalso
        have hd2 := (maskDisjoint_true_iff I J).mp h2
        have hd1 : maskDisjoint (maskClear I a) J = true := (maskDisjoint_true_iff _ _).mpr (by
          intro i ⟨hA, hB⟩; unfold maskClear at hA
          by_cases hia : i = a
          · subst hia; simp at hA
          · simp [hia] at hA; exact hd2 i ⟨hA, hB⟩)
        rw [h1] at hd1; exact Bool.noConfusion hd1
      · exfalso
        have hd1 := (maskDisjoint_true_iff _ _).mp h1
        have hd2 : maskDisjoint I J = true := (maskDisjoint_true_iff _ _).mpr (by
          intro i ⟨hA, hB⟩
          by_cases hia : i = a
          · subst hia; rw [hJa] at hB; exact Bool.noConfusion hB
          · exact hd1 i ⟨by unfold maskClear; simp [hia, hA], hB⟩)
        rw [h2] at hd2; exact Bool.noConfusion hd2
    have h1 : formEq (formAdd (wedge (formScale (signQ (maskCountBelow I a)) (formBasis (maskClear I a))) (formBasis J))
        (formScale (signQ (maskDeg I)) (wedge (formBasis I) formZero)))
        (if maskDisjoint I J then
          formScale (qMul (signQ (maskCountBelow I a)) (signQ (maskInvCount (maskClear I a) J)))
            (formBasis (maskUnion (maskClear I a) J)) else formZero) := by
      refine formEq_trans (formAdd_congr
        (formEq_trans (wedge_scale_left _ _ _) (formScale_congr (qEq_refl _) (wedge_basis (maskClear I a) J)))
        (formScale_congr (qEq_refl _) (wedge_zero_right _))) ?_
      rw [hdj_iff]
      cases hdj : maskDisjoint I J
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro K; unfold formAdd formScale formZero
        exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_zero _)) (qAdd_zero qZero)
      · simp only [↓reduceIte]
        intro K; unfold formAdd formScale formZero
        exact qEq_trans (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qMul_zero _)) (qAdd_zero _)
    refine formEq_trans h1 ?_
    cases hdj : maskDisjoint I J
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact formEq_symm (iota_zero a)
    · simp only [↓reduceIte]
      have hUa : maskUnion I J a = true := by unfold maskUnion; simp [hIa]
      have hu : maskUnion (maskClear I a) J = maskClear (maskUnion I J) a := by
        funext i; unfold maskUnion maskClear
        by_cases hia : i = a
        · subst hia; simp [hJa]
        · simp [hia]
      refine formEq_symm (formEq_trans (iota_scale a _ _) (formEq_trans (formScale_congr (qEq_refl _) (iota_basis a (maskUnion I J))) ?_))
      simp only [hUa, ↓reduceIte]
      rw [hu]
      have hinv := maskInvCount_set_left' (maskClear I a) J a (by unfold maskClear; simp)
      rw [maskSet_clear_same I a hIa] at hinv
      have hcb := maskCountBelow_union_disjoint I J a hdj
      intro K; unfold formScale
      refine qEq_trans (qEq_symm (qMul_assoc _ _ _)) ?_
      apply qMul_congr _ (qEq_refl _)
      refine qEq_trans (qEq_symm (signQ_add _ _)) ?_
      exact qEq_trans (signQ_eq_of_mod_eq (by rw [hcb, hinv]; omega)) (signQ_add _ _)
  · simp only [↓reduceIte]
    have hdj : maskDisjoint I J = false := by
      cases h : maskDisjoint I J
      · rfl
      · exfalso; exact (maskDisjoint_true_iff I J).mp h a ⟨hIa, hJa⟩
    simp only [hdj, Bool.false_eq_true, ↓reduceIte]
    have hdj_eq : maskDisjoint (maskClear I a) J = maskDisjoint I (maskClear J a) := by
      cases h1 : maskDisjoint (maskClear I a) J <;> cases h2 : maskDisjoint I (maskClear J a) <;> try rfl
      · exfalso
        have hd2 := (maskDisjoint_true_iff _ _).mp h2
        have hd1 : maskDisjoint (maskClear I a) J = true := (maskDisjoint_true_iff _ _).mpr (by
          intro i ⟨hA, hB⟩; unfold maskClear at hA
          by_cases hia : i = a
          · subst hia; simp at hA
          · simp [hia] at hA; exact hd2 i ⟨hA, by unfold maskClear; simp [hia, hB]⟩)
        rw [h1] at hd1; exact Bool.noConfusion hd1
      · exfalso
        have hd1 := (maskDisjoint_true_iff _ _).mp h1
        have hd2 : maskDisjoint I (maskClear J a) = true := (maskDisjoint_true_iff _ _).mpr (by
          intro i ⟨hA, hB⟩; unfold maskClear at hB
          by_cases hia : i = a
          · subst hia; simp at hB
          · simp [hia] at hB; exact hd1 i ⟨by unfold maskClear; simp [hia, hA], hB⟩)
        rw [h2] at hd2; exact Bool.noConfusion hd2
    refine formEq_trans (formAdd_congr
      (formEq_trans (wedge_scale_left _ _ _) (formScale_congr (qEq_refl _) (wedge_basis (maskClear I a) J)))
      (formEq_trans (formScale_congr (qEq_refl _) (wedge_scale_right _ _ _))
        (formScale_congr (qEq_refl _) (formScale_congr (qEq_refl _) (wedge_basis I (maskClear J a)))))) ?_
    rw [hdj_eq]
    cases hdj2 : maskDisjoint I (maskClear J a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro K; unfold formAdd formScale formZero
      exact qEq_trans (qAdd_congr (qMul_zero _) (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)))
        (qEq_trans (qAdd_zero qZero) (formEq_symm (iota_zero a) K))
    · simp only [↓reduceIte]
      have hu : maskUnion (maskClear I a) J = maskUnion I (maskClear J a) := by
        funext i; unfold maskUnion maskClear
        by_cases hia : i = a
        · subst hia; simp [hIa, hJa]
        · simp [hia]
      rw [hu]
      have hinv1 := maskInvCount_set_right (maskClear I a) (maskClear J a) a
        (by unfold maskClear; simp) (by unfold maskClear; simp)
      rw [maskSet_clear_same J a hJa] at hinv1
      have hinv2 := maskInvCount_set_left' (maskClear I a) (maskClear J a) a (by unfold maskClear; simp)
      rw [maskSet_clear_same I a hIa] at hinv2
      have hdeg : maskDeg I = maskDeg (maskClear I a) + 1 := by
        unfold maskDeg
        have h1 : maskSet (maskClear I a) a = I := maskSet_clear_same I a hIa
        have h2 : finCount (maskSet (maskClear I a) a) = finCount (maskClear I a) + 1 := by
          have heq : ∀ i : Fin n, maskSet (maskClear I a) a i = (maskClear I a i || decide (i = a)) := by
            intro i; unfold maskSet maskClear
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia]
          rw [finCount_congr heq, finCount_add_disjoint _ _ (by
            intro i ⟨hA, hB⟩; simp at hB; rw [hB] at hA; unfold maskClear at hA; simp at hA)]
          rw [finCount_single a (fun i => decide (i = a)) (fun i hne => by simp [hne])]; simp
        rw [h1] at h2; exact h2
      have hcbI : maskCountBelow (maskClear I a) a = maskCountBelow I a := maskCountBelow_clear_same I a
      have hcbJ : maskCountBelow (maskClear J a) a = maskCountBelow J a := maskCountBelow_clear_same J a
      have hneg : qEq (qMul (signQ (maskCountBelow I a)) (signQ (maskInvCount (maskClear I a) J)))
          (qNeg (qMul (signQ (maskDeg I)) (qMul (signQ (maskCountBelow J a)) (signQ (maskInvCount I (maskClear J a)))))) := by
        refine qEq_trans (qEq_symm (signQ_add _ _)) ?_
        refine qEq_trans (signQ_eq_of_mod_eq (b := (maskDeg I + (maskCountBelow J a + maskInvCount I (maskClear J a))) + 1) (by omega)) ?_
        refine qEq_trans (signQ_succ _) (qNeg_congr ?_)
        exact qEq_trans (signQ_add _ _) (qMul_congr (qEq_refl _) (signQ_add _ _))
      intro K; unfold formAdd formScale
      refine qEq_trans (qAdd_congr (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qEq_refl _) (qEq_symm (qMul_assoc _ _ _))) (qEq_symm (qMul_assoc _ _ _)))) ?_
      refine qEq_trans (qEq_symm (qAdd_mul _ _ _)) ?_
      exact qEq_trans (qMul_congr (qAdd_eq_zero_iff.mpr hneg) (qEq_refl _))
        (qEq_trans (qZero_mul _) (formEq_symm (iota_zero a) K))

private theorem wedge_maskSum_left {n : Nat} (f : Mask n → Form n) (β : Form n) :
    formEq (wedge (fun I => maskSum (fun A => f A I)) β)
           (fun K => maskSum (fun A => wedge (f A) β K)) := by
  intro K
  have hfold : ∀ (l : List (Mask n)),
      qEq (wedge (fun I => l.foldr (fun A acc => qAdd (f A I) acc) qZero) β K)
          (l.foldr (fun A acc => qAdd (wedge (f A) β K) acc) qZero) := by
    intro l
    induction l with
    | nil => exact wedge_zero_left β K
    | cons A As ih =>
      simp only [List.foldr_cons]
      exact qEq_trans (wedge_add_left' (f A) (fun I => As.foldr (fun B acc => qAdd (f B I) acc) qZero) β K)
        (qAdd_congr (qEq_refl _) ih)
  exact hfold (allMasks n)

private theorem wedge_maskSum_right {n : Nat} (α : Form n) (f : Mask n → Form n) :
    formEq (wedge α (fun J => maskSum (fun B => f B J)))
           (fun K => maskSum (fun B => wedge α (f B) K)) := by
  intro K
  have hfold : ∀ (l : List (Mask n)),
      qEq (wedge α (fun J => l.foldr (fun B acc => qAdd (f B J) acc) qZero) K)
          (l.foldr (fun B acc => qAdd (wedge α (f B) K) acc) qZero) := by
    intro l
    induction l with
    | nil => exact wedge_zero_right α K
    | cons B Bs ih =>
      simp only [List.foldr_cons]
      exact qEq_trans (wedge_add_right α (f B) (fun J => Bs.foldr (fun C acc => qAdd (f C J) acc) qZero) K)
        (qAdd_congr (qEq_refl _) ih)
  exact hfold (allMasks n)

private theorem wedgeGen_maskSum {n : Nat} (a : Fin n) (f : Mask n → Form n) (K : Mask n) :
    qEq (wedgeGen a (fun J => maskSum (fun A => f A J)) K)
        (maskSum (fun A => wedgeGen a (f A) K)) := by
  unfold wedgeGen
  split
  · exact qEq_symm (maskSum_scale_left _ _)
  · exact qEq_symm maskSum_zero

private theorem iota_maskSum {n : Nat} (a : Fin n) (f : Mask n → Form n) (K : Mask n) :
    qEq (iota a (fun J => maskSum (fun A => f A J)) K)
        (maskSum (fun A => iota a (f A) K)) := by
  unfold iota
  split
  · exact qEq_symm maskSum_zero
  · exact qEq_symm (maskSum_scale_left _ _)

private theorem wedgeGen_wedge {n : Nat} (a : Fin n) (α β : Form n) :
    formEq (wedgeGen a (wedge α β)) (wedge (wedgeGen a α) β) := by
  have hα : formEq α (fun K => maskSum (fun I => formScale (α I) (formBasis I) K)) := form_decomp α
  have hβ : formEq β (fun K => maskSum (fun J => formScale (β J) (formBasis J) K)) := form_decomp β
  refine formEq_trans (wedgeGen_congr a (wedge_congr hα hβ)) ?_
  refine formEq_trans (wedgeGen_congr a (wedge_maskSum_left _ _)) ?_
  refine formEq_symm (formEq_trans (wedge_congr (wedgeGen_congr a hα) hβ) ?_)
  intro K
  refine qEq_trans (wedge_congr (fun J => wedgeGen_maskSum a (fun I => formScale (α I) (formBasis I)) J) (formEq_refl _) K) ?_
  refine qEq_trans (wedge_maskSum_left (fun I => wedgeGen a (formScale (α I) (formBasis I))) _ K) ?_
  refine qEq_symm (qEq_trans (wedgeGen_maskSum a (fun I => wedge (formScale (α I) (formBasis I)) _) K) ?_)
  apply maskSum_congr; intro I
  have h1 := wedge_maskSum_right (formScale (α I) (formBasis I)) (fun J => formScale (β J) (formBasis J))
  have h2 := wedge_maskSum_right (wedgeGen a (formScale (α I) (formBasis I))) (fun J => formScale (β J) (formBasis J))
  refine qEq_trans (wedgeGen_congr a h1 K) ?_
  refine qEq_trans (wedgeGen_maskSum a _ K) ?_
  refine qEq_symm (qEq_trans (h2 K) ?_)
  apply maskSum_congr; intro J
  refine qEq_symm ?_
  refine qEq_trans (wedgeGen_congr a (wedge_scale_left (α I) _ _) K) ?_
  refine qEq_trans (wedgeGen_scale a (α I) _ K) ?_
  refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_congr a (wedge_scale_right (β J) _ _) K)) ?_
  refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_scale a (β J) _ K)) ?_
  refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (wedgeGen_wedge_basis a I J K))) ?_
  refine qEq_symm ?_
  refine qEq_trans (wedge_congr (wedgeGen_scale a (α I) (formBasis I)) (formEq_refl _) K) ?_
  refine qEq_trans (wedge_scale_left (α I) _ _ K) ?_
  exact qMul_congr (qEq_refl _) (wedge_scale_right (β J) _ _ K)

private theorem wedge_wedgeGen {n : Nat} (p : Nat) (a : Fin n) (α β : Form n) (hα : formHomog p α) :
    formEq (wedge α (wedgeGen a β)) (formScale (signQ p) (wedgeGen a (wedge α β))) := by
  have hαd : formEq α (fun K => maskSum (fun I => formScale (α I) (formBasis I) K)) := form_decomp α
  have hβd : formEq β (fun K => maskSum (fun J => formScale (β J) (formBasis J) K)) := form_decomp β
  intro K
  refine qEq_trans (wedge_congr hαd (wedgeGen_congr a hβd) K) ?_
  refine qEq_trans (wedge_maskSum_left _ _ K) ?_
  refine qEq_symm (qEq_trans (formScale_congr (qEq_refl _) (wedgeGen_congr a (wedge_congr hαd hβd)) K) ?_)
  refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_congr a (wedge_maskSum_left _ _) K)) ?_
  refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_maskSum a _ K)) ?_
  refine qEq_trans (qEq_symm (maskSum_scale_left _ _)) ?_
  apply maskSum_congr; intro I
  by_cases hdeg : maskDeg I = p
  · have h1 := wedge_maskSum_right (formScale (α I) (formBasis I)) (fun J => wedgeGen a (formScale (β J) (formBasis J))) K
    have h2 := wedge_maskSum_right (formScale (α I) (formBasis I)) (fun J => formScale (β J) (formBasis J))
    refine qEq_symm (qEq_trans (wedge_congr (formEq_refl _) (fun L => wedgeGen_maskSum a (fun J => formScale (β J) (formBasis J)) L) K) ?_)
    refine qEq_trans h1 ?_
    refine qEq_symm (qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_congr a h2 K)) ?_)
    refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_maskSum a _ K)) ?_
    refine qEq_trans (qEq_symm (maskSum_scale_left _ _)) ?_
    apply maskSum_congr; intro J
    refine qEq_symm ?_
    refine qEq_trans (wedge_congr (formEq_refl _) (wedgeGen_scale a (β J) (formBasis J)) K) ?_
    refine qEq_trans (wedge_scale_left (α I) _ _ K) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (wedge_scale_right (β J) _ _ K)) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (wedge_wedgeGen_basis a I J K))) ?_
    rw [hdeg]; unfold formScale
    refine qEq_symm ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_congr a (wedge_scale_left (α I) _ _) K)) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_scale a (α I) _ K)) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (wedgeGen_congr a (wedge_scale_right (β J) _ _) K))) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (wedgeGen_scale a (β J) _ K))) ?_
    exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _))
        (qEq_trans (qMul_assoc _ _ _)
          (qMul_congr (qEq_refl _)
            (qEq_trans (qEq_symm (qMul_assoc _ _ _))
              (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))))))
  · have hz : qEq (α I) qZero := hα I hdeg
    have h0 : formEq (formScale (α I) (formBasis I)) formZero := fun L =>
      qEq_trans (qMul_congr hz (qEq_refl _)) (qZero_mul _)
    let β' : Form n := fun L => maskSum (fun J => formScale (β J) (formBasis J) L)
    have hL : qEq (wedge (formScale (α I) (formBasis I)) (wedgeGen a β') K) qZero :=
      qEq_trans (wedge_congr h0 (formEq_refl _) K) (wedge_zero_left _ K)
    have hR : qEq (qMul (signQ p) (wedgeGen a (wedge (formScale (α I) (formBasis I)) β') K)) qZero :=
      qEq_trans (qMul_congr (qEq_refl _)
        (qEq_trans (wedgeGen_congr a (wedge_congr h0 (formEq_refl _)) K)
          (qEq_trans (wedgeGen_congr a (wedge_zero_left _) K) (wedgeGen_zero a K)))) (qMul_zero _)
    exact qEq_trans hR (qEq_symm hL)

private theorem iota_wedge_homog {n : Nat} (p : Nat) (a : Fin n) (α β : Form n) (hα : formHomog p α) :
    formEq (iota a (wedge α β))
           (formAdd (wedge (iota a α) β) (formScale (signQ p) (wedge α (iota a β)))) := by
  have hαd : formEq α (fun K => maskSum (fun I => formScale (α I) (formBasis I) K)) := form_decomp α
  have hβd : formEq β (fun K => maskSum (fun J => formScale (β J) (formBasis J) K)) := form_decomp β
  intro K
  refine qEq_trans (iota_congr a (wedge_congr hαd hβd) K) ?_
  refine qEq_trans (iota_congr a (wedge_maskSum_left _ _) K) ?_
  refine qEq_trans (iota_maskSum a _ K) ?_
  refine qEq_symm (qEq_trans (qAdd_congr
    (qEq_trans (wedge_congr (iota_congr a hαd) hβd K)
      (qEq_trans (wedge_congr (fun L => iota_maskSum a _ L) (formEq_refl _) K) (wedge_maskSum_left _ _ K)))
    (qEq_trans (formScale_congr (qEq_refl _) (wedge_congr hαd (iota_congr a hβd)) K)
      (qEq_trans (qMul_congr (qEq_refl _) (wedge_maskSum_left _ _ K)) (qEq_symm (maskSum_scale_left _ _))))) ?_)
  refine qEq_trans (qEq_symm (maskSum_add _ _)) ?_
  apply maskSum_congr; intro I
  by_cases hdeg : maskDeg I = p
  · have h1 := wedge_maskSum_right (formScale (α I) (formBasis I)) (fun J => formScale (β J) (formBasis J))
    have h2 := wedge_maskSum_right (iota a (formScale (α I) (formBasis I))) (fun J => formScale (β J) (formBasis J))
    have h3 := wedge_maskSum_right (formScale (α I) (formBasis I)) (fun J => iota a (formScale (β J) (formBasis J)))
    refine qEq_symm (qEq_trans (iota_congr a h1 K) ?_)
    refine qEq_trans (iota_maskSum a _ K) ?_
    refine qEq_symm (qEq_trans (qAdd_congr (h2 K)
      (qEq_trans (qMul_congr (qEq_refl _)
        (qEq_trans (wedge_congr (formEq_refl _) (fun L => iota_maskSum a _ L) K) (h3 K)))
        (qEq_symm (maskSum_scale_left _ _)))) ?_)
    refine qEq_trans (qEq_symm (maskSum_add _ _)) ?_
    apply maskSum_congr; intro J
    refine qEq_symm ?_
    refine qEq_trans (iota_congr a (wedge_scale_left (α I) _ _) K) ?_
    refine qEq_trans (iota_scale a (α I) _ K) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (iota_congr a (wedge_scale_right (β J) _ _) K)) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (iota_scale a (β J) _ K)) ?_
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (iota_wedge_basis a I J K))) ?_
    rw [hdeg]; unfold formAdd formScale
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_add _ _ _)) (qEq_trans (qMul_add _ _ _) ?_)
    apply qAdd_congr
    · refine qEq_symm (qEq_trans (wedge_congr (iota_scale a (α I) (formBasis I)) (formEq_refl _) K) ?_)
      exact qEq_trans (wedge_scale_left (α I) _ _ K) (qMul_congr (qEq_refl _) (wedge_scale_right (β J) _ _ K))
    · refine qEq_symm (qEq_trans (qMul_congr (qEq_refl _) (wedge_congr (formEq_refl _) (iota_scale a (β J) (formBasis J)) K)) ?_)
      refine qEq_trans (qMul_congr (qEq_refl _) (wedge_scale_left (α I) _ _ K)) ?_
      refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (wedge_scale_right (β J) _ _ K))) ?_
      exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _))
          (qEq_trans (qMul_assoc _ _ _)
            (qMul_congr (qEq_refl _)
              (qEq_trans (qEq_symm (qMul_assoc _ _ _))
                (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))))))
  · have hz : qEq (α I) qZero := hα I hdeg
    have h0 : formEq (formScale (α I) (formBasis I)) formZero := fun L =>
      qEq_trans (qMul_congr hz (qEq_refl _)) (qZero_mul _)
    let β' : Form n := fun L => maskSum (fun J => formScale (β J) (formBasis J) L)
    have hL : qEq (iota a (wedge (formScale (α I) (formBasis I)) β') K) qZero :=
      qEq_trans (iota_congr a (wedge_congr h0 (formEq_refl _)) K)
        (qEq_trans (iota_congr a (wedge_zero_left _) K) (iota_zero a K))
    have hR1 : qEq (wedge (iota a (formScale (α I) (formBasis I))) β' K) qZero :=
      qEq_trans (wedge_congr (iota_congr a h0) (formEq_refl _) K)
        (qEq_trans (wedge_congr (iota_zero a) (formEq_refl _) K) (wedge_zero_left _ K))
    have hR2 : qEq (qMul (signQ p) (wedge (formScale (α I) (formBasis I)) (iota a β') K)) qZero :=
      qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (wedge_congr h0 (formEq_refl _) K) (wedge_zero_left _ K))) (qMul_zero _)
    exact qEq_trans (qAdd_congr hR1 hR2) (qEq_trans (qAdd_zero qZero) (qEq_symm hL))

private theorem wedgeGen_iota_wedge {n : Nat} (j m : Fin n) (α β : Form n) :
    formEq (wedgeGen j (iota m (wedge α β)))
           (formAdd (wedge (wedgeGen j (iota m α)) β) (wedge α (wedgeGen j (iota m β)))) := by
  have hαd : formEq α (fun K => maskSum (fun I => formScale (α I) (formBasis I) K)) := form_decomp α
  have hβd : formEq β (fun K => maskSum (fun J => formScale (β J) (formBasis J) K)) := form_decomp β
  intro K
  refine qEq_trans (wedgeGen_congr j (iota_congr m (wedge_congr hαd hβd)) K) ?_
  refine qEq_trans (wedgeGen_congr j (iota_congr m (wedge_maskSum_left _ _)) K) ?_
  refine qEq_trans (wedgeGen_congr j (fun L => iota_maskSum m _ L) K) ?_
  refine qEq_trans (wedgeGen_maskSum j _ K) ?_
  refine qEq_symm (qEq_trans (qAdd_congr
    (qEq_trans (wedge_congr (wedgeGen_congr j (iota_congr m hαd)) hβd K)
      (qEq_trans (wedge_congr (wedgeGen_congr j (fun L => iota_maskSum m _ L)) (formEq_refl _) K)
        (qEq_trans (wedge_congr (fun L => wedgeGen_maskSum j _ L) (formEq_refl _) K) (wedge_maskSum_left _ _ K))))
    (qEq_trans (wedge_congr hαd (wedgeGen_congr j (iota_congr m hβd)) K) (wedge_maskSum_left _ _ K))) ?_)
  refine qEq_trans (qEq_symm (maskSum_add _ _)) ?_
  apply maskSum_congr; intro I
  have hhom : formHomog (maskDeg I) (formScale (α I) (formBasis I)) := by
    intro L hne; unfold formScale formBasis
    have hf : maskEq I L = false := by
      cases h : maskEq I L
      · rfl
      · exact absurd (by rw [(maskEq_true_iff I L).mp h]) hne
    simp [hf]; exact qMul_zero _
  have hstep := iota_wedge_homog (maskDeg I) m (formScale (α I) (formBasis I))
    (fun L => maskSum (fun J => formScale (β J) (formBasis J) L)) hhom
  refine qEq_symm (qEq_trans (wedgeGen_congr j hstep K) ?_)
  refine qEq_trans (wedgeGen_add j _ _ K) ?_
  apply qAdd_congr
  · exact wedgeGen_wedge j _ _ K
  · refine qEq_trans (wedgeGen_scale j _ _ K) ?_
    have hwg := wedge_wedgeGen (maskDeg I) j (formScale (α I) (formBasis I))
      (iota m (fun L => maskSum (fun J => formScale (β J) (formBasis J) L))) hhom K
    refine qEq_symm (qEq_trans hwg ?_)
    unfold formScale; exact qEq_refl _

/-! ### Part F: Lie Derivative, Cartan Magic Formula, and `dCE² = 0` -/

private theorem lieDeriv_congr {n : Nat} (L : FinDimLieAlg n) (a : Fin n) {α β : Form n}
    (h : formEq α β) : formEq (lieDeriv L a α) (lieDeriv L a β) := by
  intro K; unfold lieDeriv
  apply finSum_congr; intro j; apply finSum_congr; intro m
  exact qMul_congr (qEq_refl _) (wedgeGen_congr j (iota_congr m h) K)

private theorem lieDeriv_zero {n : Nat} (L : FinDimLieAlg n) (a : Fin n) :
    formEq (lieDeriv L a formZero) formZero := by
  intro K; unfold lieDeriv formZero
  refine qEq_trans (finSum_congr (fun j => qEq_trans (finSum_congr (fun m => ?_)) finSum_zero)) finSum_zero
  exact qEq_trans (qMul_congr (qEq_refl _)
    (qEq_trans (wedgeGen_congr j (iota_zero m) K) (wedgeGen_zero j K))) (qMul_zero _)

private theorem lieDeriv_add {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (α β : Form n) :
    formEq (lieDeriv L a (formAdd α β)) (formAdd (lieDeriv L a α) (lieDeriv L a β)) := by
  intro K; unfold lieDeriv formAdd
  refine qEq_trans (finSum_congr (fun j => qEq_trans (finSum_congr (fun m => ?_)) (finSum_add _ _))) (finSum_add _ _)
  exact qEq_trans (qMul_congr (qEq_refl _)
    (qEq_trans (wedgeGen_congr j (iota_add m α β) K) (wedgeGen_add j _ _ K))) (qMul_add _ _ _)

private theorem lieDeriv_scale {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (c : Q) (α : Form n) :
    formEq (lieDeriv L a (formScale c α)) (formScale c (lieDeriv L a α)) := by
  intro K; unfold lieDeriv formScale
  refine qEq_trans (finSum_congr (fun j => qEq_trans (finSum_congr (fun m => ?_)) (finSum_scale_left c _))) (finSum_scale_left c _)
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (wedgeGen_congr j (iota_scale m c α) K) (wedgeGen_scale j c _ K))) ?_
  exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
    (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))

private theorem lieDeriv_finSum {n k : Nat} (L : FinDimLieAlg n) (a : Fin n) (f : Fin k → Form n) :
    formEq (lieDeriv L a (fun I => finSum (fun i => f i I)))
           (fun K => finSum (fun i => lieDeriv L a (f i) K)) := by
  induction k with
  | zero => exact lieDeriv_zero L a
  | succ r ihr =>
    intro K
    exact qEq_trans (lieDeriv_add L a (f 0) (fun I => finSum (fun i => f i.succ I)) K)
      (qAdd_congr (qEq_refl _) (ihr (fun i => f i.succ) K))

private theorem dCE_congr {n : Nat} (L : FinDimLieAlg n) {α β : Form n} (h : formEq α β) :
    formEq (dCE L α) (dCE L β) := by
  intro K; unfold dCE
  exact qMul_congr (qEq_refl _) (finSum_congr (fun k => wedgeGen_congr k (lieDeriv_congr L k h) K))

private theorem dCE_zero {n : Nat} (L : FinDimLieAlg n) : formEq (dCE L formZero) formZero := by
  intro K; unfold dCE formZero
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (finSum_congr (fun k => ?_)) finSum_zero)) (qMul_zero _)
  exact qEq_trans (wedgeGen_congr k (lieDeriv_zero L k) K) (wedgeGen_zero k K)

private theorem dCE_add {n : Nat} (L : FinDimLieAlg n) (α β : Form n) :
    formEq (dCE L (formAdd α β)) (formAdd (dCE L α) (dCE L β)) := by
  intro K; unfold dCE formAdd
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (finSum_congr (fun k => ?_)) (finSum_add _ _))) (qMul_add _ _ _)
  exact qEq_trans (wedgeGen_congr k (lieDeriv_add L k α β) K) (wedgeGen_add k _ _ K)

private theorem dCE_neg {n : Nat} (L : FinDimLieAlg n) (α : Form n) :
    formEq (dCE L (formNeg α)) (formNeg (dCE L α)) := by
  intro K
  have h1 := dCE_add L α (formNeg α) K
  have h2 : formEq (formAdd α (formNeg α)) formZero := fun I => qAdd_neg_cancel (α I)
  have h3 : qEq (qAdd (dCE L α K) (dCE L (formNeg α) K)) qZero :=
    qEq_trans (qEq_symm h1) (qEq_trans (dCE_congr L h2 K) (dCE_zero L K))
  exact qAdd_eq_zero_iff.mp (qEq_trans (qAdd_comm _ _) h3)

private theorem dCE_sub {n : Nat} (L : FinDimLieAlg n) (α β : Form n) :
    formEq (dCE L (formSub α β)) (formSub (dCE L α) (dCE L β)) :=
  formEq_trans (dCE_add L α (formNeg β)) (formAdd_congr (formEq_refl _) (dCE_neg L β))

private theorem dCE_scale {n : Nat} (L : FinDimLieAlg n) (c : Q) (α : Form n) :
    formEq (dCE L (formScale c α)) (formScale c (dCE L α)) := by
  intro K; unfold dCE formScale
  have h1 : qEq (finSum (fun k => wedgeGen k (lieDeriv L k (formScale c α)) K))
      (qMul c (finSum (fun k => wedgeGen k (lieDeriv L k α) K))) :=
    qEq_trans (finSum_congr (fun k => qEq_trans (wedgeGen_congr k (lieDeriv_scale L k c α) K) (wedgeGen_scale k c _ K)))
      (finSum_scale_left c (fun k => wedgeGen k (lieDeriv L k α) K))
  exact qEq_trans (qMul_congr (qEq_refl qHalf) h1)
    (qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _)))

private theorem dCE_finSum {n k : Nat} (L : FinDimLieAlg n) (f : Fin k → Form n) :
    formEq (dCE L (fun I => finSum (fun i => f i I)))
           (fun K => finSum (fun i => dCE L (f i) K)) := by
  induction k with
  | zero => exact dCE_zero L
  | succ r ihr =>
    intro K
    exact qEq_trans (dCE_add L (f 0) (fun I => finSum (fun i => f i.succ I)) K)
      (qAdd_congr (qEq_refl _) (ihr (fun i => f i.succ) K))

private theorem lieDeriv_iota_comm {n : Nat} (L : FinDimLieAlg n) (a b : Fin n) (α : Form n) :
    formEq (formSub (lieDeriv L a (iota b α)) (iota b (lieDeriv L a α)))
           (fun K => finSum (fun m => qMul (L.c a b m) (iota m α K))) := by
  intro K; unfold formSub lieDeriv
  have hR : qEq (iota b (lieDeriv L a α) K)
      (finSum (fun j => finSum (fun m => qMul (qNeg (L.c a j m)) (iota b (wedgeGen j (iota m α)) K)))) := by
    refine qEq_trans (iota_finSum b (fun j J => finSum (fun m => qMul (qNeg (L.c a j m)) (wedgeGen j (iota m α) J))) K) ?_
    apply finSum_congr; intro j
    refine qEq_trans (iota_finSum b (fun m J => qMul (qNeg (L.c a j m)) (wedgeGen j (iota m α) J)) K) ?_
    apply finSum_congr; intro m
    exact iota_scale b _ _ K
  refine qEq_trans (qSub_congr (qEq_refl _) hR) ?_
  refine qEq_trans (qEq_symm (finSum_sub _ _)) ?_
  have hterm : ∀ j m,
      qEq (qSub (qMul (qNeg (L.c a j m)) (wedgeGen j (iota m (iota b α)) K))
                (qMul (qNeg (L.c a j m)) (iota b (wedgeGen j (iota m α)) K)))
          (qMul (L.c a j m) (if b = j then iota m α K else qZero)) := by
    intro j m
    refine qEq_trans (qEq_symm (qMul_sub _ _ _)) ?_
    have h1 : qEq (wedgeGen j (iota m (iota b α)) K) (qNeg (wedgeGen j (iota b (iota m α)) K)) :=
      qAdd_eq_zero_iff.mp (qEq_trans (qEq_symm (wedgeGen_add j _ _ K))
        (qEq_trans (wedgeGen_congr j (iota_anticomm m b α) K) (wedgeGen_zero j K)))
    have h2 : qEq (qSub (wedgeGen j (iota m (iota b α)) K) (iota b (wedgeGen j (iota m α)) K))
        (qNeg (if b = j then iota m α K else qZero)) := by
      refine qEq_trans (qSub_congr h1 (qEq_refl _)) ?_
      refine qEq_trans (qEq_symm (qNeg_add _ _)) ?_
      apply qNeg_congr
      have hc := iota_wedgeGen_comm b j (iota m α) K
      refine qEq_trans (qAdd_comm _ _) (qEq_trans hc ?_)
      split <;> exact qEq_refl _
    refine qEq_trans (qMul_congr (qEq_refl _) h2) ?_
    exact qEq_trans (qMul_neg _ _) (qEq_trans (qNeg_congr (qNeg_mul _ _)) (qNeg_neg _))
  refine qEq_trans (finSum_congr (fun j => qEq_trans (qEq_symm (finSum_sub _ _)) (finSum_congr (fun m => hterm j m)))) ?_
  refine qEq_trans (finSum_swap _) ?_
  apply finSum_congr; intro m
  refine qEq_trans (finSum_single b _ (fun j hne => by
    have hne' : ¬ b = j := fun heq => hne heq.symm
    simp only [hne', ↓reduceIte]; exact qMul_zero _)) ?_
  simp only [↓reduceIte]

private theorem lieDeriv_wedgeGen_comm {n : Nat} (L : FinDimLieAlg n) (a b : Fin n) (α : Form n) :
    formEq (formSub (lieDeriv L a (wedgeGen b α)) (wedgeGen b (lieDeriv L a α)))
           (fun K => finSum (fun j => qMul (qNeg (L.c a j b)) (wedgeGen j α K))) := by
  intro K; unfold formSub lieDeriv
  have hR : qEq (wedgeGen b (lieDeriv L a α) K)
      (finSum (fun j => finSum (fun m => qMul (qNeg (L.c a j m)) (wedgeGen b (wedgeGen j (iota m α)) K)))) := by
    refine qEq_trans (wedgeGen_finSum b (fun j J => finSum (fun m => qMul (qNeg (L.c a j m)) (wedgeGen j (iota m α) J))) K) ?_
    apply finSum_congr; intro j
    refine qEq_trans (wedgeGen_finSum b (fun m J => qMul (qNeg (L.c a j m)) (wedgeGen j (iota m α) J)) K) ?_
    apply finSum_congr; intro m
    exact wedgeGen_scale b _ _ K
  refine qEq_trans (qSub_congr (qEq_refl _) hR) ?_
  refine qEq_trans (qEq_symm (finSum_sub _ _)) ?_
  have hterm : ∀ j m,
      qEq (qSub (qMul (qNeg (L.c a j m)) (wedgeGen j (iota m (wedgeGen b α)) K))
                (qMul (qNeg (L.c a j m)) (wedgeGen b (wedgeGen j (iota m α)) K)))
          (qMul (qNeg (L.c a j m)) (if m = b then wedgeGen j α K else qZero)) := by
    intro j m
    refine qEq_trans (qEq_symm (qMul_sub _ _ _)) ?_
    have h1 : qEq (wedgeGen b (wedgeGen j (iota m α)) K) (qNeg (wedgeGen j (wedgeGen b (iota m α)) K)) :=
      qAdd_eq_zero_iff.mp (wedgeGen_anticomm b j (iota m α) K)
    have h2 : qEq (qSub (wedgeGen j (iota m (wedgeGen b α)) K) (wedgeGen b (wedgeGen j (iota m α)) K))
        (if m = b then wedgeGen j α K else qZero) := by
      refine qEq_trans (qSub_congr (qEq_refl _) h1) ?_
      refine qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _)) ?_
      refine qEq_trans (qEq_symm (wedgeGen_add j _ _ K)) ?_
      refine qEq_trans (wedgeGen_congr j (iota_wedgeGen_comm m b α) K) ?_
      split
      · exact qEq_refl _
      · exact wedgeGen_zero j K
    exact qMul_congr (qEq_refl _) h2
  refine qEq_trans (finSum_congr (fun j => qEq_trans (qEq_symm (finSum_sub _ _)) (finSum_congr (fun m => hterm j m)))) ?_
  apply finSum_congr; intro j
  refine qEq_trans (finSum_single b _ (fun m hne => by
    simp only [hne, ↓reduceIte]; exact qMul_zero _)) ?_
  simp only [↓reduceIte]

private theorem lieDeriv_comm {n : Nat} (L : FinDimLieAlg n) (a b : Fin n) (α : Form n) :
    formEq (formSub (lieDeriv L a (lieDeriv L b α)) (lieDeriv L b (lieDeriv L a α)))
           (fun K => finSum (fun m => qMul (L.c a b m) (lieDeriv L m α K))) := by
  intro K
  -- Expand `L_a (L_b α) - L_b (L_a α)` via `lieDeriv_wedgeGen_comm` and `lieDeriv_iota_comm`
  have h1 : qEq (lieDeriv L a (lieDeriv L b α) K)
      (finSum (fun j => finSum (fun m => qMul (qNeg (L.c b j m)) (lieDeriv L a (wedgeGen j (iota m α)) K)))) := by
    refine qEq_trans (lieDeriv_finSum L a (fun j J => finSum (fun m => qMul (qNeg (L.c b j m)) (wedgeGen j (iota m α) J))) K) ?_
    apply finSum_congr; intro j
    refine qEq_trans (lieDeriv_finSum L a (fun m J => qMul (qNeg (L.c b j m)) (wedgeGen j (iota m α) J)) K) ?_
    apply finSum_congr; intro m
    exact lieDeriv_scale L a _ _ K
  -- For each (j, m):
  -- `L_a (e^j ∧ ι_m α) - e^j ∧ ι_m (L_a α) = [L_a, e^j] ι_m α + e^j ∧ [L_a, ι_m] α`
  have hstep : ∀ j m,
      qEq (qSub (lieDeriv L a (wedgeGen j (iota m α)) K) (wedgeGen j (iota m (lieDeriv L a α)) K))
          (qAdd (finSum (fun r => qMul (qNeg (L.c a r j)) (wedgeGen r (iota m α) K)))
                (finSum (fun r => qMul (L.c a m r) (wedgeGen j (iota r α) K)))) := by
    intro j m
    have hw := lieDeriv_wedgeGen_comm L a j (iota m α) K
    have hi := lieDeriv_iota_comm L a m α
    have hwi : qEq (qSub (wedgeGen j (lieDeriv L a (iota m α)) K) (wedgeGen j (iota m (lieDeriv L a α)) K))
        (finSum (fun r => qMul (L.c a m r) (wedgeGen j (iota r α) K))) := by
      have hsub : formEq (formSub (lieDeriv L a (iota m α)) (iota m (lieDeriv L a α)))
          (fun J => finSum (fun r => qMul (L.c a m r) (iota r α J))) := hi
      have hwg_sub : qEq (wedgeGen j (formSub (lieDeriv L a (iota m α)) (iota m (lieDeriv L a α))) K)
          (qSub (wedgeGen j (lieDeriv L a (iota m α)) K) (wedgeGen j (iota m (lieDeriv L a α)) K)) := by
        refine qEq_trans (wedgeGen_add j _ _ K) (qAdd_congr (qEq_refl _) ?_)
        exact qAdd_eq_zero_iff.mp (qEq_trans (qAdd_comm _ _)
          (qEq_trans (qEq_symm (wedgeGen_add j (iota m (lieDeriv L a α)) (formNeg (iota m (lieDeriv L a α))) K))
            (qEq_trans (wedgeGen_congr j (fun I => qAdd_neg_cancel _) K) (wedgeGen_zero j K))))
      refine qEq_trans (qEq_symm hwg_sub) (qEq_trans (wedgeGen_congr j hsub K) ?_)
      refine qEq_trans (wedgeGen_finSum j (fun r J => qMul (L.c a m r) (iota r α J)) K) ?_
      apply finSum_congr; intro r; exact wedgeGen_scale j _ _ K
    have hsplit : ∀ x y z : Q, qEq (qSub x z) (qAdd (qSub x y) (qSub y z)) := by
      intro x y z
      refine qEq_symm (qEq_trans (qAdd_assoc x (qNeg y) (qAdd y (qNeg z))) ?_)
      refine qEq_trans (qAdd_congr (qEq_refl x)
        (qEq_trans (qEq_symm (qAdd_assoc (qNeg y) y (qNeg z)))
          (qEq_trans (qAdd_congr (qNeg_add_cancel y) (qEq_refl _)) (qZero_add _)))) (qEq_refl _)
    exact qEq_trans (hsplit _ (wedgeGen j (lieDeriv L a (iota m α)) K) _) (qAdd_congr hw hwi)
  -- Now sum over j, m with weight `-c_{b,j}^m`
  have hdiff : qEq (qSub (lieDeriv L a (lieDeriv L b α) K) (lieDeriv L b (lieDeriv L a α) K))
      (qAdd (finSum (fun r => finSum (fun m =>
              qMul (finSum (fun j => qMul (L.c b j m) (L.c a r j))) (wedgeGen r (iota m α) K))))
            (finSum (fun j => finSum (fun r =>
              qMul (finSum (fun m => qMul (qNeg (L.c b j m)) (L.c a m r))) (wedgeGen j (iota r α) K))))) := by
    refine qEq_trans (qSub_congr h1 (qEq_refl _)) ?_
    unfold lieDeriv
    refine qEq_trans (qEq_symm (finSum_sub _ _)) ?_
    refine qEq_trans (finSum_congr (fun j => qEq_trans (qEq_symm (finSum_sub _ _))
      (finSum_congr (fun m => qEq_trans (qEq_symm (qMul_sub _ _ _))
        (qEq_trans (qMul_congr (qEq_refl _) (hstep j m)) (qMul_add _ _ _)))))) ?_
    refine qEq_trans (finSum_congr (fun j => finSum_add _ _)) (qEq_trans (finSum_add _ _) ?_)
    apply qAdd_congr
    · -- First triple sum: ∑_j ∑_m (-c_{b,j}^m) * ∑_r (-c_{a,r}^j) (e^r ∧ ι_m α)
      have hA : qEq (finSum (fun j => finSum (fun m => qMul (qNeg (L.c b j m)) (finSum (fun r => qMul (qNeg (L.c a r j)) (wedgeGen r (iota m α) K))))))
          (finSum (fun j => finSum (fun r => finSum (fun m => qMul (qMul (L.c b j m) (L.c a r j)) (wedgeGen r (iota m α) K))))) := by
        apply finSum_congr; intro j
        refine qEq_trans (finSum_congr (fun m => qEq_symm (finSum_scale_left _ _))) ?_
        refine qEq_trans (finSum_swap _) ?_
        apply finSum_congr; intro r; apply finSum_congr; intro m
        refine qEq_trans (qEq_symm (qMul_assoc _ _ _)) ?_
        exact qMul_congr (qEq_trans (qMul_neg _ _) (qEq_trans (qNeg_congr (qNeg_mul _ _)) (qNeg_neg _))) (qEq_refl _)
      refine qEq_trans hA (qEq_trans (finSum_swap _) ?_)
      apply finSum_congr; intro r
      refine qEq_trans (finSum_swap _) ?_
      apply finSum_congr; intro m
      exact finSum_scale_right _ _
    · -- Second triple sum: ∑_j ∑_m (-c_{b,j}^m) * ∑_r c_{a,m}^r (e^j ∧ ι_r α)
      apply finSum_congr; intro j
      refine qEq_trans (finSum_congr (fun m => qEq_symm (finSum_scale_left _ _))) ?_
      refine qEq_trans (finSum_swap _) ?_
      apply finSum_congr; intro r
      refine qEq_trans (finSum_congr (fun m => qEq_symm (qMul_assoc _ _ _))) ?_
      exact finSum_scale_right _ _
  -- Combine both double sums indexed by (j, r) and apply Jacobi!
  refine qEq_trans hdiff ?_
  refine qEq_trans (qEq_symm (finSum_add _ _)) ?_
  have hR_exp : qEq (finSum (fun m => qMul (L.c a b m) (lieDeriv L m α K)))
      (finSum (fun j => finSum (fun r => qMul (finSum (fun m => qMul (L.c a b m) (qNeg (L.c m j r)))) (wedgeGen j (iota r α) K)))) := by
    unfold lieDeriv
    refine qEq_trans (finSum_congr (fun m => qEq_symm (finSum_scale_left _ _))) ?_
    refine qEq_trans (finSum_swap _) ?_
    apply finSum_congr; intro j
    refine qEq_trans (finSum_congr (fun m => qEq_symm (finSum_scale_left _ _))) ?_
    refine qEq_trans (finSum_swap _) ?_
    apply finSum_congr; intro r
    refine qEq_trans (finSum_congr (fun m => qEq_symm (qMul_assoc _ _ _))) ?_
    exact finSum_scale_right _ _
  refine qEq_trans ?_ (qEq_symm hR_exp)
  apply finSum_congr; intro j
  refine qEq_trans (qEq_symm (finSum_add _ _)) ?_
  apply finSum_congr; intro r
  refine qEq_trans (qEq_symm (qAdd_mul _ _ _)) ?_
  apply qMul_congr _ (qEq_refl _)
  -- Show ∑_m (c_{b,m}^r c_{a,j}^m + (-c_{b,j}^m) c_{a,m}^r) = ∑_m c_{a,b}^m (-c_{m,j}^r)
  -- By Jacobi on (a, b, j, r): ∑_m (c_{a,b}^m c_{m,j}^r + c_{b,j}^m c_{m,a}^r + c_{j,a}^m c_{m,b}^r) = 0
  have hjac := L.jacobi a b j r
  have hterm : ∀ m,
      qEq (qAdd (qMul (L.c b m r) (L.c a j m)) (qMul (qNeg (L.c b j m)) (L.c a m r)))
          (qAdd (qMul (L.c b j m) (L.c m a r)) (qMul (L.c j a m) (L.c m b r))) := by
    intro m
    refine qEq_trans (qAdd_comm _ _) ?_
    apply qAdd_congr
    · exact qEq_trans (qNeg_mul _ _) (qEq_trans (qEq_symm (qMul_neg _ _))
        (qMul_congr (qEq_refl _) (qEq_trans (qNeg_congr (L.anti_symm a m r)) (qNeg_neg _))))
    · refine qEq_trans (qMul_comm _ _) ?_
      exact qEq_trans (qMul_congr (L.anti_symm a j m) (L.anti_symm b m r))
        (qEq_trans (qMul_neg _ _) (qEq_trans (qNeg_congr (qNeg_mul _ _)) (qNeg_neg _)))
  have hsum1 : qEq (qAdd (finSum (fun m => qMul (L.c b m r) (L.c a j m)))
                         (finSum (fun m => qMul (qNeg (L.c b j m)) (L.c a m r))))
                   (finSum (fun m => qAdd (qMul (L.c b j m) (L.c m a r)) (qMul (L.c j a m) (L.c m b r)))) :=
    qEq_trans (qEq_symm (finSum_add _ _)) (finSum_congr hterm)
  have hsum2 : qEq (qAdd (finSum (fun m => qMul (L.c a b m) (L.c m j r)))
                         (finSum (fun m => qAdd (qMul (L.c b j m) (L.c m a r)) (qMul (L.c j a m) (L.c m b r)))))
                   qZero :=
    qEq_trans (qEq_symm (finSum_add _ _))
      (qEq_trans (finSum_congr (fun m => qEq_symm (qAdd_assoc _ _ _))) hjac)
  have hsum3 := qAdd_eq_zero_iff.mp (qEq_trans (qAdd_comm _ _) hsum2)
  exact qEq_trans hsum1 (qEq_trans hsum3 (qEq_trans (qEq_symm (finSum_neg _))
    (finSum_congr (fun m => qEq_symm (qMul_neg _ _)))))

/-- Cartan's magic formula: `d_CE (ι_a α) + ι_a (d_CE α) = L_a α`. -/
private theorem dCE_iota_add_iota_dCE {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (α : Form n) :
    formEq (formAdd (dCE L (iota a α)) (iota a (dCE L α))) (lieDeriv L a α) := by
  intro K; unfold formAdd dCE
  have h2 : qEq (iota a (dCE L α) K)
      (qMul qHalf (finSum (fun k => iota a (wedgeGen k (lieDeriv L k α)) K))) := by
    refine qEq_trans (iota_scale a qHalf (fun J => finSum (fun k => wedgeGen k (lieDeriv L k α) J)) K) ?_
    exact qMul_congr (qEq_refl _) (iota_finSum a (fun k => wedgeGen k (lieDeriv L k α)) K)
  refine qEq_trans (qAdd_congr (qEq_refl _) h2) ?_
  refine qEq_trans (qEq_symm (qMul_add qHalf _ _)) ?_
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_symm (finSum_add _ _))) ?_
  -- For each k: `e^k ∧ L_k(ι_a α) + ι_a(e^k ∧ L_k α)`
  -- `= (if a = k then L_k α else 0) + e^k ∧ [L_k, ι_a] α`
  have hterm : ∀ k,
      qEq (qAdd (wedgeGen k (lieDeriv L k (iota a α)) K) (iota a (wedgeGen k (lieDeriv L k α)) K))
          (qAdd (if a = k then lieDeriv L k α K else qZero)
                (finSum (fun m => qMul (L.c k a m) (wedgeGen k (iota m α) K)))) := by
    intro k
    have hc := iota_wedgeGen_comm a k (lieDeriv L k α) K
    have hi : qEq (iota a (wedgeGen k (lieDeriv L k α)) K)
        (qSub (if a = k then lieDeriv L k α K else qZero) (wedgeGen k (iota a (lieDeriv L k α)) K)) := by
      have hsub := qSub_congr hc (qEq_refl (wedgeGen k (iota a (lieDeriv L k α)) K))
      have hcancel : qEq (qSub (qAdd (iota a (wedgeGen k (lieDeriv L k α)) K) (wedgeGen k (iota a (lieDeriv L k α)) K))
            (wedgeGen k (iota a (lieDeriv L k α)) K)) (iota a (wedgeGen k (lieDeriv L k α)) K) :=
        qEq_trans (qAdd_assoc _ _ _)
          (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_neg_cancel _)) (qAdd_zero _))
      refine qEq_trans (qEq_symm hcancel) (qEq_trans hsub ?_)
      split <;> exact qEq_refl _
    refine qEq_trans (qAdd_congr (qEq_refl _) hi) ?_
    refine qEq_trans (qAdd_comm _ _) ?_
    refine qEq_trans (qAdd_assoc _ _ _) ?_
    apply qAdd_congr (qEq_refl _)
    refine qEq_trans (qAdd_comm _ _) ?_
    -- `wedgeGen k (L_k (ι_a α)) - wedgeGen k (ι_a (L_k α))`
    have hwg_sub : qEq (qSub (wedgeGen k (lieDeriv L k (iota a α)) K) (wedgeGen k (iota a (lieDeriv L k α)) K))
        (wedgeGen k (formSub (lieDeriv L k (iota a α)) (iota a (lieDeriv L k α))) K) := by
      refine qEq_symm (qEq_trans (wedgeGen_add k _ _ K) (qAdd_congr (qEq_refl _) ?_))
      exact qAdd_eq_zero_iff.mp (qEq_trans (qAdd_comm _ _)
        (qEq_trans (qEq_symm (wedgeGen_add k (iota a (lieDeriv L k α)) (formNeg (iota a (lieDeriv L k α))) K))
          (qEq_trans (wedgeGen_congr k (fun I => qAdd_neg_cancel _) K) (wedgeGen_zero k K))))
    refine qEq_trans hwg_sub (qEq_trans (wedgeGen_congr k (lieDeriv_iota_comm L k a α) K) ?_)
    refine qEq_trans (wedgeGen_finSum k (fun m J => qMul (L.c k a m) (iota m α J)) K) ?_
    apply finSum_congr; intro m; exact wedgeGen_scale k _ _ K
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (finSum_congr hterm) (finSum_add _ _))) ?_
  have hfirst : qEq (finSum (fun k => if a = k then lieDeriv L k α K else qZero)) (lieDeriv L a α K) := by
    refine qEq_trans (finSum_single a _ (fun k hne => by
      have hne' : ¬ a = k := fun heq => hne heq.symm
      simp [hne'])) ?_
    simp only [↓reduceIte]
  have hsecond : qEq (finSum (fun k => finSum (fun m => qMul (L.c k a m) (wedgeGen k (iota m α) K))))
      (lieDeriv L a α K) := by
    unfold lieDeriv
    apply finSum_congr; intro k; apply finSum_congr; intro m
    exact qMul_congr (L.anti_symm k a m) (qEq_refl _)
  refine qEq_trans (qMul_congr (qEq_refl _) (qAdd_congr hfirst hsecond)) ?_
  exact qEq_trans (qMul_add qHalf _ _)
    (qEq_trans (qEq_symm (qAdd_mul qHalf qHalf _))
      (qEq_trans (qMul_congr qHalf_add_qHalf (qEq_refl _)) (qOne_mul _)))

/-- `d_CE` commutes with every Lie derivative `L_a`. -/
private theorem dCE_lieDeriv_comm {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (α : Form n) :
    formEq (dCE L (lieDeriv L a α)) (lieDeriv L a (dCE L α)) := by
  intro K
  have hR : qEq (lieDeriv L a (dCE L α) K)
      (qMul qHalf (finSum (fun k => lieDeriv L a (wedgeGen k (lieDeriv L k α)) K))) := by
    unfold dCE
    refine qEq_trans (lieDeriv_scale L a qHalf (fun J => finSum (fun k => wedgeGen k (lieDeriv L k α) J)) K) ?_
    exact qMul_congr (qEq_refl _) (lieDeriv_finSum L a (fun k => wedgeGen k (lieDeriv L k α)) K)
  refine qEq_symm (qEq_trans hR ?_)
  unfold dCE
  apply qMul_congr (qEq_refl _)
  -- Show `∑_k L_a (e^k ∧ L_k α) - ∑_k e^k ∧ L_k (L_a α) = 0`
  have hdiff : qEq (qSub (finSum (fun k => lieDeriv L a (wedgeGen k (lieDeriv L k α)) K))
                         (finSum (fun k => wedgeGen k (lieDeriv L k (lieDeriv L a α)) K))) qZero := by
    refine qEq_trans (qEq_symm (finSum_sub _ _)) ?_
    have hstep : ∀ k,
        qEq (qSub (lieDeriv L a (wedgeGen k (lieDeriv L k α)) K) (wedgeGen k (lieDeriv L k (lieDeriv L a α)) K))
            (qAdd (finSum (fun j => qMul (qNeg (L.c a j k)) (wedgeGen j (lieDeriv L k α) K)))
                  (finSum (fun m => qMul (L.c a k m) (wedgeGen k (lieDeriv L m α) K)))) := by
      intro k
      have hw := lieDeriv_wedgeGen_comm L a k (lieDeriv L k α) K
      have hl := lieDeriv_comm L a k α
      have hwl : qEq (qSub (wedgeGen k (lieDeriv L a (lieDeriv L k α)) K) (wedgeGen k (lieDeriv L k (lieDeriv L a α)) K))
          (finSum (fun m => qMul (L.c a k m) (wedgeGen k (lieDeriv L m α) K))) := by
        have hwg_sub : qEq (qSub (wedgeGen k (lieDeriv L a (lieDeriv L k α)) K) (wedgeGen k (lieDeriv L k (lieDeriv L a α)) K))
            (wedgeGen k (formSub (lieDeriv L a (lieDeriv L k α)) (lieDeriv L k (lieDeriv L a α))) K) := by
          refine qEq_symm (qEq_trans (wedgeGen_add k _ _ K) (qAdd_congr (qEq_refl _) ?_))
          exact qAdd_eq_zero_iff.mp (qEq_trans (qAdd_comm _ _)
            (qEq_trans (qEq_symm (wedgeGen_add k (lieDeriv L k (lieDeriv L a α)) (formNeg (lieDeriv L k (lieDeriv L a α))) K))
              (qEq_trans (wedgeGen_congr k (fun I => qAdd_neg_cancel _) K) (wedgeGen_zero k K))))
        refine qEq_trans hwg_sub (qEq_trans (wedgeGen_congr k hl K) ?_)
        refine qEq_trans (wedgeGen_finSum k (fun m J => qMul (L.c a k m) (lieDeriv L m α J)) K) ?_
        apply finSum_congr; intro m; exact wedgeGen_scale k _ _ K
      have hsplit : ∀ x y z : Q, qEq (qSub x z) (qAdd (qSub x y) (qSub y z)) := by
        intro x y z
        refine qEq_symm (qEq_trans (qAdd_assoc x (qNeg y) (qAdd y (qNeg z))) ?_)
        exact qAdd_congr (qEq_refl x)
          (qEq_trans (qEq_symm (qAdd_assoc (qNeg y) y (qNeg z)))
            (qEq_trans (qAdd_congr (qNeg_add_cancel y) (qEq_refl _)) (qZero_add _)))
      exact qEq_trans (hsplit _ (wedgeGen k (lieDeriv L a (lieDeriv L k α)) K) _) (qAdd_congr hw hwl)
    refine qEq_trans (finSum_congr hstep) (qEq_trans (finSum_add _ _) ?_)
    refine qEq_trans (qAdd_congr (finSum_swap _) (qEq_refl _)) ?_
    refine qEq_trans (qEq_symm (finSum_add _ _)) ?_
    refine qEq_trans (finSum_congr (fun j => qEq_trans (qEq_symm (finSum_add _ _))
      (qEq_trans (finSum_congr (fun m => qEq_trans (qEq_symm (qAdd_mul _ _ _))
        (qEq_trans (qMul_congr (qNeg_add_cancel _) (qEq_refl _)) (qZero_mul _)))) finSum_zero))) finSum_zero
  exact qSub_eq_zero_iff.mp hdiff

private theorem exists_true_of_finCount_pos : {n : Nat} → (I : Mask n) →
    0 < finCount I → ∃ a : Fin n, I a = true
  | 0, _, h => by unfold finCount at h; omega
  | _ + 1, I, h => by
    unfold finCount at h
    cases h0 : I 0
    · simp [h0] at h
      obtain ⟨a', ha'⟩ := exists_true_of_finCount_pos (fun i => I i.succ) h
      exact ⟨a'.succ, ha'⟩
    · exact ⟨0, h0⟩

private theorem maskDeg_clear {n : Nat} (K : Mask n) (a : Fin n) (hKa : K a = true) :
    maskDeg (maskClear K a) + 1 = maskDeg K := by
  unfold maskDeg
  have h1 : maskSet (maskClear K a) a = K := maskSet_clear_same K a hKa
  have heq : ∀ i : Fin n, maskSet (maskClear K a) a i = (maskClear K a i || decide (i = a)) := by
    intro i; unfold maskSet maskClear
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  have h2 : finCount (maskSet (maskClear K a) a) = finCount (maskClear K a) + 1 := by
    rw [finCount_congr heq, finCount_add_disjoint _ _ (by
      intro i ⟨hA, hB⟩; simp at hB; rw [hB] at hA; unfold maskClear at hA; simp at hA)]
    rw [finCount_single a (fun i => decide (i = a)) (fun i hne => by simp [hne])]; simp
  rw [h1] at h2; omega

private theorem iota_dCE_dCE {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (α : Form n) :
    formEq (iota a (dCE L (dCE L α))) (dCE L (dCE L (iota a α))) := by
  have hc1 := dCE_iota_add_iota_dCE L a (dCE L α)
  have hc2 := dCE_iota_add_iota_dCE L a α
  intro K
  -- From `d(ι_a(dα)) + ι_a(ddα) = L_a(dα) = d(L_a α) = d(d(ι_a α) + ι_a(dα)) = dd(ι_a α) + d(ι_a(dα))`
  have hL : qEq (qAdd (iota a (dCE L (dCE L α)) K) (dCE L (iota a (dCE L α)) K))
      (lieDeriv L a (dCE L α) K) :=
    qEq_trans (qAdd_comm _ _) (hc1 K)
  have hR : qEq (qAdd (dCE L (dCE L (iota a α)) K) (dCE L (iota a (dCE L α)) K))
      (lieDeriv L a (dCE L α) K) :=
    qEq_trans (qEq_symm (dCE_add L (dCE L (iota a α)) (iota a (dCE L α)) K))
      (qEq_trans (dCE_congr L hc2 K) (dCE_lieDeriv_comm L a α K))
  exact qEq_of_add_right (qEq_trans hL (qEq_symm hR))

/-- Chevalley–Eilenberg differential squares to zero: `d_CE (d_CE α) = 0`. -/
private theorem dCE_dCE {n : Nat} (L : FinDimLieAlg n) (α : Form n) :
    formEq (dCE L (dCE L α)) formZero := by
  have hdeg : ∀ m (β : Form n) (K : Mask n), maskDeg K = m → qEq (dCE L (dCE L β) K) qZero := by
    intro m
    induction m with
    | zero =>
      intro β K hK
      unfold dCE
      refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (finSum_congr (fun k => ?_)) finSum_zero)) (qMul_zero _)
      have hKk : K k = false := by
        cases hk : K k
        · rfl
        · exfalso
          have hpos : 0 < finCount K := by
            have h1 := maskDeg_clear K k hk
            unfold maskDeg at h1; omega
          unfold maskDeg at hK; omega
      unfold wedgeGen; simp only [hKk, Bool.false_eq_true, ↓reduceIte]
    | succ m ih =>
      intro β K hK
      have hpos : 0 < finCount K := by unfold maskDeg at hK; omega
      obtain ⟨a, hKa⟩ := exists_true_of_finCount_pos K hpos
      let K' := maskClear K a
      have hK'deg : maskDeg K' = m := by dsimp only [K']; have := maskDeg_clear K a hKa; omega
      have hK'a : K' a = false := by unfold K' maskClear; simp
      have hset : maskSet K' a = K := maskSet_clear_same K a hKa
      have h0 : qEq (iota a (dCE L (dCE L β)) K') qZero :=
        qEq_trans (iota_dCE_dCE L a β K') (ih (iota a β) K' hK'deg)
      unfold iota at h0
      simp only [hK'a, Bool.false_eq_true, ↓reduceIte] at h0
      rw [hset] at h0
      have hmul := qMul_congr (qEq_refl (signQ (maskCountBelow K' a))) h0
      exact qEq_trans (qEq_symm (qOne_mul _))
        (qEq_trans (qMul_congr (qEq_symm (signQ_mul_self (maskCountBelow K' a))) (qEq_refl _))
          (qEq_trans (qMul_assoc _ _ _) (qEq_trans hmul (qMul_zero _))))
  intro K
  exact hdeg (maskDeg K) α K rfl

private theorem lieDeriv_wedge {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (α β : Form n) :
    formEq (lieDeriv L a (wedge α β))
           (formAdd (wedge (lieDeriv L a α) β) (wedge α (lieDeriv L a β))) := by
  intro K; unfold lieDeriv formAdd
  have hstep : ∀ j m,
      qEq (qMul (qNeg (L.c a j m)) (wedgeGen j (iota m (wedge α β)) K))
          (qAdd (qMul (qNeg (L.c a j m)) (wedge (wedgeGen j (iota m α)) β K))
                (qMul (qNeg (L.c a j m)) (wedge α (wedgeGen j (iota m β)) K))) := fun j m =>
    qEq_trans (qMul_congr (qEq_refl _) (wedgeGen_iota_wedge j m α β K)) (qMul_add _ _ _)
  refine qEq_trans (finSum_congr (fun j => qEq_trans (finSum_congr (fun m => hstep j m)) (finSum_add _ _)))
    (qEq_trans (finSum_add _ _) ?_)
  apply qAdd_congr
  · refine qEq_symm (qEq_trans (wedge_finSum_left _ β K) ?_)
    apply finSum_congr; intro j
    refine qEq_trans (wedge_finSum_left _ β K) ?_
    apply finSum_congr; intro m
    exact wedge_scale_left _ _ _ K
  · refine qEq_symm (qEq_trans (wedge_finSum_right α _ K) ?_)
    apply finSum_congr; intro j
    refine qEq_trans (wedge_finSum_right α _ K) ?_
    apply finSum_congr; intro m
    exact wedge_scale_right _ _ _ K

private theorem dCE_wedge {n : Nat} (L : FinDimLieAlg n) (p : Nat) (α β : Form n) (hα : formHomog p α) :
    formEq (dCE L (wedge α β))
           (formAdd (wedge (dCE L α) β) (formScale (signQ p) (wedge α (dCE L β)))) := by
  intro K; unfold dCE formAdd formScale
  have hstep : ∀ k,
      qEq (wedgeGen k (lieDeriv L k (wedge α β)) K)
          (qAdd (wedge (wedgeGen k (lieDeriv L k α)) β K)
                (qMul (signQ p) (wedge α (wedgeGen k (lieDeriv L k β)) K))) := by
    intro k
    refine qEq_trans (wedgeGen_congr k (lieDeriv_wedge L k α β) K) ?_
    refine qEq_trans (wedgeGen_add k _ _ K) ?_
    apply qAdd_congr
    · exact wedgeGen_wedge k _ _ K
    · have hwg := wedge_wedgeGen p k α (lieDeriv L k β) hα K
      refine qEq_symm (qEq_trans (qMul_congr (qEq_refl _) hwg) ?_)
      unfold formScale
      exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (signQ_mul_self p) (qEq_refl _)) (qOne_mul _))
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (finSum_congr hstep) (finSum_add _ _))) ?_
  refine qEq_trans (qMul_add qHalf _ _) ?_
  apply qAdd_congr
  · refine qEq_symm (qEq_trans (wedge_scale_left qHalf _ β K) ?_)
    exact qMul_congr (qEq_refl _) (wedge_finSum_left _ β K)
  · refine qEq_symm (qEq_trans (qMul_congr (qEq_refl _) (wedge_scale_right qHalf α _ K)) ?_)
    refine qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _)) |> fun h =>
      qEq_trans h (qMul_congr (qEq_refl _)
        (qEq_trans (qMul_congr (qEq_refl _) (wedge_finSum_right α _ K)) (qEq_symm (finSum_scale_left _ _))))

private theorem dCE_of_invariant {n : Nat} (L : FinDimLieAlg n) (α : Form n) (h : IsInvariant L α) :
    formEq (dCE L α) formZero := by
  intro K; unfold dCE formZero
  refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (finSum_congr (fun k => ?_)) finSum_zero)) (qMul_zero _)
  exact qEq_trans (wedgeGen_congr k (h k) K) (wedgeGen_zero k K)

private theorem isInvariant_one {n : Nat} (L : FinDimLieAlg n) : IsInvariant L formOne := by
  intro a K; unfold lieDeriv formZero
  refine qEq_trans (finSum_congr (fun j => qEq_trans (finSum_congr (fun m => ?_)) finSum_zero)) finSum_zero
  have hi : formEq (iota m (formOne (n := n))) formZero := by
    intro J; unfold iota formOne formBasis formZero
    split
    · exact qEq_refl _
    · have hf : maskEq maskEmpty (maskSet J m) = false := by
        cases h : maskEq maskEmpty (maskSet J m)
        · rfl
        · have heq := (maskEq_true_iff _ _).mp h
          have := congrFun heq m; unfold maskEmpty maskSet at this; simp at this
      simp [hf]; exact qMul_zero _
  exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (wedgeGen_congr j hi K) (wedgeGen_zero j K))) (qMul_zero _)

private theorem isInvariant_wedge {n : Nat} (L : FinDimLieAlg n) (α β : Form n)
    (hα : IsInvariant L α) (hβ : IsInvariant L β) : IsInvariant L (wedge α β) := by
  intro a
  refine formEq_trans (lieDeriv_wedge L a α β) ?_
  intro K; unfold formAdd
  exact qEq_trans (qAdd_congr
    (qEq_trans (wedge_congr (hα a) (formEq_refl _) K) (wedge_zero_left _ K))
    (qEq_trans (wedge_congr (formEq_refl _) (hβ a) K) (wedge_zero_right _ K))) (qAdd_zero qZero)

/-! ### Part G: Casimir Strong Deformation Retract Theorem (Part 2) -/

private theorem dCE_casimirHomotopy {n : Nat} (L : FinDimLieAlg n) (gInv : Fin n → Fin n → Q)
    (α : Form n) :
    formEq (formAdd (dCE L (casimirHomotopy L gInv α)) (casimirHomotopy L gInv (dCE L α)))
           (casimirOp L gInv α) := by
  intro K; unfold formAdd casimirOp
  have h1 : qEq (dCE L (casimirHomotopy L gInv α) K)
      (finSum (fun a => finSum (fun b => qMul (gInv a b) (dCE L (iota a (lieDeriv L b α)) K)))) := by
    unfold casimirHomotopy
    refine qEq_trans (dCE_finSum L (fun a J => finSum (fun b => qMul (gInv a b) (iota a (lieDeriv L b α) J))) K) ?_
    apply finSum_congr; intro a
    refine qEq_trans (dCE_finSum L (fun b J => qMul (gInv a b) (iota a (lieDeriv L b α) J)) K) ?_
    apply finSum_congr; intro b
    exact dCE_scale L _ _ K
  have h2 : qEq (casimirHomotopy L gInv (dCE L α) K)
      (finSum (fun a => finSum (fun b => qMul (gInv a b) (iota a (dCE L (lieDeriv L b α)) K)))) := by
    unfold casimirHomotopy
    apply finSum_congr; intro a; apply finSum_congr; intro b
    exact qMul_congr (qEq_refl _) (iota_congr a (formEq_symm (dCE_lieDeriv_comm L b α)) K)
  refine qEq_trans (qAdd_congr h1 h2) ?_
  refine qEq_trans (qEq_symm (finSum_add _ _)) ?_
  apply finSum_congr; intro a
  refine qEq_trans (qEq_symm (finSum_add _ _)) ?_
  apply finSum_congr; intro b
  exact qEq_trans (qEq_symm (qMul_add _ _ _))
    (qMul_congr (qEq_refl _) (dCE_iota_add_iota_dCE L a (lieDeriv L b α) K))

private theorem dCE_casimirOp_comm {n : Nat} (L : FinDimLieAlg n) (gInv : Fin n → Fin n → Q)
    (α : Form n) :
    formEq (dCE L (casimirOp L gInv α)) (casimirOp L gInv (dCE L α)) := by
  intro K; unfold casimirOp
  refine qEq_trans (dCE_finSum L (fun a J => finSum (fun b => qMul (gInv a b) (lieDeriv L a (lieDeriv L b α) J))) K) ?_
  apply finSum_congr; intro a
  refine qEq_trans (dCE_finSum L (fun b J => qMul (gInv a b) (lieDeriv L a (lieDeriv L b α) J)) K) ?_
  apply finSum_congr; intro b
  refine qEq_trans (dCE_scale L _ _ K) ?_
  exact qMul_congr (qEq_refl _)
    (qEq_trans (dCE_lieDeriv_comm L a (lieDeriv L b α) K)
      (lieDeriv_congr L a (dCE_lieDeriv_comm L b α) K))

private theorem casimir_sdr_of_splitting {n : Nat} (L : FinDimLieAlg n)
    (gInv : Fin n → Fin n → Q) (P G : Form n → Form n)
    (hS : HasCasimirSplitting L gInv P G) :
    IsInvariantSDR L P (fun α => G (casimirHomotopy L gInv α)) ∧
    (∀ α, formEq (dCE L α) formZero → ∃ β, formEq (formSub α (P α)) (dCE L β)) ∧
    (∀ α, IsInvariant L α → (∃ β, formEq α (dCE L β)) → formEq α formZero) := by
  have hG_zero : formEq (G formZero) formZero := by
    intro K
    have h1 := hS.G_linear_add formZero formZero K
    have h2 : formEq (formAdd (formZero (n := n)) formZero) formZero := fun _ => qAdd_zero qZero
    have h3 := qEq_trans (qEq_symm h1) (hS.G_congr _ _ h2 K)
    exact qEq_of_add_right (qEq_trans h3 (qEq_symm (qZero_add _)))
  have hP_dCE : ∀ α, formEq (P (dCE L α)) formZero := by
    intro α
    have h1 : formEq (formSub (dCE L α) (P (dCE L α))) (dCE L α) := by
      refine formEq_trans (formEq_symm (hS.G_casimir (dCE L α))) ?_
      refine formEq_trans (hS.G_congr _ _ (formEq_symm (dCE_casimirOp_comm L gInv α))) ?_
      refine formEq_trans (formEq_symm (hS.G_comm_dCE (casimirOp L gInv α))) ?_
      refine formEq_trans (dCE_congr L (hS.G_casimir α)) ?_
      refine formEq_trans (dCE_sub L α (P α)) ?_
      intro K; unfold formSub
      exact qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qNeg_congr (dCE_of_invariant L (P α) (hS.proj_inv α) K)) qNeg_zero))
        (qAdd_zero _)
    intro K
    have h2 : qEq (qAdd (qNeg (P (dCE L α) K)) (dCE L α K)) (qAdd qZero (dCE L α K)) :=
      qEq_trans (qAdd_comm _ _) (qEq_trans (h1 K) (qEq_symm (qZero_add _)))
    have h3 := qEq_of_add_right h2
    exact qEq_trans (qEq_symm (qNeg_neg _)) (qEq_trans (qNeg_congr h3) qNeg_zero)
  have hSDR : IsInvariantSDR L P (fun α => G (casimirHomotopy L gInv α)) := {
    proj_inv := hS.proj_inv
    proj_id_on_inv := hS.proj_id_on_inv
    proj_chain := hP_dCE
    homotopy_eq := fun α =>
      formEq_trans (formAdd_congr (hS.G_comm_dCE _) (formEq_refl _))
        (formEq_trans (formEq_symm (hS.G_linear_add _ _))
          (formEq_trans (hS.G_congr _ _ (dCE_casimirHomotopy L gInv α)) (hS.G_casimir α)))
    side_PH := fun α => hS.PG_zero (casimirHomotopy L gInv α)
    side_Hi := fun α hα => by
      have hh0 : formEq (casimirHomotopy L gInv α) formZero := by
        intro K; unfold casimirHomotopy formZero
        refine qEq_trans (finSum_congr (fun a => qEq_trans (finSum_congr (fun b => ?_)) finSum_zero)) finSum_zero
        exact qEq_trans (qMul_congr (qEq_refl _)
          (qEq_trans (iota_congr a (hα b) K) (iota_zero a K))) (qMul_zero _)
      exact formEq_trans (hS.G_congr _ _ hh0) hG_zero
  }
  refine ⟨hSDR, ?_, ?_⟩
  · intro α hα
    refine ⟨G (casimirHomotopy L gInv α), ?_⟩
    refine formEq_trans (formEq_symm (hSDR.homotopy_eq α)) ?_
    have h0 : formEq (G (casimirHomotopy L gInv (dCE L α))) formZero := by
      have hh : formEq (casimirHomotopy L gInv (dCE L α)) formZero := by
        intro K; unfold casimirHomotopy formZero
        refine qEq_trans (finSum_congr (fun a => qEq_trans (finSum_congr (fun b => ?_)) finSum_zero)) finSum_zero
        exact qEq_trans (qMul_congr (qEq_refl _)
          (qEq_trans (iota_congr a (formEq_trans (lieDeriv_congr L b hα) (lieDeriv_zero L b)) K) (iota_zero a K))) (qMul_zero _)
      exact formEq_trans (hS.G_congr _ _ hh) hG_zero
    intro K; unfold formAdd; exact qEq_trans (qAdd_congr (qEq_refl _) (h0 K)) (qAdd_zero _)
  · intro α hα ⟨β, hβ⟩
    have h1 := hSDR.proj_id_on_inv α hα
    have h2 : formEq (P α) formZero := by
      have h3 := hSDR.homotopy_eq α
      -- `P α = P (dCE L β) = 0` via `proj_chain`? Wait: P may not have P_congr in general, so use `homotopy_eq` on `β`!
      -- From `α = dCE L β`, apply `hSDR.homotopy_eq α` directly? No: `P α = α - (d H α + H d α)`.
      -- Wait: `dCE L (dCE L β) = 0`, and `H α = 0` since `α` is invariant, so `α - P α = 0` (already known).
      -- Instead, use `hS.G_casimir` directly on `α = dCE L β`:
      -- `G (casimirOp (dCE L β)) = formSub (dCE L β) (P (dCE L β)) = dCE L β = α`,
      -- while `casimirOp α = 0` since `α` is invariant, so `G (casimirOp α) = 0`!
      have hC0 : formEq (casimirOp L gInv α) formZero := by
        intro K; unfold casimirOp formZero
        refine qEq_trans (finSum_congr (fun a => qEq_trans (finSum_congr (fun b => ?_)) finSum_zero)) finSum_zero
        exact qEq_trans (qMul_congr (qEq_refl _)
          (qEq_trans (lieDeriv_congr L a (hα b) K) (lieDeriv_zero L a K))) (qMul_zero _)
      have hCeq : formEq (casimirOp L gInv (dCE L β)) formZero := by
        refine formEq_trans ?_ hC0
        intro K; unfold casimirOp
        apply finSum_congr; intro a; apply finSum_congr; intro b
        exact qMul_congr (qEq_refl _) (lieDeriv_congr L a (lieDeriv_congr L b (formEq_symm hβ)) K)
      have hGC0 : formEq (G (casimirOp L gInv (dCE L β))) formZero :=
        formEq_trans (hS.G_congr _ _ hCeq) hG_zero
      have hα0 : formEq α formZero := by
        refine formEq_trans hβ (formEq_trans ?_ hGC0)
        refine formEq_trans ?_ (formEq_symm (hS.G_casimir (dCE L β)))
        intro K; unfold formSub
        exact qEq_symm (qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qNeg_congr (hP_dCE β K)) qNeg_zero)) (qAdd_zero _))
      exact formEq_trans h1 hα0
    exact formEq_trans (formEq_symm h1) h2

/-! ### Part H: Concrete 3D Witnesses (`sl_2(ℚ)` and Heisenberg `h_3(ℚ)`) -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; rfl

private theorem finSum3 (f : Fin 3 → Q) :
    finSum f = qAdd (f 0) (qAdd (f 1) (qAdd (f 2) qZero)) := rfl

private theorem finAll3 (f : Fin 3 → Bool) :
    finAll f = (f 0 && (f 1 && (f 2 && true))) := rfl

private theorem finCount3 (f : Fin 3 → Bool) :
    finCount f = (if f 0 then 1 else 0) + ((if f 1 then 1 else 0) + ((if f 2 then 1 else 0) + 0)) := rfl

private theorem finNatSum3 (f : Fin 3 → Nat) :
    finNatSum f = f 0 + (f 1 + (f 2 + 0)) := rfl

private theorem qMul_zero_of (c x : Q) (h : qEq c qZero) : qEq (qMul c x) qZero :=
  qEq_trans (qMul_congr h (qEq_refl x)) (qZero_mul x)

private theorem qMul_const_eq (c1 c2 x : Q) (h : qEq c1 c2) : qEq (qMul c1 x) (qMul c2 x) :=
  qMul_congr h (qEq_refl x)

private theorem qMul_qMul_eq (c1 c2 c3 x : Q) (h : qEq (qMul c1 c2) c3) :
    qEq (qMul c1 (qMul c2 x)) (qMul c3 x) :=
  qEq_trans (qEq_symm (qMul_assoc c1 c2 x)) (qMul_congr h (qEq_refl x))

private theorem qMul3_eq (a b c d x : Q) (h : qEq (qMul a (qMul b c)) d) :
    qEq (qMul a (qMul b (qMul c x))) (qMul d x) :=
  qEq_trans (qMul_congr (qEq_refl a) (qEq_symm (qMul_assoc b c x)))
    (qEq_trans (qEq_symm (qMul_assoc a (qMul b c) x)) (qMul_congr h (qEq_refl x)))

private theorem qMul_add_qMul_eq (c1 c2 c3 x : Q) (h : qEq (qAdd c1 c2) c3) :
    qEq (qAdd (qMul c1 x) (qMul c2 x)) (qMul c3 x) :=
  qEq_trans (qEq_symm (qAdd_mul c1 c2 x)) (qMul_congr h (qEq_refl x))

private theorem qMul_qMul_add_qMul_qMul_eq (a1 b1 a2 b2 c x : Q)
    (h : qEq (qAdd (qMul a1 b1) (qMul a2 b2)) c) :
    qEq (qAdd (qMul a1 (qMul b1 x)) (qMul a2 (qMul b2 x))) (qMul c x) :=
  qEq_trans (qAdd_congr (qEq_symm (qMul_assoc a1 b1 x)) (qEq_symm (qMul_assoc a2 b2 x)))
    (qEq_trans (qEq_symm (qAdd_mul _ _ x)) (qMul_congr h (qEq_refl x)))

private theorem qMul_qMul_add_qMul_qMul_zero (a1 b1 a2 b2 x : Q)
    (h : qEq (qAdd (qMul a1 b1) (qMul a2 b2)) qZero) :
    qEq (qAdd (qMul a1 (qMul b1 x)) (qMul a2 (qMul b2 x))) qZero :=
  qEq_trans (qMul_qMul_add_qMul_qMul_eq a1 b1 a2 b2 qZero x h) (qZero_mul x)

private theorem qMul3_add_qMul3_zero (a1 b1 c1 a2 b2 c2 x : Q)
    (h : qEq (qAdd (qMul a1 (qMul b1 c1)) (qMul a2 (qMul b2 c2))) qZero) :
    qEq (qAdd (qMul a1 (qMul b1 (qMul c1 x))) (qMul a2 (qMul b2 (qMul c2 x)))) qZero :=
  qEq_trans (qAdd_congr (qMul3_eq a1 b1 c1 _ x (qEq_refl _)) (qMul3_eq a2 b2 c2 _ x (qEq_refl _)))
    (qEq_trans (qEq_symm (qAdd_mul _ _ x)) (qEq_trans (qMul_congr h (qEq_refl x)) (qZero_mul x)))

private theorem qAdd3_zero_1 (x : Q) : qEq (qAdd x (qAdd qZero (qAdd qZero qZero))) x :=
  qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero qZero)) (qAdd_zero qZero))) (qAdd_zero x)

private theorem qAdd3_zero_2 (x : Q) : qEq (qAdd qZero (qAdd x (qAdd qZero qZero))) x :=
  qEq_trans (qZero_add _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero qZero)) (qAdd_zero x))

private theorem qAdd3_zero_3 (x : Q) : qEq (qAdd qZero (qAdd qZero (qAdd x qZero))) x :=
  qEq_trans (qZero_add _) (qEq_trans (qZero_add _) (qAdd_zero x))

private theorem qAdd3_all_zero : qEq (qAdd qZero (qAdd qZero (qAdd qZero qZero))) qZero :=
  qAdd3_zero_1 qZero

private def m3 (b0 b1 b2 : Bool) : Mask 3 :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2

private theorem mask3_cases (I : Mask 3) :
    I = m3 false false false ∨ I = m3 true false false ∨
    I = m3 false true false ∨ I = m3 true true false ∨
    I = m3 false false true ∨ I = m3 true false true ∨
    I = m3 false true true ∨ I = m3 true true true := by
  have heq : I = m3 (I 0) (I 1) (I 2) := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  cases h0 : I 0 <;> cases h1 : I 1 <;> cases h2 : I 2 <;>
    rw [h0, h1, h2] at heq <;> simp [heq]

private def sl2GInv (a b : Fin 3) : Q :=
  match a.val, b.val with
  | 0, 0 => qHalf
  | 1, 2 => qOne
  | 2, 1 => qOne
  | _, _ => qZero

private def sl2P (α : Form 3) : Form 3 :=
  fun I => if maskEq I maskEmpty || maskEq I maskFull then α I else qZero

private def sl2G (α : Form 3) : Form 3 :=
  fun I => if maskEq I maskEmpty || maskEq I maskFull then qZero else qMul ⟨1, 4, by decide⟩ (α I)

private theorem maskClear_m3_0 (b0 b1 b2 : Bool) : maskClear (m3 b0 b1 b2) 0 = m3 false b1 b2 := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem maskClear_m3_1 (b0 b1 b2 : Bool) : maskClear (m3 b0 b1 b2) 1 = m3 b0 false b2 := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem maskClear_m3_2 (b0 b1 b2 : Bool) : maskClear (m3 b0 b1 b2) 2 = m3 b0 b1 false := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem maskSet_m3_0 (b0 b1 b2 : Bool) : maskSet (m3 b0 b1 b2) 0 = m3 true b1 b2 := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem maskSet_m3_1 (b0 b1 b2 : Bool) : maskSet (m3 b0 b1 b2) 1 = m3 b0 true b2 := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem maskSet_m3_2 (b0 b1 b2 : Bool) : maskSet (m3 b0 b1 b2) 2 = m3 b0 b1 true := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem sl2_lieDeriv_0_simp (α : Form 3) (I : Mask 3) :
    qEq (lieDeriv sl2LieAlg 0 α I)
        (qAdd (qMul (qInt (-2)) (wedgeGen 1 (iota 1 α) I))
              (qMul (qInt 2) (wedgeGen 2 (iota 2 α) I))) := by
  unfold lieDeriv; rw [finSum3]; simp only [finSum3, sl2LieAlg, sl2C]
  have h0 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  have h1 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 0 α) I))
                (qAdd (qMul (qNeg (qInt 2)) (wedgeGen 1 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 2 α) I)) qZero)))
                (qMul (qInt (-2)) (wedgeGen 1 (iota 1 α) I)) :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_const_eq _ (qInt (-2)) _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) (qAdd3_zero_2 _)
  have h2 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 1 α) I))
                (qAdd (qMul (qNeg (qInt (-2))) (wedgeGen 2 (iota 2 α) I)) qZero)))
                (qMul (qInt 2) (wedgeGen 2 (iota 2 α) I)) :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_const_eq _ (qInt 2) _ (by decide)) (qEq_refl _)))) (qAdd3_zero_3 _)
  exact qEq_trans (qAdd_congr h0 (qAdd_congr h1 (qAdd_congr h2 (qEq_refl _))))
    (qEq_trans (qZero_add _) (qAdd_congr (qEq_refl _) (qAdd_zero _)))

private theorem sl2_lieDeriv_1_simp (α : Form 3) (I : Mask 3) :
    qEq (lieDeriv sl2LieAlg 1 α I)
        (qAdd (qMul (qInt 2) (wedgeGen 0 (iota 1 α) I))
              (qMul (qInt (-1)) (wedgeGen 2 (iota 0 α) I))) := by
  unfold lieDeriv; rw [finSum3]; simp only [finSum3, sl2LieAlg, sl2C]
  have h0 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 0 α) I))
                (qAdd (qMul (qNeg (qInt (-2))) (wedgeGen 0 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 2 α) I)) qZero)))
                (qMul (qInt 2) (wedgeGen 0 (iota 1 α) I)) :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_const_eq _ (qInt 2) _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) (qAdd3_zero_2 _)
  have h1 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  have h2 : qEq (qAdd (qMul (qNeg qOne) (wedgeGen 2 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 2 α) I)) qZero)))
                (qMul (qInt (-1)) (wedgeGen 2 (iota 0 α) I)) :=
    qEq_trans (qAdd_congr (qMul_const_eq _ (qInt (-1)) _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) (qAdd3_zero_1 _)
  exact qEq_trans (qAdd_congr h0 (qAdd_congr h1 (qAdd_congr h2 (qEq_refl _))))
    (qAdd_congr (qEq_refl _) (qEq_trans (qZero_add _) (qAdd_zero _)))

private theorem sl2_lieDeriv_2_simp (α : Form 3) (I : Mask 3) :
    qEq (lieDeriv sl2LieAlg 2 α I)
        (qAdd (qMul (qInt (-2)) (wedgeGen 0 (iota 2 α) I))
              (qMul (qInt 1) (wedgeGen 1 (iota 0 α) I))) := by
  unfold lieDeriv; rw [finSum3]; simp only [finSum3, sl2LieAlg, sl2C]
  have h0 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 1 α) I))
                (qAdd (qMul (qNeg (qInt 2)) (wedgeGen 0 (iota 2 α) I)) qZero)))
                (qMul (qInt (-2)) (wedgeGen 0 (iota 2 α) I)) :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_const_eq _ (qInt (-2)) _ (by decide)) (qEq_refl _)))) (qAdd3_zero_3 _)
  have h1 : qEq (qAdd (qMul (qNeg (qInt (-1))) (wedgeGen 1 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 2 α) I)) qZero)))
                (qMul (qInt 1) (wedgeGen 1 (iota 0 α) I)) :=
    qEq_trans (qAdd_congr (qMul_const_eq _ (qInt 1) _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) (qAdd3_zero_1 _)
  have h2 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  exact qEq_trans (qAdd_congr h0 (qAdd_congr h1 (qAdd_congr h2 (qEq_refl _))))
    (qAdd_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero qZero)) (qAdd_zero _)))

private theorem sl2_lieDeriv_eval (α : Form 3) :
    (∀ I, qEq (lieDeriv sl2LieAlg 0 α I)
      (if maskEq I (m3 false true false) then qMul (qInt (-2)) (α (m3 false true false))
       else if maskEq I (m3 true true false) then qMul (qInt (-2)) (α (m3 true true false))
       else if maskEq I (m3 false false true) then qMul (qInt 2) (α (m3 false false true))
       else if maskEq I (m3 true false true) then qMul (qInt 2) (α (m3 true false true))
       else qZero)) ∧
    (∀ I, qEq (lieDeriv sl2LieAlg 1 α I)
      (if maskEq I (m3 true false false) then qMul (qInt 2) (α (m3 false true false))
       else if maskEq I (m3 false false true) then qMul (qInt (-1)) (α (m3 true false false))
       else if maskEq I (m3 true false true) then qMul (qInt 2) (α (m3 false true true))
       else if maskEq I (m3 false true true) then qMul (qInt 1) (α (m3 true true false))
       else qZero)) ∧
    (∀ I, qEq (lieDeriv sl2LieAlg 2 α I)
      (if maskEq I (m3 true false false) then qMul (qInt (-2)) (α (m3 false false true))
       else if maskEq I (m3 false true false) then qMul (qInt 1) (α (m3 true false false))
       else if maskEq I (m3 true true false) then qMul (qInt 2) (α (m3 false true true))
       else if maskEq I (m3 false true true) then qMul (qInt 1) (α (m3 true false true))
       else qZero)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I
    refine qEq_trans (sl2_lieDeriv_0_simp α I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [wedgeGen, iota, maskEq, finAll3,
        maskClear_m3_1, maskClear_m3_2, maskSet_m3_1, maskSet_m3_2,
        maskCountBelow, finCount3, signQ, m3]
      simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]
      first
      | exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_zero _)) (qAdd_zero qZero)
      | exact qEq_trans (qAdd_congr (qMul3_eq _ _ _ _ _ (by decide)) (qMul_zero _)) (qAdd_zero _)
      | exact qEq_trans (qAdd_congr (qMul_zero _) (qMul3_eq _ _ _ _ _ (by decide))) (qZero_add _)
      | exact qMul3_add_qMul3_zero _ _ _ _ _ _ _ (by decide)
  · intro I
    refine qEq_trans (sl2_lieDeriv_1_simp α I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [wedgeGen, iota, maskEq, finAll3,
        maskClear_m3_0, maskClear_m3_2, maskSet_m3_0, maskSet_m3_1,
        maskCountBelow, finCount3, signQ, m3]
      simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]
      first
      | exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_zero _)) (qAdd_zero qZero)
      | exact qEq_trans (qAdd_congr (qMul3_eq _ _ _ _ _ (by decide)) (qMul_zero _)) (qAdd_zero _)
      | exact qEq_trans (qAdd_congr (qMul_zero _) (qMul3_eq _ _ _ _ _ (by decide))) (qZero_add _)
  · intro I
    refine qEq_trans (sl2_lieDeriv_2_simp α I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [wedgeGen, iota, maskEq, finAll3,
        maskClear_m3_0, maskClear_m3_1, maskSet_m3_0, maskSet_m3_2,
        maskCountBelow, finCount3, signQ, m3]
      simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]
      first
      | exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_zero _)) (qAdd_zero qZero)
      | exact qEq_trans (qAdd_congr (qMul3_eq _ _ _ _ _ (by decide)) (qMul_zero _)) (qAdd_zero _)
      | exact qEq_trans (qAdd_congr (qMul_zero _) (qMul3_eq _ _ _ _ _ (by decide))) (qZero_add _)

private theorem qEq_zero_of_qMul_qInt_eq_zero (k : Int) (hk : k ≠ 0) (x : Q)
    (h : qEq (qMul (qInt k) x) qZero) : qEq x qZero := by
  unfold qMul qZero qInt qEq at h
  unfold qZero qInt qEq
  simp at h ⊢
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 hk
  · exact h2

private theorem sl2_invariant_iff (α : Form 3) :
    IsInvariant sl2LieAlg α ↔
      ∀ I : Mask 3, I ≠ maskEmpty → I ≠ maskFull → qEq (α I) qZero := by
  obtain ⟨hL0, hL1, hL2⟩ := sl2_lieDeriv_eval α
  constructor
  · intro hinv I hne0 hne7
    have h0 := fun J => qEq_trans (qEq_symm (hL0 J)) (hinv 0 J)
    have h1 := fun J => qEq_trans (qEq_symm (hL1 J)) (hinv 1 J)
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hne0; funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
    · have ha := h1 (m3 false false true)
      simp only [maskEq, finAll3, m3, formZero] at ha; simp at ha
      exact qEq_zero_of_qMul_qInt_eq_zero (-1) (by decide) _ ha
    · have ha := h0 (m3 false true false)
      simp only [maskEq, finAll3, m3, formZero] at ha; simp at ha
      exact qEq_zero_of_qMul_qInt_eq_zero (-2) (by decide) _ ha
    · have ha := h0 (m3 true true false)
      simp only [maskEq, finAll3, m3, formZero] at ha; simp at ha
      exact qEq_zero_of_qMul_qInt_eq_zero (-2) (by decide) _ ha
    · have ha := h0 (m3 false false true)
      simp only [maskEq, finAll3, m3, formZero] at ha; simp at ha
      exact qEq_zero_of_qMul_qInt_eq_zero 2 (by decide) _ ha
    · have ha := h0 (m3 true false true)
      simp only [maskEq, finAll3, m3, formZero] at ha; simp at ha
      exact qEq_zero_of_qMul_qInt_eq_zero 2 (by decide) _ ha
    · have ha := h1 (m3 true false true)
      simp only [maskEq, finAll3, m3, formZero] at ha; simp at ha
      exact qEq_zero_of_qMul_qInt_eq_zero 2 (by decide) _ ha
    · exfalso; apply hne7; funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  · intro hzero a I
    have hz : ∀ b0 b1 b2, ¬ (b0 = false ∧ b1 = false ∧ b2 = false) →
        ¬ (b0 = true ∧ b1 = true ∧ b2 = true) → qEq (α (m3 b0 b1 b2)) qZero := by
      intro b0 b1 b2 hne0 hne7
      apply hzero
      · intro heq; apply hne0
        exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩
      · intro heq; apply hne7
        exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩
    have hz1 := hz true false false (by decide) (by decide)
    have hz2 := hz false true false (by decide) (by decide)
    have hz3 := hz true true false (by decide) (by decide)
    have hz4 := hz false false true (by decide) (by decide)
    have hz5 := hz true false true (by decide) (by decide)
    have hz6 := hz false true true (by decide) (by decide)
    rcases fin3_cases a with rfl | rfl | rfl
    · refine qEq_trans (hL0 I) ?_
      rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [maskEq, finAll3, m3, formZero]; simp
        try first
        | exact qEq_trans (qMul_congr (qEq_refl _) hz1) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz2) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz3) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz4) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz5) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz6) (qMul_zero _)
    · refine qEq_trans (hL1 I) ?_
      rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [maskEq, finAll3, m3, formZero]; simp
        try first
        | exact qEq_trans (qMul_congr (qEq_refl _) hz1) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz2) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz3) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz4) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz5) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz6) (qMul_zero _)
    · refine qEq_trans (hL2 I) ?_
      rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [maskEq, finAll3, m3, formZero]; simp
        try first
        | exact qEq_trans (qMul_congr (qEq_refl _) hz1) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz2) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz3) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz4) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz5) (qMul_zero _)
        | exact qEq_trans (qMul_congr (qEq_refl _) hz6) (qMul_zero _)

private theorem sl2_casimir_eval (α : Form 3) (I : Mask 3) :
    qEq (casimirOp sl2LieAlg sl2GInv α I)
        (if maskEq I maskEmpty || maskEq I maskFull then qZero else qMul (qInt 4) (α I)) := by
  obtain ⟨h0, h1', h2⟩ := sl2_lieDeriv_eval α
  have h00 := (sl2_lieDeriv_eval (lieDeriv sl2LieAlg 0 α)).1 I
  have h12 := (sl2_lieDeriv_eval (lieDeriv sl2LieAlg 2 α)).2.1 I
  have h21 := (sl2_lieDeriv_eval (lieDeriv sl2LieAlg 1 α)).2.2 I
  unfold casimirOp
  rw [finSum3]
  simp only [finSum3, sl2GInv]
  have hsum : qEq (qAdd (qAdd (qMul qHalf (lieDeriv sl2LieAlg 0 (lieDeriv sl2LieAlg 0 α) I))
                          (qAdd (qMul qZero (lieDeriv sl2LieAlg 0 (lieDeriv sl2LieAlg 1 α) I))
                                (qAdd (qMul qZero (lieDeriv sl2LieAlg 0 (lieDeriv sl2LieAlg 2 α) I)) qZero)))
                    (qAdd (qAdd (qMul qZero (lieDeriv sl2LieAlg 1 (lieDeriv sl2LieAlg 0 α) I))
                                (qAdd (qMul qZero (lieDeriv sl2LieAlg 1 (lieDeriv sl2LieAlg 1 α) I))
                                      (qAdd (qMul qOne (lieDeriv sl2LieAlg 1 (lieDeriv sl2LieAlg 2 α) I)) qZero)))
                          (qAdd (qAdd (qMul qZero (lieDeriv sl2LieAlg 2 (lieDeriv sl2LieAlg 0 α) I))
                                      (qAdd (qMul qOne (lieDeriv sl2LieAlg 2 (lieDeriv sl2LieAlg 1 α) I))
                                            (qAdd (qMul qZero (lieDeriv sl2LieAlg 2 (lieDeriv sl2LieAlg 2 α) I)) qZero)))
                                qZero)))
                  (qAdd (qMul qHalf (lieDeriv sl2LieAlg 0 (lieDeriv sl2LieAlg 0 α) I))
                        (qAdd (lieDeriv sl2LieAlg 1 (lieDeriv sl2LieAlg 2 α) I)
                              (lieDeriv sl2LieAlg 2 (lieDeriv sl2LieAlg 1 α) I))) := by
    refine qAdd_congr ?_ ?_
    · refine qEq_trans (qAdd_congr (qEq_refl _)
        (qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_congr (qZero_mul _) (qEq_refl _)) (qAdd_zero _))) (qAdd_zero _))) (qAdd_zero _)
    · refine qEq_trans (qAdd_congr ?_ (qEq_trans (qAdd_congr ?_ (qEq_refl _)) (qAdd_zero _))) (qEq_refl _)
      · exact qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_zero _) (qOne_mul _))) (qZero_add _))) (qZero_add _)
      · exact qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_congr (qOne_mul _) (qEq_trans (qAdd_congr (qZero_mul _) (qEq_refl _)) (qAdd_zero _))) (qAdd_zero _))) (qZero_add _)
  refine qEq_trans hsum ?_
  refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl _) h00) (qAdd_congr h12 h21)) ?_
  rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [maskEq, finAll3, m3, maskEmpty, maskFull]; simp
    exact qEq_trans (qAdd_congr (qMul_zero _) (qAdd_zero qZero)) (qAdd_zero qZero)
  · have ha := h2 (m3 false true false)
    have hb := h1' (m3 false false true)
    simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at ha hb ⊢; simp at ha hb ⊢
    refine qEq_trans (qAdd_congr (qMul_zero _) (qAdd_congr (qMul_congr (qEq_refl _) ha) (qMul_congr (qEq_refl _) hb))) ?_
    exact qEq_trans (qZero_add _) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ _ _ (by decide))
  · have ha := h0 (m3 false true false)
    have hb := h1' (m3 true false false)
    simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at ha hb ⊢; simp at ha hb ⊢
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) ha)) (qAdd_congr (qEq_refl _) (qMul_congr (qEq_refl _) hb))) ?_
    refine qEq_trans (qAdd_congr (qMul3_eq _ _ _ (qInt 2) _ (by decide)) (qEq_trans (qZero_add _) (qMul_qMul_eq _ _ (qInt 2) _ (by decide)))) ?_
    exact qMul_add_qMul_eq _ _ _ _ (by decide)
  · have ha := h0 (m3 true true false)
    have hb := h1' (m3 false true true)
    simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at ha hb ⊢; simp at ha hb ⊢
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) ha)) (qAdd_congr (qEq_refl _) (qMul_congr (qEq_refl _) hb))) ?_
    refine qEq_trans (qAdd_congr (qMul3_eq _ _ _ (qInt 2) _ (by decide)) (qEq_trans (qZero_add _) (qMul_qMul_eq _ _ (qInt 2) _ (by decide)))) ?_
    exact qMul_add_qMul_eq _ _ _ _ (by decide)
  · have ha := h0 (m3 false false true)
    have hb := h2 (m3 true false false)
    simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at ha hb ⊢; simp at ha hb ⊢
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) ha)) (qAdd_congr (qMul_congr (qEq_refl _) hb) (qEq_refl _))) ?_
    refine qEq_trans (qAdd_congr (qMul3_eq _ _ _ (qInt 2) _ (by decide)) (qEq_trans (qAdd_zero _) (qMul_qMul_eq _ _ (qInt 2) _ (by decide)))) ?_
    exact qMul_add_qMul_eq _ _ _ _ (by decide)
  · have ha := h0 (m3 true false true)
    have hb := h2 (m3 false true true)
    simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at ha hb ⊢; simp at ha hb ⊢
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) ha)) (qAdd_congr (qMul_congr (qEq_refl _) hb) (qEq_refl _))) ?_
    refine qEq_trans (qAdd_congr (qMul3_eq _ _ _ (qInt 2) _ (by decide)) (qEq_trans (qAdd_zero _) (qMul_qMul_eq _ _ (qInt 2) _ (by decide)))) ?_
    exact qMul_add_qMul_eq _ _ _ _ (by decide)
  · have ha := h2 (m3 true true false)
    have hb := h1' (m3 true false true)
    simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at ha hb ⊢; simp at ha hb ⊢
    refine qEq_trans (qAdd_congr (qMul_zero _) (qAdd_congr (qMul_congr (qEq_refl _) ha) (qMul_congr (qEq_refl _) hb))) ?_
    exact qEq_trans (qZero_add _) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ _ _ (by decide))
  · simp only [maskEq, finAll3, m3, maskEmpty, maskFull]; simp
    exact qEq_trans (qAdd_congr (qMul_zero _) (qAdd_zero qZero)) (qAdd_zero qZero)

private theorem sl2_dCE_eval (α : Form 3) (I : Mask 3) :
    qEq (dCE sl2LieAlg α I)
        (if maskEq I (m3 true true false) then qMul (qInt (-2)) (α (m3 false true false))
         else if maskEq I (m3 true false true) then qMul (qInt 2) (α (m3 false false true))
         else if maskEq I (m3 false true true) then qMul (qInt (-1)) (α (m3 true false false))
         else qZero) := by
  obtain ⟨h0, h1, h2⟩ := sl2_lieDeriv_eval α
  unfold dCE
  rw [finSum3]
  refine qEq_trans (qMul_congr (qEq_refl _) (qAdd_congr (wedgeGen_congr 0 h0 I)
    (qAdd_congr (wedgeGen_congr 1 h1 I) (qAdd_congr (wedgeGen_congr 2 h2 I) (qEq_refl _))))) ?_
  rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [wedgeGen, maskEq, finAll3, m3, maskClear_m3_0, maskClear_m3_1, maskClear_m3_2,
       maskCountBelow, finCount3, signQ]
     simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte])
  · exact qEq_trans (qMul_congr (qEq_refl _) qAdd3_all_zero) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qMul_zero _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero qZero)) (qAdd_zero qZero))) (qAdd_zero qZero))) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_congr (qMul_zero _) (qAdd_zero qZero))) qAdd3_all_zero)) (qMul_zero _)
  · refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero _)) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ (qInt (-4)) _ (by decide)))) ?_
    exact qMul_qMul_eq _ _ _ _ (by decide)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_congr (qEq_refl _) (qAdd_congr (qMul_zero _) (qEq_refl _)))) qAdd3_all_zero)) (qMul_zero _)
  · refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qZero_add _) (qAdd_zero _))) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ (qInt 4) _ (by decide)))) ?_
    exact qMul_qMul_eq _ _ _ _ (by decide)
  · refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qZero_add _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero _)) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ (qInt (-2)) _ (by decide))))) ?_
    exact qMul_qMul_eq _ _ _ _ (by decide)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qMul_zero _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero _)) (qMul_qMul_add_qMul_qMul_zero _ _ _ _ _ (by decide)))) (qAdd_zero qZero))) (qMul_zero _)

private theorem sl2_h_eval (α : Form 3) (I : Mask 3) :
    qEq (casimirHomotopy sl2LieAlg sl2GInv α I)
        (if maskEq I (m3 true false false) then qMul (qInt (-4)) (α (m3 false true true))
         else if maskEq I (m3 false true false) then qMul (qInt (-2)) (α (m3 true true false))
         else if maskEq I (m3 false false true) then qMul (qInt 2) (α (m3 true false true))
         else qZero) := by
  obtain ⟨h0, h1, h2⟩ := sl2_lieDeriv_eval α
  unfold casimirHomotopy
  rw [finSum3]
  simp only [finSum3, sl2GInv]
  have hsum : qEq (qAdd (qAdd (qMul qHalf (iota 0 (lieDeriv sl2LieAlg 0 α) I))
                          (qAdd (qMul qZero (iota 0 (lieDeriv sl2LieAlg 1 α) I))
                                (qAdd (qMul qZero (iota 0 (lieDeriv sl2LieAlg 2 α) I)) qZero)))
                    (qAdd (qAdd (qMul qZero (iota 1 (lieDeriv sl2LieAlg 0 α) I))
                                (qAdd (qMul qZero (iota 1 (lieDeriv sl2LieAlg 1 α) I))
                                      (qAdd (qMul qOne (iota 1 (lieDeriv sl2LieAlg 2 α) I)) qZero)))
                          (qAdd (qAdd (qMul qZero (iota 2 (lieDeriv sl2LieAlg 0 α) I))
                                      (qAdd (qMul qOne (iota 2 (lieDeriv sl2LieAlg 1 α) I))
                                            (qAdd (qMul qZero (iota 2 (lieDeriv sl2LieAlg 2 α) I)) qZero)))
                                qZero)))
                  (qAdd (qMul qHalf (iota 0 (lieDeriv sl2LieAlg 0 α) I))
                        (qAdd (iota 1 (lieDeriv sl2LieAlg 2 α) I)
                              (iota 2 (lieDeriv sl2LieAlg 1 α) I))) := by
    refine qAdd_congr ?_ ?_
    · refine qEq_trans (qAdd_congr (qEq_refl _)
        (qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_congr (qZero_mul _) (qEq_refl _)) (qAdd_zero _))) (qAdd_zero _))) (qAdd_zero _)
    · refine qEq_trans (qAdd_congr ?_ (qEq_trans (qAdd_congr ?_ (qEq_refl _)) (qAdd_zero _))) (qEq_refl _)
      · exact qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_zero _) (qOne_mul _))) (qZero_add _))) (qZero_add _)
      · exact qEq_trans (qAdd_congr (qZero_mul _) (qEq_trans (qAdd_congr (qOne_mul _) (qEq_trans (qAdd_congr (qZero_mul _) (qEq_refl _)) (qAdd_zero _))) (qAdd_zero _))) (qZero_add _)
  refine qEq_trans hsum ?_
  refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl _) (iota_congr 0 h0 I))
    (qAdd_congr (iota_congr 1 h2 I) (iota_congr 2 h1 I))) ?_
  rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [iota, maskEq, finAll3, m3, maskSet_m3_0, maskSet_m3_1, maskSet_m3_2,
       maskCountBelow, finCount3, signQ]
     simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte])
  · exact qEq_trans (qAdd_congr (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _))
      (qMul_qMul_add_qMul_qMul_zero _ _ _ _ _ (by decide))) (qAdd_zero qZero)
  · exact qEq_trans (qAdd_congr (qMul_zero _) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ (qInt (-4)) _ (by decide))) (qZero_add _)
  · refine qEq_trans (qAdd_congr (qMul3_eq _ _ _ (qInt (-1)) _ (by decide)) (qEq_trans (qZero_add _) (qMul_qMul_eq _ _ (qInt (-1)) _ (by decide)))) ?_
    exact qMul_add_qMul_eq _ _ _ _ (by decide)
  · exact qEq_trans (qAdd_congr (qMul_zero _) (qEq_trans (qAdd_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero qZero))) (qAdd_zero qZero)
  · refine qEq_trans (qAdd_congr (qMul3_eq _ _ _ (qInt 1) _ (by decide)) (qEq_trans (qAdd_zero _) (qMul_qMul_eq _ _ (qInt 1) _ (by decide)))) ?_
    exact qMul_add_qMul_eq _ _ _ _ (by decide)
  · exact qEq_trans (qAdd_congr (qMul_zero _) (qEq_trans (qAdd_congr (qMul_zero _) (qEq_refl _)) (qAdd_zero qZero))) (qAdd_zero qZero)
  · exact qEq_trans (qAdd_congr (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)) (qAdd_zero qZero)) (qAdd_zero qZero)
  · exact qEq_trans (qAdd_congr (qMul_zero _) (qAdd_zero qZero)) (qAdd_zero qZero)

private theorem sl2_has_casimir_splitting : HasCasimirSplitting sl2LieAlg sl2GInv sl2P sl2G where
  proj_inv := fun α => by
    rw [sl2_invariant_iff]
    intro I hne0 hne7
    dsimp only [sl2P]
    have h0 : maskEq I maskEmpty = false := by
      cases h : maskEq I maskEmpty
      · rfl
      · exact absurd ((maskEq_true_iff _ _).mp h) hne0
    have h7 : maskEq I maskFull = false := by
      cases h : maskEq I maskFull
      · rfl
      · exact absurd ((maskEq_true_iff _ _).mp h) hne7
    simp [h0, h7]
  proj_id_on_inv := fun α hα I => by
    have hz := (sl2_invariant_iff α).mp hα
    dsimp only [sl2P]
    by_cases h0 : I = maskEmpty
    · subst h0; rw [maskEq_refl]; simp
    · by_cases h7 : I = maskFull
      · subst h7; rw [maskEq_refl]; simp
      · have he0 : maskEq I maskEmpty = false := by
          cases h : maskEq I maskEmpty
          · rfl
          · exact absurd ((maskEq_true_iff _ _).mp h) h0
        have he7 : maskEq I maskFull = false := by
          cases h : maskEq I maskFull
          · rfl
          · exact absurd ((maskEq_true_iff _ _).mp h) h7
        simp only [he0, he7, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact qEq_symm (hz I h0 h7)
  G_congr := fun α β h I => by
    dsimp only [sl2G]
    split
    · exact qEq_refl _
    · exact qMul_congr (qEq_refl _) (h I)
  G_linear_add := fun α β I => by
    dsimp only [sl2G, formAdd]
    split
    · exact qEq_symm (qAdd_zero qZero)
    · exact qMul_add _ _ _
  G_comm_dCE := fun α I => by
    refine qEq_trans (sl2_dCE_eval (sl2G α) I) ?_
    have h1 := sl2_dCE_eval α I
    dsimp only [sl2G]
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at h1 ⊢
      simp at h1 ⊢
      try first
      | exact qEq_symm (qEq_trans (qMul_congr (qEq_refl _) h1) (qMul_zero _))
      | exact qEq_symm (qEq_trans (qMul_congr (qEq_refl _) h1)
          (qEq_trans (qEq_symm (qMul_assoc _ _ _))
            (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))))
  G_casimir := fun α I => by
    have hc := sl2_casimir_eval α I
    dsimp only [sl2G, sl2P, formSub]
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [maskEq, finAll3, m3, maskEmpty, maskFull] at hc ⊢
      simp at hc ⊢
      first
      | exact qEq_symm (qSub_self _)
      | exact qEq_trans (qMul_congr (qEq_refl _) hc)
          (qEq_trans (qMul_qMul_eq _ _ qOne _ (by decide))
            (qEq_trans (qOne_mul _) (qEq_symm (qSub_zero _))))
  PG_zero := fun α I => by
    dsimp only [sl2P, sl2G, formZero]
    split <;> exact qEq_refl _

private theorem sl2_part3 :
    (∃ P H, IsInvariantSDR sl2LieAlg P H ∧ (∀ α, formEq (H (H α)) formZero)) ∧
    (∀ α, IsInvariant sl2LieAlg α ↔
      ∀ I : Mask 3, I ≠ maskEmpty → I ≠ maskFull → qEq (α I) qZero) := by
  refine ⟨?_, sl2_invariant_iff⟩
  refine ⟨sl2P, fun α => sl2G (casimirHomotopy sl2LieAlg sl2GInv α),
    (casimir_sdr_of_splitting sl2LieAlg sl2GInv sl2P sl2G sl2_has_casimir_splitting).1, ?_⟩
  intro α I
  have h1 := sl2_h_eval (sl2G (casimirHomotopy sl2LieAlg sl2GInv α)) I
  have h2 := fun J => sl2_h_eval α J
  dsimp only [sl2G, formZero]
  rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [maskEq, finAll3, m3, maskEmpty, maskFull]; simp
  · refine qEq_trans (qMul_congr (qEq_refl _) h1) ?_
    have h6 := h2 (m3 false true true)
    simp only [maskEq, finAll3, m3] at h6 ⊢; simp at h6 ⊢
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) h6))) ?_
    exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _))) (qMul_zero _)
  · refine qEq_trans (qMul_congr (qEq_refl _) h1) ?_
    have h3 := h2 (m3 true true false)
    simp only [maskEq, finAll3, m3] at h3 ⊢; simp at h3 ⊢
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) h3))) ?_
    exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _))) (qMul_zero _)
  · refine qEq_trans (qMul_congr (qEq_refl _) h1) ?_
    simp only [maskEq, finAll3, m3]; simp
    exact qMul_zero _
  · refine qEq_trans (qMul_congr (qEq_refl _) h1) ?_
    have h5 := h2 (m3 true false true)
    simp only [maskEq, finAll3, m3] at h5 ⊢; simp at h5 ⊢
    refine qEq_trans (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) (qMul_congr (qEq_refl _) h5))) ?_
    exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _))) (qMul_zero _)
  · refine qEq_trans (qMul_congr (qEq_refl _) h1) ?_
    simp only [maskEq, finAll3, m3]; simp
    exact qMul_zero _
  · refine qEq_trans (qMul_congr (qEq_refl _) h1) ?_
    simp only [maskEq, finAll3, m3]; simp
    exact qMul_zero _
  · simp only [maskEq, finAll3, m3, maskEmpty, maskFull]; simp

/-! ### Part I: Nilpotent Contrast — 3D Heisenberg Lie Algebra `h_3(ℚ)` (Part 4) -/

private theorem heis_lieDeriv_0_simp (α : Form 3) (I : Mask 3) :
    qEq (lieDeriv heisLieAlg 0 α I) (qMul (qInt (-1)) (wedgeGen 1 (iota 2 α) I)) := by
  unfold lieDeriv; rw [finSum3]; simp only [finSum3, heisLieAlg, heisC]
  have h0 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  have h1 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 1 α) I))
                (qAdd (qMul (qNeg qOne) (wedgeGen 1 (iota 2 α) I)) qZero)))
                (qMul (qInt (-1)) (wedgeGen 1 (iota 2 α) I)) :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_const_eq _ (qInt (-1)) _ (by decide)) (qEq_refl _)))) (qAdd3_zero_3 _)
  have h2 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  exact qEq_trans (qAdd_congr h0 (qAdd_congr h1 (qAdd_congr h2 (qEq_refl _)))) (qAdd3_zero_2 _)

private theorem heis_lieDeriv_1_simp (α : Form 3) (I : Mask 3) :
    qEq (lieDeriv heisLieAlg 1 α I) (qMul (qInt 1) (wedgeGen 0 (iota 2 α) I)) := by
  unfold lieDeriv; rw [finSum3]; simp only [finSum3, heisLieAlg, heisC]
  have h0 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 0 (iota 1 α) I))
                (qAdd (qMul (qNeg (qInt (-1))) (wedgeGen 0 (iota 2 α) I)) qZero)))
                (qMul (qInt 1) (wedgeGen 0 (iota 2 α) I)) :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_const_eq _ (qInt 1) _ (by decide)) (qEq_refl _)))) (qAdd3_zero_3 _)
  have h1 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 1 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  have h2 : qEq (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen 2 (iota 2 α) I)) qZero))) qZero :=
    qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
      (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
  exact qEq_trans (qAdd_congr h0 (qAdd_congr h1 (qAdd_congr h2 (qEq_refl _)))) (qAdd3_zero_1 _)

private theorem heis_lieDeriv_eval (α : Form 3) :
    (∀ I, qEq (lieDeriv heisLieAlg 0 α I)
      (if maskEq I (m3 false true false) then qMul (qInt (-1)) (α (m3 false false true))
       else if maskEq I (m3 true true false) then qMul (qInt (-1)) (α (m3 true false true))
       else qZero)) ∧
    (∀ I, qEq (lieDeriv heisLieAlg 1 α I)
      (if maskEq I (m3 true false false) then qMul (qInt 1) (α (m3 false false true))
       else if maskEq I (m3 true true false) then qMul (qInt (-1)) (α (m3 false true true))
       else qZero)) ∧
    (∀ I, qEq (lieDeriv heisLieAlg 2 α I) qZero) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I
    refine qEq_trans (heis_lieDeriv_0_simp α I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [wedgeGen, iota, maskEq, finAll3,
        maskClear_m3_1, maskSet_m3_2,
        maskCountBelow, finCount3, signQ, m3]
      simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]
      first
      | exact qMul_zero _
      | exact qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)
      | exact qMul3_eq _ _ _ _ _ (by decide)
  · intro I
    refine qEq_trans (heis_lieDeriv_1_simp α I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [wedgeGen, iota, maskEq, finAll3,
        maskClear_m3_0, maskSet_m3_2,
        maskCountBelow, finCount3, signQ, m3]
      simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]
      first
      | exact qMul_zero _
      | exact qEq_trans (qMul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)
      | exact qMul3_eq _ _ _ _ _ (by decide)
  · intro I
    unfold lieDeriv; rw [finSum3]; simp only [finSum3, heisLieAlg, heisC]
    have hz : ∀ j : Fin 3, qEq (qAdd (qMul (qNeg qZero) (wedgeGen j (iota 0 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen j (iota 1 α) I))
                (qAdd (qMul (qNeg qZero) (wedgeGen j (iota 2 α) I)) qZero))) qZero := fun j =>
      qEq_trans (qAdd_congr (qMul_zero_of _ _ (by decide))
        (qAdd_congr (qMul_zero_of _ _ (by decide))
          (qAdd_congr (qMul_zero_of _ _ (by decide)) (qEq_refl _)))) qAdd3_all_zero
    exact qEq_trans (qAdd_congr (hz 0) (qAdd_congr (hz 1) (qAdd_congr (hz 2) (qEq_refl _)))) qAdd3_all_zero

private theorem heis_dCE_eval (α : Form 3) (I : Mask 3) :
    qEq (dCE heisLieAlg α I)
        (if maskEq I (m3 true true false) then qMul (qInt (-1)) (α (m3 false false true)) else qZero) := by
  obtain ⟨h0, h1, h2⟩ := heis_lieDeriv_eval α
  unfold dCE
  rw [finSum3]
  refine qEq_trans (qMul_congr (qEq_refl _) (qAdd_congr (wedgeGen_congr 0 h0 I)
    (qAdd_congr (wedgeGen_congr 1 h1 I) (qAdd_congr (wedgeGen_congr 2 h2 I) (qEq_refl _))))) ?_
  rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [wedgeGen, maskEq, finAll3, m3, maskClear_m3_0, maskClear_m3_1,
       maskCountBelow, finCount3, signQ]
     simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte])
  · exact qEq_trans (qMul_congr (qEq_refl _) qAdd3_all_zero) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qMul_zero _) (qAdd_congr (qEq_refl _) (qAdd_zero qZero))) qAdd3_all_zero)) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_congr (qMul_zero _) (qAdd_zero qZero))) qAdd3_all_zero)) (qMul_zero _)
  · refine qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero _)) (qMul_qMul_add_qMul_qMul_eq _ _ _ _ (qInt (-2)) _ (by decide)))) ?_
    exact qMul_qMul_eq _ _ _ _ (by decide)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_congr (qEq_refl _) (qAdd_congr (qMul_zero _) (qEq_refl _)))) qAdd3_all_zero)) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qMul_zero _) (qAdd_congr (qEq_refl _) (qAdd_congr (qMul_zero _) (qEq_refl _)))) qAdd3_all_zero)) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_congr (qMul_zero _) (qAdd_congr (qMul_zero _) (qEq_refl _)))) qAdd3_all_zero)) (qMul_zero _)
  · exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_congr (qMul_zero _) (qAdd_congr (qMul_zero _) (qAdd_congr (qMul_zero _) (qEq_refl _)))) qAdd3_all_zero)) (qMul_zero _)

private theorem heis_part4 :
    (formEq (dCE heisLieAlg (formGen 0)) formZero ∧
     formEq (dCE heisLieAlg (formGen 1)) formZero ∧
     formEq (dCE heisLieAlg (formGen 2)) (formNeg (wedge (formGen 0) (formGen 1)))) ∧
    formEq (dCE heisLieAlg (wedge (formGen 0) (formGen 2))) formZero ∧
    (∀ β, ¬ formEq (dCE heisLieAlg β) (wedge (formGen 0) (formGen 2))) ∧
    (∀ α, IsInvariant heisLieAlg α →
      ∀ β, ¬ formEq (formSub (wedge (formGen 0) (formGen 2)) α) (dCE heisLieAlg β)) ∧
    ¬ ∃ P H, IsInvariantSDR heisLieAlg P H := by
  have hgen01 : formEq (wedge (formGen (n := 3) 0) (formGen 1)) (formBasis (m3 true true false)) := by
    refine formEq_trans (wedge_basis (maskSingle (n := 3) 0) (maskSingle (n := 3) 1)) ?_
    intro I
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [maskDisjoint, maskInvCount, finNatSum3, finCount3, maskSingle,
        maskEq, finAll3, formBasis, signQ, qOne, qZero, qInt, qEq, m3]
      decide
  have hgen02 : formEq (wedge (formGen (n := 3) 0) (formGen 2)) (formBasis (m3 true false true)) := by
    refine formEq_trans (wedge_basis (maskSingle (n := 3) 0) (maskSingle (n := 3) 2)) ?_
    intro I
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [maskDisjoint, maskInvCount, finNatSum3, finCount3, maskSingle,
        maskEq, finAll3, formBasis, signQ, qOne, qZero, qInt, qEq, m3]
      decide
  have hd0 : formEq (dCE heisLieAlg (formGen 0)) formZero := by
    intro I; refine qEq_trans (heis_dCE_eval (formGen 0) I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [formGen, formBasis, maskSingle, maskEq, finAll3, m3, qMul, qInt, qZero, qOne, formZero, qEq]; decide
  have hd1 : formEq (dCE heisLieAlg (formGen 1)) formZero := by
    intro I; refine qEq_trans (heis_dCE_eval (formGen 1) I) ?_
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [formGen, formBasis, maskSingle, maskEq, finAll3, m3, qMul, qInt, qZero, qOne, formZero, qEq]; decide
  have hd2 : formEq (dCE heisLieAlg (formGen 2)) (formNeg (wedge (formGen 0) (formGen 1))) := by
    intro I
    refine qEq_trans (heis_dCE_eval (formGen 2) I) (qEq_trans ?_ (qNeg_congr (qEq_symm (hgen01 I))))
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [formGen, formBasis, maskSingle, maskEq, finAll3, m3, qMul, qNeg, qInt, qZero, qOne, qEq]; decide
  have hcocycle : formEq (dCE heisLieAlg (wedge (formGen 0) (formGen 2))) formZero := by
    intro I
    refine qEq_trans (dCE_congr heisLieAlg hgen02 I) (qEq_trans (heis_dCE_eval (formBasis (m3 true false true)) I) ?_)
    rcases mask3_cases I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [formBasis, maskEq, finAll3, m3, qMul, qInt, qZero, qOne, formZero, qEq]; decide
  have hnot_cob : ∀ β, ¬ formEq (dCE heisLieAlg β) (wedge (formGen 0) (formGen 2)) := by
    intro β hβ
    have h5 := qEq_trans (qEq_symm (heis_dCE_eval β (m3 true false true)))
      (qEq_trans (hβ (m3 true false true)) (hgen02 (m3 true false true)))
    simp only [formBasis, maskEq, finAll3, m3, qZero, qOne, qInt, qEq] at h5; simp at h5
  have hnot_inv_coh : ∀ α, IsInvariant heisLieAlg α →
      ∀ β, ¬ formEq (formSub (wedge (formGen 0) (formGen 2)) α) (dCE heisLieAlg β) := by
    intro α hα β hβ
    have hL0 := (heis_lieDeriv_eval α).1 (m3 true true false)
    have hα5 : qEq (α (m3 true false true)) qZero := by
      have h0 := qEq_trans (qEq_symm hL0) (hα 0 (m3 true true false))
      simp only [maskEq, finAll3, m3, formZero] at h0; simp at h0
      exact qEq_zero_of_qMul_qInt_eq_zero (-1) (by decide) _ h0
    have h5 := hβ (m3 true false true)
    have hd5 := heis_dCE_eval β (m3 true false true)
    have hw5 := hgen02 (m3 true false true)
    have hsub5 : qEq (formSub (wedge (formGen 0) (formGen 2)) α (m3 true false true)) qOne := by
      unfold formSub
      refine qEq_trans (qSub_congr hw5 hα5) ?_
      refine qEq_trans (qSub_zero _) ?_
      simp only [formBasis, maskEq, finAll3, m3, qOne, qInt, qEq]; decide
    have hd5' : qEq (dCE heisLieAlg β (m3 true false true)) qZero := by
      refine qEq_trans hd5 ?_
      simp only [maskEq, finAll3, m3]; simp
    have hzero5 : qEq qOne qZero := qEq_trans (qEq_symm hsub5) (qEq_trans h5 hd5')
    simp only [qOne, qZero, qInt, qEq] at hzero5; simp at hzero5
  have hno_sdr : ¬ ∃ P H, IsInvariantSDR heisLieAlg P H := by
    rintro ⟨P, H, hSDR⟩
    have hPinv := hSDR.proj_inv (wedge (formGen 0) (formGen 2))
    have hhom := hSDR.homotopy_eq (wedge (formGen 0) (formGen 2))
    have hd_inv : IsInvariant heisLieAlg (dCE heisLieAlg (wedge (formGen 0) (formGen 2))) := by
      intro a
      exact formEq_trans (lieDeriv_congr heisLieAlg a hcocycle) (lieDeriv_zero heisLieAlg a)
    have hHd : formEq (H (dCE heisLieAlg (wedge (formGen 0) (formGen 2)))) formZero :=
      hSDR.side_Hi _ hd_inv
    have hcoh : formEq (formSub (wedge (formGen 0) (formGen 2)) (P (wedge (formGen 0) (formGen 2))))
        (dCE heisLieAlg (H (wedge (formGen 0) (formGen 2)))) := by
      refine formEq_trans (formEq_symm hhom) ?_
      intro I; unfold formAdd
      exact qEq_trans (qAdd_congr (qEq_refl _) (hHd I)) (qAdd_zero _)
    exact hnot_inv_coh _ hPinv _ hcoh
  exact ⟨⟨hd0, hd1, hd2⟩, hcocycle, hnot_cob, hnot_inv_coh, hno_sdr⟩

/-! ### Main Theorem Proof -/

theorem OMA.solution : type_of% @OMA.S_mo_460812.main := by
  refine ⟨?_, ?_, sl2_part3, heis_part4⟩
  · intro n L
    exact ⟨dCE_dCE L, dCE_iota_add_iota_dCE L, dCE_wedge L,
      dCE_of_invariant L, isInvariant_one L, isInvariant_wedge L⟩
  · intro n L gInv P G
    exact ⟨dCE_casimirHomotopy L gInv, casimir_sdr_of_splitting L gInv P G⟩
