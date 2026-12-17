import OMAStatements.S_mo_257270

namespace OMA.S_mo_257270

private theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n :=
  fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)

private theorem fin_castSucc_inj {n : Nat} {i j : Fin n} (h : i.castSucc = j.castSucc) : i = j :=
  Fin.ext (by simpa using congrArg Fin.val h)

/-! ### Section 1: Ring, Field, Finite Sum, and Multi-Index Helpers -/

private theorem ring_add_zero (R : Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add (R : Ring) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem ring_add_left_cancel (R : Ring) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  calc
    b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [ring_neg_add]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [ring_neg_add]
    _ = c := R.zero_add c

private theorem ring_neg_zero (R : Ring) : R.neg R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.zero)
  rw [R.add_neg, R.zero_add]

private theorem ring_add_four (R : Ring) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem ring_neg_add_distrib (R : Ring) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_add_left_cancel R (a := R.add a b)
  rw [R.add_neg, ring_add_four, R.add_neg, R.add_neg, R.zero_add]

private theorem ring_mul_zero (R : Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul (R : Ring) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  apply ring_add_left_cancel R (a := R.mul R.zero a)
  rw [← R.right_distrib, R.zero_add, ring_add_zero]

private theorem ring_mul_neg (R : Ring) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_add_left_cancel R (a := R.mul a b)
  rw [R.add_neg, ← R.left_distrib, R.add_neg, ring_mul_zero]

private theorem ring_sub_self (R : Ring) (a : R.Carrier) : R.sub a a = R.zero :=
  R.add_neg a

private theorem ring_sub_eq_zero_iff (R : Ring) (a b : R.Carrier) :
    R.sub a b = R.zero ↔ a = b := by
  constructor
  · intro h
    unfold Ring.sub at h
    calc
      a = R.add a R.zero := (ring_add_zero R a).symm
      _ = R.add a (R.add (R.neg b) b) := by rw [ring_neg_add]
      _ = R.add (R.add a (R.neg b)) b := (R.add_assoc _ _ _).symm
      _ = R.add R.zero b := by rw [h]
      _ = b := R.zero_add b
  · intro h; subst h; exact R.add_neg a

private theorem ring_sub_add_cancel (R : Ring) (a b : R.Carrier) :
    R.add (R.sub a b) b = a := by
  unfold Ring.sub
  rw [R.add_assoc, ring_neg_add, ring_add_zero]

private theorem ring_add_sub_cancel (R : Ring) (a b : R.Carrier) :
    R.sub (R.add a b) b = a := by
  unfold Ring.sub
  rw [R.add_assoc, R.add_neg, ring_add_zero]

private theorem ring_sub_add (R : Ring) (a b c d : R.Carrier) :
    R.sub (R.add a b) (R.add c d) = R.add (R.sub a c) (R.sub b d) := by
  unfold Ring.sub
  rw [ring_neg_add_distrib, ring_add_four]

private theorem deriv_zero {R : Ring} (δ : RingDeriv R) : δ.toFun R.zero = R.zero := by
  apply ring_add_left_cancel R (a := δ.toFun R.zero)
  rw [← δ.map_add, R.zero_add, ring_add_zero]

private theorem deriv_one {R : Ring} (δ : RingDeriv R) : δ.toFun R.one = R.zero := by
  have h := δ.map_mul R.one R.one
  rw [R.one_mul, R.mul_one, R.one_mul] at h
  apply ring_add_left_cancel R (a := δ.toFun R.one)
  rw [← h, ring_add_zero]

private theorem field_mul_ne_zero (F : Field0) {a b : F.toRing.Carrier}
    (ha : a ≠ F.toRing.zero) (hb : b ≠ F.toRing.zero) :
    F.toRing.mul a b ≠ F.toRing.zero := by
  intro hab
  have h1 : F.toRing.mul (F.toRing.mul (F.toRing.mul a b) (F.inv b)) (F.inv a) = F.toRing.zero := by
    rw [hab, ring_zero_mul, ring_zero_mul]
  rw [F.toRing.mul_assoc a b (F.inv b), F.mul_inv_cancel b hb, F.toRing.mul_one,
    F.mul_inv_cancel a ha] at h1
  exact F.zero_ne_one h1.symm

private theorem field_inv_mul_cancel (F : Field0) {a : F.toRing.Carrier}
    (ha : a ≠ F.toRing.zero) : F.toRing.mul (F.inv a) a = F.toRing.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem vs_add_zero {F : Field0} (V : KVecSpace F) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem vs_neg_add {F : Field0} (V : KVecSpace F) (x : V.Carrier) :
    V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private theorem vs_add_left_cancel {F : Field0} (V : KVecSpace F) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  calc
    b = V.add V.zero b := (V.zero_add b).symm
    _ = V.add (V.add (V.neg a) a) b := by rw [vs_neg_add]
    _ = V.add (V.neg a) (V.add a b) := V.add_assoc _ _ _
    _ = V.add (V.neg a) (V.add a c) := by rw [h]
    _ = V.add (V.add (V.neg a) a) c := (V.add_assoc _ _ _).symm
    _ = V.add V.zero c := by rw [vs_neg_add]
    _ = c := V.zero_add c

private theorem vs_zero_smul {F : Field0} (V : KVecSpace F) (x : V.Carrier) :
    V.smul F.toRing.zero x = V.zero := by
  apply vs_add_left_cancel V (a := V.smul F.toRing.zero x)
  rw [← V.add_smul, F.toRing.zero_add, vs_add_zero]

private theorem vs_smul_zero {F : Field0} (V : KVecSpace F) (a : F.toRing.Carrier) :
    V.smul a V.zero = V.zero := by
  apply vs_add_left_cancel V (a := V.smul a V.zero)
  rw [← V.smul_add, V.zero_add, vs_add_zero]

private theorem vs_add_four {F : Field0} (V : KVecSpace F) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private theorem finSum_ext (R : Ring) {k : Nat} (f g : Fin k → R.Carrier)
    (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private theorem finSum_zero (R : Ring) {k : Nat} (f : Fin k → R.Carrier)
    (h : ∀ i, f i = R.zero) : finSum R f = R.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h, R.zero_add]

private theorem finSum_add (R : Ring) {k : Nat} (f g : Fin k → R.Carrier) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction k with
  | zero => exact (R.zero_add R.zero).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), ring_add_four]

private theorem finSum_mul_left (R : Ring) (r : R.Carrier) {k : Nat} (f : Fin k → R.Carrier) :
    R.mul r (finSum R f) = finSum R (fun i => R.mul r (f i)) := by
  induction k with
  | zero => exact ring_mul_zero R r
  | succ k ih =>
    simp only [finSum, R.left_distrib]
    rw [ih (fun i => f i.castSucc)]

private theorem finSum_mul_right (R : Ring) {k : Nat} (f : Fin k → R.Carrier) (r : R.Carrier) :
    R.mul (finSum R f) r = finSum R (fun i => R.mul (f i) r) := by
  induction k with
  | zero => exact ring_zero_mul R r
  | succ k ih =>
    simp only [finSum, R.right_distrib]
    rw [ih (fun i => f i.castSucc)]

private theorem finSum_single (R : Ring) {k : Nat} (f : Fin k → R.Carrier) (j : Fin k)
    (h : ∀ i, i ≠ j → f i = R.zero) : finSum R f = f j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last k
    · subst hj
      rw [finSum_zero R (fun i => f i.castSucc) (fun i => h i.castSucc (fin_castSucc_ne_last i)),
        R.zero_add]
    · have hlt : j.val < k := by
        have := j.isLt
        have hne : j.val ≠ k := fun hv => hj (Fin.ext hv)
        omega
      let j' : Fin k := ⟨j.val, hlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      rw [h (Fin.last k) (Ne.symm hj), ring_add_zero]
      rw [ih (fun i => f i.castSucc) j' (fun i hi => h i.castSucc (fun heq => by
        apply hi; exact fin_castSucc_inj (heq.trans hcast.symm)))]
      rw [hcast]

private theorem ring_pow_add (R : Ring) (a : R.Carrier) (m n : Nat) :
    R.pow a (m + n) = R.mul (R.pow a m) (R.pow a n) := by
  induction m with
  | zero => rw [Nat.zero_add, Ring.pow, R.one_mul]
  | succ m ih => rw [Nat.succ_add, Ring.pow, Ring.pow, ih, R.mul_assoc]

private theorem ring_pow_comm (R : Ring) {a b : R.Carrier} (h : R.mul a b = R.mul b a) (m : Nat) :
    R.mul (R.pow a m) b = R.mul b (R.pow a m) := by
  induction m with
  | zero => rw [Ring.pow, R.one_mul, R.mul_one]
  | succ m ih =>
    rw [Ring.pow, R.mul_assoc, ih, ← R.mul_assoc, h, R.mul_assoc]

private theorem ring_pow_pow_comm (R : Ring) {a b : R.Carrier} (h : R.mul a b = R.mul b a)
    (m k : Nat) : R.mul (R.pow a m) (R.pow b k) = R.mul (R.pow b k) (R.pow a m) := by
  induction k with
  | zero => rw [Ring.pow, R.mul_one, R.one_mul]
  | succ k ih =>
    rw [Ring.pow, ← R.mul_assoc, ring_pow_comm R h m, R.mul_assoc, ih, ← R.mul_assoc]

private theorem finProd_ext (R : Ring) {k : Nat} (f g : Fin k → R.Carrier)
    (h : ∀ i, f i = g i) : finProd R f = finProd R g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private theorem finProd_one (R : Ring) {k : Nat} (f : Fin k → R.Carrier)
    (h : ∀ i, f i = R.one) : finProd R f = R.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h, R.one_mul]

private theorem finProd_mul_comm (R : Ring) {k : Nat} (f : Fin k → R.Carrier) (x : R.Carrier)
    (h : ∀ i, R.mul (f i) x = R.mul x (f i)) :
    R.mul (finProd R f) x = R.mul x (finProd R f) := by
  induction k with
  | zero => rw [finProd, R.one_mul, R.mul_one]
  | succ k ih =>
    simp only [finProd]
    rw [R.mul_assoc, h (Fin.last k), ← R.mul_assoc, ih (fun i => f i.castSucc) (fun i => h i.castSucc),
      R.mul_assoc]

private theorem finProd_mul_distrib (R : Ring) {k : Nat} (f g : Fin k → R.Carrier)
    (h : ∀ i j, R.mul (f i) (g j) = R.mul (g j) (f i)) :
    R.mul (finProd R f) (finProd R g) = finProd R (fun i => R.mul (f i) (g i)) := by
  induction k with
  | zero => exact R.one_mul R.one
  | succ k ih =>
    simp only [finProd]
    have hcomm : R.mul (f (Fin.last k)) (finProd R (fun i => g i.castSucc)) =
        R.mul (finProd R (fun i => g i.castSucc)) (f (Fin.last k)) := by
      have h' := finProd_mul_comm R (fun i => g i.castSucc) (f (Fin.last k))
        (fun i => (h (Fin.last k) i.castSucc).symm)
      exact h'.symm
    calc
      R.mul (R.mul (finProd R (fun i => f i.castSucc)) (f (Fin.last k)))
          (R.mul (finProd R (fun i => g i.castSucc)) (g (Fin.last k)))
        = R.mul (finProd R (fun i => f i.castSucc))
            (R.mul (R.mul (f (Fin.last k)) (finProd R (fun i => g i.castSucc))) (g (Fin.last k))) := by
          rw [R.mul_assoc, R.mul_assoc]
      _ = R.mul (finProd R (fun i => f i.castSucc))
            (R.mul (R.mul (finProd R (fun i => g i.castSucc)) (f (Fin.last k))) (g (Fin.last k))) := by
          rw [hcomm]
      _ = R.mul (R.mul (finProd R (fun i => f i.castSucc)) (finProd R (fun i => g i.castSucc)))
            (R.mul (f (Fin.last k)) (g (Fin.last k))) := by
          rw [R.mul_assoc, ← R.mul_assoc (finProd R (fun i => f i.castSucc))]
      _ = R.mul (finProd R (fun i => R.mul (f i.castSucc) (g i.castSucc)))
            (R.mul (f (Fin.last k)) (g (Fin.last k))) := by
          rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i j => h i.castSucc j.castSucc)]

/-! ### Section 2: Multi-Index Operations and PBW Expansion -/

private def miZero (n : Nat) : Fin n → Nat := fun _ => 0

private def miUnit {n : Nat} (i : Fin n) : Fin n → Nat := fun j => if j = i then 1 else 0

private def miAdd {n : Nat} (α β : Fin n → Nat) : Fin n → Nat := fun i => α i + β i

private def miSubUnit {n : Nat} (α : Fin n → Nat) (i : Fin n) : Fin n → Nat :=
  fun j => if j = i then α i - 1 else α j

private def natFinSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => natFinSum (fun i => f i.castSucc) + f (Fin.last _)

private def miSnoc {n : Nat} (α : Fin n → Nat) (m : Nat) : Fin (n + 1) → Nat :=
  fun i => if h : i.val < n then α ⟨i.val, h⟩ else m

private theorem miSnoc_last {n : Nat} (α : Fin n → Nat) (m : Nat) :
    miSnoc α m (Fin.last n) = m := by
  simp [miSnoc]

private theorem miSnoc_castSucc {n : Nat} (α : Fin n → Nat) (m : Nat) (i : Fin n) :
    miSnoc α m i.castSucc = α i := by
  simp [miSnoc, i.isLt]

private def miInit {n : Nat} (α : Fin (n + 1) → Nat) : Fin n → Nat :=
  fun i => α i.castSucc

private theorem miSnoc_init_last {n : Nat} (α : Fin (n + 1) → Nat) :
    miSnoc (miInit α) (α (Fin.last n)) = α := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [miSnoc_last]
  · intro j; rw [miSnoc_castSucc]; rfl

private theorem miSnoc_eq_iff {n : Nat} (α β : Fin n → Nat) (a b : Nat) :
    miSnoc α a = miSnoc β b ↔ α = β ∧ a = b := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h i.castSucc
      simpa [miSnoc_castSucc] using hi
    · have hl := congrFun h (Fin.last n)
      simpa [miSnoc_last] using hl
  · rintro ⟨rfl, rfl⟩; rfl

/-- Sum over all multi-indices `α : Fin n → Nat` with `∀ i, α i < N` in a ring `R`. -/
private def miBoxSum (R : Ring) : (n : Nat) → (N : Nat) → ((Fin n → Nat) → R.Carrier) → R.Carrier
  | 0, _, f => f Fin.elim0
  | n + 1, N, f => finSum R (fun m : Fin N => miBoxSum R n N (fun α => f (miSnoc α m.val)))

private theorem miBoxSum_ext (R : Ring) (n N : Nat) (f g : (Fin n → Nat) → R.Carrier)
    (h : ∀ α, (∀ i, α i < N) → f α = g α) :
    miBoxSum R n N f = miBoxSum R n N g := by
  induction n with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [miBoxSum]
    apply finSum_ext
    intro m
    apply ih
    intro α hα
    apply h (miSnoc α m.val)
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [miSnoc_last]; exact m.isLt
    · intro j; rw [miSnoc_castSucc]; exact hα j

private theorem miBoxSum_zero (R : Ring) (n N : Nat) (f : (Fin n → Nat) → R.Carrier)
    (h : ∀ α, (∀ i, α i < N) → f α = R.zero) : miBoxSum R n N f = R.zero := by
  induction n with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [miBoxSum]
    apply finSum_zero
    intro m
    apply ih
    intro α hα
    apply h (miSnoc α m.val)
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [miSnoc_last]; exact m.isLt
    · intro j; rw [miSnoc_castSucc]; exact hα j

private theorem miBoxSum_add (R : Ring) (n N : Nat) (f g : (Fin n → Nat) → R.Carrier) :
    miBoxSum R n N (fun α => R.add (f α) (g α)) =
      R.add (miBoxSum R n N f) (miBoxSum R n N g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [miBoxSum]
    rw [← finSum_add]
    apply finSum_ext
    intro m
    exact ih _ _

private theorem miBoxSum_mul_left (R : Ring) (r : R.Carrier) (n N : Nat)
    (f : (Fin n → Nat) → R.Carrier) :
    R.mul r (miBoxSum R n N f) = miBoxSum R n N (fun α => R.mul r (f α)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [miBoxSum]
    rw [finSum_mul_left]
    apply finSum_ext
    intro m
    exact ih _

private theorem miBoxSum_mul_right (R : Ring) (n N : Nat)
    (f : (Fin n → Nat) → R.Carrier) (r : R.Carrier) :
    R.mul (miBoxSum R n N f) r = miBoxSum R n N (fun α => R.mul (f α) r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [miBoxSum]
    rw [finSum_mul_right]
    apply finSum_ext
    intro m
    exact ih _

private theorem miBoxSum_single (R : Ring) (n N : Nat) (f : (Fin n → Nat) → R.Carrier)
    (β : Fin n → Nat) (hβ : ∀ i, β i < N)
    (h : ∀ α, (∀ i, α i < N) → α ≠ β → f α = R.zero) :
    miBoxSum R n N f = f β := by
  induction n with
  | zero =>
    have heq : Fin.elim0 = β := funext (fun i => Fin.elim0 i)
    rw [miBoxSum, heq]
  | succ n ih =>
    simp only [miBoxSum]
    let m0 : Fin N := ⟨β (Fin.last n), hβ (Fin.last n)⟩
    rw [finSum_single R _ m0]
    · rw [ih _ (miInit β) (fun i => hβ i.castSucc)]
      · rw [miSnoc_init_last]
      · intro α hα hne
        apply h (miSnoc α m0.val)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [miSnoc_last]; exact m0.isLt
          · intro j; rw [miSnoc_castSucc]; exact hα j
        · intro heq
          apply hne
          have h1 := heq.trans (miSnoc_init_last β).symm
          exact ((miSnoc_eq_iff α (miInit β) m0.val (β (Fin.last n))).mp h1).1
    · intro m hm
      apply miBoxSum_zero
      intro α hα
      apply h (miSnoc α m.val)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [miSnoc_last]; exact m.isLt
        · intro j; rw [miSnoc_castSucc]; exact hα j
      · intro heq
        apply hm
        have hl := congrFun heq (Fin.last n)
        rw [miSnoc_last] at hl
        exact Fin.ext hl

private theorem coeff_zero {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) (α : Fin n → Nat) :
    D.coeff D.alg.zero α = K.field.toRing.zero := by
  have h := D.coeff_add D.alg.zero D.alg.zero α
  rw [D.alg.zero_add] at h
  apply ring_add_left_cancel K.field.toRing (a := D.coeff D.alg.zero α)
  rw [← h, ring_add_zero]

private theorem coeff_neg {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) (α : Fin n → Nat) :
    D.coeff (D.alg.neg P) α = K.field.toRing.neg (D.coeff P α) := by
  apply ring_add_left_cancel K.field.toRing (a := D.coeff P α)
  rw [← D.coeff_add, D.alg.add_neg, coeff_zero, K.field.toRing.add_neg]

private theorem coeff_sub {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P Q : D.alg.Carrier) (α : Fin n → Nat) :
    D.coeff (D.alg.sub P Q) α = K.field.toRing.sub (D.coeff P α) (D.coeff Q α) := by
  unfold Ring.sub
  rw [D.coeff_add, coeff_neg]

private theorem coeff_finSum {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) {k : Nat}
    (f : Fin k → D.alg.Carrier) (β : Fin n → Nat) :
    D.coeff (finSum D.alg f) β = finSum K.field.toRing (fun i => D.coeff (f i) β) := by
  induction k with
  | zero => exact coeff_zero D β
  | succ k ih =>
    simp only [finSum]
    rw [D.coeff_add, ih]

private theorem coeff_miBoxSum {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) (m N : Nat)
    (f : (Fin m → Nat) → D.alg.Carrier) (β : Fin n → Nat) :
    D.coeff (miBoxSum D.alg m N f) β = miBoxSum K.field.toRing m N (fun α => D.coeff (f α) β) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [miBoxSum]
    rw [coeff_finSum]
    apply finSum_ext
    intro j
    exact ih _

private theorem coeff_eq_iff {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P Q : D.alg.Carrier) : P = Q ↔ ∀ α, D.coeff P α = D.coeff Q α := by
  constructor
  · intro h α; rw [h]
  · intro h
    have hsub : D.alg.sub P Q = D.alg.zero := by
      apply D.coeff_eq_zero
      intro α
      rw [coeff_sub, h α, ring_sub_self]
    exact (ring_sub_eq_zero_iff D.alg P Q).mp hsub

private theorem diffMonomial_zero {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) :
    diffMonomial D.alg D.gen (miZero n) = D.alg.one := by
  unfold diffMonomial miZero
  exact finProd_one D.alg _ (fun _ => rfl)

private theorem diffMonomial_mul {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (α β : Fin n → Nat) :
    D.alg.mul (diffMonomial D.alg D.gen α) (diffMonomial D.alg D.gen β) =
      diffMonomial D.alg D.gen (miAdd α β) := by
  unfold diffMonomial miAdd
  rw [finProd_mul_distrib D.alg]
  · apply finProd_ext
    intro i
    exact (ring_pow_add D.alg (D.gen i) (α i) (β i)).symm
  · intro i j
    exact ring_pow_pow_comm D.alg (D.comm_deriv_deriv i j) (α i) (β j)

private theorem diffMonomial_unit {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) (i : Fin n) :
    diffMonomial D.alg D.gen (miUnit i) = D.gen i := by
  unfold diffMonomial miUnit
  have hgen : ∀ (k : Nat) (f : Fin k → D.alg.Carrier) (j : Fin k),
      (∀ t, t ≠ j → f t = D.alg.one) → finProd D.alg f = f j := by
    intro k f j hj
    induction k with
    | zero => exact Fin.elim0 j
    | succ k ih =>
      simp only [finProd]
      by_cases hlast : j = Fin.last k
      · subst hlast
        rw [finProd_one D.alg (fun t => f t.castSucc)
          (fun t => hj t.castSucc (fin_castSucc_ne_last t)), D.alg.one_mul]
      · have hlt : j.val < k := by
          have := j.isLt
          have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
          omega
        let j' : Fin k := ⟨j.val, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        rw [hj (Fin.last k) (Ne.symm hlast), D.alg.mul_one]
        rw [ih (fun t => f t.castSucc) j' (fun t ht => hj t.castSucc (fun heq => by
          apply ht; exact fin_castSucc_inj (heq.trans hcast.symm)))]
        rw [hcast]
  rw [hgen n (fun j => D.alg.pow (D.gen j) (if j = i then 1 else 0)) i]
  · simp [Ring.pow, D.alg.mul_one]
  · intro t ht; simp [ht, Ring.pow]

private theorem pbw_expand {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) (N : Nat)
    (hsupp : ∀ α : Fin n → Nat, (∃ i : Fin n, N ≤ α i) → D.coeff P α = K.field.toRing.zero) :
    P = miBoxSum D.alg n N (fun α => D.alg.mul (D.embed (D.coeff P α)) (diffMonomial D.alg D.gen α)) := by
  rw [coeff_eq_iff]
  intro β
  rw [coeff_miBoxSum]
  by_cases hβ : ∀ i, β i < N
  · rw [miBoxSum_single K.field.toRing n N _ β hβ]
    · rw [D.coeff_smul, D.coeff_monomial_self, K.field.toRing.mul_one]
    · intro α _ hne
      rw [D.coeff_smul, D.coeff_monomial_ne α β hne, ring_mul_zero]
  · have hex : ∃ i : Fin n, N ≤ β i := by
      apply Classical.byContradiction
      intro hno
      apply hβ
      intro i
      apply Classical.byContradiction
      intro hnotlt
      exact hno ⟨i, Nat.le_of_not_lt hnotlt⟩
    rw [hsupp β hex]
    symm
    apply miBoxSum_zero
    intro α hα
    have hne : α ≠ β := by
      intro heq
      rcases hex with ⟨i, hi⟩
      have := hα i
      rw [heq] at this
      omega
    rw [D.coeff_smul, D.coeff_monomial_ne α β hne, ring_mul_zero]

private theorem coeff_embed_zero {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (f : K.field.toRing.Carrier) :
    D.coeff (D.embed f) (miZero n) = f := by
  have h1 : D.embed f = D.alg.mul (D.embed f) (diffMonomial D.alg D.gen (miZero n)) := by
    rw [diffMonomial_zero, D.alg.mul_one]
  rw [h1, D.coeff_smul, D.coeff_monomial_self, K.field.toRing.mul_one]

private theorem coeff_embed_ne {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (f : K.field.toRing.Carrier) (β : Fin n → Nat) (hβ : β ≠ miZero n) :
    D.coeff (D.embed f) β = K.field.toRing.zero := by
  have h1 : D.embed f = D.alg.mul (D.embed f) (diffMonomial D.alg D.gen (miZero n)) := by
    rw [diffMonomial_zero, D.alg.mul_one]
  rw [h1, D.coeff_smul, D.coeff_monomial_ne (miZero n) β (Ne.symm hβ), ring_mul_zero]

private theorem embed_ofNat {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) (m : Nat) :
    D.embed (K.field.toRing.ofNat m) = D.alg.ofNat m := by
  induction m with
  | zero => exact D.embed_zero
  | succ m ih => simp only [Ring.ofNat, D.embed_add, ih, D.embed_one]

/-! ### Section 3: Constructive Existence of `DiffOpAlgebra K` via Iterated Ore Extensions -/

private def oreCoeff (R : Ring) : List R.Carrier → Nat → R.Carrier
  | [], _ => R.zero
  | a :: _, 0 => a
  | _ :: tl, k + 1 => oreCoeff R tl k

private def OreEquiv (R : Ring) (p q : List R.Carrier) : Prop :=
  ∀ k : Nat, oreCoeff R p k = oreCoeff R q k

private def oreSetoid (R : Ring) : Setoid (List R.Carrier) where
  r := OreEquiv R
  iseqv := {
    refl := fun _ _ => rfl
    symm := fun h k => (h k).symm
    trans := fun h1 h2 k => (h1 k).trans (h2 k)
  }

private def oreAddRaw (R : Ring) : List R.Carrier → List R.Carrier → List R.Carrier
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => R.add a b :: oreAddRaw R p q

private def oreNegRaw (R : Ring) (p : List R.Carrier) : List R.Carrier :=
  p.map R.neg

private def oreSmulRaw (R : Ring) (r : R.Carrier) (p : List R.Carrier) : List R.Carrier :=
  p.map (R.mul r)

private def oreMulVarRaw (R : Ring) (δ : RingDeriv R) (q : List R.Carrier) : List R.Carrier :=
  oreAddRaw R (q.map δ.toFun) (R.zero :: q)

private def oreMulRaw (R : Ring) (δ : RingDeriv R) :
    List R.Carrier → List R.Carrier → List R.Carrier
  | [], _ => []
  | a :: p', q => oreAddRaw R (oreSmulRaw R a q) (oreMulRaw R δ p' (oreMulVarRaw R δ q))

private theorem oreCoeff_add (R : Ring) (p q : List R.Carrier) (k : Nat) :
    oreCoeff R (oreAddRaw R p q) k = R.add (oreCoeff R p k) (oreCoeff R q k) := by
  induction p generalizing q k with
  | nil => simp [oreAddRaw, oreCoeff, R.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [oreAddRaw, oreCoeff, ring_add_zero]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k => exact ih q k

private theorem oreCoeff_map (R : Ring) (f : R.Carrier → R.Carrier) (hf : f R.zero = R.zero)
    (p : List R.Carrier) (k : Nat) :
    oreCoeff R (p.map f) k = f (oreCoeff R p k) := by
  induction p generalizing k with
  | nil => simp [oreCoeff, hf]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

private theorem oreCoeff_neg (R : Ring) (p : List R.Carrier) (k : Nat) :
    oreCoeff R (oreNegRaw R p) k = R.neg (oreCoeff R p k) :=
  oreCoeff_map R R.neg (ring_neg_zero R) p k

private theorem oreCoeff_smul (R : Ring) (r : R.Carrier) (p : List R.Carrier) (k : Nat) :
    oreCoeff R (oreSmulRaw R r p) k = R.mul r (oreCoeff R p k) :=
  oreCoeff_map R (R.mul r) (ring_mul_zero R r) p k

private theorem oreCoeff_mulVar_zero (R : Ring) (δ : RingDeriv R) (q : List R.Carrier) :
    oreCoeff R (oreMulVarRaw R δ q) 0 = δ.toFun (oreCoeff R q 0) := by
  unfold oreMulVarRaw
  rw [oreCoeff_add, oreCoeff_map R δ.toFun (deriv_zero δ)]
  exact ring_add_zero R _

private theorem oreCoeff_mulVar_succ (R : Ring) (δ : RingDeriv R) (q : List R.Carrier) (k : Nat) :
    oreCoeff R (oreMulVarRaw R δ q) (k + 1) =
      R.add (δ.toFun (oreCoeff R q (k + 1))) (oreCoeff R q k) := by
  unfold oreMulVarRaw
  rw [oreCoeff_add, oreCoeff_map R δ.toFun (deriv_zero δ)]
  rfl

private theorem oreCoeff_ge_length (R : Ring) (p : List R.Carrier) (k : Nat)
    (hk : p.length ≤ k) : oreCoeff R p k = R.zero := by
  induction p generalizing k with
  | nil => rfl
  | cons _ p ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (Nat.le_of_succ_le_succ hk)

private theorem oreEquiv_add (R : Ring) {p1 p2 q1 q2 : List R.Carrier}
    (hp : OreEquiv R p1 p2) (hq : OreEquiv R q1 q2) :
    OreEquiv R (oreAddRaw R p1 q1) (oreAddRaw R p2 q2) := fun k => by
  rw [oreCoeff_add, oreCoeff_add, hp k, hq k]

private theorem oreEquiv_neg (R : Ring) {p1 p2 : List R.Carrier} (hp : OreEquiv R p1 p2) :
    OreEquiv R (oreNegRaw R p1) (oreNegRaw R p2) := fun k => by
  rw [oreCoeff_neg, oreCoeff_neg, hp k]

private theorem oreEquiv_smul (R : Ring) (r : R.Carrier) {q1 q2 : List R.Carrier}
    (hq : OreEquiv R q1 q2) :
    OreEquiv R (oreSmulRaw R r q1) (oreSmulRaw R r q2) := fun k => by
  rw [oreCoeff_smul, oreCoeff_smul, hq k]

private theorem oreEquiv_mulVar (R : Ring) (δ : RingDeriv R) {q1 q2 : List R.Carrier}
    (hq : OreEquiv R q1 q2) :
    OreEquiv R (oreMulVarRaw R δ q1) (oreMulVarRaw R δ q2) := fun k => by
  cases k with
  | zero => rw [oreCoeff_mulVar_zero, oreCoeff_mulVar_zero, hq 0]
  | succ k => rw [oreCoeff_mulVar_succ, oreCoeff_mulVar_succ, hq (k + 1), hq k]

private theorem oreEquiv_mul_right (R : Ring) (δ : RingDeriv R) (p : List R.Carrier)
    {q1 q2 : List R.Carrier} (hq : OreEquiv R q1 q2) :
    OreEquiv R (oreMulRaw R δ p q1) (oreMulRaw R δ p q2) := by
  induction p generalizing q1 q2 with
  | nil => intro _; rfl
  | cons a p ih =>
    exact oreEquiv_add R (oreEquiv_smul R a hq) (ih (oreEquiv_mulVar R δ hq))

private theorem oreEquiv_mul_zero_left (R : Ring) (δ : RingDeriv R) (p q : List R.Carrier)
    (hp : OreEquiv R p []) : OreEquiv R (oreMulRaw R δ p q) [] := by
  induction p generalizing q with
  | nil => intro _; rfl
  | cons a p ih =>
    have ha : a = R.zero := hp 0
    have hpt : OreEquiv R p [] := fun k => hp (k + 1)
    intro k
    rw [oreMulRaw, oreCoeff_add, oreCoeff_smul, ha, ring_zero_mul, R.zero_add]
    exact ih (oreMulVarRaw R δ q) hpt k

private theorem oreEquiv_mul_left (R : Ring) (δ : RingDeriv R) {p1 p2 : List R.Carrier}
    (hp : OreEquiv R p1 p2) (q : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ p1 q) (oreMulRaw R δ p2 q) := by
  induction p1 generalizing p2 q with
  | nil =>
    have h2 : OreEquiv R p2 [] := fun k => (hp k).symm
    exact fun k => (oreEquiv_mul_zero_left R δ p2 q h2 k).symm
  | cons a1 p1 ih =>
    cases p2 with
    | nil => exact oreEquiv_mul_zero_left R δ (a1 :: p1) q hp
    | cons a2 p2 =>
      have ha : a1 = a2 := hp 0
      have hpt : OreEquiv R p1 p2 := fun k => hp (k + 1)
      intro k
      rw [oreMulRaw, oreMulRaw, oreCoeff_add, oreCoeff_add, oreCoeff_smul, oreCoeff_smul, ha]
      rw [ih hpt (oreMulVarRaw R δ q) k]

private theorem oreEquiv_mul (R : Ring) (δ : RingDeriv R) {p1 p2 q1 q2 : List R.Carrier}
    (hp : OreEquiv R p1 p2) (hq : OreEquiv R q1 q2) :
    OreEquiv R (oreMulRaw R δ p1 q1) (oreMulRaw R δ p2 q2) :=
  fun k => (oreEquiv_mul_left R δ hp q1 k).trans (oreEquiv_mul_right R δ p2 hq k)

private theorem oreMulVar_add (R : Ring) (δ : RingDeriv R) (q1 q2 : List R.Carrier) :
    OreEquiv R (oreMulVarRaw R δ (oreAddRaw R q1 q2))
      (oreAddRaw R (oreMulVarRaw R δ q1) (oreMulVarRaw R δ q2)) := by
  intro k
  cases k with
  | zero =>
    rw [oreCoeff_add, oreCoeff_mulVar_zero, oreCoeff_mulVar_zero, oreCoeff_mulVar_zero,
      oreCoeff_add, δ.map_add]
  | succ k =>
    rw [oreCoeff_add, oreCoeff_mulVar_succ, oreCoeff_mulVar_succ, oreCoeff_mulVar_succ,
      oreCoeff_add, oreCoeff_add, δ.map_add, ring_add_four]

private theorem oreMul_left_distrib (R : Ring) (δ : RingDeriv R) (p q1 q2 : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ p (oreAddRaw R q1 q2))
      (oreAddRaw R (oreMulRaw R δ p q1) (oreMulRaw R δ p q2)) := by
  induction p generalizing q1 q2 with
  | nil => intro k; simp [oreMulRaw, oreCoeff_add, oreCoeff, R.zero_add]
  | cons a p ih =>
    intro k
    have h1 := ih (oreMulVarRaw R δ q1) (oreMulVarRaw R δ q2) k
    have h2 := oreEquiv_mul_right R δ p (oreMulVar_add R δ q1 q2) k
    rw [oreMulRaw, oreMulRaw, oreMulRaw, oreCoeff_add, oreCoeff_add, oreCoeff_add, oreCoeff_add,
      oreCoeff_smul, oreCoeff_smul, oreCoeff_smul, oreCoeff_add, R.left_distrib]
    rw [h2, h1, oreCoeff_add, ring_add_four]

private theorem oreMul_right_distrib (R : Ring) (δ : RingDeriv R) (p1 p2 q : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ (oreAddRaw R p1 p2) q)
      (oreAddRaw R (oreMulRaw R δ p1 q) (oreMulRaw R δ p2 q)) := by
  induction p1 generalizing p2 q with
  | nil => intro k; rw [oreAddRaw, oreMulRaw, oreCoeff_add, oreCoeff, R.zero_add]
  | cons a1 p1 ih =>
    cases p2 with
    | nil => intro k; simp only [oreAddRaw, oreMulRaw, oreCoeff_add, oreCoeff, ring_add_zero]
    | cons a2 p2 =>
      intro k
      rw [oreAddRaw, oreMulRaw, oreMulRaw, oreMulRaw, oreCoeff_add, oreCoeff_add, oreCoeff_add,
        oreCoeff_add, oreCoeff_smul, oreCoeff_smul, oreCoeff_smul, R.right_distrib]
      rw [ih p2 (oreMulVarRaw R δ q) k, oreCoeff_add, ring_add_four]

private theorem oreMul_smul_left (R : Ring) (δ : RingDeriv R) (a : R.Carrier)
    (p q : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ (oreSmulRaw R a p) q) (oreSmulRaw R a (oreMulRaw R δ p q)) := by
  induction p generalizing q with
  | nil => intro k; rw [oreSmulRaw, List.map_nil, oreMulRaw, oreCoeff_smul, oreCoeff, ring_mul_zero]
  | cons b p ih =>
    intro k
    have hcons : oreSmulRaw R a (b :: p) = R.mul a b :: oreSmulRaw R a p := rfl
    rw [hcons, oreMulRaw, oreMulRaw, oreCoeff_add, oreCoeff_smul, oreCoeff_smul,
      oreCoeff_add, oreCoeff_smul, R.left_distrib, R.mul_assoc]
    have h := ih (oreMulVarRaw R δ q) k
    rw [oreCoeff_smul] at h
    rw [h]

private theorem oreMulVar_smul (R : Ring) (δ : RingDeriv R) (a : R.Carrier) (q : List R.Carrier) :
    OreEquiv R (oreMulVarRaw R δ (oreSmulRaw R a q))
      (oreAddRaw R (oreSmulRaw R (δ.toFun a) q) (oreSmulRaw R a (oreMulVarRaw R δ q))) := by
  intro k
  cases k with
  | zero =>
    rw [oreCoeff_mulVar_zero, oreCoeff_add, oreCoeff_smul, oreCoeff_smul, oreCoeff_smul,
      oreCoeff_mulVar_zero, δ.map_mul]
  | succ k =>
    rw [oreCoeff_mulVar_succ, oreCoeff_add, oreCoeff_smul, oreCoeff_smul, oreCoeff_smul,
      oreCoeff_smul, oreCoeff_mulVar_succ, δ.map_mul, R.left_distrib, R.add_assoc]

private theorem oreMul_mulVar_left (R : Ring) (δ : RingDeriv R) (p q : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ (oreMulVarRaw R δ p) q) (oreMulVarRaw R δ (oreMulRaw R δ p q)) := by
  induction p generalizing q with
  | nil =>
    intro k
    have h0 : OreEquiv R (oreMulVarRaw R δ []) [] := by
      intro m; cases m with
      | zero => rw [oreCoeff_mulVar_zero]; exact deriv_zero δ
      | succ m => rw [oreCoeff_mulVar_succ, oreCoeff, oreCoeff, deriv_zero, R.zero_add]
    exact (oreEquiv_mul_zero_left R δ (oreMulVarRaw R δ []) q h0 k).trans (h0 k).symm
  | cons a p ih =>
    have hsplit : OreEquiv R (oreMulVarRaw R δ (a :: p))
        (oreAddRaw R [δ.toFun a] (oreAddRaw R (R.zero :: (p.map δ.toFun)) (R.zero :: a :: p))) := by
      intro k
      cases k with
      | zero =>
        rw [oreCoeff_mulVar_zero, oreCoeff_add, oreCoeff_add]
        simp only [oreCoeff, R.zero_add, ring_add_zero]
      | succ k =>
        rw [oreCoeff_mulVar_succ, oreCoeff_add, oreCoeff_add]
        simp only [oreCoeff, R.zero_add]
        rw [oreCoeff_map R δ.toFun (deriv_zero δ)]
    have hstep1 : OreEquiv R (oreMulRaw R δ (oreMulVarRaw R δ (a :: p)) q)
        (oreAddRaw R (oreMulRaw R δ [δ.toFun a] q)
          (oreAddRaw R (oreMulRaw R δ (R.zero :: p.map δ.toFun) q)
            (oreMulRaw R δ (R.zero :: a :: p) q))) := by
      intro k
      rw [oreEquiv_mul_left R δ hsplit q k, oreMul_right_distrib, oreCoeff_add,
        oreMul_right_distrib, oreCoeff_add, oreCoeff_add, oreCoeff_add]
    have hstep2 : OreEquiv R (oreMulRaw R δ [δ.toFun a] q) (oreSmulRaw R (δ.toFun a) q) := by
      intro k; rw [oreMulRaw, oreMulRaw, oreCoeff_add, oreCoeff, ring_add_zero]
    have hstep3 : OreEquiv R (oreAddRaw R (oreMulRaw R δ (R.zero :: p.map δ.toFun) q)
        (oreMulRaw R δ (R.zero :: a :: p) q))
        (oreAddRaw R (oreSmulRaw R a (oreMulVarRaw R δ q))
          (oreMulRaw R δ (oreMulVarRaw R δ p) (oreMulVarRaw R δ q))) := by
      intro k
      simp only [oreMulRaw]
      rw [oreCoeff_add, oreCoeff_add, oreCoeff_add, oreCoeff_add, oreCoeff_smul, oreCoeff_smul,
        ring_zero_mul, R.zero_add, R.zero_add]
      have hq' := oreMul_right_distrib R δ (p.map δ.toFun) (R.zero :: p) (oreMulVarRaw R δ q) k
      rw [oreCoeff_add] at hq'
      have h0p : oreCoeff R (oreMulRaw R δ (R.zero :: p) (oreMulVarRaw R δ q)) k =
          oreCoeff R (oreMulRaw R δ p (oreMulVarRaw R δ (oreMulVarRaw R δ q))) k := by
        rw [oreMulRaw, oreCoeff_add, oreCoeff_smul, ring_zero_mul, R.zero_add]
      rw [← h0p]
      have hmv_def : oreMulVarRaw R δ p = oreAddRaw R (p.map δ.toFun) (R.zero :: p) := rfl
      rw [oreCoeff_add, oreCoeff_smul, hmv_def, hq',
        R.add_comm (oreCoeff R (oreMulRaw R δ (p.map δ.toFun) (oreMulVarRaw R δ q)) k),
        R.add_assoc, R.add_comm (oreCoeff R (oreMulRaw R δ (R.zero :: p) (oreMulVarRaw R δ q)) k)]
    intro k
    rw [hstep1 k, oreCoeff_add, hstep2 k, hstep3 k, oreCoeff_add]
    rw [oreMulRaw, oreMulVar_add, oreCoeff_add, oreMulVar_smul, oreCoeff_add, ← ih (oreMulVarRaw R δ q) k,
      R.add_assoc]

private theorem oreMul_assoc (R : Ring) (δ : RingDeriv R) (p q r : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ (oreMulRaw R δ p q) r) (oreMulRaw R δ p (oreMulRaw R δ q r)) := by
  induction p generalizing q r with
  | nil => intro _; rfl
  | cons a p ih =>
    intro k
    rw [oreMulRaw, oreMulRaw, oreMul_right_distrib, oreCoeff_add, oreCoeff_add,
      oreMul_smul_left, ih (oreMulVarRaw R δ q) r k,
      oreEquiv_mul_right R δ p (oreMul_mulVar_left R δ q r) k]

private theorem oreMul_one_left (R : Ring) (δ : RingDeriv R) (q : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ [R.one] q) q := by
  intro k
  rw [oreMulRaw, oreMulRaw, oreCoeff_add, oreCoeff_smul, R.one_mul, oreCoeff, ring_add_zero]

private theorem oreMul_one_right (R : Ring) (δ : RingDeriv R) (p : List R.Carrier) :
    OreEquiv R (oreMulRaw R δ p [R.one]) p := by
  have hvar : ∀ (m : Nat) (l : List R.Carrier),
      (∀ k, oreCoeff R l k = if k = m then R.one else R.zero) →
      ∀ k, oreCoeff R (oreMulVarRaw R δ l) k = if k = m + 1 then R.one else R.zero := by
    intro m l hl k
    cases k with
    | zero =>
      rw [oreCoeff_mulVar_zero, hl 0]
      cases m with
      | zero => exact deriv_one δ
      | succ _ => exact deriv_zero δ
    | succ k =>
      rw [oreCoeff_mulVar_succ, hl (k + 1), hl k]
      have hdk : δ.toFun (if k + 1 = m then R.one else R.zero) = R.zero := by
        by_cases hkm : k + 1 = m
        · rw [if_pos hkm]; exact deriv_one δ
        · rw [if_neg hkm]; exact deriv_zero δ
      rw [hdk, R.zero_add]
      by_cases hkm : k = m
      · rw [if_pos hkm, if_pos (congrArg Nat.succ hkm)]
      · rw [if_neg hkm, if_neg (fun h => hkm (Nat.succ.inj h))]
  have hgen : ∀ (p : List R.Carrier) (m : Nat) (l : List R.Carrier),
      (∀ k, oreCoeff R l k = if k = m then R.one else R.zero) →
      ∀ k, oreCoeff R (oreMulRaw R δ p l) k = if m ≤ k then oreCoeff R p (k - m) else R.zero := by
    intro p
    induction p with
    | nil =>
      intro m l _ k
      rw [oreMulRaw, oreCoeff]
      by_cases h : m ≤ k
      · rw [if_pos h, oreCoeff]
      · rw [if_neg h]
    | cons a p ih =>
      intro m l hl k
      rw [oreMulRaw, oreCoeff_add, oreCoeff_smul, hl k,
        ih (m + 1) (oreMulVarRaw R δ l) (hvar m l hl) k]
      by_cases hkm : k = m
      · subst hkm
        rw [if_pos rfl, R.mul_one, if_neg (Nat.not_succ_le_self k), ring_add_zero,
          if_pos (Nat.le_refl k), Nat.sub_self, oreCoeff]
      · rw [if_neg hkm, ring_mul_zero, R.zero_add]
        by_cases hle : m ≤ k
        · have hlt : m + 1 ≤ k := Nat.lt_of_le_of_ne hle (Ne.symm hkm)
          rw [if_pos hlt, if_pos hle]
          have hsub : k - m = (k - (m + 1)) + 1 := by omega
          rw [hsub, oreCoeff]
        · have hnot : ¬ (m + 1 ≤ k) := by omega
          rw [if_neg hnot, if_neg hle]
  intro k
  have h0 : ∀ j, oreCoeff R [R.one] j = if j = 0 then R.one else R.zero := by
    intro j; cases j with | zero => rfl | succ _ => rfl
  rw [hgen p 0 [R.one] h0 k, if_pos (Nat.zero_le k), Nat.sub_zero]

private def OreExt (R : Ring) (δ : RingDeriv R) : Ring where
  Carrier := Quotient (oreSetoid R)
  zero := Quotient.mk (oreSetoid R) []
  one := Quotient.mk (oreSetoid R) [R.one]
  add := Quotient.lift₂ (fun p q => Quotient.mk (oreSetoid R) (oreAddRaw R p q))
    (fun _ _ _ _ hp hq => Quotient.sound (oreEquiv_add R hp hq))
  neg := Quotient.lift (fun p => Quotient.mk (oreSetoid R) (oreNegRaw R p))
    (fun _ _ hp => Quotient.sound (oreEquiv_neg R hp))
  mul := Quotient.lift₂ (fun p q => Quotient.mk (oreSetoid R) (oreMulRaw R δ p q))
    (fun _ _ _ _ hp hq => Quotient.sound (oreEquiv_mul R δ hp hq))
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r =>
    Quotient.sound fun k => by simp only [oreCoeff_add, R.add_assoc]
  zero_add := fun a => Quotient.inductionOn a fun p =>
    Quotient.sound fun k => by simp only [oreCoeff_add, oreCoeff, R.zero_add]
  add_neg := fun a => Quotient.inductionOn a fun p =>
    Quotient.sound fun k => by simp only [oreCoeff_add, oreCoeff_neg, oreCoeff, R.add_neg]
  add_comm := fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound fun k => by simp only [oreCoeff_add, R.add_comm]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r =>
    Quotient.sound (oreMul_assoc R δ p q r)
  one_mul := fun a => Quotient.inductionOn a fun p =>
    Quotient.sound (oreMul_one_left R δ p)
  mul_one := fun a => Quotient.inductionOn a fun p =>
    Quotient.sound (oreMul_one_right R δ p)
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun p q r =>
    Quotient.sound (oreMul_left_distrib R δ p q r)
  right_distrib := fun a b c => Quotient.inductionOn₃ a b c fun p q r =>
    Quotient.sound (oreMul_right_distrib R δ p q r)

private def OreExt.const {R : Ring} {δ : RingDeriv R} (r : R.Carrier) : (OreExt R δ).Carrier :=
  Quotient.mk (oreSetoid R) [r]

private def OreExt.var {R : Ring} {δ : RingDeriv R} : (OreExt R δ).Carrier :=
  Quotient.mk (oreSetoid R) [R.zero, R.one]

private def OreExt.coeff {R : Ring} {δ : RingDeriv R} (P : (OreExt R δ).Carrier) (k : Nat) :
    R.Carrier :=
  Quotient.liftOn P (fun p => oreCoeff R p k) (fun _ _ h => h k)

private def OreExt.liftDeriv {R : Ring} {δ : RingDeriv R} (δ' : RingDeriv R)
    (hcomm : ∀ a, δ'.toFun (δ.toFun a) = δ.toFun (δ'.toFun a)) :
    RingDeriv (OreExt R δ) where
  toFun := Quotient.lift (fun p => Quotient.mk (oreSetoid R) (p.map δ'.toFun))
    (fun _ _ hp => Quotient.sound fun k => by
      rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_map R δ'.toFun (deriv_zero δ'), hp k])
  map_add := fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound fun k => by
      rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_add, oreCoeff_add,
        oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_map R δ'.toFun (deriv_zero δ'),
        δ'.map_add]
  map_mul := fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound (by
      have hmv : ∀ l, OreEquiv R ((oreMulVarRaw R δ l).map δ'.toFun)
          (oreMulVarRaw R δ (l.map δ'.toFun)) := by
        intro l k
        cases k with
        | zero =>
          rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_mulVar_zero,
            oreCoeff_mulVar_zero, oreCoeff_map R δ'.toFun (deriv_zero δ'), hcomm]
        | succ k =>
          rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_mulVar_succ,
            oreCoeff_mulVar_succ, oreCoeff_map R δ'.toFun (deriv_zero δ'),
            oreCoeff_map R δ'.toFun (deriv_zero δ'), δ'.map_add, hcomm]
      have hsm : ∀ c l, OreEquiv R ((oreSmulRaw R c l).map δ'.toFun)
          (oreAddRaw R (oreSmulRaw R (δ'.toFun c) l) (oreSmulRaw R c (l.map δ'.toFun))) := by
        intro c l k
        rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_smul, oreCoeff_add,
          oreCoeff_smul, oreCoeff_smul, oreCoeff_map R δ'.toFun (deriv_zero δ'), δ'.map_mul]
      induction p generalizing q with
      | nil =>
        intro k
        simp only [oreMulRaw, List.map_nil, oreCoeff_add, oreCoeff, R.zero_add]
      | cons c p ih =>
        intro k
        simp only [List.map_cons, oreMulRaw]
        rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_add, δ'.map_add,
          oreCoeff_add, oreCoeff_add, oreCoeff_add]
        have hsm' := hsm c q k
        rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_add] at hsm'
        have hih := ih (oreMulVarRaw R δ q) k
        rw [oreCoeff_map R δ'.toFun (deriv_zero δ'), oreCoeff_add] at hih
        rw [hsm', hih, oreEquiv_mul_right R δ p (hmv q) k, ring_add_four])

private theorem oreExt_const_zero {R : Ring} {δ : RingDeriv R} :
    OreExt.const (δ := δ) R.zero = (OreExt R δ).zero :=
  Quotient.sound fun k => by cases k <;> rfl

private theorem oreExt_const_add {R : Ring} {δ : RingDeriv R} (a b : R.Carrier) :
    OreExt.const (δ := δ) (R.add a b) = (OreExt R δ).add (OreExt.const a) (OreExt.const b) :=
  Quotient.sound fun k => by
    rw [oreCoeff_add]; cases k <;> simp [oreCoeff, R.zero_add]

private theorem oreExt_const_mul {R : Ring} {δ : RingDeriv R} (a b : R.Carrier) :
    OreExt.const (δ := δ) (R.mul a b) = (OreExt R δ).mul (OreExt.const a) (OreExt.const b) :=
  Quotient.sound fun k => by
    simp only [oreMulRaw, oreCoeff_add, oreCoeff_smul, oreCoeff, ring_add_zero]
    cases k <;> simp [oreCoeff, ring_mul_zero]

private theorem oreExt_var_const {R : Ring} {δ : RingDeriv R} (r : R.Carrier) :
    (OreExt R δ).sub ((OreExt R δ).mul OreExt.var (OreExt.const r))
      ((OreExt R δ).mul (OreExt.const r) OreExt.var) = OreExt.const (δ.toFun r) := by
  apply Quotient.sound
  intro k
  simp only [oreMulRaw, oreCoeff_add, oreCoeff_neg, oreCoeff_smul, oreCoeff,
    ring_zero_mul, R.zero_add, ring_add_zero, R.one_mul]
  cases k with
  | zero =>
    rw [oreCoeff_mulVar_zero]
    simp only [oreCoeff, ring_mul_zero, ring_neg_zero, ring_add_zero]
  | succ k =>
    cases k with
    | zero =>
      rw [oreCoeff_mulVar_succ]
      simp only [oreCoeff, deriv_zero, R.zero_add, R.mul_one, R.add_neg]
    | succ k =>
      rw [oreCoeff_mulVar_succ]
      simp only [oreCoeff, deriv_zero, R.zero_add, ring_mul_zero, ring_neg_zero]

private theorem oreExt_coeff_var_pow {R : Ring} {δ : RingDeriv R} (m k : Nat) :
    OreExt.coeff ((OreExt R δ).pow OreExt.var m) k = if k = m then R.one else R.zero := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ _ => rfl
  | succ m ih =>
    have hmul : ∀ (P : (OreExt R δ).Carrier),
        OreExt.coeff ((OreExt R δ).mul OreExt.var P) k =
          match k with
          | 0 => δ.toFun (OreExt.coeff P 0)
          | k + 1 => R.add (δ.toFun (OreExt.coeff P (k + 1))) (OreExt.coeff P k) := by
      intro P
      refine Quotient.inductionOn P fun p => ?_
      change oreCoeff R (oreMulRaw R δ [R.zero, R.one] p) k = _
      simp only [oreMulRaw, oreCoeff_add, oreCoeff_smul, ring_zero_mul, R.zero_add, R.one_mul,
        oreCoeff, ring_add_zero]
      cases k with
      | zero => exact oreCoeff_mulVar_zero R δ p
      | succ k => exact oreCoeff_mulVar_succ R δ p k
    rw [Ring.pow, hmul]
    cases k with
    | zero =>
      dsimp only
      rw [ih 0, if_neg (Nat.zero_ne_add_one m)]
      by_cases h0 : 0 = m
      · rw [if_pos h0]; exact deriv_one δ
      · rw [if_neg h0]; exact deriv_zero δ
    | succ k =>
      dsimp only
      rw [ih (k + 1), ih k]
      have hdk : δ.toFun (if k + 1 = m then R.one else R.zero) = R.zero := by
        by_cases hkm : k + 1 = m
        · rw [if_pos hkm]; exact deriv_one δ
        · rw [if_neg hkm]; exact deriv_zero δ
      rw [hdk, R.zero_add]
      by_cases hkm : k = m
      · rw [if_pos hkm, if_pos (congrArg Nat.succ hkm)]
      · rw [if_neg hkm, if_neg (fun h => hkm (Nat.succ.inj h))]

private theorem oreExt_coeff_const_mul {R : Ring} {δ : RingDeriv R}
    (r : R.Carrier) (P : (OreExt R δ).Carrier) (k : Nat) :
    OreExt.coeff ((OreExt R δ).mul (OreExt.const r) P) k = R.mul r (OreExt.coeff P k) := by
  refine Quotient.inductionOn P fun p => ?_
  change oreCoeff R (oreMulRaw R δ [r] p) k = R.mul r (oreCoeff R p k)
  simp only [oreMulRaw, oreCoeff_add, oreCoeff_smul, oreCoeff, ring_add_zero]

private def diffFieldInit {n : Nat} (K : DiffField (n + 1)) : DiffField n where
  field := K.field
  deriv := fun i => K.deriv i.castSucc
  deriv_comm := fun i j a => K.deriv_comm i.castSucc j.castSucc a
  coord := fun i => K.coord i.castSucc
  deriv_coord := fun i j => by
    have h := K.deriv_coord i.castSucc j.castSucc
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl] at h; rw [if_pos rfl]; exact h
    · have hne : i.castSucc ≠ j.castSucc := fun heq => hij (fin_castSucc_inj heq)
      rw [if_neg hne] at h; rw [if_neg hij]; exact h

private structure DiffOpConstruction {n : Nat} (K : DiffField n) where
  doa : DiffOpAlgebra K
  lift : (δ : RingDeriv K.field.toRing) →
    (∀ i : Fin n, ∀ a, δ.toFun ((K.deriv i).toFun a) = (K.deriv i).toFun (δ.toFun a)) →
    RingDeriv doa.alg
  lift_embed : ∀ δ h f, (lift δ h).toFun (doa.embed f) = doa.embed (δ.toFun f)
  lift_gen : ∀ δ h i, (lift δ h).toFun (doa.gen i) = doa.alg.zero
  lift_comm : ∀ δ1 h1 δ2 h2,
    (∀ a, δ1.toFun (δ2.toFun a) = δ2.toFun (δ1.toFun a)) →
    ∀ P, (lift δ1 h1).toFun ((lift δ2 h2).toFun P) = (lift δ2 h2).toFun ((lift δ1 h1).toFun P)

private def buildDiffOp : (n : Nat) → (K : DiffField n) → DiffOpConstruction K
  | 0, K => {
      doa := {
        alg := K.field.toRing
        embed := id
        embed_zero := rfl
        embed_one := rfl
        embed_add := fun _ _ => rfl
        embed_mul := fun _ _ => rfl
        gen := Fin.elim0
        comm_deriv_field := fun i => Fin.elim0 i
        comm_deriv_deriv := fun i => Fin.elim0 i
        coeff := fun P _ => P
        coeff_add := fun _ _ _ => rfl
        coeff_smul := fun _ _ _ => rfl
        coeff_monomial_self := fun _ => rfl
        coeff_monomial_ne := fun α β hne => False.elim (hne (funext (fun i => Fin.elim0 i)))
        coeff_fin_supp := fun _ => ⟨0, fun _ ⟨i, _⟩ => Fin.elim0 i⟩
        coeff_eq_zero := fun P h => h Fin.elim0
      }
      lift := fun δ _ => δ
      lift_embed := fun _ _ _ => rfl
      lift_gen := fun _ _ i => Fin.elim0 i
      lift_comm := fun _ _ _ _ h a => h a
    }
  | n + 1, K =>
    let prev := buildDiffOp n (diffFieldInit K)
    let δn : RingDeriv prev.doa.alg :=
      prev.lift (K.deriv (Fin.last n)) (fun i a => K.deriv_comm (Fin.last n) i.castSucc a)
    let R := OreExt prev.doa.alg δn
    let emb : K.field.toRing.Carrier → R.Carrier := fun f => OreExt.const (prev.doa.embed f)
    let g : Fin (n + 1) → R.Carrier := fun i =>
      if h : i.val < n then OreExt.const (prev.doa.gen ⟨i.val, h⟩) else OreExt.var
    let cf : R.Carrier → (Fin (n + 1) → Nat) → K.field.toRing.Carrier :=
      fun P α => prev.doa.coeff (OreExt.coeff P (α (Fin.last n))) (miInit α)
    have hg_cast : ∀ i : Fin n, g i.castSucc = OreExt.const (prev.doa.gen i) := by
      intro i
      simp only [g, Fin.val_castSucc, i.isLt, dite_true]
    have hg_last : g (Fin.last n) = OreExt.var := by
      dsimp only [g]; rw [dif_neg (by simp)]
    have hconst_pow : ∀ (x : prev.doa.alg.Carrier) (k : Nat),
        R.pow (OreExt.const x) k = OreExt.const (prev.doa.alg.pow x k) := by
      intro x k
      induction k with
      | zero => rfl
      | succ k ih => rw [Ring.pow, Ring.pow, ih, ← oreExt_const_mul]
    have hconst_finProd : ∀ {m : Nat} (f : Fin m → prev.doa.alg.Carrier),
        finProd R (fun i => OreExt.const (f i)) = OreExt.const (finProd prev.doa.alg f) := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih => dsimp only [finProd]; rw [ih, ← oreExt_const_mul]
    have hmono : ∀ α : Fin (n + 1) → Nat,
        diffMonomial R g α =
          R.mul (OreExt.const (diffMonomial prev.doa.alg prev.doa.gen (miInit α)))
            (R.pow OreExt.var (α (Fin.last n))) := by
      intro α
      unfold diffMonomial
      simp only [finProd, hg_last]
      rw [finProd_ext R (fun i : Fin n => R.pow (g i.castSucc) (α i.castSucc))
        (fun i : Fin n => OreExt.const (prev.doa.alg.pow (prev.doa.gen i) (miInit α i)))
        (fun i => by rw [hg_cast i, hconst_pow]; rfl)]
      rw [hconst_finProd]
    {
      doa := {
        alg := R
        embed := emb
        embed_zero := (congrArg OreExt.const prev.doa.embed_zero).trans oreExt_const_zero
        embed_one := congrArg OreExt.const prev.doa.embed_one
        embed_add := fun a b => (congrArg OreExt.const (prev.doa.embed_add a b)).trans (oreExt_const_add _ _)
        embed_mul := fun a b => (congrArg OreExt.const (prev.doa.embed_mul a b)).trans (oreExt_const_mul _ _)
        gen := g
        comm_deriv_field := fun i f => by
          refine Fin.lastCases ?_ ?_ i
          · rw [hg_last]
            dsimp only [emb, R]
            rw [oreExt_var_const]
            exact congrArg OreExt.const (prev.lift_embed (K.deriv (Fin.last n)) _ f)
          · intro j
            rw [hg_cast j]
            dsimp only [emb, R]
            rw [← oreExt_const_mul, ← oreExt_const_mul]
            have hsub : ∀ a b : prev.doa.alg.Carrier,
                (OreExt prev.doa.alg δn).sub (OreExt.const a) (OreExt.const b) =
                  OreExt.const (prev.doa.alg.sub a b) := fun a b =>
              Quotient.sound fun k => by
                rw [oreCoeff_add, oreCoeff_neg]
                cases k with
                | zero => rfl
                | succ _ => simp [oreCoeff, ring_neg_zero, prev.doa.alg.zero_add]
            rw [hsub, prev.doa.comm_deriv_field j f]
            rfl
        comm_deriv_deriv := fun i j => by
          refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
          · rfl
          · intro j'
            rw [hg_last, hg_cast j']
            have h := oreExt_var_const (δ := δn) (prev.doa.gen j')
            have h0 : δn.toFun (prev.doa.gen j') = prev.doa.alg.zero := prev.lift_gen _ _ j'
            rw [h0, oreExt_const_zero] at h
            exact (ring_sub_eq_zero_iff (OreExt prev.doa.alg δn) _ _).mp h
          · intro i'
            rw [hg_last, hg_cast i']
            have h := oreExt_var_const (δ := δn) (prev.doa.gen i')
            have h0 : δn.toFun (prev.doa.gen i') = prev.doa.alg.zero := prev.lift_gen _ _ i'
            rw [h0, oreExt_const_zero] at h
            exact ((ring_sub_eq_zero_iff (OreExt prev.doa.alg δn) _ _).mp h).symm
          · intro i' j'
            rw [hg_cast i', hg_cast j']
            dsimp only [R]
            rw [← oreExt_const_mul, ← oreExt_const_mul, prev.doa.comm_deriv_deriv i' j']
        coeff := cf
        coeff_add := fun P Q α => by
          refine Quotient.inductionOn₂ P Q fun p q => ?_
          change prev.doa.coeff (oreCoeff prev.doa.alg (oreAddRaw prev.doa.alg p q) (α (Fin.last n))) (miInit α) = _
          rw [oreCoeff_add, prev.doa.coeff_add]
          rfl
        coeff_smul := fun f P α => by
          dsimp only [cf, emb, R]
          rw [oreExt_coeff_const_mul]
          exact prev.doa.coeff_smul f _ (miInit α)
        coeff_monomial_self := fun α => by
          dsimp only [cf]
          rw [hmono α]
          dsimp only [R]
          rw [oreExt_coeff_const_mul, oreExt_coeff_var_pow, if_pos rfl, prev.doa.alg.mul_one]
          exact prev.doa.coeff_monomial_self (miInit α)
        coeff_monomial_ne := fun α β hne => by
          dsimp only [cf]
          rw [hmono α]
          dsimp only [R]
          rw [oreExt_coeff_const_mul, oreExt_coeff_var_pow]
          by_cases hl : β (Fin.last n) = α (Fin.last n)
          · rw [if_pos hl, prev.doa.alg.mul_one]
            have hinit : miInit α ≠ miInit β := by
              intro hi
              apply hne
              rw [← miSnoc_init_last α, ← miSnoc_init_last β, hi, hl]
            exact prev.doa.coeff_monomial_ne (miInit α) (miInit β) hinit
          · rw [if_neg hl, ring_mul_zero]
            exact coeff_zero prev.doa (miInit β)
        coeff_fin_supp := fun P => by
          refine Quotient.inductionOn P fun p => ?_
          have hlist : ∀ l : List prev.doa.alg.Carrier,
              ∃ M : Nat, ∀ k : Nat, ∀ γ : Fin n → Nat,
                (∃ i : Fin n, M ≤ γ i) →
                prev.doa.coeff (oreCoeff prev.doa.alg l k) γ = K.field.toRing.zero := by
            intro l
            induction l with
            | nil => exact ⟨0, fun _ γ _ => coeff_zero prev.doa γ⟩
            | cons a tl ih =>
              rcases prev.doa.coeff_fin_supp a with ⟨M1, hM1⟩
              rcases ih with ⟨M2, hM2⟩
              refine ⟨max M1 M2, fun k γ ⟨i, hi⟩ => ?_⟩
              cases k with
              | zero => exact hM1 γ ⟨i, Nat.le_trans (Nat.le_max_left M1 M2) hi⟩
              | succ k => exact hM2 k γ ⟨i, Nat.le_trans (Nat.le_max_right M1 M2) hi⟩
          rcases hlist p with ⟨M, hM⟩
          refine ⟨max p.length M, fun α ⟨i, hi⟩ => ?_⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro hlast
            have hge : p.length ≤ α (Fin.last n) := Nat.le_trans (Nat.le_max_left _ _) hlast
            change prev.doa.coeff (oreCoeff prev.doa.alg p (α (Fin.last n))) (miInit α) = _
            rw [oreCoeff_ge_length prev.doa.alg p _ hge]
            exact coeff_zero prev.doa (miInit α)
          · intro j hj
            have hge : M ≤ miInit α j := Nat.le_trans (Nat.le_max_right _ _) hj
            exact hM (α (Fin.last n)) (miInit α) ⟨j, hge⟩
        coeff_eq_zero := fun P => by
          refine Quotient.inductionOn P fun p hp => ?_
          apply Quotient.sound
          intro k
          apply prev.doa.coeff_eq_zero
          intro γ
          have hα := hp (miSnoc γ k)
          have hl : miSnoc γ k (Fin.last n) = k := by rw [miSnoc_last]
          have hi : miInit (miSnoc γ k) = γ := by
            funext j; simp [miInit, miSnoc_castSucc]
          change prev.doa.coeff (oreCoeff prev.doa.alg p (miSnoc γ k (Fin.last n)))
            (miInit (miSnoc γ k)) = K.field.toRing.zero at hα
          rw [hl, hi] at hα
          exact hα
      }
      lift := fun δ hcomm =>
        OreExt.liftDeriv (prev.lift δ (fun i a => hcomm i.castSucc a))
          (prev.lift_comm δ (fun i a => hcomm i.castSucc a)
            (K.deriv (Fin.last n)) (fun i a => K.deriv_comm (Fin.last n) i.castSucc a)
            (fun a => hcomm (Fin.last n) a))
      lift_embed := fun δ hcomm f =>
        Quotient.sound fun k => by
          let L := prev.lift δ (fun i a => hcomm i.castSucc a)
          rw [oreCoeff_map prev.doa.alg L.toFun (deriv_zero L)]
          cases k with
          | zero => exact prev.lift_embed δ _ f
          | succ _ => exact deriv_zero L
      lift_gen := fun δ hcomm i => by
        let L := prev.lift δ (fun i a => hcomm i.castSucc a)
        refine Fin.lastCases ?_ ?_ i
        · dsimp only
          rw [hg_last]
          apply Quotient.sound
          intro k
          rw [oreCoeff_map prev.doa.alg L.toFun (deriv_zero L)]
          cases k with
          | zero => exact deriv_zero L
          | succ k =>
            cases k with
            | zero => exact deriv_one L
            | succ _ => exact deriv_zero L
        · intro j
          dsimp only
          rw [hg_cast j]
          apply Quotient.sound
          intro k
          rw [oreCoeff_map prev.doa.alg L.toFun (deriv_zero L)]
          cases k with
          | zero => exact prev.lift_gen δ _ j
          | succ _ => exact deriv_zero L
      lift_comm := fun δ1 h1 δ2 h2 h12 P =>
        Quotient.inductionOn P fun p =>
          Quotient.sound fun k => by
            let L1 := prev.lift δ1 (fun i a => h1 i.castSucc a)
            let L2 := prev.lift δ2 (fun i a => h2 i.castSucc a)
            rw [oreCoeff_map prev.doa.alg L1.toFun (deriv_zero L1),
              oreCoeff_map prev.doa.alg L2.toFun (deriv_zero L2),
              oreCoeff_map prev.doa.alg L2.toFun (deriv_zero L2),
              oreCoeff_map prev.doa.alg L1.toFun (deriv_zero L1)]
            exact prev.lift_comm δ1 _ δ2 _ h12 (oreCoeff prev.doa.alg p k)
    }

/-! ### Section 4: Simplicity of `D_n` (Part 1b) -/

private theorem comm_gen_coord_ne {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    {i j : Fin n} (hne : j ≠ i) :
    D.alg.mul (D.gen j) (D.embed (K.coord i)) = D.alg.mul (D.embed (K.coord i)) (D.gen j) := by
  have h := D.comm_deriv_field j (K.coord i)
  rw [K.deriv_coord j i, if_neg hne, D.embed_zero] at h
  exact (ring_sub_eq_zero_iff D.alg _ _).mp h

private theorem comm_gen_coord_self {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K) (i : Fin n) :
    D.alg.mul (D.gen i) (D.embed (K.coord i)) =
      D.alg.add (D.alg.mul (D.embed (K.coord i)) (D.gen i)) D.alg.one := by
  have h := D.comm_deriv_field i (K.coord i)
  rw [K.deriv_coord i i, if_pos rfl, D.embed_one] at h
  have h2 := congrArg (fun x => D.alg.add x (D.alg.mul (D.embed (K.coord i)) (D.gen i))) h
  rw [ring_sub_add_cancel, D.alg.add_comm] at h2
  exact h2

private theorem comm_pow_coord_self {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (i : Fin n) (k : Nat) :
    D.alg.sub (D.alg.mul (D.alg.pow (D.gen i) k) (D.embed (K.coord i)))
      (D.alg.mul (D.embed (K.coord i)) (D.alg.pow (D.gen i) k)) =
      if k = 0 then D.alg.zero
      else D.alg.mul (D.embed (K.field.toRing.ofNat k)) (D.alg.pow (D.gen i) (k - 1)) := by
  induction k with
  | zero =>
    simp only [Ring.pow, D.alg.one_mul, D.alg.mul_one, ring_sub_self, ite_true]
  | succ k ih =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    have hstep : D.alg.mul (D.alg.pow (D.gen i) (k + 1)) (D.embed (K.coord i)) =
        D.alg.add (D.alg.mul (D.alg.mul (D.embed (K.coord i)) (D.gen i)) (D.alg.pow (D.gen i) k))
          (D.alg.add (D.alg.pow (D.gen i) k)
            (D.alg.mul (D.gen i)
              (D.alg.sub (D.alg.mul (D.alg.pow (D.gen i) k) (D.embed (K.coord i)))
                (D.alg.mul (D.embed (K.coord i)) (D.alg.pow (D.gen i) k))))) := by
      have h1 : D.alg.mul (D.alg.pow (D.gen i) k) (D.embed (K.coord i)) =
          D.alg.add (D.alg.mul (D.embed (K.coord i)) (D.alg.pow (D.gen i) k))
            (D.alg.sub (D.alg.mul (D.alg.pow (D.gen i) k) (D.embed (K.coord i)))
              (D.alg.mul (D.embed (K.coord i)) (D.alg.pow (D.gen i) k))) := by
        rw [D.alg.add_comm, ring_sub_add_cancel]
      rw [Ring.pow, D.alg.mul_assoc]
      conv => lhs; rw [h1]
      rw [D.alg.left_distrib, ← D.alg.mul_assoc (D.gen i) (D.embed (K.coord i)),
        comm_gen_coord_self, D.alg.right_distrib, D.alg.one_mul, D.alg.add_assoc]
    rw [hstep]
    have hassoc : D.alg.mul (D.alg.mul (D.embed (K.coord i)) (D.gen i)) (D.alg.pow (D.gen i) k) =
        D.alg.mul (D.embed (K.coord i)) (D.alg.pow (D.gen i) (k + 1)) := by
      rw [D.alg.mul_assoc, Ring.pow]
    rw [hassoc, D.alg.add_comm (D.alg.mul (D.embed (K.coord i)) (D.alg.pow (D.gen i) (k + 1))),
      ring_add_sub_cancel, ih]
    cases k with
    | zero =>
      simp only [ite_true, ring_mul_zero, ring_add_zero, Ring.ofNat, K.field.toRing.zero_add,
        D.embed_one, D.alg.one_mul]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have hcomm : D.alg.mul (D.gen i) (D.embed (K.field.toRing.ofNat (k + 1))) =
          D.alg.mul (D.embed (K.field.toRing.ofNat (k + 1))) (D.gen i) := by
        have hnat : ∀ m : Nat, (K.deriv i).toFun (K.field.toRing.ofNat m) = K.field.toRing.zero := by
          intro m
          induction m with
          | zero => exact deriv_zero (K.deriv i)
          | succ m ihm =>
            rw [Ring.ofNat, (K.deriv i).map_add, ihm, deriv_one, K.field.toRing.zero_add]
        have hc := D.comm_deriv_field i (K.field.toRing.ofNat (k + 1))
        rw [hnat, D.embed_zero] at hc
        exact (ring_sub_eq_zero_iff D.alg _ _).mp hc
      rw [← D.alg.mul_assoc, hcomm, D.alg.mul_assoc]
      have hpow : D.alg.mul (D.gen i) (D.alg.pow (D.gen i) k) = D.alg.pow (D.gen i) (k + 1) := rfl
      rw [hpow]
      symm
      rw [Ring.ofNat, D.embed_add, D.embed_one, D.alg.right_distrib, D.alg.one_mul, D.alg.add_comm]

private theorem comm_monomial_coord {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (α : Fin n → Nat) (i : Fin n) :
    D.alg.sub (D.alg.mul (diffMonomial D.alg D.gen α) (D.embed (K.coord i)))
      (D.alg.mul (D.embed (K.coord i)) (diffMonomial D.alg D.gen α)) =
      if α i = 0 then D.alg.zero
      else D.alg.mul (D.embed (K.field.toRing.ofNat (α i)))
        (diffMonomial D.alg D.gen (miSubUnit α i)) := by
  let rest : Fin n → Nat := fun j => if j = i then 0 else α j
  let only : Fin n → Nat := fun j => if j = i then α i else 0
  have hsplit : α = miAdd rest only := by
    funext j
    simp only [miAdd, rest, only]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hrest_comm : D.alg.mul (diffMonomial D.alg D.gen rest) (D.embed (K.coord i)) =
      D.alg.mul (D.embed (K.coord i)) (diffMonomial D.alg D.gen rest) := by
    unfold diffMonomial
    apply finProd_mul_comm
    intro j
    by_cases hji : j = i
    · subst hji; simp [rest, Ring.pow, D.alg.one_mul, D.alg.mul_one]
    · simp only [rest, if_neg hji]
      exact ring_pow_comm D.alg (comm_gen_coord_ne D hji) (α j)
  have honly : diffMonomial D.alg D.gen only = D.alg.pow (D.gen i) (α i) := by
    unfold diffMonomial only
    have hgen : ∀ (k : Nat) (f : Fin k → D.alg.Carrier) (j : Fin k),
        (∀ t, t ≠ j → f t = D.alg.one) → finProd D.alg f = f j := by
      intro k f j hj
      induction k with
      | zero => exact Fin.elim0 j
      | succ k ih =>
        simp only [finProd]
        by_cases hlast : j = Fin.last k
        · subst hlast
          rw [finProd_one D.alg (fun t => f t.castSucc)
            (fun t => hj t.castSucc (fin_castSucc_ne_last t)), D.alg.one_mul]
        · have hlt : j.val < k := by
            have := j.isLt
            have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
            omega
          let j' : Fin k := ⟨j.val, hlt⟩
          have hcast : j'.castSucc = j := Fin.ext rfl
          rw [hj (Fin.last k) (Ne.symm hlast), D.alg.mul_one]
          rw [ih (fun t => f t.castSucc) j' (fun t ht => hj t.castSucc (fun heq => by
            apply ht; exact fin_castSucc_inj (heq.trans hcast.symm)))]
          rw [hcast]
    rw [hgen n (fun j => D.alg.pow (D.gen j) (if j = i then α i else 0)) i]
    · simp
    · intro t ht; simp [ht, Ring.pow]
  have hsub_mul : ∀ A B C : D.alg.Carrier,
      D.alg.mul A (D.alg.sub B C) = D.alg.sub (D.alg.mul A B) (D.alg.mul A C) := by
    intro A B C; unfold Ring.sub; rw [D.alg.left_distrib, ring_mul_neg]
  conv => lhs; rw [hsplit, ← diffMonomial_mul, honly, D.alg.mul_assoc,
    ← D.alg.mul_assoc (D.embed (K.coord i)), ← hrest_comm, D.alg.mul_assoc, ← hsub_mul,
    comm_pow_coord_self]
  by_cases h0 : α i = 0
  · rw [if_pos h0, if_pos h0, ring_mul_zero]
  · rw [if_neg h0, if_neg h0]
    have hcomm_nat : D.alg.mul (diffMonomial D.alg D.gen rest)
        (D.embed (K.field.toRing.ofNat (α i))) =
        D.alg.mul (D.embed (K.field.toRing.ofNat (α i)))
          (diffMonomial D.alg D.gen rest) := by
      rw [embed_ofNat]
      have hnat_comm : ∀ (m : Nat) (x : D.alg.Carrier),
          D.alg.mul x (D.alg.ofNat m) = D.alg.mul (D.alg.ofNat m) x := by
        intro m x
        induction m with
        | zero => rw [Ring.ofNat, ring_mul_zero, ring_zero_mul]
        | succ m ihm =>
          rw [Ring.ofNat, D.alg.left_distrib, D.alg.right_distrib, ihm, D.alg.mul_one, D.alg.one_mul]
      exact hnat_comm (α i) _
    rw [← D.alg.mul_assoc, hcomm_nat, D.alg.mul_assoc]
    have hsub_only : diffMonomial D.alg D.gen (miSubUnit α i) =
        D.alg.mul (diffMonomial D.alg D.gen rest) (D.alg.pow (D.gen i) (α i - 1)) := by
      let only' : Fin n → Nat := fun j => if j = i then α i - 1 else 0
      have hsp : miSubUnit α i = miAdd rest only' := by
        funext j; simp only [miSubUnit, miAdd, rest, only']
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [hsp, ← diffMonomial_mul]
      congr 1
      unfold diffMonomial only'
      have hgen : ∀ (k : Nat) (f : Fin k → D.alg.Carrier) (j : Fin k),
          (∀ t, t ≠ j → f t = D.alg.one) → finProd D.alg f = f j := by
        intro k f j hj
        induction k with
        | zero => exact Fin.elim0 j
        | succ k ih =>
          simp only [finProd]
          by_cases hlast : j = Fin.last k
          · subst hlast
            rw [finProd_one D.alg (fun t => f t.castSucc)
              (fun t => hj t.castSucc (fin_castSucc_ne_last t)), D.alg.one_mul]
          · have hlt : j.val < k := by
              have := j.isLt
              have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
              omega
            let j' : Fin k := ⟨j.val, hlt⟩
            have hcast : j'.castSucc = j := Fin.ext rfl
            rw [hj (Fin.last k) (Ne.symm hlast), D.alg.mul_one]
            rw [ih (fun t => f t.castSucc) j' (fun t ht => hj t.castSucc (fun heq => by
              apply ht; exact fin_castSucc_inj (heq.trans hcast.symm)))]
            rw [hcast]
      rw [hgen n (fun j => D.alg.pow (D.gen j) (if j = i then α i - 1 else 0)) i]
      · simp
      · intro t ht; simp [ht, Ring.pow]
    rw [hsub_only]

private theorem natFinSum_subUnit {n : Nat} (α : Fin n → Nat) (i : Fin n) (hpos : 0 < α i) :
    natFinSum (miSubUnit α i) + 1 = natFinSum α := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [natFinSum]
    refine Fin.lastCases ?_ ?_ i hpos
    · intro hlast
      have hcast : (fun j : Fin n => miSubUnit α (Fin.last n) j.castSucc) = fun j => α j.castSucc := by
        funext j; simp [miSubUnit, fin_castSucc_ne_last]
      rw [hcast]
      simp only [miSubUnit, ite_true]
      omega
    · intro j hj
      have hlast : miSubUnit α j.castSucc (Fin.last n) = α (Fin.last n) := by
        simp [miSubUnit, (fin_castSucc_ne_last j).symm]
      have hcast : (fun t : Fin n => miSubUnit α j.castSucc t.castSucc) =
          miSubUnit (fun t => α t.castSucc) j := by
        funext t; simp [miSubUnit, Fin.ext_iff]
      rw [hlast, hcast]
      have hih := ih (fun t => α t.castSucc) j hj
      omega

private theorem natFinSum_eq_zero_iff {n : Nat} (α : Fin n → Nat) :
    natFinSum α = 0 ↔ α = miZero n := by
  induction n with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [natFinSum, Nat.add_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hinit := (ih (miInit α)).mp h1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact h2
      · intro j; exact congrFun hinit j
    · intro h
      subst h
      exact ⟨(ih (miZero n)).mpr rfl, rfl⟩

private theorem coeff_comm_coord {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) (i : Fin n) (β : Fin n → Nat) :
    D.coeff (D.alg.sub (D.alg.mul P (D.embed (K.coord i))) (D.alg.mul (D.embed (K.coord i)) P)) β =
      K.field.toRing.mul (K.field.toRing.ofNat (β i + 1)) (D.coeff P (miAdd β (miUnit i))) := by
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  let M := max N (β i + 2)
  have hM : ∀ α : Fin n → Nat, (∃ j : Fin n, M ≤ α j) → D.coeff P α = K.field.toRing.zero :=
    fun α ⟨j, hj⟩ => hN α ⟨j, Nat.le_trans (Nat.le_max_left _ _) hj⟩
  have hP := pbw_expand D P M hM
  have hcomm_box : D.alg.sub (D.alg.mul P (D.embed (K.coord i))) (D.alg.mul (D.embed (K.coord i)) P) =
      miBoxSum D.alg n M (fun α =>
        if α i = 0 then D.alg.zero
        else D.alg.mul (D.embed (K.field.toRing.mul (K.field.toRing.ofNat (α i)) (D.coeff P α)))
          (diffMonomial D.alg D.gen (miSubUnit α i))) := by
    conv => lhs; rw [hP]
    rw [miBoxSum_mul_right, miBoxSum_mul_left]
    have hsub_box : ∀ (m : Nat) (f g : (Fin m → Nat) → D.alg.Carrier),
        D.alg.sub (miBoxSum D.alg m M f) (miBoxSum D.alg m M g) =
          miBoxSum D.alg m M (fun α => D.alg.sub (f α) (g α)) := by
      intro m f g
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [miBoxSum]
        have hsub_fin : ∀ {k : Nat} (u v : Fin k → D.alg.Carrier),
            D.alg.sub (finSum D.alg u) (finSum D.alg v) =
              finSum D.alg (fun t => D.alg.sub (u t) (v t)) := by
          intro k u v
          induction k with
          | zero => exact ring_sub_self D.alg D.alg.zero
          | succ k ihk =>
            simp only [finSum]
            rw [ring_sub_add, ihk]
        rw [hsub_fin]
        apply finSum_ext
        intro j
        exact ihm _ _
    rw [hsub_box]
    apply miBoxSum_ext
    intro α _
    have hcomm_f : D.alg.mul (D.embed (K.coord i)) (D.embed (D.coeff P α)) =
        D.alg.mul (D.embed (D.coeff P α)) (D.embed (K.coord i)) := by
      rw [← D.embed_mul, ← D.embed_mul, K.field.mul_comm]
    have hsub_mul : ∀ A B C : D.alg.Carrier,
        D.alg.sub (D.alg.mul A B) (D.alg.mul A C) = D.alg.mul A (D.alg.sub B C) := by
      intro A B C; unfold Ring.sub; rw [D.alg.left_distrib, ring_mul_neg]
    rw [D.alg.mul_assoc, ← D.alg.mul_assoc (D.embed (K.coord i)), hcomm_f, D.alg.mul_assoc,
      hsub_mul, comm_monomial_coord]
    by_cases h0 : α i = 0
    · rw [if_pos h0, if_pos h0, ring_mul_zero]
    · rw [if_neg h0, if_neg h0, ← D.alg.mul_assoc, ← D.embed_mul, K.field.mul_comm]
  rw [hcomm_box, coeff_miBoxSum]
  by_cases hβ : ∀ j, miAdd β (miUnit i) j < M
  · rw [miBoxSum_single K.field.toRing n M _ (miAdd β (miUnit i)) hβ]
    · have hne0 : miAdd β (miUnit i) i ≠ 0 := by simp [miAdd, miUnit]
      have hval : miAdd β (miUnit i) i = β i + 1 := by simp [miAdd, miUnit]
      have hsub : miSubUnit (miAdd β (miUnit i)) i = β := by
        funext j; simp only [miSubUnit, miAdd, miUnit]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [if_neg hne0, hval, hsub, D.coeff_smul, D.coeff_monomial_self, K.field.toRing.mul_one]
    · intro α _ hne
      by_cases h0 : α i = 0
      · rw [if_pos h0, coeff_zero]
      · rw [if_neg h0, D.coeff_smul]
        have hsub_ne : miSubUnit α i ≠ β := by
          intro heq
          apply hne
          funext j
          have hj := congrFun heq j
          simp only [miSubUnit, miAdd, miUnit] at hj ⊢
          by_cases hji : j = i
          · subst hji; simp only [ite_true] at hj ⊢; omega
          · simp only [if_neg hji, Nat.add_zero] at hj ⊢; exact hj
        rw [D.coeff_monomial_ne _ _ hsub_ne, ring_mul_zero]
  · have hex : ∃ j : Fin n, M ≤ miAdd β (miUnit i) j := by
      apply Classical.byContradiction
      intro hno
      apply hβ
      intro j
      apply Classical.byContradiction
      intro hnotlt
      exact hno ⟨j, Nat.le_of_not_lt hnotlt⟩
    rw [hM (miAdd β (miUnit i)) hex, ring_mul_zero]
    apply miBoxSum_zero
    intro α hα
    by_cases h0 : α i = 0
    · rw [if_pos h0, coeff_zero]
    · rw [if_neg h0, D.coeff_smul]
      have hsub_ne : miSubUnit α i ≠ β := by
        intro heq
        rcases hex with ⟨j, hj⟩
        have hαj := hα j
        have heqj := congrFun heq j
        simp only [miSubUnit] at heqj
        simp only [miAdd, miUnit] at hj
        by_cases hji : j = i
        · subst hji; simp only [ite_true] at heqj hj; omega
        · simp only [if_neg hji, Nat.add_zero] at heqj hj; omega
      rw [D.coeff_monomial_ne _ _ hsub_ne, ring_mul_zero]

private theorem simplicity_of_diffOpAlg {n : Nat} (K : DiffField n) (D : DiffOpAlgebra K)
    (I : TwoSidedIdeal D.alg) (hI : ∃ P, I.mem P ∧ P ≠ D.alg.zero) : I.mem D.alg.one := by
  have hmain : ∀ d : Nat, ∀ P : D.alg.Carrier, I.mem P → P ≠ D.alg.zero →
      (∀ α : Fin n → Nat, d < natFinSum α → D.coeff P α = K.field.toRing.zero) →
      I.mem D.alg.one := by
    intro d
    induction d with
    | zero =>
      intro P hPm hPne hdeg
      have hc0 : D.coeff P (miZero n) ≠ K.field.toRing.zero := by
        intro hz
        apply hPne
        apply D.coeff_eq_zero
        intro α
        by_cases hα : natFinSum α = 0
        · rw [(natFinSum_eq_zero_iff α).mp hα]; exact hz
        · exact hdeg α (Nat.pos_of_ne_zero hα)
      have hPeq : P = D.embed (D.coeff P (miZero n)) := by
        rw [coeff_eq_iff]
        intro α
        by_cases hα : α = miZero n
        · subst hα; rw [coeff_embed_zero]
        · rw [coeff_embed_ne D _ α hα]
          have hpos : 0 < natFinSum α := Nat.pos_of_ne_zero (fun hz => hα ((natFinSum_eq_zero_iff α).mp hz))
          exact hdeg α hpos
      have h1 : D.alg.one = D.alg.mul (D.embed (K.field.inv (D.coeff P (miZero n)))) P := by
        calc
          D.alg.one = D.embed K.field.toRing.one := D.embed_one.symm
          _ = D.embed (K.field.toRing.mul (K.field.inv (D.coeff P (miZero n))) (D.coeff P (miZero n))) := by
            rw [field_inv_mul_cancel K.field hc0]
          _ = D.alg.mul (D.embed (K.field.inv (D.coeff P (miZero n)))) (D.embed (D.coeff P (miZero n))) :=
            D.embed_mul _ _
          _ = D.alg.mul (D.embed (K.field.inv (D.coeff P (miZero n)))) P := by rw [← hPeq]
      rw [h1]
      exact I.mul_left_mem _ hPm
    | succ d ih =>
      intro P hPm hPne hdeg
      by_cases hlow : ∀ α : Fin n → Nat, d < natFinSum α → D.coeff P α = K.field.toRing.zero
      · exact ih P hPm hPne hlow
      · have hex : ∃ α : Fin n → Nat, natFinSum α = d + 1 ∧ D.coeff P α ≠ K.field.toRing.zero := by
          apply Classical.byContradiction
          intro hno
          apply hlow
          intro α hgt
          by_cases heq : natFinSum α = d + 1
          · apply Classical.byContradiction
            intro hne
            exact hno ⟨α, heq, hne⟩
          · exact hdeg α (by omega)
        rcases hex with ⟨α, hαdeg, hαne⟩
        have hex_i : ∃ i : Fin n, 0 < α i := by
          apply Classical.byContradiction
          intro hno
          have h0 : α = miZero n := by
            funext j
            apply Classical.byContradiction
            intro hj
            exact hno ⟨j, Nat.pos_of_ne_zero hj⟩
          have := (natFinSum_eq_zero_iff α).mpr h0
          omega
        rcases hex_i with ⟨i, hi⟩
        let Q := D.alg.sub (D.alg.mul P (D.embed (K.coord i))) (D.alg.mul (D.embed (K.coord i)) P)
        have hQm : I.mem Q := I.add_mem (I.mul_right_mem _ hPm) (I.neg_mem (I.mul_left_mem _ hPm))
        have hQne : Q ≠ D.alg.zero := by
          intro hQz
          have hc := congrArg (fun X => D.coeff X (miSubUnit α i)) hQz
          rw [coeff_zero, coeff_comm_coord] at hc
          have hadd : miAdd (miSubUnit α i) (miUnit i) = α := by
            funext j; simp only [miAdd, miSubUnit, miUnit]
            by_cases hji : j = i
            · subst hji; simp only [ite_true]; omega
            · simp [hji]
          have hval : miSubUnit α i i + 1 = α i := by simp only [miSubUnit, ite_true]; omega
          rw [hadd, hval] at hc
          exact field_mul_ne_zero K.field (K.field.char_zero (α i) (Nat.ne_of_gt hi)) hαne hc
        have hQdeg : ∀ β : Fin n → Nat, d < natFinSum β → D.coeff Q β = K.field.toRing.zero := by
          intro β hβ
          rw [coeff_comm_coord]
          have hadd_deg : natFinSum (miAdd β (miUnit i)) = natFinSum β + 1 := by
            have hsub : miSubUnit (miAdd β (miUnit i)) i = β := by
              funext j; simp only [miSubUnit, miAdd, miUnit]
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji]
            have hpos : 0 < miAdd β (miUnit i) i := by simp [miAdd, miUnit]
            have h1 := natFinSum_subUnit (miAdd β (miUnit i)) i hpos
            rw [hsub] at h1
            exact h1.symm
          rw [hdeg (miAdd β (miUnit i)) (by omega), ring_mul_zero]
        exact ih Q hQm hQne hQdeg
  rcases hI with ⟨P, hPm, hPne⟩
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  apply hmain (n * N) P hPm hPne
  intro α hgt
  have hex : ∃ i : Fin n, N ≤ α i := by
    apply Classical.byContradiction
    intro hno
    have hle : ∀ (m : Nat) (f : Fin m → Nat), (∀ i, f i < N) → natFinSum f ≤ m * N := by
      intro m f hf
      induction m with
      | zero => simp [natFinSum]
      | succ m ihm =>
        simp only [natFinSum]
        have h1 := ihm (fun i => f i.castSucc) (fun i => hf i.castSucc)
        have h2 := hf (Fin.last m)
        have h3 : (m + 1) * N = m * N + N := Nat.succ_mul m N
        omega
    have hbound := hle n α (fun i => Classical.byContradiction fun hlt => hno ⟨i, Nat.le_of_not_lt hlt⟩)
    omega
  exact hN α hex

/-! ### Section 5: Integrable Connections and Compatible Left `D_n`-Modules (Part 2) -/

private def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iterOp f m x)

private theorem iterOp_comm {α : Type} {f g : α → α} (h : ∀ x, f (g x) = g (f x)) (m : Nat) (x : α) :
    iterOp f m (g x) = g (iterOp f m x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterOp, iterOp, ih, h]

private def connFinSum {F : Field0} (V : KVecSpace F) : {k : Nat} → (Fin k → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | _ + 1, f => V.add (connFinSum V (fun i => f i.castSucc)) (f (Fin.last _))

private theorem connFinSum_ext {F : Field0} (V : KVecSpace F) {k : Nat}
    (f g : Fin k → V.Carrier) (h : ∀ i, f i = g i) : connFinSum V f = connFinSum V g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [connFinSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private theorem connFinSum_zero {F : Field0} (V : KVecSpace F) {k : Nat}
    (f : Fin k → V.Carrier) (h : ∀ i, f i = V.zero) : connFinSum V f = V.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [connFinSum]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h, V.zero_add]

private theorem connFinSum_add {F : Field0} (V : KVecSpace F) {k : Nat}
    (f g : Fin k → V.Carrier) :
    connFinSum V (fun i => V.add (f i) (g i)) = V.add (connFinSum V f) (connFinSum V g) := by
  induction k with
  | zero => exact (V.zero_add V.zero).symm
  | succ k ih =>
    simp only [connFinSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), vs_add_four]

private theorem connFinSum_map {F : Field0} (V : KVecSpace F) (T : V.Carrier → V.Carrier)
    (h0 : T V.zero = V.zero) (hadd : ∀ x y, T (V.add x y) = V.add (T x) (T y))
    {k : Nat} (f : Fin k → V.Carrier) :
    T (connFinSum V f) = connFinSum V (fun i => T (f i)) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    simp only [connFinSum, hadd]
    rw [ih (fun i => f i.castSucc)]

private def connBoxSum {F : Field0} (V : KVecSpace F) :
    (n : Nat) → (N : Nat) → ((Fin n → Nat) → V.Carrier) → V.Carrier
  | 0, _, f => f Fin.elim0
  | n + 1, N, f => connFinSum V (fun m : Fin N => connBoxSum V n N (fun α => f (miSnoc α m.val)))

private theorem connBoxSum_ext {F : Field0} (V : KVecSpace F) (n N : Nat)
    (f g : (Fin n → Nat) → V.Carrier) (h : ∀ α, (∀ i, α i < N) → f α = g α) :
    connBoxSum V n N f = connBoxSum V n N g := by
  induction n with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [connBoxSum]
    apply connFinSum_ext
    intro m
    apply ih
    intro α hα
    apply h (miSnoc α m.val)
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [miSnoc_last]; exact m.isLt
    · intro j; rw [miSnoc_castSucc]; exact hα j

private theorem connBoxSum_zero {F : Field0} (V : KVecSpace F) (n N : Nat)
    (f : (Fin n → Nat) → V.Carrier) (h : ∀ α, (∀ i, α i < N) → f α = V.zero) :
    connBoxSum V n N f = V.zero := by
  induction n with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [connBoxSum]
    apply connFinSum_zero
    intro m
    apply ih
    intro α hα
    apply h (miSnoc α m.val)
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [miSnoc_last]; exact m.isLt
    · intro j; rw [miSnoc_castSucc]; exact hα j

private theorem connBoxSum_add {F : Field0} (V : KVecSpace F) (n N : Nat)
    (f g : (Fin n → Nat) → V.Carrier) :
    connBoxSum V n N (fun α => V.add (f α) (g α)) =
      V.add (connBoxSum V n N f) (connBoxSum V n N g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [connBoxSum]
    rw [← connFinSum_add]
    apply connFinSum_ext
    intro m
    exact ih _ _

private theorem connBoxSum_map {F : Field0} (V : KVecSpace F) (T : V.Carrier → V.Carrier)
    (h0 : T V.zero = V.zero) (hadd : ∀ x y, T (V.add x y) = V.add (T x) (T y))
    (n N : Nat) (f : (Fin n → Nat) → V.Carrier) :
    T (connBoxSum V n N f) = connBoxSum V n N (fun α => T (f α)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [connBoxSum]
    rw [connFinSum_map V T h0 hadd]
    apply connFinSum_ext
    intro m
    exact ih _

private theorem connBoxSum_single {F : Field0} (V : KVecSpace F) (n N : Nat)
    (f : (Fin n → Nat) → V.Carrier) (β : Fin n → Nat) (hβ : ∀ i, β i < N)
    (h : ∀ α, (∀ i, α i < N) → α ≠ β → f α = V.zero) :
    connBoxSum V n N f = f β := by
  induction n with
  | zero =>
    have heq : Fin.elim0 = β := funext (fun i => Fin.elim0 i)
    rw [connBoxSum, heq]
  | succ n ih =>
    simp only [connBoxSum]
    let m0 : Fin N := ⟨β (Fin.last n), hβ (Fin.last n)⟩
    have hfin_single : ∀ {k : Nat} (g : Fin k → V.Carrier) (j : Fin k),
        (∀ i, i ≠ j → g i = V.zero) → connFinSum V g = g j := by
      intro k g j hj
      induction k with
      | zero => exact Fin.elim0 j
      | succ k ihk =>
        simp only [connFinSum]
        by_cases hlast : j = Fin.last k
        · subst hlast
          rw [connFinSum_zero V (fun i => g i.castSucc)
            (fun i => hj i.castSucc (fin_castSucc_ne_last i)), V.zero_add]
        · have hlt : j.val < k := by
            have := j.isLt
            have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
            omega
          let j' : Fin k := ⟨j.val, hlt⟩
          have hcast : j'.castSucc = j := Fin.ext rfl
          rw [hj (Fin.last k) (Ne.symm hlast), vs_add_zero]
          rw [ihk (fun i => g i.castSucc) j' (fun i hi => hj i.castSucc (fun heq => by
            apply hi; exact fin_castSucc_inj (heq.trans hcast.symm)))]
          rw [hcast]
    rw [hfin_single _ m0]
    · rw [ih _ (miInit β) (fun i => hβ i.castSucc)]
      · rw [miSnoc_init_last]
      · intro α hα hne
        apply h (miSnoc α m0.val)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [miSnoc_last]; exact m0.isLt
          · intro j; rw [miSnoc_castSucc]; exact hα j
        · intro heq
          apply hne
          have h1 := heq.trans (miSnoc_init_last β).symm
          exact ((miSnoc_eq_iff α (miInit β) m0.val (β (Fin.last n))).mp h1).1
    · intro m hm
      apply connBoxSum_zero
      intro α hα
      apply h (miSnoc α m.val)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [miSnoc_last]; exact m.isLt
        · intro j; rw [miSnoc_castSucc]; exact hα j
      · intro heq
        apply hm
        have hl := congrFun heq (Fin.last n)
        rw [miSnoc_last] at hl
        exact Fin.ext hl

private theorem connBoxSum_mono {F : Field0} (V : KVecSpace F) (n N1 N2 : Nat) (hle : N1 ≤ N2)
    (f : (Fin n → Nat) → V.Carrier)
    (hsupp : ∀ α : Fin n → Nat, (∃ i : Fin n, N1 ≤ α i) → f α = V.zero) :
    connBoxSum V n N1 f = connBoxSum V n N2 f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [connBoxSum]
    have hfin_ext : ∀ (A B : Nat) (hAB : A ≤ B) (g : Nat → V.Carrier),
        (∀ m, A ≤ m → g m = V.zero) →
        connFinSum V (fun i : Fin A => g i.val) = connFinSum V (fun i : Fin B => g i.val) := by
      intro A B hAB g hg
      induction B with
      | zero =>
        have hA0 : A = 0 := Nat.eq_zero_of_le_zero hAB
        subst hA0; rfl
      | succ B ihB =>
        by_cases hle' : A ≤ B
        · simp only [connFinSum, Fin.val_castSucc, Fin.val_last]
          rw [hg B hle', vs_add_zero]
          exact ihB hle'
        · have hEq : A = B + 1 := by omega
          subst hEq; rfl
    calc
      connFinSum V (fun m : Fin N1 => connBoxSum V n N1 (fun α => f (miSnoc α m.val)))
        = connFinSum V (fun m : Fin N1 => connBoxSum V n N2 (fun α => f (miSnoc α m.val))) := by
          apply connFinSum_ext
          intro m
          exact ih (fun α => f (miSnoc α m.val)) (fun α ⟨i, hi⟩ => hsupp _ ⟨i.castSucc, by
            simpa [miSnoc_castSucc] using hi⟩)
      _ = connFinSum V (fun m : Fin N2 => connBoxSum V n N2 (fun α => f (miSnoc α m.val))) := by
          exact hfin_ext N1 N2 hle (fun m => connBoxSum V n N2 (fun α => f (miSnoc α m)))
            (fun m hm => connBoxSum_zero V n N2 _ fun α _ =>
              hsupp (miSnoc α m) ⟨Fin.last n, by simpa [miSnoc_last] using hm⟩)

/-- Apply `∇^α = ∇_0^{α 0} ∘ ... ∘ ∇_{n-1}^{α (n-1)}` to a vector `x`. -/
private def nablaMonomial {n : Nat} {K : DiffField n} (C : IntegrableConn K) :
    {k : Nat} → (Fin k → Fin n) → (Fin k → Nat) → C.vs.Carrier → C.vs.Carrier
  | 0, _, _, x => x
  | _ + 1, idx, α, x =>
    nablaMonomial C (fun i => idx i.castSucc) (fun i => α i.castSucc)
      (iterOp (C.nabla (idx (Fin.last _))) (α (Fin.last _)) x)

private def nablaPow {n : Nat} {K : DiffField n} (C : IntegrableConn K)
    (α : Fin n → Nat) (x : C.vs.Carrier) : C.vs.Carrier :=
  nablaMonomial C id α x

private theorem nabla_zero {n : Nat} {K : DiffField n} (C : IntegrableConn K) (i : Fin n) :
    C.nabla i C.vs.zero = C.vs.zero := by
  apply vs_add_left_cancel C.vs (a := C.nabla i C.vs.zero)
  rw [← C.nabla_add, C.vs.zero_add, vs_add_zero]

private theorem iterOp_nabla_add {n : Nat} {K : DiffField n} (C : IntegrableConn K)
    (i : Fin n) (m : Nat) (x y : C.vs.Carrier) :
    iterOp (C.nabla i) m (C.vs.add x y) =
      C.vs.add (iterOp (C.nabla i) m x) (iterOp (C.nabla i) m y) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterOp, ih, C.nabla_add]; rfl

private theorem nablaPow_add {n : Nat} {K : DiffField n} (C : IntegrableConn K)
    (α : Fin n → Nat) (x y : C.vs.Carrier) :
    nablaPow C α (C.vs.add x y) = C.vs.add (nablaPow C α x) (nablaPow C α y) := by
  have hgen : ∀ {k : Nat} (idx : Fin k → Fin n) (β : Fin k → Nat) (u v : C.vs.Carrier),
      nablaMonomial C idx β (C.vs.add u v) =
        C.vs.add (nablaMonomial C idx β u) (nablaMonomial C idx β v) := by
    intro k idx β u v
    induction k generalizing u v with
    | zero => rfl
    | succ k ih =>
      simp only [nablaMonomial]
      rw [iterOp_nabla_add, ih]
  exact hgen id α x y

private theorem nablaPow_miZero {n : Nat} {K : DiffField n} (C : IntegrableConn K)
    (x : C.vs.Carrier) : nablaPow C (miZero n) x = x := by
  have hgen : ∀ {k : Nat} (idx : Fin k → Fin n) (β : Fin k → Nat),
      (∀ i, β i = 0) → nablaMonomial C idx β x = x := by
    intro k idx β h0
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [nablaMonomial, h0 (Fin.last k), iterOp]
      exact ih _ _ (fun i => h0 i.castSucc)
  exact hgen id (miZero n) (fun _ => rfl)

private theorem nabla_nablaPow {n : Nat} {K : DiffField n} (C : IntegrableConn K)
    (i : Fin n) (α : Fin n → Nat) (x : C.vs.Carrier) :
    C.nabla i (nablaPow C α x) = nablaPow C (miAdd α (miUnit i)) x := by
  have hcomm_mon : ∀ {k : Nat} (idx : Fin k → Fin n) (β : Fin k → Nat) (y : C.vs.Carrier),
      C.nabla i (nablaMonomial C idx β y) = nablaMonomial C idx β (C.nabla i y) := by
    intro k idx β y
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      simp only [nablaMonomial]
      rw [ih, ← iterOp_comm (fun z => C.nabla_comm (idx (Fin.last k)) i z)]
  have hgen : ∀ (k : Nat) (idx : Fin k → Fin n), (∀ a b, idx a = idx b → a = b) →
      ∀ (β : Fin k → Nat) (y : C.vs.Carrier),
      (∃ j : Fin k, idx j = i) →
      C.nabla i (nablaMonomial C idx β y) =
        nablaMonomial C idx (fun t => β t + if idx t = i then 1 else 0) y := by
    intro k
    induction k with
    | zero => intro _ _ _ _ ⟨j, _⟩; exact Fin.elim0 j
    | succ k ih =>
      intro idx hidx β y ⟨j, hj⟩
      simp only [nablaMonomial]
      by_cases hlast : idx (Fin.last k) = i
      · rw [if_pos hlast]
        have hcast : (fun t : Fin k => β t.castSucc + if idx t.castSucc = i then 1 else 0) =
            fun t => β t.castSucc := by
          funext t
          have hne : idx t.castSucc ≠ i := by
            intro heq
            have := hidx t.castSucc (Fin.last k) (heq.trans hlast.symm)
            exact fin_castSucc_ne_last t this
          simp [hne]
        rw [hcast, hcomm_mon, hlast]
        have h1 : C.nabla i (iterOp (C.nabla i) (β (Fin.last k)) y) =
            iterOp (C.nabla i) (β (Fin.last k) + 1) y := by
          rw [iterOp]
        rw [h1]
      · rw [if_neg hlast, Nat.add_zero]
        have hlt : j ≠ Fin.last k := fun heq => hlast (heq ▸ hj)
        have hlt' : j.val < k := by
          have := j.isLt
          have hne : j.val ≠ k := fun hv => hlt (Fin.ext hv)
          omega
        exact ih (fun t => idx t.castSucc) (fun a b hab => fin_castSucc_inj (hidx _ _ hab))
          (fun t => β t.castSucc) _ ⟨⟨j.val, hlt'⟩, hj⟩
  exact hgen n id (fun _ _ h => h) α x ⟨i, rfl⟩

private theorem nablaPow_miUnit {n : Nat} {K : DiffField n} (C : IntegrableConn K)
    (i : Fin n) (x : C.vs.Carrier) : nablaPow C (miUnit i) x = C.nabla i x := by
  have h1 := nabla_nablaPow C i (miZero n) x
  rw [nablaPow_miZero] at h1
  have h2 : miAdd (miZero n) (miUnit i) = miUnit i := by
    funext j; simp [miAdd, miZero, miUnit]
  rw [h2] at h1
  exact h1.symm

private theorem integrable_conn_dmod {n : Nat} (K : DiffField n) (D : DiffOpAlgebra K)
    (C : IntegrableConn K) :
    ∃ act, IsCompatibleDMod D C act ∧
      ∀ act', IsCompatibleDMod D C act' → ∀ P x, act' P x = act P x := by
  let act : D.alg.Carrier → C.vs.Carrier → C.vs.Carrier := fun P x =>
    let N := Classical.choose (D.coeff_fin_supp P)
    connBoxSum C.vs n N (fun α => C.vs.smul (D.coeff P α) (nablaPow C α x))
  have hact_eq : ∀ (P : D.alg.Carrier) (x : C.vs.Carrier) (M : Nat),
      (∀ α : Fin n → Nat, (∃ i : Fin n, M ≤ α i) → D.coeff P α = K.field.toRing.zero) →
      act P x = connBoxSum C.vs n M (fun α => C.vs.smul (D.coeff P α) (nablaPow C α x)) := by
    intro P x M hM
    dsimp only [act]
    let N := Classical.choose (D.coeff_fin_supp P)
    have hN : ∀ α : Fin n → Nat, (∃ i : Fin n, N ≤ α i) → D.coeff P α = K.field.toRing.zero :=
      Classical.choose_spec (D.coeff_fin_supp P)
    let Kmax := max N M
    have h1 := connBoxSum_mono C.vs n N Kmax (Nat.le_max_left N M)
      (fun α => C.vs.smul (D.coeff P α) (nablaPow C α x))
      (fun α h => by rw [hN α h, vs_zero_smul])
    have h2 := connBoxSum_mono C.vs n M Kmax (Nat.le_max_right N M)
      (fun α => C.vs.smul (D.coeff P α) (nablaPow C α x))
      (fun α h => by rw [hM α h, vs_zero_smul])
    exact h1.trans h2.symm
  have hact_add_P : ∀ P Q x, act (D.alg.add P Q) x = C.vs.add (act P x) (act Q x) := by
    intro P Q x
    rcases D.coeff_fin_supp P with ⟨NP, hNP⟩
    rcases D.coeff_fin_supp Q with ⟨NQ, hNQ⟩
    let M := max NP NQ
    have hP' : ∀ α, (∃ i, M ≤ α i) → D.coeff P α = K.field.toRing.zero :=
      fun α ⟨i, hi⟩ => hNP α ⟨i, Nat.le_trans (Nat.le_max_left _ _) hi⟩
    have hQ' : ∀ α, (∃ i, M ≤ α i) → D.coeff Q α = K.field.toRing.zero :=
      fun α ⟨i, hi⟩ => hNQ α ⟨i, Nat.le_trans (Nat.le_max_right _ _) hi⟩
    have hPQ' : ∀ α, (∃ i, M ≤ α i) → D.coeff (D.alg.add P Q) α = K.field.toRing.zero := by
      intro α h; rw [D.coeff_add, hP' α h, hQ' α h, K.field.toRing.zero_add]
    rw [hact_eq _ x M hPQ', hact_eq P x M hP', hact_eq Q x M hQ', ← connBoxSum_add]
    apply connBoxSum_ext
    intro α _
    rw [D.coeff_add, C.vs.add_smul]
  have hact_add_x : ∀ P x y, act P (C.vs.add x y) = C.vs.add (act P x) (act P y) := by
    intro P x y
    rcases D.coeff_fin_supp P with ⟨N, hN⟩
    rw [hact_eq P (C.vs.add x y) N hN, hact_eq P x N hN, hact_eq P y N hN, ← connBoxSum_add]
    apply connBoxSum_ext
    intro α _
    rw [nablaPow_add, C.vs.smul_add]
  have hact_smul : ∀ f P x, act (D.alg.mul (D.embed f) P) x = C.vs.smul f (act P x) := by
    intro f P x
    rcases D.coeff_fin_supp P with ⟨N, hN⟩
    have hfP : ∀ α, (∃ i, N ≤ α i) → D.coeff (D.alg.mul (D.embed f) P) α = K.field.toRing.zero := by
      intro α h; rw [D.coeff_smul, hN α h, ring_mul_zero]
    rw [hact_eq _ x N hfP, hact_eq P x N hN,
      connBoxSum_map C.vs (C.vs.smul f) (vs_smul_zero C.vs f) (C.vs.smul_add f)]
    apply connBoxSum_ext
    intro α _
    rw [D.coeff_smul, C.vs.mul_smul]
  have hact_mono : ∀ α x, act (diffMonomial D.alg D.gen α) x = nablaPow C α x := by
    intro α x
    let M := natFinSum α + 1
    have hα : ∀ i, α i < M := by
      intro i
      have hle : ∀ {k : Nat} (f : Fin k → Nat) (j : Fin k), f j ≤ natFinSum f := by
        intro k f j
        induction k with
        | zero => exact Fin.elim0 j
        | succ k ihk =>
          simp only [natFinSum]
          refine Fin.lastCases ?_ ?_ j
          · exact Nat.le_add_left _ _
          · intro j'; exact Nat.le_trans (ihk (fun t => f t.castSucc) j') (Nat.le_add_right _ _)
      exact Nat.lt_succ_of_le (hle α i)
    have hsupp : ∀ β, (∃ i, M ≤ β i) → D.coeff (diffMonomial D.alg D.gen α) β = K.field.toRing.zero := by
      intro β ⟨i, hi⟩
      apply D.coeff_monomial_ne
      intro heq; subst heq; have := hα i; omega
    rw [hact_eq _ x M hsupp, connBoxSum_single C.vs n M _ α hα]
    · rw [D.coeff_monomial_self, C.vs.one_smul]
    · intro β _ hne
      rw [D.coeff_monomial_ne α β (Ne.symm hne), vs_zero_smul]
  have hact_one : ∀ x, act D.alg.one x = x := by
    intro x
    rw [← diffMonomial_zero D, hact_mono, nablaPow_miZero]
  have hact_embed : ∀ f x, act (D.embed f) x = C.vs.smul f x := by
    intro f x
    have h1 : D.embed f = D.alg.mul (D.embed f) D.alg.one := (D.alg.mul_one _).symm
    rw [h1, hact_smul, hact_one]
  have hact_gen : ∀ i x, act (D.gen i) x = C.nabla i x := by
    intro i x
    rw [← diffMonomial_unit D i, hact_mono, nablaPow_miUnit]
  have hact_mul_gen : ∀ i Q x, act (D.alg.mul (D.gen i) Q) x = C.nabla i (act Q x) := by
    intro i Q x
    rcases D.coeff_fin_supp Q with ⟨N, hN⟩
    have hQ := pbw_expand D Q N hN
    have hcomm_gen : ∀ f α, D.alg.mul (D.gen i) (D.alg.mul (D.embed f) (diffMonomial D.alg D.gen α)) =
        D.alg.add
          (D.alg.mul (D.embed ((K.deriv i).toFun f)) (diffMonomial D.alg D.gen α))
          (D.alg.mul (D.embed f) (diffMonomial D.alg D.gen (miAdd (miUnit i) α))) := by
      intro f α
      have hc := D.comm_deriv_field i f
      have hc' : D.alg.mul (D.gen i) (D.embed f) =
          D.alg.add (D.embed ((K.deriv i).toFun f)) (D.alg.mul (D.embed f) (D.gen i)) := by
        have h2 := congrArg (fun u => D.alg.add u (D.alg.mul (D.embed f) (D.gen i))) hc
        rw [ring_sub_add_cancel] at h2
        exact h2
      rw [← D.alg.mul_assoc, hc', D.alg.right_distrib, D.alg.mul_assoc, ← diffMonomial_unit D i,
        diffMonomial_mul]
    have hact_box : ∀ (m : Nat) (f : (Fin m → Nat) → D.alg.Carrier),
        act (miBoxSum D.alg m N f) x = connBoxSum C.vs m N (fun γ => act (f γ) x) := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [miBoxSum, connBoxSum]
        have hact_fin : ∀ {k : Nat} (u : Fin k → D.alg.Carrier),
            act (finSum D.alg u) x = connFinSum C.vs (fun t => act (u t) x) := by
          intro k u
          induction k with
          | zero =>
            simp only [finSum, connFinSum]
            rw [hact_eq D.alg.zero x 0 (fun _ _ => coeff_zero D _)]
            exact connBoxSum_zero C.vs n 0 _ (fun α _ => by rw [coeff_zero, vs_zero_smul])
          | succ k ihk => simp only [finSum, connFinSum, hact_add_P, ihk]
        rw [hact_fin]
        apply connFinSum_ext
        intro j
        exact ihm _
    conv => lhs; rw [hQ, miBoxSum_mul_left]
    rw [hact_box, hact_eq Q x N hN,
      connBoxSum_map C.vs (C.nabla i) (nabla_zero C i) (C.nabla_add i)]
    apply connBoxSum_ext
    intro α _
    rw [hcomm_gen, hact_add_P, hact_smul, hact_smul, hact_mono, hact_mono, C.nabla_smul]
    have hadd_comm : miAdd (miUnit i) α = miAdd α (miUnit i) := by
      funext j; simp [miAdd, Nat.add_comm]
    rw [hadd_comm, ← nabla_nablaPow]
  have hact_mul_pow : ∀ i m Q x,
      act (D.alg.mul (D.alg.pow (D.gen i) m) Q) x = iterOp (C.nabla i) m (act Q x) := by
    intro i m Q x
    induction m with
    | zero => rw [Ring.pow, D.alg.one_mul]; rfl
    | succ m ih => rw [Ring.pow, D.alg.mul_assoc, hact_mul_gen, ih]; rfl
  have hact_mul_mono : ∀ α Q x,
      act (D.alg.mul (diffMonomial D.alg D.gen α) Q) x = nablaPow C α (act Q x) := by
    intro α Q x
    have hgen : ∀ {k : Nat} (idx : Fin k → Fin n) (β : Fin k → Nat) (R : D.alg.Carrier),
        act (D.alg.mul (finProd D.alg (fun t => D.alg.pow (D.gen (idx t)) (β t))) R) x =
          nablaMonomial C idx β (act R x) := by
      intro k idx β R
      induction k generalizing R with
      | zero => rw [finProd, D.alg.one_mul]; rfl
      | succ k ihk =>
        simp only [finProd, nablaMonomial]
        rw [D.alg.mul_assoc, ihk, hact_mul_pow]
    exact hgen id α Q
  have hact_mul : ∀ P Q x, act (D.alg.mul P Q) x = act P (act Q x) := by
    intro P Q x
    rcases D.coeff_fin_supp P with ⟨N, hN⟩
    have hP := pbw_expand D P N hN
    have hact_box : ∀ (m : Nat) (f : (Fin m → Nat) → D.alg.Carrier),
        act (miBoxSum D.alg m N f) x = connBoxSum C.vs m N (fun γ => act (f γ) x) := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [miBoxSum, connBoxSum]
        have hact_fin : ∀ {k : Nat} (u : Fin k → D.alg.Carrier),
            act (finSum D.alg u) x = connFinSum C.vs (fun t => act (u t) x) := by
          intro k u
          induction k with
          | zero =>
            simp only [finSum, connFinSum]
            rw [hact_eq D.alg.zero x 0 (fun _ _ => coeff_zero D _)]
            exact connBoxSum_zero C.vs n 0 _ (fun α _ => by rw [coeff_zero, vs_zero_smul])
          | succ k ihk => simp only [finSum, connFinSum, hact_add_P, ihk]
        rw [hact_fin]
        apply connFinSum_ext
        intro j
        exact ihm _
    conv => lhs; rw [hP, miBoxSum_mul_right]
    rw [hact_box, hact_eq P (act Q x) N hN]
    apply connBoxSum_ext
    intro α _
    rw [D.alg.mul_assoc, hact_smul, hact_mul_mono]
  refine ⟨act, ⟨hact_one, hact_mul, hact_add_x, hact_add_P, hact_embed, hact_gen⟩, ?_⟩
  intro act' ⟨h1', hmul', _, haddP', hemb', hgen'⟩ P x
  have hact'_zero : act' D.alg.zero x = C.vs.zero := by
    apply vs_add_left_cancel C.vs (a := act' D.alg.zero x)
    rw [← haddP', D.alg.zero_add, vs_add_zero]
  have hact'_pow : ∀ i m y, act' (D.alg.pow (D.gen i) m) y = iterOp (C.nabla i) m y := by
    intro i m y
    induction m with
    | zero => exact h1' y
    | succ m ih => rw [Ring.pow, hmul', hgen', ih]; rfl
  have hact'_mono : ∀ α y, act' (diffMonomial D.alg D.gen α) y = nablaPow C α y := by
    intro α y
    have hgen : ∀ {k : Nat} (idx : Fin k → Fin n) (β : Fin k → Nat) (z : C.vs.Carrier),
        act' (finProd D.alg (fun t => D.alg.pow (D.gen (idx t)) (β t))) z =
          nablaMonomial C idx β z := by
      intro k idx β z
      induction k generalizing z with
      | zero => exact h1' z
      | succ k ihk =>
        simp only [finProd, nablaMonomial]
        rw [hmul', ihk, hact'_pow]
    exact hgen id α y
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  have hP := pbw_expand D P N hN
  have hact'_box : ∀ (m : Nat) (f : (Fin m → Nat) → D.alg.Carrier),
      act' (miBoxSum D.alg m N f) x = connBoxSum C.vs m N (fun γ => act' (f γ) x) := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [miBoxSum, connBoxSum]
      have hact'_fin : ∀ {k : Nat} (u : Fin k → D.alg.Carrier),
          act' (finSum D.alg u) x = connFinSum C.vs (fun t => act' (u t) x) := by
        intro k u
        induction k with
        | zero => exact hact'_zero
        | succ k ihk => simp only [finSum, connFinSum, haddP', ihk]
      rw [hact'_fin]
      apply connFinSum_ext
      intro j
      exact ihm _
  conv => lhs; rw [hP]
  rw [hact'_box, hact_eq P x N hN]
  apply connBoxSum_ext
  intro α _
  rw [hmul', hemb', hact'_mono]

/-! ### Section 6: The `n = 1` Classification Regime (Part 3) -/

private theorem fin1_eq_const (α : Fin 1 → Nat) : α = fun _ => α ⟨0, by omega⟩ := by
  funext i
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  rw [hi]

private theorem diffMonomial_1 {K : DiffField 1} (D : DiffOpAlgebra K) (m : Nat) :
    diffMonomial D.alg D.gen (fun _ => m) = D.alg.pow (D.gen ⟨0, by omega⟩) m := by
  unfold diffMonomial
  simp only [finProd, D.alg.one_mul]
  rfl

private theorem coeff_mul_gen0_1 {K : DiffField 1} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) (m : Nat) :
    D.coeff (D.alg.mul (D.gen ⟨0, by omega⟩) P) (fun _ => m) =
      match m with
      | 0 => (K.deriv ⟨0, by omega⟩).toFun (D.coeff P (fun _ => 0))
      | m + 1 => K.field.toRing.add
          ((K.deriv ⟨0, by omega⟩).toFun (D.coeff P (fun _ => m + 1)))
          (D.coeff P (fun _ => m)) := by
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  let M := max N (m + 2)
  have hM : ∀ α : Fin 1 → Nat, (∃ i, M ≤ α i) → D.coeff P α = K.field.toRing.zero :=
    fun α ⟨i, hi⟩ => hN α ⟨i, Nat.le_trans (Nat.le_max_left _ _) hi⟩
  have hP := pbw_expand D P M hM
  have hcomm : ∀ f k,
      D.alg.mul (D.gen ⟨0, by omega⟩) (D.alg.mul (D.embed f) (D.alg.pow (D.gen ⟨0, by omega⟩) k)) =
        D.alg.add
          (D.alg.mul (D.embed ((K.deriv ⟨0, by omega⟩).toFun f))
            (D.alg.pow (D.gen ⟨0, by omega⟩) k))
          (D.alg.mul (D.embed f) (D.alg.pow (D.gen ⟨0, by omega⟩) (k + 1))) := by
    intro f k
    have hc := D.comm_deriv_field ⟨0, by omega⟩ f
    have hc' : D.alg.mul (D.gen ⟨0, by omega⟩) (D.embed f) =
        D.alg.add (D.embed ((K.deriv ⟨0, by omega⟩).toFun f))
          (D.alg.mul (D.embed f) (D.gen ⟨0, by omega⟩)) := by
      have h2 := congrArg (fun u => D.alg.add u (D.alg.mul (D.embed f) (D.gen ⟨0, by omega⟩))) hc
      rw [ring_sub_add_cancel] at h2
      exact h2
    rw [← D.alg.mul_assoc, hc', D.alg.right_distrib, D.alg.mul_assoc, Ring.pow]
  have hbox1 : ∀ (f : (Fin 1 → Nat) → D.alg.Carrier),
      miBoxSum D.alg 1 M f = finSum D.alg (fun j : Fin M => f (fun _ => j.val)) := by
    intro f
    simp only [miBoxSum]
    apply finSum_ext
    intro j
    have heq : miSnoc (Fin.elim0 : Fin 0 → Nat) j.val = fun _ => j.val := by
      funext i
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      rw [hi]; rw [miSnoc_last]
    rw [heq]
  have hP' : P = finSum D.alg (fun j : Fin M =>
      D.alg.mul (D.embed (D.coeff P (fun _ => j.val)))
        (D.alg.pow (D.gen ⟨0, by omega⟩) j.val)) := by
    conv => lhs; rw [hP, hbox1]
    apply finSum_ext
    intro j
    rw [diffMonomial_1]
  conv => lhs; rw [hP', finSum_mul_left]
  rw [coeff_finSum]
  have hterm : ∀ j : Fin M,
      D.coeff (D.alg.mul (D.gen ⟨0, by omega⟩)
        (D.alg.mul (D.embed (D.coeff P (fun _ => j.val)))
          (D.alg.pow (D.gen ⟨0, by omega⟩) j.val))) (fun _ => m) =
      K.field.toRing.add
        (if j.val = m then (K.deriv ⟨0, by omega⟩).toFun (D.coeff P (fun _ => j.val))
          else K.field.toRing.zero)
        (if j.val + 1 = m then D.coeff P (fun _ => j.val) else K.field.toRing.zero) := by
    intro j
    rw [hcomm, D.coeff_add, D.coeff_smul, D.coeff_smul, ← diffMonomial_1, ← diffMonomial_1]
    congr 1
    · by_cases hjm : j.val = m
      · rw [if_pos hjm, hjm, D.coeff_monomial_self, K.field.toRing.mul_one]
      · rw [if_neg hjm, D.coeff_monomial_ne _ _ (fun h => hjm (congrFun h ⟨0, by omega⟩)),
          ring_mul_zero]
    · by_cases hjm : j.val + 1 = m
      · rw [if_pos hjm, hjm, D.coeff_monomial_self, K.field.toRing.mul_one]
      · rw [if_neg hjm, D.coeff_monomial_ne _ _ (fun h => hjm (congrFun h ⟨0, by omega⟩)),
          ring_mul_zero]
  rw [finSum_ext K.field.toRing _ _ hterm, finSum_add]
  have hm_lt : m < M := Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right N (m + 2))
  rw [finSum_single K.field.toRing _ ⟨m, hm_lt⟩ (fun j hj => if_neg (fun h => hj (Fin.ext h)))]
  simp only [ite_true]
  cases m with
  | zero =>
    rw [finSum_zero K.field.toRing _ (fun j => if_neg (Nat.succ_ne_zero j.val)), ring_add_zero]
  | succ m =>
    have hm_lt' : m < M := Nat.lt_trans (Nat.lt_succ_self m) hm_lt
    rw [finSum_single K.field.toRing _ ⟨m, hm_lt'⟩
      (fun j hj => if_neg (fun h => hj (Fin.ext (Nat.succ.inj h))))]
    simp only [ite_true]

private theorem coeff_pow_mul_1 {K : DiffField 1} (D : DiffOpAlgebra K)
    (Q : D.alg.Carrier) (d : Nat)
    (hQd : ∀ m, d < m → D.coeff Q (fun _ => m) = K.field.toRing.zero) (k : Nat) :
    D.coeff (D.alg.mul (D.alg.pow (D.gen ⟨0, by omega⟩) k) Q) (fun _ => k + d) =
      D.coeff Q (fun _ => d) ∧
    (∀ m, k + d < m →
      D.coeff (D.alg.mul (D.alg.pow (D.gen ⟨0, by omega⟩) k) Q) (fun _ => m) =
        K.field.toRing.zero) := by
  induction k with
  | zero =>
    rw [Ring.pow, D.alg.one_mul, Nat.zero_add]
    exact ⟨rfl, hQd⟩
  | succ k ih =>
    rcases ih with ⟨ih_lead, ih_above⟩
    rw [Ring.pow, D.alg.mul_assoc]
    constructor
    · rw [Nat.succ_add, coeff_mul_gen0_1]
      dsimp only
      rw [ih_above (k + d + 1) (Nat.lt_succ_self _), deriv_zero, K.field.toRing.zero_add, ih_lead]
    · intro m hm
      cases m with
      | zero => omega
      | succ m =>
        rw [coeff_mul_gen0_1]
        dsimp only
        rw [ih_above (m + 1) (by omega), ih_above m (by omega), deriv_zero, K.field.toRing.zero_add]

private theorem left_euclidean_1 (K : DiffField 1) (D : DiffOpAlgebra K)
    (P Q : D.alg.Carrier) (hQ : Q ≠ D.alg.zero) :
    ∃ A R : D.alg.Carrier,
      P = D.alg.add (D.alg.mul A Q) R ∧
      (R = D.alg.zero ∨
        ∃ d : Nat, D.coeff Q (fun _ => d) ≠ K.field.toRing.zero ∧
          ∀ m : Nat, d ≤ m → D.coeff R (fun _ => m) = K.field.toRing.zero) := by
  have hex_deg : ∀ X : D.alg.Carrier, X ≠ D.alg.zero →
      ∃ d : Nat, D.coeff X (fun _ => d) ≠ K.field.toRing.zero ∧
        ∀ m : Nat, d < m → D.coeff X (fun _ => m) = K.field.toRing.zero := by
    intro X hX
    rcases D.coeff_fin_supp X with ⟨N, hN⟩
    have haux : ∀ k : Nat, (∀ m, k ≤ m → D.coeff X (fun _ => m) = K.field.toRing.zero) →
        ∃ d : Nat, D.coeff X (fun _ => d) ≠ K.field.toRing.zero ∧
          ∀ m : Nat, d < m → D.coeff X (fun _ => m) = K.field.toRing.zero := by
      intro k
      induction k with
      | zero =>
        intro h0
        exfalso; apply hX; apply D.coeff_eq_zero
        intro α; rw [fin1_eq_const α]; exact h0 _ (Nat.zero_le _)
      | succ k ihk =>
        intro hk
        by_cases hck : D.coeff X (fun _ => k) = K.field.toRing.zero
        · exact ihk (fun m hm => by
            by_cases heq : m = k
            · subst heq; exact hck
            · exact hk m (by omega))
        · exact ⟨k, hck, fun m hm => hk m hm⟩
    exact haux N (fun m hm => hN (fun _ => m) ⟨⟨0, by omega⟩, hm⟩)
  rcases hex_deg Q hQ with ⟨d, hQd_ne, hQd_above⟩
  have hdiv : ∀ n : Nat, ∀ P : D.alg.Carrier,
      (∀ m, n ≤ m → D.coeff P (fun _ => m) = K.field.toRing.zero) →
      ∃ A R : D.alg.Carrier,
        P = D.alg.add (D.alg.mul A Q) R ∧
        (∀ m : Nat, d ≤ m → D.coeff R (fun _ => m) = K.field.toRing.zero) := by
    intro n
    induction n with
    | zero =>
      intro P hP
      refine ⟨D.alg.zero, P, by rw [ring_zero_mul, D.alg.zero_add], fun m _ => hP m (Nat.zero_le m)⟩
    | succ n ihn =>
      intro P hP
      by_cases hlt : n < d
      · refine ⟨D.alg.zero, P, by rw [ring_zero_mul, D.alg.zero_add],
          fun m hm => hP m (by omega)⟩
      · let k := n - d
        have hkd : k + d = n := by omega
        let c := K.field.toRing.mul (D.coeff P (fun _ => n)) (K.field.inv (D.coeff Q (fun _ => d)))
        let term := D.alg.mul (D.embed c) (D.alg.pow (D.gen ⟨0, by omega⟩) k)
        let P' := D.alg.sub P (D.alg.mul term Q)
        have hP'_above : ∀ m, n ≤ m → D.coeff P' (fun _ => m) = K.field.toRing.zero := by
          intro m hm
          rcases coeff_pow_mul_1 D Q d hQd_above k with ⟨hlead, habove⟩
          simp only [P', term]
          rw [coeff_sub, D.alg.mul_assoc, D.coeff_smul]
          by_cases hmn : m = n
          · subst hmn
            have hlead' : D.coeff (D.alg.mul (D.alg.pow (D.gen ⟨0, by omega⟩) k) Q) (fun _ => m) =
                D.coeff Q (fun _ => d) := by rw [← hkd]; exact hlead
            rw [hlead']
            simp only [c]
            rw [K.field.toRing.mul_assoc, field_inv_mul_cancel K.field hQd_ne,
              K.field.toRing.mul_one, ring_sub_self]
          · rw [hP m (by omega), habove m (by omega), ring_mul_zero, ring_sub_self]
        rcases ihn P' hP'_above with ⟨A', R, hPR, hR⟩
        refine ⟨D.alg.add term A', R, ?_, hR⟩
        rw [D.alg.right_distrib, D.alg.add_assoc, ← hPR]
        simp only [P']
        rw [D.alg.add_comm, ring_sub_add_cancel]
  rcases D.coeff_fin_supp P with ⟨NP, hNP⟩
  rcases hdiv NP P (fun m hm => hNP (fun _ => m) ⟨⟨0, by omega⟩, hm⟩) with ⟨A, R, hPR, hR⟩
  exact ⟨A, R, hPR, Or.inr ⟨d, hQd_ne, hR⟩⟩

private theorem left_pid_1 (K : DiffField 1) (D : DiffOpAlgebra K) (I : LeftIdeal D.alg) :
    I.IsPrincipal := by
  by_cases hall : ∀ P, I.mem P → P = D.alg.zero
  · refine ⟨D.alg.zero, fun P => ⟨fun hP => ⟨D.alg.zero, by rw [hall P hP, ring_mul_zero]⟩, ?_⟩⟩
    rintro ⟨A, rfl⟩; rw [ring_mul_zero]; exact I.zero_mem
  · have hex_nz : ∃ P, I.mem P ∧ P ≠ D.alg.zero := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro P hP
      apply Classical.byContradiction
      intro hne
      exact hno ⟨P, hP, hne⟩
    have hex_deg : ∃ d : Nat, ∃ L : D.alg.Carrier, I.mem L ∧
        D.coeff L (fun _ => d) ≠ K.field.toRing.zero ∧
        ∀ m, d < m → D.coeff L (fun _ => m) = K.field.toRing.zero := by
      rcases hex_nz with ⟨P, hPm, hPne⟩
      rcases D.coeff_fin_supp P with ⟨N, hN⟩
      have haux : ∀ k : Nat, (∀ m, k ≤ m → D.coeff P (fun _ => m) = K.field.toRing.zero) →
          ∃ d : Nat, D.coeff P (fun _ => d) ≠ K.field.toRing.zero ∧
            ∀ m, d < m → D.coeff P (fun _ => m) = K.field.toRing.zero := by
        intro k
        induction k with
        | zero =>
          intro h0; exfalso; apply hPne; apply D.coeff_eq_zero
          intro α; rw [fin1_eq_const α]; exact h0 _ (Nat.zero_le _)
        | succ k ihk =>
          intro hk
          by_cases hck : D.coeff P (fun _ => k) = K.field.toRing.zero
          · exact ihk (fun m hm => by
              by_cases heq : m = k
              · subst heq; exact hck
              · exact hk m (by omega))
          · exact ⟨k, hck, fun m hm => hk m hm⟩
      rcases haux N (fun m hm => hN (fun _ => m) ⟨⟨0, by omega⟩, hm⟩) with ⟨d, h1, h2⟩
      exact ⟨d, P, hPm, h1, h2⟩
    have hmin : ∀ k : Nat,
        (∃ L : D.alg.Carrier, I.mem L ∧ D.coeff L (fun _ => k) ≠ K.field.toRing.zero ∧
          ∀ m, k < m → D.coeff L (fun _ => m) = K.field.toRing.zero) →
        ∃ d : Nat, (∃ L : D.alg.Carrier, I.mem L ∧ D.coeff L (fun _ => d) ≠ K.field.toRing.zero ∧
          ∀ m, d < m → D.coeff L (fun _ => m) = K.field.toRing.zero) ∧
          ∀ d' < d, ¬ ∃ L : D.alg.Carrier, I.mem L ∧ D.coeff L (fun _ => d') ≠ K.field.toRing.zero ∧
            ∀ m, d' < m → D.coeff L (fun _ => m) = K.field.toRing.zero := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hsm : ∃ d' < k, ∃ L : D.alg.Carrier, I.mem L ∧
            D.coeff L (fun _ => d') ≠ K.field.toRing.zero ∧
            ∀ m, d' < m → D.coeff L (fun _ => m) = K.field.toRing.zero
        · rcases hsm with ⟨d', hd'lt, hd'⟩
          exact ih d' hd'lt hd'
        · refine ⟨k, hk, fun d' hd'lt h => hsm ⟨d', hd'lt, h⟩⟩
    rcases hex_deg with ⟨k0, hk0⟩
    rcases hmin k0 hk0 with ⟨d, ⟨L, hLm, hLd_ne, hLd_above⟩, hminimal⟩
    have hLne : L ≠ D.alg.zero := fun hz => hLd_ne (by rw [hz, coeff_zero])
    refine ⟨L, fun P => ⟨?_, ?_⟩⟩
    · intro hPm
      rcases left_euclidean_1 K D P L hLne with ⟨A, R, hPR, hRcase⟩
      rcases hRcase with rfl | ⟨dQ, hdQ_ne, hRabove⟩
      · exact ⟨A, by rw [hPR, ring_add_zero]⟩
      · by_cases hRz : R = D.alg.zero
        · exact ⟨A, by rw [hPR, hRz, ring_add_zero]⟩
        · exfalso
          have hRm : I.mem R := by
            have hReq : R = D.alg.sub P (D.alg.mul A L) := by
              rw [hPR, D.alg.add_comm, ring_add_sub_cancel]
            rw [hReq]; exact I.add_mem hPm (I.neg_mem (I.mul_left_mem A hLm))
          have hdQ_le : dQ ≤ d := by
            apply Classical.byContradiction
            intro hgt; exact hdQ_ne (hLd_above dQ (Nat.lt_of_not_le hgt))
          have haux : ∀ k : Nat, (∀ m, k ≤ m → D.coeff R (fun _ => m) = K.field.toRing.zero) →
              ∃ d' : Nat, d' < k ∧ D.coeff R (fun _ => d') ≠ K.field.toRing.zero ∧
                ∀ m, d' < m → D.coeff R (fun _ => m) = K.field.toRing.zero := by
            intro k
            induction k with
            | zero =>
              intro h0; exfalso; apply hRz; apply D.coeff_eq_zero
              intro α; rw [fin1_eq_const α]; exact h0 _ (Nat.zero_le _)
            | succ k ihk =>
              intro hk
              by_cases hck : D.coeff R (fun _ => k) = K.field.toRing.zero
              · rcases ihk (fun m hm => by
                  by_cases heq : m = k
                  · subst heq; exact hck
                  · exact hk m (by omega)) with ⟨d', hd'lt, h1, h2⟩
                exact ⟨d', Nat.lt_succ_of_lt hd'lt, h1, h2⟩
              · exact ⟨k, Nat.lt_succ_self k, hck, fun m hm => hk m hm⟩
          rcases haux dQ hRabove with ⟨d', hd'lt, h1, h2⟩
          exact hminimal d' (Nat.lt_of_lt_of_le hd'lt hdQ_le) ⟨R, hRm, h1, h2⟩
    · rintro ⟨A, rfl⟩
      exact I.mul_left_mem A hLm

/-! ### Section 7: Structural Breakdown for `n ≥ 2` (Part 4) -/

private theorem coeff_mul_gen_right {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) (i : Fin n) (β : Fin n → Nat) :
    D.coeff (D.alg.mul P (D.gen i)) β =
      if β i = 0 then K.field.toRing.zero else D.coeff P (miSubUnit β i) := by
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  let M := max N (β i + 1)
  have hM : ∀ α : Fin n → Nat, (∃ j, M ≤ α j) → D.coeff P α = K.field.toRing.zero :=
    fun α ⟨j, hj⟩ => hN α ⟨j, Nat.le_trans (Nat.le_max_left _ _) hj⟩
  have hP := pbw_expand D P M hM
  conv => lhs; rw [hP, miBoxSum_mul_right]
  rw [coeff_miBoxSum]
  by_cases h0 : β i = 0
  · rw [if_pos h0]
    apply miBoxSum_zero
    intro α _
    rw [D.alg.mul_assoc, ← diffMonomial_unit D i, diffMonomial_mul, D.coeff_smul]
    have hne : miAdd α (miUnit i) ≠ β := by
      intro heq
      have hi := congrFun heq i
      simp only [miAdd, miUnit, ite_true] at hi
      omega
    rw [D.coeff_monomial_ne _ _ hne, ring_mul_zero]
  · rw [if_neg h0]
    by_cases hsub : ∀ j, miSubUnit β i j < M
    · rw [miBoxSum_single K.field.toRing n M _ (miSubUnit β i) hsub]
      · rw [D.alg.mul_assoc, ← diffMonomial_unit D i, diffMonomial_mul, D.coeff_smul]
        have heq : miAdd (miSubUnit β i) (miUnit i) = β := by
          funext j; simp only [miAdd, miSubUnit, miUnit]
          by_cases hji : j = i
          · subst hji; simp only [ite_true]; omega
          · simp [hji]
        rw [heq, D.coeff_monomial_self, K.field.toRing.mul_one]
      · intro α _ hne
        rw [D.alg.mul_assoc, ← diffMonomial_unit D i, diffMonomial_mul, D.coeff_smul]
        have hne' : miAdd α (miUnit i) ≠ β := by
          intro heq
          apply hne
          funext j
          have hj := congrFun heq j
          simp only [miAdd, miUnit, miSubUnit] at hj ⊢
          by_cases hji : j = i
          · subst hji; simp only [ite_true] at hj ⊢; omega
          · simp only [if_neg hji, Nat.add_zero] at hj ⊢; exact hj
        rw [D.coeff_monomial_ne _ _ hne', ring_mul_zero]
    · have hex : ∃ j : Fin n, M ≤ miSubUnit β i j := by
        apply Classical.byContradiction
        intro hno
        apply hsub
        intro j
        apply Classical.byContradiction
        intro hnotlt
        exact hno ⟨j, Nat.le_of_not_lt hnotlt⟩
      rw [hM (miSubUnit β i) hex]
      apply miBoxSum_zero
      intro α hα
      rw [D.alg.mul_assoc, ← diffMonomial_unit D i, diffMonomial_mul, D.coeff_smul]
      have hne' : miAdd α (miUnit i) ≠ β := by
        intro heq
        rcases hex with ⟨j, hj⟩
        have hαj := hα j
        have heqj := congrFun heq j
        simp only [miAdd, miUnit] at heqj
        simp only [miSubUnit] at hj
        by_cases hji : j = i
        · subst hji; simp only [ite_true] at heqj hj; omega
        · simp only [if_neg hji, Nat.add_zero] at heqj hj; omega
      rw [D.coeff_monomial_ne _ _ hne', ring_mul_zero]

private theorem coeff_mul_gen_left {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (i : Fin n) (Q : D.alg.Carrier) (β : Fin n → Nat) :
    D.coeff (D.alg.mul (D.gen i) Q) β =
      K.field.toRing.add
        ((K.deriv i).toFun (D.coeff Q β))
        (if β i = 0 then K.field.toRing.zero else D.coeff Q (miSubUnit β i)) := by
  rcases D.coeff_fin_supp Q with ⟨N, hN⟩
  let M := max N (β i + 2)
  have hM : ∀ α : Fin n → Nat, (∃ j, M ≤ α j) → D.coeff Q α = K.field.toRing.zero :=
    fun α ⟨j, hj⟩ => hN α ⟨j, Nat.le_trans (Nat.le_max_left _ _) hj⟩
  have hQ := pbw_expand D Q M hM
  have hcomm : ∀ f α,
      D.alg.mul (D.gen i) (D.alg.mul (D.embed f) (diffMonomial D.alg D.gen α)) =
        D.alg.add
          (D.alg.mul (D.embed ((K.deriv i).toFun f)) (diffMonomial D.alg D.gen α))
          (D.alg.mul (D.embed f) (diffMonomial D.alg D.gen (miAdd α (miUnit i)))) := by
    intro f α
    have hc := D.comm_deriv_field i f
    have hc' : D.alg.mul (D.gen i) (D.embed f) =
        D.alg.add (D.embed ((K.deriv i).toFun f)) (D.alg.mul (D.embed f) (D.gen i)) := by
      have h2 := congrArg (fun u => D.alg.add u (D.alg.mul (D.embed f) (D.gen i))) hc
      rw [ring_sub_add_cancel] at h2
      exact h2
    have hadd_comm : miAdd (miUnit i) α = miAdd α (miUnit i) := by
      funext j; simp [miAdd, Nat.add_comm]
    rw [← D.alg.mul_assoc, hc', D.alg.right_distrib, D.alg.mul_assoc, ← diffMonomial_unit D i,
      diffMonomial_mul, hadd_comm]
  conv => lhs; rw [hQ, miBoxSum_mul_left]
  rw [coeff_miBoxSum]
  have hsplit : miBoxSum K.field.toRing n M
      (fun α => D.coeff (D.alg.mul (D.gen i)
        (D.alg.mul (D.embed (D.coeff Q α)) (diffMonomial D.alg D.gen α))) β) =
      K.field.toRing.add
        (miBoxSum K.field.toRing n M (fun α =>
          D.coeff (D.alg.mul (D.embed ((K.deriv i).toFun (D.coeff Q α)))
            (diffMonomial D.alg D.gen α)) β))
        (miBoxSum K.field.toRing n M (fun α =>
          D.coeff (D.alg.mul (D.embed (D.coeff Q α))
            (diffMonomial D.alg D.gen (miAdd α (miUnit i)))) β)) := by
    rw [← miBoxSum_add]
    apply miBoxSum_ext
    intro α _
    rw [hcomm, D.coeff_add]
  rw [hsplit]
  congr 1
  · by_cases hβ : ∀ j, β j < M
    · rw [miBoxSum_single K.field.toRing n M _ β hβ]
      · rw [D.coeff_smul, D.coeff_monomial_self, K.field.toRing.mul_one]
      · intro α _ hne
        rw [D.coeff_smul, D.coeff_monomial_ne α β hne, ring_mul_zero]
    · have hex : ∃ j, M ≤ β j := by
        apply Classical.byContradiction
        intro hno; apply hβ; intro j
        apply Classical.byContradiction; intro hlt; exact hno ⟨j, Nat.le_of_not_lt hlt⟩
      rw [hM β hex, deriv_zero]
      apply miBoxSum_zero
      intro α hα
      have hne : α ≠ β := by
        intro heq; rcases hex with ⟨j, hj⟩; have := hα j; rw [heq] at this; omega
      rw [D.coeff_smul, D.coeff_monomial_ne α β hne, ring_mul_zero]
  · by_cases h0 : β i = 0
    · rw [if_pos h0]
      apply miBoxSum_zero
      intro α _
      rw [D.coeff_smul]
      have hne : miAdd α (miUnit i) ≠ β := by
        intro heq; have hi := congrFun heq i; simp only [miAdd, miUnit, ite_true] at hi; omega
      rw [D.coeff_monomial_ne _ _ hne, ring_mul_zero]
    · rw [if_neg h0]
      by_cases hsub : ∀ j, miSubUnit β i j < M
      · rw [miBoxSum_single K.field.toRing n M _ (miSubUnit β i) hsub]
        · rw [D.coeff_smul]
          have heq : miAdd (miSubUnit β i) (miUnit i) = β := by
            funext j; simp only [miAdd, miSubUnit, miUnit]
            by_cases hji : j = i
            · subst hji; simp only [ite_true]; omega
            · simp [hji]
          rw [heq, D.coeff_monomial_self, K.field.toRing.mul_one]
        · intro α _ hne
          rw [D.coeff_smul]
          have hne' : miAdd α (miUnit i) ≠ β := by
            intro heq; apply hne; funext j
            have hj := congrFun heq j
            simp only [miAdd, miUnit, miSubUnit] at hj ⊢
            by_cases hji : j = i
            · subst hji; simp only [ite_true] at hj ⊢; omega
            · simp only [if_neg hji, Nat.add_zero] at hj ⊢; exact hj
          rw [D.coeff_monomial_ne _ _ hne', ring_mul_zero]
      · have hex : ∃ j, M ≤ miSubUnit β i j := by
          apply Classical.byContradiction
          intro hno; apply hsub; intro j
          apply Classical.byContradiction; intro hlt; exact hno ⟨j, Nat.le_of_not_lt hlt⟩
        rw [hM (miSubUnit β i) hex]
        apply miBoxSum_zero
        intro α hα
        rw [D.coeff_smul]
        have hne' : miAdd α (miUnit i) ≠ β := by
          intro heq; rcases hex with ⟨j, hj⟩
          have hαj := hα j; have heqj := congrFun heq j
          simp only [miAdd, miUnit] at heqj; simp only [miSubUnit] at hj
          by_cases hji : j = i
          · subst hji; simp only [ite_true] at heqj hj; omega
          · simp only [if_neg hji, Nat.add_zero] at heqj hj; omega
        rw [D.coeff_monomial_ne _ _ hne', ring_mul_zero]

/-- Strict lexicographic order on `Fin n → Nat`. -/
private def miLexLt : {n : Nat} → (Fin n → Nat) → (Fin n → Nat) → Prop
  | 0, _, _ => False
  | n + 1, α, β =>
    α (Fin.last n) < β (Fin.last n) ∨
      (α (Fin.last n) = β (Fin.last n) ∧ miLexLt (miInit α) (miInit β))

private theorem miLexLt_irrefl {n : Nat} (α : Fin n → Nat) : ¬ miLexLt α α := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro (h | ⟨_, h⟩)
    · exact Nat.lt_irrefl _ h
    · exact ih (miInit α) h

private theorem miLexLt_trans {n : Nat} {α β γ : Fin n → Nat}
    (h1 : miLexLt α β) (h2 : miLexLt β γ) : miLexLt α γ := by
  induction n with
  | zero => exact h1
  | succ n ih =>
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, ih h1 h2⟩

private theorem miLexLt_trichotomy {n : Nat} (α β : Fin n → Nat) :
    miLexLt α β ∨ α = β ∨ miLexLt β α := by
  induction n with
  | zero => exact Or.inr (Or.inl (funext (fun i => Fin.elim0 i)))
  | succ n ih =>
    by_cases hlt : α (Fin.last n) < β (Fin.last n)
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : β (Fin.last n) < α (Fin.last n)
      · exact Or.inr (Or.inr (Or.inl hgt))
      · have heq : α (Fin.last n) = β (Fin.last n) := by omega
        rcases ih (miInit α) (miInit β) with h1 | h2 | h3
        · exact Or.inl (Or.inr ⟨heq, h1⟩)
        · refine Or.inr (Or.inl ?_)
          rw [← miSnoc_init_last α, ← miSnoc_init_last β, h2, heq]
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))

private theorem miLexLt_add_left {n : Nat} {α β : Fin n → Nat} (γ : Fin n → Nat)
    (h : miLexLt α β) : miLexLt (miAdd γ α) (miAdd γ β) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rcases h with hlt | ⟨heq, hlt⟩
    · exact Or.inl (Nat.add_lt_add_left hlt _)
    · exact Or.inr ⟨congrArg (γ (Fin.last n) + ·) heq, ih (miInit γ) hlt⟩

private def miGrLexLt {n : Nat} (α β : Fin n → Nat) : Prop :=
  natFinSum α < natFinSum β ∨ (natFinSum α = natFinSum β ∧ miLexLt α β)

private theorem natFinSum_add {n : Nat} (α β : Fin n → Nat) :
    natFinSum (miAdd α β) = natFinSum α + natFinSum β := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natFinSum, miAdd]
    have hih : natFinSum (fun i => α i.castSucc + β i.castSucc) =
        natFinSum (fun i => α i.castSucc) + natFinSum (fun i => β i.castSucc) :=
      ih (miInit α) (miInit β)
    rw [hih]; omega

private theorem miGrLexLt_irrefl {n : Nat} (α : Fin n → Nat) : ¬ miGrLexLt α α := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact miLexLt_irrefl α h

private theorem miGrLexLt_trans {n : Nat} {α β γ : Fin n → Nat}
    (h1 : miGrLexLt α β) (h2 : miGrLexLt β γ) : miGrLexLt α γ := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, miLexLt_trans h1 h2⟩

private theorem miGrLexLt_trichotomy {n : Nat} (α β : Fin n → Nat) :
    miGrLexLt α β ∨ α = β ∨ miGrLexLt β α := by
  by_cases hlt : natFinSum α < natFinSum β
  · exact Or.inl (Or.inl hlt)
  · by_cases hgt : natFinSum β < natFinSum α
    · exact Or.inr (Or.inr (Or.inl hgt))
    · have heq : natFinSum α = natFinSum β := by omega
      rcases miLexLt_trichotomy α β with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))

private theorem miGrLexLt_add_left {n : Nat} {α β : Fin n → Nat} (γ : Fin n → Nat)
    (h : miGrLexLt α β) : miGrLexLt (miAdd γ α) (miAdd γ β) := by
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (by rw [natFinSum_add, natFinSum_add]; omega)
  · exact Or.inr ⟨by rw [natFinSum_add, natFinSum_add, heq], miLexLt_add_left γ hlt⟩

private theorem miGrLexLt_add_right {n : Nat} {α β : Fin n → Nat} (γ : Fin n → Nat)
    (h : miGrLexLt α β) : miGrLexLt (miAdd α γ) (miAdd β γ) := by
  have h1 : miAdd α γ = miAdd γ α := funext (fun i => Nat.add_comm _ _)
  have h2 : miAdd β γ = miAdd γ β := funext (fun i => Nat.add_comm _ _)
  rw [h1, h2]; exact miGrLexLt_add_left γ h

private theorem coeff_mono_mul_lead {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (α : Fin n → Nat) (Q : D.alg.Carrier) (β : Fin n → Nat)
    (hQmax : ∀ γ, miGrLexLt β γ → D.coeff Q γ = K.field.toRing.zero) :
    D.coeff (D.alg.mul (diffMonomial D.alg D.gen α) Q) (miAdd α β) = D.coeff Q β ∧
    (∀ δ, miGrLexLt (miAdd α β) δ →
      D.coeff (D.alg.mul (diffMonomial D.alg D.gen α) Q) δ = K.field.toRing.zero) := by
  have hstep : ∀ (i : Fin n) (R : D.alg.Carrier) (μ : Fin n → Nat),
      (∀ γ, miGrLexLt μ γ → D.coeff R γ = K.field.toRing.zero) →
      D.coeff (D.alg.mul (D.gen i) R) (miAdd (miUnit i) μ) = D.coeff R μ ∧
      (∀ δ, miGrLexLt (miAdd (miUnit i) μ) δ →
        D.coeff (D.alg.mul (D.gen i) R) δ = K.field.toRing.zero) := by
    intro i R μ hRmax
    have hμ_lt : miGrLexLt μ (miAdd (miUnit i) μ) := by
      left
      rw [natFinSum_add]
      have hu : natFinSum (miUnit i) = 1 := by
        have h1 := natFinSum_subUnit (miUnit i) i (by simp [miUnit])
        have h0 : miSubUnit (miUnit i) i = miZero n := by
          funext j; simp only [miSubUnit, miUnit, miZero]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [h0, (natFinSum_eq_zero_iff (miZero n)).mpr rfl] at h1
        exact h1.symm
      rw [hu]; omega
    constructor
    · rw [coeff_mul_gen_left, hRmax _ hμ_lt, deriv_zero, K.field.toRing.zero_add]
      have hne0 : miAdd (miUnit i) μ i ≠ 0 := by simp [miAdd, miUnit]
      have hsub : miSubUnit (miAdd (miUnit i) μ) i = μ := by
        funext j; simp only [miSubUnit, miAdd, miUnit]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [if_neg hne0, hsub]
    · intro δ hδ
      rw [coeff_mul_gen_left, hRmax δ (miGrLexLt_trans hμ_lt hδ), deriv_zero,
        K.field.toRing.zero_add]
      by_cases h0 : δ i = 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        apply hRmax
        have hadd_sub : miAdd (miUnit i) (miSubUnit δ i) = δ := by
          funext j; simp only [miAdd, miUnit, miSubUnit]
          by_cases hji : j = i
          · subst hji; simp only [ite_true]; omega
          · simp [hji]
        rcases miGrLexLt_trichotomy μ (miSubUnit δ i) with hlt | heq | hgt
        · exact hlt
        · exfalso; rw [heq, hadd_sub] at hδ; exact miGrLexLt_irrefl δ hδ
        · exfalso
          have h1 := miGrLexLt_add_left (miUnit i) hgt
          rw [hadd_sub] at h1
          exact miGrLexLt_irrefl δ (miGrLexLt_trans h1 hδ)
  have hgen : ∀ (d : Nat) (α : Fin n → Nat), natFinSum α = d →
      D.coeff (D.alg.mul (diffMonomial D.alg D.gen α) Q) (miAdd α β) = D.coeff Q β ∧
      (∀ δ, miGrLexLt (miAdd α β) δ →
        D.coeff (D.alg.mul (diffMonomial D.alg D.gen α) Q) δ = K.field.toRing.zero) := by
    intro d
    induction d with
    | zero =>
      intro α h0
      rw [(natFinSum_eq_zero_iff α).mp h0, diffMonomial_zero, D.alg.one_mul]
      have hadd0 : miAdd (miZero n) β = β := funext (fun j => Nat.zero_add _)
      rw [hadd0]
      exact ⟨rfl, hQmax⟩
    | succ d ihd =>
      intro α hdeg
      have hex_i : ∃ i : Fin n, 0 < α i := by
        apply Classical.byContradiction
        intro hno
        have h0 : α = miZero n := by
          funext j; apply Classical.byContradiction; intro hj; exact hno ⟨j, Nat.pos_of_ne_zero hj⟩
        have := (natFinSum_eq_zero_iff α).mpr h0; omega
      rcases hex_i with ⟨i, hi⟩
      let α' := miSubUnit α i
      have hα_split : α = miAdd (miUnit i) α' := by
        funext j; simp only [miAdd, miUnit, α', miSubUnit]
        by_cases hji : j = i
        · subst hji; simp only [ite_true]; omega
        · simp [hji]
      have hα'_deg : natFinSum α' = d := by
        have h1 := natFinSum_subUnit α i hi; dsimp only [α']; omega
      rcases ihd α' hα'_deg with ⟨ih_lead, ih_above⟩
      have hadd_assoc : miAdd α β = miAdd (miUnit i) (miAdd α' β) := by
        rw [hα_split]; funext j; simp [miAdd, Nat.add_assoc]
      have hmono_split : diffMonomial D.alg D.gen α =
          D.alg.mul (D.gen i) (diffMonomial D.alg D.gen α') := by
        rw [hα_split, ← diffMonomial_mul, diffMonomial_unit]
      rw [hmono_split, D.alg.mul_assoc, hadd_assoc]
      rcases hstep i (D.alg.mul (diffMonomial D.alg D.gen α') Q) (miAdd α' β) ih_above with ⟨h1, h2⟩
      exact ⟨h1.trans ih_lead, h2⟩
  exact hgen (natFinSum α) α rfl

private theorem miGrLexLt_snoc {m : Nat} {α β : Fin m → Nat} (B : Nat) (h : miGrLexLt α β) :
    miGrLexLt (miSnoc α B) (miSnoc β B) := by
  have hsum : ∀ γ : Fin m → Nat, natFinSum (miSnoc γ B) = natFinSum γ + B := by
    intro γ
    simp only [natFinSum, miSnoc_last]
    have heq : (fun i : Fin m => miSnoc γ B i.castSucc) = γ := funext (fun i => miSnoc_castSucc γ B i)
    rw [heq]
  have hinit : ∀ γ : Fin m → Nat, miInit (miSnoc γ B) = γ :=
    fun γ => funext (fun i => miSnoc_castSucc γ B i)
  rcases h with hdeg | ⟨hdeg, hlex⟩
  · left; rw [hsum, hsum]; omega
  · right
    refine ⟨by rw [hsum, hsum, hdeg], ?_⟩
    right
    rw [miSnoc_last, miSnoc_last, hinit, hinit]
    exact ⟨rfl, hlex⟩

private theorem exists_grlex_max {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P : D.alg.Carrier) (hP : P ≠ D.alg.zero) :
    ∃ α : Fin n → Nat, D.coeff P α ≠ K.field.toRing.zero ∧
      ∀ γ : Fin n → Nat, miGrLexLt α γ → D.coeff P γ = K.field.toRing.zero := by
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  -- Find maximum over the finite box `[0, N)^n` by induction on `n`
  have hbox_max : ∀ (m : Nat) (f : (Fin m → Nat) → Prop),
      (∃ α : Fin m → Nat, (∀ i, α i < N) ∧ f α) →
      ∃ α : Fin m → Nat, (∀ i, α i < N) ∧ f α ∧
        ∀ β : Fin m → Nat, (∀ i, β i < N) → f β → β = α ∨ miGrLexLt β α := by
    intro m
    induction m with
    | zero =>
      intro f ⟨α, _, hf⟩
      refine ⟨α, fun i => Fin.elim0 i, hf, fun β _ _ => Or.inl (funext fun i => Fin.elim0 i)⟩
    | succ m ihm =>
      intro f ⟨α0, hα0, hf0⟩
      -- Induct on upper bound `B` for the last coordinate `α (Fin.last m) < B`
      have hlast : ∀ B : Nat,
          (∃ α : Fin (m + 1) → Nat, (∀ i : Fin m, α i.castSucc < N) ∧ α (Fin.last m) < B ∧ f α) →
          ∃ α : Fin (m + 1) → Nat, (∀ i : Fin m, α i.castSucc < N) ∧ α (Fin.last m) < B ∧ f α ∧
            ∀ β : Fin (m + 1) → Nat, (∀ i : Fin m, β i.castSucc < N) → β (Fin.last m) < B → f β →
              β = α ∨ miGrLexLt β α := by
        intro B
        induction B with
        | zero => rintro ⟨_, _, hlt, _⟩; omega
        | succ B ihB =>
          intro hexB
          by_cases htop : ∃ γ : Fin m → Nat, (∀ i, γ i < N) ∧ f (miSnoc γ B)
          · rcases ihm (fun γ => f (miSnoc γ B)) htop with ⟨γmax, hγlt, hγf, hγmax⟩
            let α1 := miSnoc γmax B
            have hα1_init : ∀ i : Fin m, α1 i.castSucc < N := fun i => by
              simpa [α1, miSnoc_castSucc] using hγlt i
            have hα1_last : α1 (Fin.last m) = B := by simp [α1, miSnoc_last]
            by_cases hbelow : ∃ α : Fin (m + 1) → Nat,
                (∀ i : Fin m, α i.castSucc < N) ∧ α (Fin.last m) < B ∧ f α
            · rcases ihB hbelow with ⟨α2, hα2_init, hα2_last, hα2_f, hα2_max⟩
              rcases miGrLexLt_trichotomy α1 α2 with h12 | heq | h21
              · refine ⟨α2, hα2_init, Nat.lt_succ_of_lt hα2_last, hα2_f, fun β hβi hβl hβf => ?_⟩
                by_cases hbl : β (Fin.last m) < B
                · exact hα2_max β hβi hbl hβf
                · have hbeq : β (Fin.last m) = B := by omega
                  have hβs : miSnoc (miInit β) B = β := by rw [← hbeq, miSnoc_init_last]
                  rcases hγmax (miInit β) hβi (hβs.symm ▸ hβf) with heqi | hlti
                  · right
                    have hβ1 : β = α1 := by rw [← hβs, heqi]
                    rw [hβ1]; exact h12
                  · right
                    have hβ1 : miGrLexLt β α1 := by
                      rw [← hβs]; exact miGrLexLt_snoc B hlti
                    exact miGrLexLt_trans hβ1 h12
              · have hlast_eq := congrFun heq (Fin.last m); rw [hα1_last] at hlast_eq; omega
              · refine ⟨α1, hα1_init, by rw [hα1_last]; exact Nat.lt_succ_self B, hγf, fun β hβi hβl hβf => ?_⟩
                by_cases hbl : β (Fin.last m) < B
                · rcases hα2_max β hβi hbl hβf with rfl | hlt2
                  · exact Or.inr h21
                  · exact Or.inr (miGrLexLt_trans hlt2 h21)
                · have hbeq : β (Fin.last m) = B := by omega
                  have hβs : miSnoc (miInit β) B = β := by rw [← hbeq, miSnoc_init_last]
                  rcases hγmax (miInit β) hβi (hβs.symm ▸ hβf) with heqi | hlti
                  · left; rw [← hβs, heqi]
                  · right
                    rw [← hβs]; exact miGrLexLt_snoc B hlti
            · refine ⟨α1, hα1_init, by rw [hα1_last]; exact Nat.lt_succ_self B, hγf, fun β hβi hβl hβf => ?_⟩
              by_cases hbl : β (Fin.last m) < B
              · exfalso; exact hbelow ⟨β, hβi, hbl, hβf⟩
              · have hbeq : β (Fin.last m) = B := by omega
                have hβs : miSnoc (miInit β) B = β := by rw [← hbeq, miSnoc_init_last]
                rcases hγmax (miInit β) hβi (hβs.symm ▸ hβf) with heqi | hlti
                · left; rw [← hβs, heqi]
                · right
                  rw [← hβs]; exact miGrLexLt_snoc B hlti
          · have hbelow : ∃ α : Fin (m + 1) → Nat,
                (∀ i : Fin m, α i.castSucc < N) ∧ α (Fin.last m) < B ∧ f α := by
              rcases hexB with ⟨α, hαi, hαl, hαf⟩
              by_cases hbl : α (Fin.last m) < B
              · exact ⟨α, hαi, hbl, hαf⟩
              · exfalso
                have hbeq : α (Fin.last m) = B := by omega
                have hαs : miSnoc (miInit α) B = α := by rw [← hbeq, miSnoc_init_last]
                exact htop ⟨miInit α, hαi, hαs.symm ▸ hαf⟩
            rcases ihB hbelow with ⟨α, hαi, hαl, hαf, hαmax⟩
            refine ⟨α, hαi, Nat.lt_succ_of_lt hαl, hαf, fun β hβi hβl hβf => ?_⟩
            by_cases hbl : β (Fin.last m) < B
            · exact hαmax β hβi hbl hβf
            · exfalso
              have hbeq : β (Fin.last m) = B := by omega
              have hβs : miSnoc (miInit β) B = β := by rw [← hbeq, miSnoc_init_last]
              exact htop ⟨miInit β, hβi, hβs.symm ▸ hβf⟩
      rcases hlast N ⟨α0, fun i => hα0 i.castSucc, hα0 (Fin.last m), hf0⟩ with ⟨α, hαi, hαl, hαf, hαmax⟩
      refine ⟨α, fun i => Fin.lastCases hαl hαi i, hαf,
        fun β hβ hβf => hαmax β (fun i => hβ i.castSucc) (hβ (Fin.last m)) hβf⟩
  have hex_nz : ∃ α : Fin n → Nat, (∀ i, α i < N) ∧ D.coeff P α ≠ K.field.toRing.zero := by
    apply Classical.byContradiction
    intro hno
    apply hP
    apply D.coeff_eq_zero
    intro α
    by_cases hlt : ∀ i, α i < N
    · apply Classical.byContradiction; intro hne; exact hno ⟨α, hlt, hne⟩
    · apply hN α
      apply Classical.byContradiction; intro hno2; apply hlt; intro i
      apply Classical.byContradiction; intro hnotlt; exact hno2 ⟨i, Nat.le_of_not_lt hnotlt⟩
  rcases hbox_max n (fun α => D.coeff P α ≠ K.field.toRing.zero) hex_nz with ⟨α, _, hαne, hαmax⟩
  refine ⟨α, hαne, fun γ hγ => ?_⟩
  by_cases hlt : ∀ i, γ i < N
  · apply Classical.byContradiction
    intro hne
    rcases hαmax γ hlt hne with rfl | hlt'
    · exact miGrLexLt_irrefl γ hγ
    · exact miGrLexLt_irrefl α (miGrLexLt_trans hγ hlt')
  · apply hN γ
    apply Classical.byContradiction; intro hno2; apply hlt; intro i
    apply Classical.byContradiction; intro hnotlt; exact hno2 ⟨i, Nat.le_of_not_lt hnotlt⟩

private theorem coeff_mul_grlex_lead {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)
    (P Q : D.alg.Carrier) (α β : Fin n → Nat)
    (hPmax : ∀ γ, miGrLexLt α γ → D.coeff P γ = K.field.toRing.zero)
    (hQmax : ∀ γ, miGrLexLt β γ → D.coeff Q γ = K.field.toRing.zero) :
    D.coeff (D.alg.mul P Q) (miAdd α β) = K.field.toRing.mul (D.coeff P α) (D.coeff Q β) ∧
    (∀ δ, miGrLexLt (miAdd α β) δ → D.coeff (D.alg.mul P Q) δ = K.field.toRing.zero) := by
  rcases D.coeff_fin_supp P with ⟨N, hN⟩
  let M := max N (natFinSum α + 1)
  have hM : ∀ γ, (∃ i, M ≤ γ i) → D.coeff P γ = K.field.toRing.zero :=
    fun γ ⟨i, hi⟩ => hN γ ⟨i, Nat.le_trans (Nat.le_max_left _ _) hi⟩
  have hαlt : ∀ i, α i < M := by
    intro i
    have hle : ∀ {k : Nat} (f : Fin k → Nat) (j : Fin k), f j ≤ natFinSum f := by
      intro k f j
      induction k with
      | zero => exact Fin.elim0 j
      | succ k ihk =>
        simp only [natFinSum]
        refine Fin.lastCases (Nat.le_add_left _ _) (fun j' => Nat.le_trans (ihk (fun t => f t.castSucc) j') (Nat.le_add_right _ _)) j
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hle α i)) (Nat.le_max_right _ _)
  have hP := pbw_expand D P M hM
  constructor
  · conv => lhs; rw [hP, miBoxSum_mul_right]
    rw [coeff_miBoxSum, miBoxSum_single K.field.toRing n M _ α hαlt]
    · rw [D.alg.mul_assoc, D.coeff_smul, (coeff_mono_mul_lead D α Q β hQmax).1]
    · intro γ _ hne
      rw [D.alg.mul_assoc, D.coeff_smul]
      rcases miGrLexLt_trichotomy γ α with hlt | heq | hgt
      · have hlt2 := miGrLexLt_add_right β hlt
        rw [(coeff_mono_mul_lead D γ Q β hQmax).2 (miAdd α β) hlt2, ring_mul_zero]
      · exfalso; exact hne heq
      · rw [hPmax γ hgt, ring_zero_mul]
  · intro δ hδ
    conv => lhs; rw [hP, miBoxSum_mul_right]
    rw [coeff_miBoxSum]
    apply miBoxSum_zero
    intro γ _
    rw [D.alg.mul_assoc, D.coeff_smul]
    rcases miGrLexLt_trichotomy γ α with hlt | heq | hgt
    · have hlt2 := miGrLexLt_trans (miGrLexLt_add_right β hlt) hδ
      rw [(coeff_mono_mul_lead D γ Q β hQmax).2 δ hlt2, ring_mul_zero]
    · subst heq
      rw [(coeff_mono_mul_lead D γ Q β hQmax).2 δ hδ, ring_mul_zero]
    · rw [hPmax γ hgt, ring_zero_mul]

private theorem part4_breakdown (n : Nat) (hn : 2 ≤ n) (K : DiffField n) (D : DiffOpAlgebra K) :
    let d0 := D.gen ⟨0, by omega⟩
    let d1 := D.gen ⟨1, by omega⟩
    (¬ inTwoGenDerivIdeal hn D D.alg.one) ∧
    (¬ ∃ L : D.alg.Carrier, ∀ P, inTwoGenDerivIdeal hn D P ↔ ∃ A, P = D.alg.mul A L) ∧
    (¬ ∃ Q : D.alg.Carrier, D.alg.one = D.alg.mul Q d0) ∧
    (∀ (N : Nat) (c : Fin N → K.field.toRing.Carrier),
      (∃ Q : D.alg.Carrier,
        finSum D.alg (fun m =>
          D.alg.mul (D.embed (c m)) (D.alg.pow d1 m.val)) =
          D.alg.mul Q d0) →
      ∀ m : Fin N, c m = K.field.toRing.zero) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
  have hnot_one : ¬ inTwoGenDerivIdeal hn D D.alg.one := by
    rintro ⟨A, B, h1⟩
    have hc := congrArg (fun X => D.coeff X (miZero n)) h1
    rw [← diffMonomial_zero D, D.coeff_monomial_self, D.coeff_add, coeff_mul_gen_right,
      coeff_mul_gen_right] at hc
    simp only [miZero, ite_true, K.field.toRing.zero_add] at hc
    exact K.field.zero_ne_one hc.symm
  have hnot_princ : ¬ ∃ L : D.alg.Carrier, ∀ P, inTwoGenDerivIdeal hn D P ↔ ∃ A, P = D.alg.mul A L := by
    rintro ⟨L, hL⟩
    have hd0_in : inTwoGenDerivIdeal hn D (D.gen i0) :=
      ⟨D.alg.one, D.alg.zero, by rw [D.alg.one_mul, ring_zero_mul, ring_add_zero]⟩
    have hd1_in : inTwoGenDerivIdeal hn D (D.gen i1) :=
      ⟨D.alg.zero, D.alg.one, by rw [ring_zero_mul, D.alg.one_mul, D.alg.zero_add]⟩
    rcases (hL (D.gen i0)).mp hd0_in with ⟨A, hA⟩
    rcases (hL (D.gen i1)).mp hd1_in with ⟨B, hB⟩
    have hLin : inTwoGenDerivIdeal hn D L := (hL L).mpr ⟨D.alg.one, (D.alg.one_mul L).symm⟩
    have hLne : L ≠ D.alg.zero := by
      intro hz; rw [hz, ring_mul_zero] at hA
      have hc := congrArg (fun X => D.coeff X (miUnit i0)) hA
      rw [← diffMonomial_unit D i0, D.coeff_monomial_self, coeff_zero] at hc
      exact K.field.zero_ne_one hc.symm
    have hAne : A ≠ D.alg.zero := by
      intro hz; rw [hz, ring_zero_mul] at hA
      have hc := congrArg (fun X => D.coeff X (miUnit i0)) hA
      rw [← diffMonomial_unit D i0, D.coeff_monomial_self, coeff_zero] at hc
      exact K.field.zero_ne_one hc.symm
    have hBne : B ≠ D.alg.zero := by
      intro hz; rw [hz, ring_zero_mul] at hB
      have hc := congrArg (fun X => D.coeff X (miUnit i1)) hB
      rw [← diffMonomial_unit D i1, D.coeff_monomial_self, coeff_zero] at hc
      exact K.field.zero_ne_one hc.symm
    rcases exists_grlex_max D L hLne with ⟨γ, hγne, hγmax⟩
    rcases exists_grlex_max D A hAne with ⟨α, hαne, hαmax⟩
    rcases exists_grlex_max D B hBne with ⟨β, hβne, hβmax⟩
    have hAL := coeff_mul_grlex_lead D A L α γ hαmax hγmax
    have hBL := coeff_mul_grlex_lead D B L β γ hβmax hγmax
    have hα_plus_γ : miAdd α γ = miUnit i0 := by
      have hne0 : D.coeff (D.gen i0) (miAdd α γ) ≠ K.field.toRing.zero := by
        rw [hA, hAL.1]; exact field_mul_ne_zero K.field hαne hγne
      apply Classical.byContradiction
      intro hne
      apply hne0
      rw [← diffMonomial_unit D i0, D.coeff_monomial_ne _ _ (Ne.symm hne)]
    have hβ_plus_γ : miAdd β γ = miUnit i1 := by
      have hne0 : D.coeff (D.gen i1) (miAdd β γ) ≠ K.field.toRing.zero := by
        rw [hB, hBL.1]; exact field_mul_ne_zero K.field hβne hγne
      apply Classical.byContradiction
      intro hne
      apply hne0
      rw [← diffMonomial_unit D i1, D.coeff_monomial_ne _ _ (Ne.symm hne)]
    have hγ0 : γ = miZero n := by
      funext j
      have h0 := congrFun hα_plus_γ j
      have h1 := congrFun hβ_plus_γ j
      simp only [miAdd, miUnit, miZero] at h0 h1 ⊢
      by_cases hj0 : j = i0
      · subst hj0
        simp only [ite_true, if_neg hi01] at h0 h1
        omega
      · simp only [if_neg hj0] at h0
        omega
    rcases hLin with ⟨U, V, hUV⟩
    have hc := congrArg (fun X => D.coeff X (miZero n)) hUV
    rw [D.coeff_add, coeff_mul_gen_right, coeff_mul_gen_right] at hc
    simp only [miZero, ite_true, K.field.toRing.zero_add] at hc
    rw [hγ0] at hγne
    exact hγne hc
  have hnot_d0_unit : ¬ ∃ Q : D.alg.Carrier, D.alg.one = D.alg.mul Q (D.gen i0) := by
    rintro ⟨Q, hQ⟩
    exact hnot_one ⟨Q, D.alg.zero, by rw [ring_zero_mul, ring_add_zero]; exact hQ⟩
  have hlin_indep : ∀ (N : Nat) (c : Fin N → K.field.toRing.Carrier),
      (∃ Q : D.alg.Carrier,
        finSum D.alg (fun m =>
          D.alg.mul (D.embed (c m)) (D.alg.pow (D.gen i1) m.val)) =
          D.alg.mul Q (D.gen i0)) →
      ∀ m : Fin N, c m = K.field.toRing.zero := by
    intro N c ⟨Q, hQ⟩ m
    let β : Fin n → Nat := fun j => if j = i1 then m.val else 0
    have hc := congrArg (fun X => D.coeff X β) hQ
    rw [coeff_mul_gen_right] at hc
    have hβ0 : β i0 = 0 := by simp [β, hi01]
    rw [if_pos hβ0, coeff_finSum] at hc
    have hpow_mono : ∀ k : Nat, D.alg.pow (D.gen i1) k =
        diffMonomial D.alg D.gen (fun j => if j = i1 then k else 0) := by
      intro k
      unfold diffMonomial
      have hgen : ∀ (r : Nat) (f : Fin r → D.alg.Carrier) (j : Fin r),
          (∀ t, t ≠ j → f t = D.alg.one) → finProd D.alg f = f j := by
        intro r f j hj
        induction r with
        | zero => exact Fin.elim0 j
        | succ r ihr =>
          simp only [finProd]
          by_cases hlast : j = Fin.last r
          · subst hlast
            rw [finProd_one D.alg (fun t => f t.castSucc)
              (fun t => hj t.castSucc (fin_castSucc_ne_last t)), D.alg.one_mul]
          · have hlt : j.val < r := by
              have := j.isLt
              have hne : j.val ≠ r := fun hv => hlast (Fin.ext hv)
              omega
            let j' : Fin r := ⟨j.val, hlt⟩
            have hcast : j'.castSucc = j := Fin.ext rfl
            rw [hj (Fin.last r) (Ne.symm hlast), D.alg.mul_one]
            rw [ihr (fun t => f t.castSucc) j' (fun t ht => hj t.castSucc (fun heq => by
              apply ht; exact fin_castSucc_inj (heq.trans hcast.symm)))]
            rw [hcast]
      symm
      rw [hgen n (fun j => D.alg.pow (D.gen j) (if j = i1 then k else 0)) i1]
      · simp
      · intro t ht; simp [ht, Ring.pow]
    rw [finSum_single K.field.toRing _ m] at hc
    · rw [D.coeff_smul, hpow_mono m.val, D.coeff_monomial_self, K.field.toRing.mul_one] at hc
      exact hc
    · intro k hkm
      rw [D.coeff_smul, hpow_mono k.val]
      have hne : (fun j : Fin n => if j = i1 then k.val else 0) ≠ β := by
        intro heq
        have hi := congrFun heq i1
        simp only [β, ite_true] at hi
        exact hkm (Fin.ext hi)
      rw [D.coeff_monomial_ne _ _ hne, ring_mul_zero]
  exact ⟨hnot_one, hnot_princ, hnot_d0_unit, hlin_indep⟩

end OMA.S_mo_257270

/-- Official solution theorem for `mo-257270`. -/
theorem OMA.solution : type_of% @OMA.S_mo_257270.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n K
    exact ⟨⟨(OMA.S_mo_257270.buildDiffOp n K).doa⟩,
      fun D I hI => OMA.S_mo_257270.simplicity_of_diffOpAlg K D I hI⟩
  · intro n K D C
    exact OMA.S_mo_257270.integrable_conn_dmod K D C
  · intro K D
    refine ⟨OMA.S_mo_257270.left_euclidean_1 K D,
      fun I _ => OMA.S_mo_257270.left_pid_1 K D I, ?_⟩
    intro L d hLd_ne hLd_above P
    have hLne : L ≠ D.alg.zero := fun hz => hLd_ne (by rw [hz, OMA.S_mo_257270.coeff_zero])
    rcases OMA.S_mo_257270.left_euclidean_1 K D P L hLne with ⟨A, R, hPR, hRcase⟩
    have hRabove : ∀ m : Nat, d ≤ m → D.coeff R (fun _ => m) = K.field.toRing.zero := by
      rcases hRcase with rfl | ⟨dQ, hdQ_ne, hR⟩
      · intro m _; exact OMA.S_mo_257270.coeff_zero D _
      · have hdQ_le : dQ ≤ d := by
          apply Classical.byContradiction
          intro hgt; exact hdQ_ne (hLd_above dQ (Nat.lt_of_not_le hgt))
        intro m hm; exact hR m (Nat.le_trans hdQ_le hm)
    have hRexp : R = OMA.S_mo_257270.finSum D.alg (fun j : Fin d =>
        D.alg.mul (D.embed (D.coeff R (fun _ => j.val)))
          (D.alg.pow (D.gen ⟨0, by omega⟩) j.val)) := by
      have h1 := OMA.S_mo_257270.pbw_expand D R d (fun α ⟨i, hi⟩ => by
        rw [OMA.S_mo_257270.fin1_eq_const α]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0] at hi
        exact hRabove _ hi)
      conv => lhs; rw [h1]
      simp only [OMA.S_mo_257270.miBoxSum]
      apply OMA.S_mo_257270.finSum_ext
      intro j
      have heq : OMA.S_mo_257270.miSnoc (Fin.elim0 : Fin 0 → Nat) j.val = fun _ => j.val := by
        funext i
        have hi : i = Fin.last 0 := Fin.ext (by omega)
        rw [hi]; exact OMA.S_mo_257270.miSnoc_last _ _
      rw [heq, OMA.S_mo_257270.diffMonomial_1]
    exact ⟨A, fun j => D.coeff R (fun _ => j.val), by conv => lhs; rw [hPR, hRexp]⟩
  · exact OMA.S_mo_257270.part4_breakdown
