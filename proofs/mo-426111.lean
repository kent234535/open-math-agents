import OMAStatements.S_mo_426111

namespace OMA.P_mo_426111

open OMA.S_mo_426111

-- ============================================================================
-- Section 1: Field Arithmetic Helpers
-- ============================================================================

section FieldHelpers

variable {k : FieldK}

private theorem f_add_zero (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private theorem f_neg_add_cancel (a : k.Carrier) : k.add (k.neg a) a = k.zero := by
  rw [k.add_comm, k.add_neg_cancel]

private theorem f_add_left_cancel {a b c : k.Carrier} (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, f_neg_add_cancel, k.zero_add, k.zero_add] at h1
  exact h1

private theorem f_add_right_cancel {a b c : k.Carrier} (h : k.add a c = k.add b c) : a = b := by
  rw [k.add_comm a c, k.add_comm b c] at h
  exact f_add_left_cancel h

private theorem f_neg_unique {a b : k.Carrier} (h : k.add a b = k.zero) : b = k.neg a := by
  apply f_add_left_cancel (a := a)
  rw [h, k.add_neg_cancel]

private theorem f_neg_zero : k.neg k.zero = k.zero :=
  (f_neg_unique (k.zero_add k.zero)).symm

private theorem f_neg_neg (a : k.Carrier) : k.neg (k.neg a) = a :=
  (f_neg_unique (f_neg_add_cancel a)).symm

private theorem f_neg_add (a b : k.Carrier) : k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  symm
  apply f_neg_unique
  rw [k.add_assoc, ← k.add_assoc b (k.neg a) (k.neg b), k.add_comm b (k.neg a),
      k.add_assoc (k.neg a) b (k.neg b), k.add_neg_cancel, f_add_zero, k.add_neg_cancel]

private theorem f_mul_one (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

private theorem f_right_distrib (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

private theorem f_mul_zero (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.add (k.mul a k.zero) k.zero := by
    rw [← k.left_distrib, k.zero_add, f_add_zero]
  exact f_add_left_cancel h

private theorem f_zero_mul (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, f_mul_zero]

private theorem f_mul_neg (a b : k.Carrier) : k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply f_neg_unique
  rw [← k.left_distrib, k.add_neg_cancel, f_mul_zero]

private theorem f_neg_mul (a b : k.Carrier) : k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, f_mul_neg, k.mul_comm]

private theorem f_inv_mul_cancel {a : k.Carrier} (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

private theorem f_mul_ne_zero {a b : k.Carrier} (ha : a ≠ k.zero) (hb : b ≠ k.zero) :
    k.mul a b ≠ k.zero := by
  intro hab
  have h1 : k.mul (k.inv a) (k.mul a b) = k.zero := by rw [hab, f_mul_zero]
  rw [← k.mul_assoc, f_inv_mul_cancel ha, k.one_mul] at h1
  exact hb h1

private theorem f_mul_eq_zero {a b : k.Carrier} (hab : k.mul a b = k.zero) :
    a = k.zero ∨ b = k.zero := by
  rcases Decidable.em (a = k.zero) with ha | ha
  · exact Or.inl ha
  · rcases Decidable.em (b = k.zero) with hb | hb
    · exact Or.inr hb
    · exact False.elim (f_mul_ne_zero ha hb hab)

private theorem f_mul_left_cancel {a b c : k.Carrier} (ha : a ≠ k.zero)
    (h : k.mul a b = k.mul a c) : b = c := by
  have h1 := congrArg (k.mul (k.inv a)) h
  rw [← k.mul_assoc, ← k.mul_assoc, f_inv_mul_cancel ha, k.one_mul, k.one_mul] at h1
  exact h1

private theorem f_sub_eq_zero {a b : k.Carrier} (h : k.add a (k.neg b) = k.zero) : a = b := by
  have h1 := congrArg (fun x => k.add x b) h
  rw [k.add_assoc, f_neg_add_cancel, f_add_zero, k.zero_add] at h1
  exact h1

end FieldHelpers

-- ============================================================================
-- Section 2: Polynomial Ring k[x]
-- ============================================================================

section PolyRing

variable {k : FieldK}

private def polyNeg {k : FieldK} : Poly k → Poly k
  | [] => []
  | a :: as => k.neg a :: polyNeg as

private def polySub {k : FieldK} (f g : Poly k) : Poly k :=
  polyAdd f (polyNeg g)

private theorem polyEq_refl (f : Poly k) : PolyEq f f := fun _ => rfl

private theorem polyEq_symm {f g : Poly k} (h : PolyEq f g) : PolyEq g f :=
  fun i => (h i).symm

private theorem polyEq_trans {f g h : Poly k} (h1 : PolyEq f g) (h2 : PolyEq g h) :
    PolyEq f h := fun i => (h1 i).trans (h2 i)

private theorem polyCoeff_zero (i : Nat) : polyCoeff (polyZero k) i = k.zero := rfl

private theorem polyCoeff_one (i : Nat) :
    polyCoeff (polyOne k) i = if i = 0 then k.one else k.zero := by
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem polyCoeff_X (i : Nat) :
    polyCoeff (polyX k) i = if i = 1 then k.one else k.zero := by
  cases i with
  | zero => rfl
  | succ i =>
      cases i with
      | zero => rfl
      | succ i => rfl

private theorem polyCoeff_add (f g : Poly k) (i : Nat) :
    polyCoeff (polyAdd f g) i = k.add (polyCoeff f i) (polyCoeff g i) := by
  induction f generalizing g i with
  | nil =>
      simp only [polyAdd, polyCoeff, k.zero_add]
  | cons a as ih =>
      cases g with
      | nil =>
          simp only [polyAdd, polyCoeff, f_add_zero]
      | cons b bs =>
          cases i with
          | zero => rfl
          | succ i => exact ih bs i

private theorem polyCoeff_neg (f : Poly k) (i : Nat) :
    polyCoeff (polyNeg f) i = k.neg (polyCoeff f i) := by
  induction f generalizing i with
  | nil => exact f_neg_zero.symm
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

private theorem polyCoeff_sub (f g : Poly k) (i : Nat) :
    polyCoeff (polySub f g) i = k.add (polyCoeff f i) (k.neg (polyCoeff g i)) := by
  rw [polySub, polyCoeff_add, polyCoeff_neg]

private theorem polyCoeff_scale (c : k.Carrier) (f : Poly k) (i : Nat) :
    polyCoeff (polyScale c f) i = k.mul c (polyCoeff f i) := by
  induction f generalizing i with
  | nil => exact (f_mul_zero c).symm
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

private theorem polyCoeff_cons_zero (f : Poly k) (i : Nat) :
    polyCoeff (k.zero :: f) i = match i with | 0 => k.zero | j + 1 => polyCoeff f j := by
  cases i <;> rfl

-- Finite sum over 0, 1, ..., n (inclusive) for Cauchy product
private def finSum (fn : Nat → k.Carrier) : Nat → k.Carrier
  | 0 => fn 0
  | n + 1 => k.add (finSum fn n) (fn (n + 1))

private theorem finSum_congr {fn gn : Nat → k.Carrier} {n : Nat}
    (h : ∀ j, j ≤ n → fn j = gn j) : finSum fn n = finSum gn n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun j hj => h j (Nat.le_succ_of_le hj)), h (n + 1) (Nat.le_refl _)]

private theorem finSum_zero {fn : Nat → k.Carrier} {n : Nat}
    (h : ∀ j, j ≤ n → fn j = k.zero) : finSum fn n = k.zero := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun j hj => h j (Nat.le_succ_of_le hj)), h (n + 1) (Nat.le_refl _), k.zero_add]

private theorem finSum_shift (fn : Nat → k.Carrier) (n : Nat) :
    finSum fn (n + 1) = k.add (fn 0) (finSum (fun j => fn (j + 1)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change k.add (finSum fn (n + 1)) (fn (n + 2)) =
        k.add (fn 0) (k.add (finSum (fun j => fn (j + 1)) n) (fn (n + 2)))
      rw [ih, k.add_assoc]

private theorem finSum_single {fn : Nat → k.Carrier} {n m : Nat} (hm : m ≤ n)
    (hz : ∀ j, j ≤ n → j ≠ m → fn j = k.zero) : finSum fn n = fn m := by
  induction n with
  | zero =>
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0; rfl
  | succ n ih =>
      simp only [finSum]
      rcases Decidable.em (m = n + 1) with rfl | hne
      · rw [finSum_zero (fun j hj => hz j (Nat.le_succ_of_le hj) (fun h => by omega)), k.zero_add]
      · have hm' : m ≤ n := by omega
        rw [ih hm' (fun j hj hjm => hz j (Nat.le_succ_of_le hj) hjm),
            hz (n + 1) (Nat.le_refl _) (fun h => hne h.symm), f_add_zero]

private theorem finSum_add (fn gn : Nat → k.Carrier) (n : Nat) :
    finSum (fun j => k.add (fn j) (gn j)) n = k.add (finSum fn n) (finSum gn n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih, k.add_assoc, ← k.add_assoc (finSum gn n) (fn (n + 1)) (gn (n + 1)),
          k.add_comm (finSum gn n) (fn (n + 1)),
          k.add_assoc (fn (n + 1)) (finSum gn n) (gn (n + 1)), ← k.add_assoc]

private theorem finSum_mul_left (c : k.Carrier) (fn : Nat → k.Carrier) (n : Nat) :
    finSum (fun j => k.mul c (fn j)) n = k.mul c (finSum fn n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih, ← k.left_distrib]

private theorem finSum_mul_right (fn : Nat → k.Carrier) (c : k.Carrier) (n : Nat) :
    finSum (fun j => k.mul (fn j) c) n = k.mul (finSum fn n) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih, ← f_right_distrib]

private theorem finSum_rev (fn : Nat → k.Carrier) (n : Nat) :
    finSum (fun j => fn (n - j)) n = finSum fn n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finSum_shift]
      simp only [Nat.sub_zero]
      have hsub : finSum (fun j => fn (n + 1 - (j + 1))) n = finSum (fun j => fn (n - j)) n :=
        finSum_congr (fun j _ => by simp only [Nat.succ_sub_succ_eq_sub])
      rw [hsub, ih, k.add_comm]
      rfl

private theorem polyCoeff_mul (f g : Poly k) (i : Nat) :
    polyCoeff (polyMul f g) i = finSum (fun j => k.mul (polyCoeff f j) (polyCoeff g (i - j))) i := by
  induction f generalizing i with
  | nil =>
      symm
      exact finSum_zero (fun j _ => f_zero_mul _)
  | cons a as ih =>
      simp only [polyMul, polyCoeff_add, polyCoeff_scale]
      cases i with
      | zero =>
          simp only [polyCoeff, finSum, Nat.sub_zero, f_add_zero]
      | succ i =>
          simp only [polyCoeff]
          rw [ih i, finSum_shift]
          simp only [Nat.sub_zero, polyCoeff]
          congr 1
          exact finSum_congr (fun j _ => by simp only [Nat.succ_sub_succ_eq_sub])

private theorem polyAdd_congr {f₁ f₂ g₁ g₂ : Poly k} (hf : PolyEq f₁ f₂) (hg : PolyEq g₁ g₂) :
    PolyEq (polyAdd f₁ g₁) (polyAdd f₂ g₂) := fun i => by
  rw [polyCoeff_add, polyCoeff_add, hf i, hg i]

private theorem polyNeg_congr {f₁ f₂ : Poly k} (hf : PolyEq f₁ f₂) :
    PolyEq (polyNeg f₁) (polyNeg f₂) := fun i => by
  rw [polyCoeff_neg, polyCoeff_neg, hf i]

private theorem polyScale_congr {c : k.Carrier} {f₁ f₂ : Poly k} (hf : PolyEq f₁ f₂) :
    PolyEq (polyScale c f₁) (polyScale c f₂) := fun i => by
  rw [polyCoeff_scale, polyCoeff_scale, hf i]

private theorem polyMul_congr {f₁ f₂ g₁ g₂ : Poly k} (hf : PolyEq f₁ f₂) (hg : PolyEq g₁ g₂) :
    PolyEq (polyMul f₁ g₁) (polyMul f₂ g₂) := fun i => by
  rw [polyCoeff_mul, polyCoeff_mul]
  exact finSum_congr (fun j _ => by rw [hf j, hg (i - j)])

private theorem polyAdd_assoc (f g h : Poly k) :
    PolyEq (polyAdd (polyAdd f g) h) (polyAdd f (polyAdd g h)) := fun i => by
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, k.add_assoc]

private theorem polyAdd_comm (f g : Poly k) : PolyEq (polyAdd f g) (polyAdd g f) := fun i => by
  rw [polyCoeff_add, polyCoeff_add, k.add_comm]

private theorem polyZero_add (f : Poly k) : PolyEq (polyAdd (polyZero k) f) f := fun i => by
  rw [polyCoeff_add, polyCoeff_zero, k.zero_add]

private theorem polyAdd_zero (f : Poly k) : PolyEq (polyAdd f (polyZero k)) f := fun i => by
  rw [polyCoeff_add, polyCoeff_zero, f_add_zero]

private theorem polyAdd_neg (f : Poly k) : PolyEq (polyAdd f (polyNeg f)) (polyZero k) := fun i => by
  rw [polyCoeff_add, polyCoeff_neg, k.add_neg_cancel, polyCoeff_zero]

private theorem polyMul_comm (f g : Poly k) : PolyEq (polyMul f g) (polyMul g f) := fun i => by
  rw [polyCoeff_mul, polyCoeff_mul, ← finSum_rev _ i]
  exact finSum_congr (fun j hj => by
    have hsub : i - (i - j) = j := by omega
    rw [hsub, k.mul_comm])

private theorem polyZero_mul (f : Poly k) : PolyEq (polyMul (polyZero k) f) (polyZero k) :=
  fun _ => rfl

private theorem polyMul_zero (f : Poly k) : PolyEq (polyMul f (polyZero k)) (polyZero k) :=
  polyEq_trans (polyMul_comm f (polyZero k)) (polyZero_mul f)

private theorem polyOne_mul (f : Poly k) : PolyEq (polyMul (polyOne k) f) f := fun i => by
  rw [polyCoeff_mul]
  rw [finSum_single (m := 0) (Nat.zero_le i) (fun j _ hj => by
    rw [polyCoeff_one, if_neg hj, f_zero_mul])]
  rw [polyCoeff_one, if_pos rfl, k.one_mul, Nat.sub_zero]

private theorem polyMul_one (f : Poly k) : PolyEq (polyMul f (polyOne k)) f :=
  polyEq_trans (polyMul_comm f (polyOne k)) (polyOne_mul f)

private theorem polyLeft_distrib (f g h : Poly k) :
    PolyEq (polyMul f (polyAdd g h)) (polyAdd (polyMul f g) (polyMul f h)) := fun i => by
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← finSum_add]
  exact finSum_congr (fun j _ => by rw [polyCoeff_add, k.left_distrib])

private theorem polyRight_distrib (f g h : Poly k) :
    PolyEq (polyMul (polyAdd f g) h) (polyAdd (polyMul f h) (polyMul g h)) :=
  polyEq_trans (polyMul_comm _ h)
    (polyEq_trans (polyLeft_distrib h f g)
      (polyAdd_congr (polyMul_comm h f) (polyMul_comm h g)))

private theorem polyScale_mul (c : k.Carrier) (f g : Poly k) :
    PolyEq (polyMul (polyScale c f) g) (polyScale c (polyMul f g)) := fun i => by
  rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, ← finSum_mul_left]
  exact finSum_congr (fun j _ => by rw [polyCoeff_scale, k.mul_assoc])

private theorem polyConsZero_mul (f g : Poly k) :
    PolyEq (polyMul (k.zero :: f) g) (k.zero :: polyMul f g) := fun i => by
  simp only [polyMul, polyCoeff_add, polyCoeff_scale, f_zero_mul, k.zero_add]

private theorem polyMul_assoc (f g h : Poly k) :
    PolyEq (polyMul (polyMul f g) h) (polyMul f (polyMul g h)) := by
  induction f with
  | nil => exact polyEq_refl _
  | cons a as ih =>
      simp only [polyMul]
      refine polyEq_trans (polyRight_distrib (polyScale a g) (k.zero :: polyMul as g) h) ?_
      refine polyAdd_congr (polyScale_mul a g h) ?_
      refine polyEq_trans (polyConsZero_mul (polyMul as g) h) ?_
      intro i
      cases i with
      | zero => rfl
      | succ i => exact ih i

-- Trim and degree properties
private theorem polyCoeff_trim (f : Poly k) (i : Nat) :
    polyCoeff (polyTrim f) i = polyCoeff f i := by
  induction f generalizing i with
  | nil => rfl
  | cons c cs ih =>
      simp only [polyTrim]
      cases htr : polyTrim cs with
      | nil =>
          have hcs : ∀ j, polyCoeff cs j = k.zero := fun j => by
            have := ih j; rw [htr] at this; exact this.symm
          rcases Decidable.em (c = k.zero) with rfl | hne
          · simp only [decide_true, ite_true]
            cases i with
            | zero => rfl
            | succ j => exact (hcs j).symm
          · have hdec : (k.decEq c k.zero).decide = false := by
              cases h : k.decEq c k.zero with
              | isTrue ht => exact False.elim (hne ht)
              | isFalse _ => rfl
            rw [hdec]
            cases i with
            | zero => rfl
            | succ j => exact (hcs j).symm
      | cons d ds =>
          cases i with
          | zero => rfl
          | succ j =>
              have := ih j
              rw [htr] at this
              exact this

private theorem polyTrim_eq_nil_iff (f : Poly k) :
    polyTrim f = [] ↔ PolyEq f (polyZero k) := by
  constructor
  · intro h i
    rw [← polyCoeff_trim, h]; rfl
  · intro h
    induction f with
    | nil => rfl
    | cons c cs ih =>
        have hc : c = k.zero := h 0
        have hcs : PolyEq cs (polyZero k) := fun i => h (i + 1)
        simp only [polyTrim, ih hcs, hc, decide_true, ite_true]

private theorem polyTrim_eq_of_polyEq {f g : Poly k} (h : PolyEq f g) :
    polyTrim f = polyTrim g := by
  induction f generalizing g with
  | nil =>
      exact ((polyTrim_eq_nil_iff g).2 (polyEq_symm h)).symm
  | cons a as ih =>
      cases g with
      | nil =>
          exact (polyTrim_eq_nil_iff (a :: as)).2 h
      | cons b bs =>
          have hab : a = b := h 0
          have hbs : PolyEq as bs := fun i => h (i + 1)
          simp only [polyTrim, hab, ih hbs]

private theorem polyTrim_idem (f : Poly k) : polyTrim (polyTrim f) = polyTrim f :=
  polyTrim_eq_of_polyEq (fun i => polyCoeff_trim f i)

private theorem polyCoeff_ge_length (f : Poly k) (i : Nat) (hi : f.length ≤ i) :
    polyCoeff f i = k.zero := by
  induction f generalizing i with
  | nil => rfl
  | cons c cs ih =>
      cases i with
      | zero => simp at hi
      | succ j => exact ih j (Nat.le_of_succ_le_succ hi)

private theorem polyTrim_last_ne_zero (f : Poly k) (hne : polyTrim f ≠ []) :
    polyCoeff (polyTrim f) ((polyTrim f).length - 1) ≠ k.zero := by
  induction f with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
      simp only [polyTrim] at hne ⊢
      cases htr : polyTrim cs with
      | nil =>
          simp only at hne ⊢
          rcases Decidable.em (c = k.zero) with rfl | hc
          · rw [htr] at hne; simp only [decide_true, ite_true] at hne
            exact False.elim (hne rfl)
          · have hdec : (k.decEq c k.zero).decide = false := by
              cases h : k.decEq c k.zero with
              | isTrue ht => exact False.elim (hc ht)
              | isFalse _ => rfl
            rw [hdec]
            exact hc
      | cons d ds =>
          simp only at hne ⊢
          rw [htr] at ih
          have hcsne : d :: ds ≠ [] := List.cons_ne_nil d ds
          have hlast := ih hcsne
          have hlen : (c :: d :: ds).length - 1 = ((d :: ds).length - 1) + 1 := by
            simp only [List.length_cons]
            omega
          rw [hlen]
          exact hlast

private theorem polyCoeff_deg_ne_zero {f : Poly k} (hf : IsNonzero f) :
    polyCoeff f (polyDeg f) ≠ k.zero := by
  have hne : polyTrim f ≠ [] := fun h => hf ((polyTrim_eq_nil_iff f).1 h)
  rw [← polyCoeff_trim]
  exact polyTrim_last_ne_zero f hne

private theorem polyCoeff_gt_deg (f : Poly k) (i : Nat) (hi : polyDeg f < i) :
    polyCoeff f i = k.zero := by
  rw [← polyCoeff_trim]
  apply polyCoeff_ge_length
  unfold polyDeg at hi
  omega

private theorem polyDeg_eq_of_polyEq {f g : Poly k} (h : PolyEq f g) :
    polyDeg f = polyDeg g := by
  unfold polyDeg
  rw [polyTrim_eq_of_polyEq h]

private theorem polyDeg_eq_of_lead (f : Poly k) (d : Nat)
    (h1 : polyCoeff f d ≠ k.zero) (h2 : ∀ i, d < i → polyCoeff f i = k.zero) :
    polyDeg f = d := by
  have hne : IsNonzero f := fun hz => h1 (hz d)
  have hle1 : polyDeg f ≤ d := by
    rcases Decidable.em (polyDeg f ≤ d) with h | h
    · exact h
    · exact False.elim (polyCoeff_deg_ne_zero hne (h2 (polyDeg f) (by omega)))
  have hle2 : d ≤ polyDeg f := by
    rcases Decidable.em (d ≤ polyDeg f) with h | h
    · exact h
    · exact False.elim (h1 (polyCoeff_gt_deg f d (by omega)))
  omega

private theorem polyCoeff_mul_deg (f g : Poly k) :
    polyCoeff (polyMul f g) (polyDeg f + polyDeg g) =
      k.mul (polyCoeff f (polyDeg f)) (polyCoeff g (polyDeg g)) := by
  rw [polyCoeff_mul]
  rw [finSum_single (m := polyDeg f) (Nat.le_add_right _ _) (fun j hj hne => by
    rcases Decidable.em (j < polyDeg f) with hlt | hge
    · have hgt : polyDeg g < polyDeg f + polyDeg g - j := by omega
      rw [polyCoeff_gt_deg g _ hgt, f_mul_zero]
    · have hgt : polyDeg f < j := by omega
      rw [polyCoeff_gt_deg f j hgt, f_zero_mul])]
  have hsub : polyDeg f + polyDeg g - polyDeg f = polyDeg g := by omega
  rw [hsub]

private theorem polyCoeff_mul_gt_deg (f g : Poly k) (i : Nat)
    (hi : polyDeg f + polyDeg g < i) : polyCoeff (polyMul f g) i = k.zero := by
  rw [polyCoeff_mul]
  apply finSum_zero
  intro j _
  rcases Decidable.em (j ≤ polyDeg f) with hle | hgt
  · have hgt2 : polyDeg g < i - j := by omega
    rw [polyCoeff_gt_deg g _ hgt2, f_mul_zero]
  · rw [polyCoeff_gt_deg f j (by omega), f_zero_mul]

private theorem polyMul_nonzero {f g : Poly k} (hf : IsNonzero f) (hg : IsNonzero g) :
    IsNonzero (polyMul f g) := by
  intro hz
  have hlc : polyCoeff (polyMul f g) (polyDeg f + polyDeg g) ≠ k.zero := by
    rw [polyCoeff_mul_deg]
    exact f_mul_ne_zero (polyCoeff_deg_ne_zero hf) (polyCoeff_deg_ne_zero hg)
  exact hlc (hz (polyDeg f + polyDeg g))

private theorem polyDeg_mul {f g : Poly k} (hf : IsNonzero f) (hg : IsNonzero g) :
    polyDeg (polyMul f g) = polyDeg f + polyDeg g := by
  apply polyDeg_eq_of_lead
  · rw [polyCoeff_mul_deg]
    exact f_mul_ne_zero (polyCoeff_deg_ne_zero hf) (polyCoeff_deg_ne_zero hg)
  · exact polyCoeff_mul_gt_deg f g

private theorem polyMul_left_cancel {f g₁ g₂ : Poly k} (hf : IsNonzero f)
    (h : PolyEq (polyMul f g₁) (polyMul f g₂)) : PolyEq g₁ g₂ := by
  have hdiff : PolyEq (polyMul f (polySub g₁ g₂)) (polyZero k) := by
    intro i
    have h1 := polyLeft_distrib f g₁ (polyNeg g₂) i
    rw [polySub, h1, polyCoeff_add]
    have hneg : polyCoeff (polyMul f (polyNeg g₂)) i = k.neg (polyCoeff (polyMul f g₂) i) := by
      have hscale : PolyEq (polyNeg g₂) (polyScale (k.neg k.one) g₂) := fun j => by
        rw [polyCoeff_neg, polyCoeff_scale, f_neg_mul, k.one_mul]
      have hmul := polyMul_congr (polyEq_refl f) hscale i
      have hcomm := polyMul_comm f (polyScale (k.neg k.one) g₂) i
      have hsc := polyScale_mul (k.neg k.one) g₂ f i
      have hcomm2 := polyMul_comm g₂ f i
      rw [hmul, hcomm, hsc, polyCoeff_scale, hcomm2, f_neg_mul, k.one_mul]
    rw [hneg, h i, k.add_neg_cancel, polyCoeff_zero]
  rcases Decidable.em (polyTrim (polySub g₁ g₂) = []) with hze | hne
  · intro i
    have h0 : polyCoeff (polySub g₁ g₂) i = k.zero := (polyTrim_eq_nil_iff _).1 hze i
    rw [polyCoeff_sub] at h0
    exact f_sub_eq_zero h0
  · exact False.elim (polyMul_nonzero hf (fun hz => hne ((polyTrim_eq_nil_iff _).2 hz)) hdiff)

private theorem polyOne_nonzero : IsNonzero (polyOne k) := fun h => k.one_ne_zero (h 0)

private theorem polyX_nonzero : IsNonzero (polyX k) := fun h => k.one_ne_zero (h 1)

private theorem polyDeg_one : polyDeg (polyOne k) = 0 := by
  apply polyDeg_eq_of_lead (polyOne k) 0 k.one_ne_zero
  intro i hi
  rw [polyCoeff_one, if_neg (by omega)]

private theorem polyDeg_X : polyDeg (polyX k) = 1 := by
  apply polyDeg_eq_of_lead (polyX k) 1 k.one_ne_zero
  intro i hi
  rw [polyCoeff_X, if_neg (by omega)]

private theorem polyPow_nonzero {f : Poly k} (hf : IsNonzero f) (n : Nat) :
    IsNonzero (polyPow f n) := by
  induction n with
  | zero => exact polyOne_nonzero
  | succ n ih => exact polyMul_nonzero hf ih

private theorem polyPow_add (f : Poly k) (m n : Nat) :
    PolyEq (polyPow f (m + n)) (polyMul (polyPow f m) (polyPow f n)) := by
  induction m with
  | zero =>
      rw [Nat.zero_add]
      exact polyEq_symm (polyOne_mul _)
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [polyPow]
      exact polyEq_trans (polyMul_congr (polyEq_refl f) ih) (polyEq_symm (polyMul_assoc f _ _))

private theorem polyDeg_pow {f : Poly k} (hf : IsNonzero f) (n : Nat) :
    polyDeg (polyPow f n) = n * polyDeg f := by
  induction n with
  | zero => simp only [polyPow, polyDeg_one, Nat.zero_mul]
  | succ n ih =>
      simp only [polyPow]
      rw [polyDeg_mul hf (polyPow_nonzero hf n), ih, Nat.succ_mul, Nat.add_comm]

private theorem polyDeg_zero_eq_const {f : Poly k} (hd : polyDeg f = 0) :
    PolyEq f [polyCoeff f 0] := fun i => by
  cases i with
  | zero => rfl
  | succ j => exact polyCoeff_gt_deg f (j + 1) (by omega)

private theorem polyDivides_refl (f : Poly k) : PolyDivides f f :=
  ⟨polyOne k, polyMul_one f⟩

private theorem polyDivides_trans {a b c : Poly k} (h1 : PolyDivides a b) (h2 : PolyDivides b c) :
    PolyDivides a c := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  exact ⟨polyMul q1 q2, polyEq_trans (polyEq_symm (polyMul_assoc a q1 q2))
    (polyEq_trans (polyMul_congr hq1 (polyEq_refl q2)) hq2)⟩

private theorem polyDivides_congr_right {d f g : Poly k} (hfg : PolyEq f g) :
    PolyDivides d f ↔ PolyDivides d g :=
  ⟨fun ⟨q, hq⟩ => ⟨q, polyEq_trans hq hfg⟩, fun ⟨q, hq⟩ => ⟨q, polyEq_trans hq (polyEq_symm hfg)⟩⟩

private theorem polyDivides_congr_left {d₁ d₂ f : Poly k} (hd : PolyEq d₁ d₂) :
    PolyDivides d₁ f ↔ PolyDivides d₂ f :=
  ⟨fun ⟨q, hq⟩ => ⟨q, polyEq_trans (polyMul_congr (polyEq_symm hd) (polyEq_refl q)) hq⟩,
   fun ⟨q, hq⟩ => ⟨q, polyEq_trans (polyMul_congr hd (polyEq_refl q)) hq⟩⟩

private theorem polyDivides_of_deg_zero {c : Poly k} (hc : IsNonzero c) (hd : polyDeg c = 0)
    (f : Poly k) : PolyDivides c f := by
  have hc0 : polyCoeff c 0 ≠ k.zero := by rw [← hd]; exact polyCoeff_deg_ne_zero hc
  refine ⟨polyScale (k.inv (polyCoeff c 0)) f, fun i => ?_⟩
  have h1 := polyMul_congr (polyDeg_zero_eq_const hd) (polyEq_refl (polyScale (k.inv (polyCoeff c 0)) f)) i
  rw [h1]
  simp only [polyMul, polyCoeff_add, polyCoeff_scale]
  have hz : polyCoeff [k.zero] i = k.zero := by cases i <;> rfl
  rw [hz, f_add_zero, ← k.mul_assoc, k.mul_inv_cancel _ hc0, k.one_mul]

private theorem polyDeg_le_of_divides {d f : Poly k} (hf : IsNonzero f) (hd : PolyDivides d f) :
    polyDeg d ≤ polyDeg f := by
  rcases hd with ⟨q, hq⟩
  have hd_ne : IsNonzero d := fun hz => hf (polyEq_trans (polyEq_symm hq)
    (polyEq_trans (polyMul_congr hz (polyEq_refl q)) (polyZero_mul q)))
  have hq_ne : IsNonzero q := fun hz => hf (polyEq_trans (polyEq_symm hq)
    (polyEq_trans (polyMul_congr (polyEq_refl d) hz) (polyMul_zero d)))
  have hdeg := polyDeg_eq_of_polyEq hq
  rw [polyDeg_mul hd_ne hq_ne] at hdeg
  omega

private theorem poly_irred_of_deg_one {p : Poly k} (hd : polyDeg p = 1) : IsIrred p := by
  refine ⟨by omega, fun a b hab => ?_⟩
  have hp_ne : IsNonzero p := fun hz => by
    have h0 : polyDeg p = 0 := polyDeg_eq_of_polyEq hz
    omega
  have ha_ne : IsNonzero a := fun hz => hp_ne (polyEq_trans (polyEq_symm hab)
    (polyEq_trans (polyMul_congr hz (polyEq_refl b)) (polyZero_mul b)))
  have hb_ne : IsNonzero b := fun hz => hp_ne (polyEq_trans (polyEq_symm hab)
    (polyEq_trans (polyMul_congr (polyEq_refl a) hz) (polyMul_zero a)))
  have hdeg := polyDeg_eq_of_polyEq hab
  rw [polyDeg_mul ha_ne hb_ne, hd] at hdeg
  omega

private theorem polyTrim_X : polyTrim (polyX k) = polyX k := by
  unfold polyX polyTrim
  have hdec : (k.decEq k.one k.zero).decide = false := by
    cases h : k.decEq k.one k.zero with
    | isTrue ht => exact False.elim (k.one_ne_zero ht)
    | isFalse _ => rfl
  simp only [polyTrim, hdec]; rfl

private def polyXIrred (k : FieldK) : MonicIrred k :=
  ⟨polyX k, polyTrim_X,
   ⟨by rw [polyDeg_X]; rfl, fun i hi => by rw [polyDeg_X] at hi; rw [polyCoeff_X, if_neg (by omega)]⟩,
   poly_irred_of_deg_one polyDeg_X⟩

private def polyXSubOne (k : FieldK) : Poly k := [k.neg k.one, k.one]

private theorem polyTrim_XSubOne : polyTrim (polyXSubOne k) = polyXSubOne k := by
  unfold polyXSubOne polyTrim
  have hdec : (k.decEq k.one k.zero).decide = false := by
    cases h : k.decEq k.one k.zero with
    | isTrue ht => exact False.elim (k.one_ne_zero ht)
    | isFalse _ => rfl
  simp only [polyTrim, hdec]; rfl

private theorem polyDeg_XSubOne : polyDeg (polyXSubOne k) = 1 := by
  apply polyDeg_eq_of_lead (polyXSubOne k) 1 k.one_ne_zero
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
      cases i with
      | zero => omega
      | succ _ => rfl

private def polyXSubOneIrred (k : FieldK) : MonicIrred k :=
  ⟨polyXSubOne k, polyTrim_XSubOne,
   ⟨by rw [polyDeg_XSubOne]; rfl,
    fun i hi => by
      rw [polyDeg_XSubOne] at hi
      cases i with
      | zero => omega
      | succ i => cases i with | zero => omega | succ _ => rfl⟩,
   poly_irred_of_deg_one polyDeg_XSubOne⟩

private theorem polyXSubOne_ne_X : (polyXSubOneIrred k).val ≠ polyX k := by
  intro h
  have h0 : polyCoeff (polyXSubOne k) 0 = polyCoeff (polyX k) 0 := congrArg (fun f => polyCoeff f 0) h
  change k.neg k.one = k.zero at h0
  have h1 : k.one = k.zero := by rw [← f_neg_neg k.one, h0, f_neg_zero]
  exact k.one_ne_zero h1

end PolyRing

-- ============================================================================
-- Section 3: Euclidean Division, Bezout, Valuations ord_p, and Infinitely Many Primes
-- ============================================================================

section PolyUFD

variable {k : FieldK}

private theorem polyIsZero_dec (f : Poly k) : PolyEq f (polyZero k) ∨ IsNonzero f := by
  rcases Decidable.em (polyTrim f = []) with h | h
  · exact Or.inl ((polyTrim_eq_nil_iff f).1 h)
  · exact Or.inr (fun hz => h ((polyTrim_eq_nil_iff f).2 hz))

private def polyMonomial (k : FieldK) (c : k.Carrier) : Nat → Poly k
  | 0 => [c]
  | n + 1 => k.zero :: polyMonomial k c n

private theorem polyCoeff_monomial (c : k.Carrier) (n i : Nat) :
    polyCoeff (polyMonomial k c n) i = if i = n then c else k.zero := by
  induction n generalizing i with
  | zero =>
      cases i with
      | zero => rfl
      | succ i => rfl
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [polyMonomial, polyCoeff]
          rw [ih i]
          rcases Decidable.em (i = n) with rfl | hne
          · rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hne, if_neg (fun h => hne (Nat.succ.inj h))]

private theorem polyCoeff_mul_monomial (c : k.Carrier) (n : Nat) (g : Poly k) (i : Nat) :
    polyCoeff (polyMul (polyMonomial k c n) g) i =
      if n ≤ i then k.mul c (polyCoeff g (i - n)) else k.zero := by
  rw [polyCoeff_mul]
  rcases Decidable.em (n ≤ i) with hle | hgt
  · rw [if_pos hle]
    rw [finSum_single (m := n) hle (fun j _ hne => by
      rw [polyCoeff_monomial, if_neg hne, f_zero_mul])]
    rw [polyCoeff_monomial, if_pos rfl]
  · rw [if_neg hgt]
    exact finSum_zero (fun j hj => by
      rw [polyCoeff_monomial, if_neg (by omega), f_zero_mul])

-- Euclidean division in k[x] by induction on a degree bound
private theorem poly_divMod_aux (g : Poly k) (hg : IsNonzero g) :
    ∀ n : Nat, ∀ f : Poly k, polyDeg f ≤ n →
      ∃ q r : Poly k, PolyEq f (polyAdd (polyMul g q) r) ∧
        (PolyEq r (polyZero k) ∨ polyDeg r < polyDeg g) := by
  intro n
  induction n with
  | zero =>
      intro f hdeg
      rcases polyIsZero_dec f with hf0 | hfne
      · exact ⟨polyZero k, polyZero k,
          polyEq_trans hf0 (polyEq_symm (polyEq_trans (polyAdd_zero _) (polyMul_zero g))),
          Or.inl (polyEq_refl _)⟩
      · rcases Decidable.em (polyDeg g = 0) with hgd0 | hgdpos
        · rcases polyDivides_of_deg_zero hg hgd0 f with ⟨q, hq⟩
          exact ⟨q, polyZero k,
            polyEq_trans (polyEq_symm hq) (polyEq_symm (polyAdd_zero _)),
            Or.inl (polyEq_refl _)⟩
        · exact ⟨polyZero k, f,
            polyEq_symm (polyEq_trans (polyAdd_congr (polyMul_zero g) (polyEq_refl f)) (polyZero_add f)),
            Or.inr (by omega)⟩
  | succ n ih =>
      intro f hdeg
      rcases polyIsZero_dec f with hf0 | hfne
      · exact ⟨polyZero k, polyZero k,
          polyEq_trans hf0 (polyEq_symm (polyEq_trans (polyAdd_zero _) (polyMul_zero g))),
          Or.inl (polyEq_refl _)⟩
      · rcases Decidable.em (polyDeg f < polyDeg g) with hlt | hge
        · exact ⟨polyZero k, f,
            polyEq_symm (polyEq_trans (polyAdd_congr (polyMul_zero g) (polyEq_refl f)) (polyZero_add f)),
            Or.inr hlt⟩
        · rcases Decidable.em (polyDeg f ≤ n) with hle | hgt
          · exact ih f hle
          · have hfeq : polyDeg f = n + 1 := by omega
            have hglt : polyDeg g ≤ n + 1 := by omega
            let c := k.mul (polyCoeff f (n + 1)) (k.inv (polyCoeff g (polyDeg g)))
            let m := polyMonomial k c (n + 1 - polyDeg g)
            let f' := polySub f (polyMul g m)
            have hf'_high : ∀ i, n < i → polyCoeff f' i = k.zero := by
              intro i hi
              rw [polyCoeff_sub, polyMul_comm g m i, polyCoeff_mul_monomial]
              rcases Decidable.em (i = n + 1) with rfl | hne
              · rw [if_pos (by omega)]
                have hsub : n + 1 - (n + 1 - polyDeg g) = polyDeg g := by omega
                rw [hsub]
                change k.add (polyCoeff f (n + 1))
                  (k.neg (k.mul (k.mul (polyCoeff f (n + 1)) (k.inv (polyCoeff g (polyDeg g))))
                    (polyCoeff g (polyDeg g)))) = k.zero
                rw [k.mul_assoc, f_inv_mul_cancel (polyCoeff_deg_ne_zero hg), f_mul_one, k.add_neg_cancel]
              · have higt : n + 1 < i := by omega
                rw [polyCoeff_gt_deg f i (by omega)]
                rcases Decidable.em (n + 1 - polyDeg g ≤ i) with hle2 | hgt2
                · rw [if_pos hle2, polyCoeff_gt_deg g (i - (n + 1 - polyDeg g)) (by omega),
                      f_mul_zero, f_neg_zero, k.zero_add]
                · rw [if_neg hgt2, f_neg_zero, k.zero_add]
            have hf'_deg : polyDeg f' ≤ n := by
              rcases polyIsZero_dec f' with h0 | hne
              · rw [polyDeg_eq_of_polyEq h0]; exact Nat.zero_le n
              · rcases Decidable.em (polyDeg f' ≤ n) with h | h
                · exact h
                · exact False.elim (polyCoeff_deg_ne_zero hne (hf'_high (polyDeg f') (by omega)))
            rcases ih f' hf'_deg with ⟨q', r, hqr, hr⟩
            refine ⟨polyAdd m q', r, fun i => ?_, hr⟩
            have h1 := hqr i
            have h2 := polyLeft_distrib g m q' i
            rw [polyCoeff_add, h2, polyCoeff_add, k.add_assoc, ← polyCoeff_add (polyMul g q') r,
                ← h1, polyCoeff_sub, k.add_comm (polyCoeff f i), ← k.add_assoc, k.add_neg_cancel, k.zero_add]

private theorem poly_divMod (f g : Poly k) (hg : IsNonzero g) :
    ∃ q r : Poly k, PolyEq f (polyAdd (polyMul g q) r) ∧
      (PolyEq r (polyZero k) ∨ polyDeg r < polyDeg g) :=
  poly_divMod_aux g hg (polyDeg f) f (Nat.le_refl _)

-- Constructive Euclidean GCD with Bezout coefficients by recursion on degree bound of b
private theorem poly_gcd_aux :
    ∀ n : Nat, ∀ a b : Poly k, (PolyEq b (polyZero k) ∨ polyDeg b ≤ n) →
      ∃ d u v : Poly k,
        PolyDivides d a ∧ PolyDivides d b ∧
        PolyEq (polyAdd (polyMul u a) (polyMul v b)) d := by
  intro n
  induction n with
  | zero =>
      intro a b hb
      rcases polyIsZero_dec b with hb0 | hbne
      · refine ⟨a, polyOne k, polyZero k, polyDivides_refl a,
          ⟨polyZero k, polyEq_trans (polyMul_zero a) (polyEq_symm hb0)⟩, ?_⟩
        exact polyEq_trans (polyAdd_congr (polyOne_mul a) (polyZero_mul b)) (polyAdd_zero a)
      · have hbd0 : polyDeg b = 0 := by
          rcases hb with h0 | hle
          · exact False.elim (hbne h0)
          · omega
        refine ⟨b, polyZero k, polyOne k, polyDivides_of_deg_zero hbne hbd0 a,
          polyDivides_refl b, ?_⟩
        exact polyEq_trans (polyAdd_congr (polyZero_mul a) (polyOne_mul b)) (polyZero_add b)
  | succ n ih =>
      intro a b hb
      rcases polyIsZero_dec b with hb0 | hbne
      · refine ⟨a, polyOne k, polyZero k, polyDivides_refl a,
          ⟨polyZero k, polyEq_trans (polyMul_zero a) (polyEq_symm hb0)⟩, ?_⟩
        exact polyEq_trans (polyAdd_congr (polyOne_mul a) (polyZero_mul b)) (polyAdd_zero a)
      · rcases poly_divMod a b hbne with ⟨q, r, hqr, hr⟩
        have hr_bound : PolyEq r (polyZero k) ∨ polyDeg r ≤ n := by
          rcases hr with hr0 | hrlt
          · exact Or.inl hr0
          · rcases hb with h0 | hle
            · exact False.elim (hbne h0)
            · exact Or.inr (by omega)
        rcases ih b r hr_bound with ⟨d, u, v, hdb, hdr, hbez⟩
        have hda : PolyDivides d a := by
          rcases hdb with ⟨q1, hq1⟩
          rcases hdr with ⟨q2, hq2⟩
          refine ⟨polyAdd (polyMul q1 q) q2, ?_⟩
          refine polyEq_trans (polyLeft_distrib d (polyMul q1 q) q2) ?_
          refine polyEq_trans (polyAdd_congr
            (polyEq_trans (polyEq_symm (polyMul_assoc d q1 q)) (polyMul_congr hq1 (polyEq_refl q)))
            hq2) (polyEq_symm hqr)
        -- d = u*b + v*r = u*b + v*(a - b*q) = v*a + (u - v*q)*b
        refine ⟨d, v, polySub u (polyMul v q), hda, hdb, fun i => ?_⟩
        have hr_eq : PolyEq r (polySub a (polyMul b q)) := fun j => by
          rw [polyCoeff_sub, hqr j, polyCoeff_add, k.add_comm (polyCoeff (polyMul b q) j),
              k.add_assoc, k.add_neg_cancel, f_add_zero]
        have h1 := hbez i
        rw [← h1]
        have hvr : polyCoeff (polyMul v r) i =
            k.add (polyCoeff (polyMul v a) i) (k.neg (polyCoeff (polyMul (polyMul v q) b) i)) := by
          have h1' := polyMul_congr (polyEq_refl v) hr_eq i
          rw [h1', polySub, polyLeft_distrib v a (polyNeg (polyMul b q)) i, polyCoeff_add]
          congr 1
          have hscale : PolyEq (polyNeg (polyMul b q)) (polyScale (k.neg k.one) (polyMul b q)) := fun j => by
            rw [polyCoeff_neg, polyCoeff_scale, f_neg_mul, k.one_mul]
          rw [polyMul_congr (polyEq_refl v) hscale i, polyMul_comm v _ i,
              polyScale_mul (k.neg k.one) (polyMul b q) v i, polyCoeff_scale,
              polyMul_comm (polyMul b q) v i, f_neg_mul, k.one_mul]
          congr 1
          exact polyEq_trans (polyMul_congr (polyEq_refl v) (polyMul_comm b q))
            (polyEq_symm (polyMul_assoc v q b)) i
        have hsubb : polyCoeff (polyMul (polySub u (polyMul v q)) b) i =
            k.add (polyCoeff (polyMul u b) i) (k.neg (polyCoeff (polyMul (polyMul v q) b) i)) := by
          rw [polySub, polyRight_distrib u (polyNeg (polyMul v q)) b i, polyCoeff_add]
          congr 1
          have hscale : PolyEq (polyNeg (polyMul v q)) (polyScale (k.neg k.one) (polyMul v q)) := fun j => by
            rw [polyCoeff_neg, polyCoeff_scale, f_neg_mul, k.one_mul]
          rw [polyMul_congr hscale (polyEq_refl b) i, polyScale_mul (k.neg k.one) (polyMul v q) b i,
              polyCoeff_scale, f_neg_mul, k.one_mul]
        rw [polyCoeff_add, polyCoeff_add, hvr, hsubb]
        rw [k.add_comm (polyCoeff (polyMul u b) i) (k.neg _), ← k.add_assoc, k.add_comm]

private theorem poly_bezout_irred {p f : Poly k} (hp : IsIrred p) (hndiv : ¬ PolyDivides p f) :
    ∃ u v : Poly k, PolyEq (polyAdd (polyMul u p) (polyMul v f)) (polyOne k) := by
  rcases poly_gcd_aux (polyDeg f) p f (Or.inr (Nat.le_refl _)) with ⟨d, u, v, hdp, hdf, hbez⟩
  have hp_ne : IsNonzero p := fun hz => by
    have h0 : polyDeg p = 0 := polyDeg_eq_of_polyEq hz
    have h1 := hp.1
    omega
  rcases hdp with ⟨q, hq⟩
  have hd_ne : IsNonzero d := fun hz => hp_ne (polyEq_trans (polyEq_symm hq)
    (polyEq_trans (polyMul_congr hz (polyEq_refl q)) (polyZero_mul q)))
  have hq_ne : IsNonzero q := fun hz => hp_ne (polyEq_trans (polyEq_symm hq)
    (polyEq_trans (polyMul_congr (polyEq_refl d) hz) (polyMul_zero d)))
  rcases hp.2 d q hq with hd0 | hq0
  · rcases polyDivides_of_deg_zero hd_ne hd0 (polyOne k) with ⟨c, hc⟩
    refine ⟨polyMul c u, polyMul c v, ?_⟩
    refine polyEq_trans (polyAdd_congr (polyMul_assoc c u p) (polyMul_assoc c v f)) ?_
    refine polyEq_trans (polyEq_symm (polyLeft_distrib c (polyMul u p) (polyMul v f))) ?_
    exact polyEq_trans (polyMul_congr (polyEq_refl c) hbez) (polyEq_trans (polyMul_comm c d) hc)
  · -- deg q = 0 means p ∣ d, hence p ∣ f, contradiction!
    have hpd : PolyDivides p d := by
      rcases polyDivides_of_deg_zero hq_ne hq0 (polyOne k) with ⟨qinv, hqinv⟩
      refine ⟨qinv, ?_⟩
      refine polyEq_trans (polyMul_congr (polyEq_symm hq) (polyEq_refl qinv)) ?_
      refine polyEq_trans (polyMul_assoc d q qinv) ?_
      exact polyEq_trans (polyMul_congr (polyEq_refl d) hqinv) (polyMul_one d)
    exact False.elim (hndiv (polyDivides_trans hpd hdf))

private theorem irred_dvd_mul {p a b : Poly k} (hp : IsIrred p)
    (hdvd : PolyDivides p (polyMul a b)) : PolyDivides p a ∨ PolyDivides p b := by
  rcases poly_gcd_aux (polyDeg a) p a (Or.inr (Nat.le_refl _)) with ⟨d, u, v, hdp, hda, hbez⟩
  have hp_ne : IsNonzero p := fun hz => by
    have h0 : polyDeg p = 0 := polyDeg_eq_of_polyEq hz
    have h1 := hp.1
    omega
  rcases hdp with ⟨q, hq⟩
  have hd_ne : IsNonzero d := fun hz => hp_ne (polyEq_trans (polyEq_symm hq)
    (polyEq_trans (polyMul_congr hz (polyEq_refl q)) (polyZero_mul q)))
  have hq_ne : IsNonzero q := fun hz => hp_ne (polyEq_trans (polyEq_symm hq)
    (polyEq_trans (polyMul_congr (polyEq_refl d) hz) (polyMul_zero d)))
  rcases hp.2 d q hq with hd0 | hq0
  · -- d has deg 0 => u*p + v*a = d is a unit => p ∣ b
    right
    rcases polyDivides_of_deg_zero hd_ne hd0 (polyOne k) with ⟨c, hc⟩
    rcases hdvd with ⟨w, hw⟩
    refine ⟨polyAdd (polyMul (polyMul c u) b) (polyMul (polyMul c v) w), ?_⟩
    -- p * (c*u*b + c*v*w) = c*(u*p + v*a)*b = c*d*b = 1*b = b
    have hcu : PolyEq (polyMul p (polyMul (polyMul c u) b)) (polyMul (polyMul c (polyMul u p)) b) :=
      polyEq_trans (polyEq_symm (polyMul_assoc p (polyMul c u) b))
        (polyMul_congr (polyEq_trans (polyMul_comm p (polyMul c u)) (polyMul_assoc c u p)) (polyEq_refl b))
    have hcv : PolyEq (polyMul p (polyMul (polyMul c v) w)) (polyMul (polyMul c (polyMul v a)) b) := by
      refine polyEq_trans (polyEq_symm (polyMul_assoc p (polyMul c v) w)) ?_
      refine polyEq_trans (polyMul_congr (polyMul_comm p (polyMul c v)) (polyEq_refl w)) ?_
      refine polyEq_trans (polyMul_assoc (polyMul c v) p w) ?_
      refine polyEq_trans (polyMul_congr (polyEq_refl (polyMul c v)) hw) ?_
      refine polyEq_trans (polyEq_symm (polyMul_assoc (polyMul c v) a b)) ?_
      exact polyMul_congr (polyMul_assoc c v a) (polyEq_refl b)
    refine polyEq_trans (polyLeft_distrib p _ _) ?_
    refine polyEq_trans (polyAdd_congr hcu hcv) ?_
    refine polyEq_trans (polyEq_symm (polyRight_distrib _ _ b)) ?_
    refine polyEq_trans (polyMul_congr (polyEq_symm (polyLeft_distrib c (polyMul u p) (polyMul v a))) (polyEq_refl b)) ?_
    refine polyEq_trans (polyMul_congr (polyEq_trans (polyMul_congr (polyEq_refl c) hbez)
      (polyEq_trans (polyMul_comm c d) hc)) (polyEq_refl b)) (polyOne_mul b)
  · left
    rcases polyDivides_of_deg_zero hq_ne hq0 (polyOne k) with ⟨qinv, hqinv⟩
    have hpd : PolyDivides p d := ⟨qinv, polyEq_trans (polyMul_congr (polyEq_symm hq) (polyEq_refl qinv))
      (polyEq_trans (polyMul_assoc d q qinv) (polyEq_trans (polyMul_congr (polyEq_refl d) hqinv) (polyMul_one d)))⟩
    exact polyDivides_trans hpd hda

private theorem monicIrred_nonzero (p : MonicIrred k) : IsNonzero p.val := fun hz => by
  have h0 : polyDeg p.val = 0 := polyDeg_eq_of_polyEq hz
  have h1 := p.property.2.2.1
  omega

private theorem monicIrred_dvd_iff (p q : MonicIrred k) :
    PolyDivides p.val q.val ↔ p = q := by
  constructor
  · intro hd
    rcases hd with ⟨c, hc⟩
    have hq_ne := monicIrred_nonzero q
    have hp_ne := monicIrred_nonzero p
    have hc_ne : IsNonzero c := fun hz => hq_ne (polyEq_trans (polyEq_symm hc)
      (polyEq_trans (polyMul_congr (polyEq_refl p.val) hz) (polyMul_zero p.val)))
    rcases q.property.2.2.2 p.val c hc with hp0 | hc0
    · have := p.property.2.2.1; omega
    · have hdeg_eq : polyDeg p.val = polyDeg q.val := by
        have h := polyDeg_eq_of_polyEq hc
        rw [polyDeg_mul hp_ne hc_ne, hc0, Nat.add_zero] at h
        exact h
      have hlc := hc (polyDeg q.val)
      have hlc_mul : polyCoeff (polyMul p.val c) (polyDeg q.val) =
          k.mul (polyCoeff p.val (polyDeg p.val)) (polyCoeff c 0) := by
        have h := polyCoeff_mul_deg p.val c
        rw [hc0, Nat.add_zero, hdeg_eq] at h
        rw [← hdeg_eq] at h
        rw [← hdeg_eq]
        exact h
      rw [hlc_mul, p.property.2.1.1, q.property.2.1.1, k.one_mul] at hlc
      have hc1 : PolyEq c (polyOne k) := fun i => by
        rw [polyDeg_zero_eq_const hc0 i, hlc]
        cases i <;> rfl
      have hpq : PolyEq p.val q.val :=
        polyEq_trans (polyEq_symm (polyMul_one p.val))
          (polyEq_trans (polyMul_congr (polyEq_refl p.val) (polyEq_symm hc1)) hc)
      apply Subtype.ext
      rw [← p.property.1, ← q.property.1]
      exact polyTrim_eq_of_polyEq hpq
  · rintro rfl
    exact polyDivides_refl p.val

-- Valuation HasOrdAt: existence, uniqueness, and additivity
private theorem exists_hasOrdAt_aux (p : MonicIrred k) :
    ∀ n : Nat, ∀ f : Poly k, IsNonzero f → polyDeg f ≤ n → ∃ m : Nat, HasOrdAt p.val f m := by
  intro n
  induction n with
  | zero =>
      intro f hf hdeg
      refine ⟨0, ⟨f, polyOne_mul f⟩, fun hd1 => ?_⟩
      have hle := polyDeg_le_of_divides hf hd1
      have hdp : polyDeg (polyPow p.val 1) = polyDeg p.val := by
        rw [polyDeg_pow (monicIrred_nonzero p) 1, Nat.one_mul]
      have h1 := p.property.2.2.1
      rw [hdp] at hle
      omega
  | succ n ih =>
      intro f hf hdeg
      rcases poly_divMod f p.val (monicIrred_nonzero p) with ⟨q, r, hqr, hr⟩
      rcases polyIsZero_dec r with hr0 | hrne
      · -- p ∣ f with f = p * q
        have hfq : PolyEq (polyMul p.val q) f :=
          polyEq_symm (polyEq_trans hqr (polyEq_trans (polyAdd_congr (polyEq_refl _) hr0) (polyAdd_zero _)))
        have hq_ne : IsNonzero q := fun hz => hf (polyEq_trans (polyEq_symm hfq)
          (polyEq_trans (polyMul_congr (polyEq_refl p.val) hz) (polyMul_zero p.val)))
        have hq_deg : polyDeg q ≤ n := by
          have hd := polyDeg_eq_of_polyEq hfq
          rw [polyDeg_mul (monicIrred_nonzero p) hq_ne] at hd
          have h1 := p.property.2.2.1
          omega
        rcases ih q hq_ne hq_deg with ⟨m, hm1, hm2⟩
        refine ⟨m + 1, ?_, ?_⟩
        · rcases hm1 with ⟨w, hw⟩
          refine ⟨w, ?_⟩
          simp only [polyPow]
          exact polyEq_trans (polyMul_assoc p.val (polyPow p.val m) w)
            (polyEq_trans (polyMul_congr (polyEq_refl p.val) hw) hfq)
        · intro hdiv
          rcases hdiv with ⟨w, hw⟩
          simp only [polyPow] at hw
          have hqdiv : PolyEq (polyMul (polyPow p.val (m + 1)) w) q :=
            polyMul_left_cancel (monicIrred_nonzero p)
              (polyEq_trans (polyEq_symm (polyMul_assoc p.val (polyPow p.val (m + 1)) w))
                (polyEq_trans hw (polyEq_symm hfq)))
          exact hm2 ⟨w, hqdiv⟩
      · -- r ≠ 0 with deg r < deg p => ¬ p ∣ f
        refine ⟨0, ⟨f, polyOne_mul f⟩, fun hdiv => ?_⟩
        rcases hdiv with ⟨w, hw⟩
        have hpw : PolyEq (polyMul p.val w) f :=
          polyEq_trans (polyMul_congr (polyEq_symm (polyMul_one p.val)) (polyEq_refl w)) hw
        -- r = f - p*q = p*(w - q) => p ∣ r, contradiction since 0 < deg p and deg r < deg p
        have hpr : PolyDivides p.val r := by
          refine ⟨polySub w q, fun i => ?_⟩
          have h1 : polyCoeff (polyMul p.val (polySub w q)) i =
              k.add (polyCoeff (polyMul p.val w) i) (k.neg (polyCoeff (polyMul p.val q) i)) := by
            rw [polySub, polyLeft_distrib p.val w (polyNeg q) i, polyCoeff_add]
            congr 1
            have hsc : PolyEq (polyNeg q) (polyScale (k.neg k.one) q) := fun j => by
              rw [polyCoeff_neg, polyCoeff_scale, f_neg_mul, k.one_mul]
            rw [polyMul_congr (polyEq_refl p.val) hsc i, polyMul_comm p.val _ i,
                polyScale_mul (k.neg k.one) q p.val i, polyCoeff_scale, polyMul_comm q p.val i,
                f_neg_mul, k.one_mul]
          rw [h1, hpw i, hqr i, polyCoeff_add, k.add_comm (polyCoeff (polyMul p.val q) i),
              k.add_assoc, k.add_neg_cancel, f_add_zero]
        have hle := polyDeg_le_of_divides hrne hpr
        rcases hr with hr0' | hrlt
        · exact hrne hr0'
        · omega

private theorem exists_hasOrdAt (p : MonicIrred k) {f : Poly k} (hf : IsNonzero f) :
    ∃ m : Nat, HasOrdAt p.val f m :=
  exists_hasOrdAt_aux p (polyDeg f) f hf (Nat.le_refl _)

private theorem polyDivides_pow_of_le {p f : Poly k} {m n : Nat} (hmn : m ≤ n)
    (hd : PolyDivides (polyPow p n) f) : PolyDivides (polyPow p m) f := by
  have hpow : PolyEq (polyPow p n) (polyMul (polyPow p m) (polyPow p (n - m))) := by
    have hadd : m + (n - m) = n := by omega
    have h := polyPow_add p m (n - m)
    rw [hadd] at h
    exact h
  exact polyDivides_trans ⟨polyPow p (n - m), polyEq_symm hpow⟩ hd

private theorem hasOrdAt_unique {p f : Poly k} {m n : Nat}
    (hm : HasOrdAt p f m) (hn : HasOrdAt p f n) : m = n := by
  rcases Decidable.em (m < n) with hlt | hge
  · exact False.elim (hm.2 (polyDivides_pow_of_le (by omega) hn.1))
  · rcases Decidable.em (n < m) with hlt2 | hge2
    · exact False.elim (hn.2 (polyDivides_pow_of_le (by omega) hm.1))
    · omega

private theorem hasOrdAt_one (p : MonicIrred k) : HasOrdAt p.val (polyOne k) 0 := by
  refine ⟨⟨polyOne k, polyOne_mul _⟩, fun hd1 => ?_⟩
  have hle := polyDeg_le_of_divides polyOne_nonzero hd1
  have hdp : polyDeg (polyPow p.val 1) = polyDeg p.val := by
    rw [polyDeg_pow (monicIrred_nonzero p) 1, Nat.one_mul]
  have h1 := p.property.2.2.1
  rw [polyDeg_one, hdp] at hle
  omega

private theorem hasOrdAt_self (p : MonicIrred k) : HasOrdAt p.val p.val 1 := by
  refine ⟨⟨polyOne k, polyEq_trans (polyMul_one _) (polyMul_one _)⟩, fun hd2 => ?_⟩
  have hle := polyDeg_le_of_divides (monicIrred_nonzero p) hd2
  rw [polyDeg_pow (monicIrred_nonzero p) 2] at hle
  have h1 := p.property.2.2.1
  omega

private theorem hasOrdAt_other {p q : MonicIrred k} (hne : p ≠ q) :
    HasOrdAt p.val q.val 0 := by
  refine ⟨⟨q.val, polyOne_mul q.val⟩, fun hd1 => ?_⟩
  have hpd : PolyDivides p.val q.val :=
    (polyDivides_congr_left (polyMul_one p.val)).1 hd1
  exact hne ((monicIrred_dvd_iff p q).1 hpd)

private theorem hasOrdAt_mul (p : MonicIrred k) {f g : Poly k} {m n : Nat}
    (hm : HasOrdAt p.val f m) (hn : HasOrdAt p.val g n) :
    HasOrdAt p.val (polyMul f g) (m + n) := by
  rcases hm.1 with ⟨f', hf'⟩
  rcases hn.1 with ⟨g', hg'⟩
  have hp_ne := monicIrred_nonzero p
  have hf'_ndiv : ¬ PolyDivides p.val f' := fun ⟨w, hw⟩ => by
    apply hm.2
    refine ⟨w, ?_⟩
    have hpow := polyPow_add p.val m 1
    refine polyEq_trans (polyMul_congr hpow (polyEq_refl w)) ?_
    refine polyEq_trans (polyMul_assoc (polyPow p.val m) (polyPow p.val 1) w) ?_
    refine polyEq_trans (polyMul_congr (polyEq_refl _)
      (polyEq_trans (polyMul_congr (polyMul_one p.val) (polyEq_refl w)) hw)) hf'
  have hg'_ndiv : ¬ PolyDivides p.val g' := fun ⟨w, hw⟩ => by
    apply hn.2
    refine ⟨w, ?_⟩
    have hpow := polyPow_add p.val n 1
    refine polyEq_trans (polyMul_congr hpow (polyEq_refl w)) ?_
    refine polyEq_trans (polyMul_assoc (polyPow p.val n) (polyPow p.val 1) w) ?_
    refine polyEq_trans (polyMul_congr (polyEq_refl _)
      (polyEq_trans (polyMul_congr (polyMul_one p.val) (polyEq_refl w)) hw)) hg'
  have hfg : PolyEq (polyMul (polyPow p.val (m + n)) (polyMul f' g')) (polyMul f g) := by
    refine polyEq_trans (polyMul_congr (polyPow_add p.val m n) (polyEq_refl _)) ?_
    refine polyEq_trans (polyMul_assoc (polyPow p.val m) (polyPow p.val n) (polyMul f' g')) ?_
    refine polyEq_trans (polyMul_congr (polyEq_refl _)
      (polyEq_trans (polyEq_symm (polyMul_assoc (polyPow p.val n) f' g'))
        (polyEq_trans (polyMul_congr (polyMul_comm (polyPow p.val n) f') (polyEq_refl g'))
          (polyMul_assoc f' (polyPow p.val n) g')))) ?_
    refine polyEq_trans (polyEq_symm (polyMul_assoc (polyPow p.val m) f' (polyMul (polyPow p.val n) g'))) ?_
    exact polyMul_congr hf' hg'
  refine ⟨⟨polyMul f' g', hfg⟩, fun hdiv => ?_⟩
  rcases hdiv with ⟨w, hw⟩
  have hpw : PolyEq (polyMul (polyPow p.val (m + n)) (polyMul p.val w)) (polyMul f g) := by
    refine polyEq_trans (polyEq_symm (polyMul_assoc (polyPow p.val (m + n)) p.val w)) ?_
    refine polyEq_trans (polyMul_congr
      (polyEq_trans (polyMul_congr (polyEq_refl _) (polyEq_symm (polyMul_one p.val)))
        (polyEq_symm (polyPow_add p.val (m + n) 1))) (polyEq_refl w)) hw
  have hdvd_fg' : PolyDivides p.val (polyMul f' g') :=
    ⟨w, polyMul_left_cancel (polyPow_nonzero hp_ne (m + n))
      (polyEq_trans hpw (polyEq_symm hfg))⟩
  rcases irred_dvd_mul p.property.2.2 hdvd_fg' with h1 | h2
  · exact hf'_ndiv h1
  · exact hg'_ndiv h2

private theorem hasOrdAt_pow (p : MonicIrred k) {f : Poly k} {n : Nat}
    (hf : HasOrdAt p.val f n) (e : Nat) :
    HasOrdAt p.val (polyPow f e) (e * n) := by
  induction e with
  | zero =>
      simp only [polyPow, Nat.zero_mul]
      exact hasOrdAt_one p
  | succ e ih =>
      simp only [polyPow]
      have h := hasOrdAt_mul p hf ih
      have heq : n + e * n = (e + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]
      rw [heq] at h
      exact h

-- Existence of a monic irreducible factor for any polynomial of degree >= 1
private theorem polyScale_nonzero_eq {c : k.Carrier} (hc : c ≠ k.zero) {f : Poly k}
    (hf : IsNonzero f) : IsNonzero (polyScale c f) := by
  intro hz
  have hlc := hz (polyDeg f)
  rw [polyCoeff_scale, polyCoeff_zero] at hlc
  exact f_mul_ne_zero hc (polyCoeff_deg_ne_zero hf) hlc

private theorem polyDeg_scale {c : k.Carrier} (hc : c ≠ k.zero) {f : Poly k}
    (hf : IsNonzero f) : polyDeg (polyScale c f) = polyDeg f := by
  apply polyDeg_eq_of_lead
  · rw [polyCoeff_scale]
    exact f_mul_ne_zero hc (polyCoeff_deg_ne_zero hf)
  · intro i hi
    rw [polyCoeff_scale, polyCoeff_gt_deg f i hi, f_mul_zero]

private theorem exists_monicIrred_dvd_aux :
    ∀ n : Nat, ∀ f : Poly k, 1 ≤ polyDeg f → polyDeg f ≤ n →
      ∃ p : MonicIrred k, PolyDivides p.val f := by
  intro n
  induction n with
  | zero => intro f h1 h0; omega
  | succ n ih =>
      intro f h1 hle
      have hf_ne : IsNonzero f := fun hz => by
        have h0 : polyDeg (polyZero k) = 0 := rfl; have := polyDeg_eq_of_polyEq hz; omega
      rcases Classical.em (IsIrred f) with hirr | hnot
      · let lc := polyCoeff f (polyDeg f)
        have hlc : lc ≠ k.zero := polyCoeff_deg_ne_zero hf_ne
        have hinv : k.inv lc ≠ k.zero := fun h0 => by
          have h1' := k.mul_inv_cancel lc hlc
          rw [h0, f_mul_zero] at h1'
          exact k.one_ne_zero h1'.symm
        let fm := polyTrim (polyScale (k.inv lc) f)
        have hfm_eq : PolyEq fm (polyScale (k.inv lc) f) := fun i => polyCoeff_trim _ i
        have hfm_deg : polyDeg fm = polyDeg f :=
          (polyDeg_eq_of_polyEq hfm_eq).trans (polyDeg_scale hinv hf_ne)
        have hfm_monic : IsMonic fm := by
          refine ⟨?_, fun i hi => polyCoeff_gt_deg fm i hi⟩
          rw [hfm_eq (polyDeg fm), hfm_deg, polyCoeff_scale, f_inv_mul_cancel hlc]
        have hfm_irred : IsIrred fm := by
          refine ⟨by omega, fun a b hab => ?_⟩
          have hab_f : PolyEq (polyMul (polyScale lc a) b) f := fun i => by
            rw [polyScale_mul lc a b i, polyCoeff_scale, hab i, hfm_eq i, polyCoeff_scale,
                ← k.mul_assoc, k.mul_inv_cancel lc hlc, k.one_mul]
          rcases hirr.2 (polyScale lc a) b hab_f with ha0 | hb0
          · left
            rcases polyIsZero_dec a with ha_z | ha_ne
            · exact polyDeg_eq_of_polyEq ha_z
            · rw [polyDeg_scale hlc ha_ne] at ha0; exact ha0
          · exact Or.inr hb0
        have hdvd : PolyDivides fm f := by
          refine ⟨[lc], fun i => ?_⟩
          rw [polyMul_congr hfm_eq (polyEq_refl [lc]) i, polyMul_comm _ [lc] i]
          simp only [polyMul, polyCoeff_add, polyCoeff_scale]
          have hz : polyCoeff [k.zero] i = k.zero := by cases i <;> rfl
          rw [hz, f_add_zero, ← k.mul_assoc, k.mul_inv_cancel lc hlc, k.one_mul]
        exact ⟨⟨fm, polyTrim_idem _, hfm_monic, hfm_irred⟩, hdvd⟩
      · have hfac : ∃ a b : Poly k, PolyEq (polyMul a b) f ∧ 1 ≤ polyDeg a ∧ 1 ≤ polyDeg b := by
          apply Classical.byContradiction
          intro hno
          apply hnot
          refine ⟨h1, fun a b hab => ?_⟩
          apply Classical.byContradiction
          intro hboth
          apply hno
          refine ⟨a, b, hab, ?_, ?_⟩
          · rcases Decidable.em (polyDeg a = 0) with h0 | hne
            · exact False.elim (hboth (Or.inl h0))
            · omega
          · rcases Decidable.em (polyDeg b = 0) with h0 | hne
            · exact False.elim (hboth (Or.inr h0))
            · omega
        rcases hfac with ⟨a, b, hab, ha1, hb1⟩
        have ha_ne : IsNonzero a := fun hz => by have h0 : polyDeg (polyZero k) = 0 := rfl; have := polyDeg_eq_of_polyEq hz; omega
        have hb_ne : IsNonzero b := fun hz => by have h0 : polyDeg (polyZero k) = 0 := rfl; have := polyDeg_eq_of_polyEq hz; omega
        have hdeg_sum := polyDeg_eq_of_polyEq hab
        rw [polyDeg_mul ha_ne hb_ne] at hdeg_sum
        have ha_le : polyDeg a ≤ n := by omega
        rcases ih a ha1 ha_le with ⟨p, hpa⟩
        exact ⟨p, polyDivides_trans hpa ⟨b, hab⟩⟩

private theorem exists_monicIrred_dvd {f : Poly k} (h1 : 1 ≤ polyDeg f) :
    ∃ p : MonicIrred k, PolyDivides p.val f :=
  exists_monicIrred_dvd_aux (polyDeg f) f h1 (Nat.le_refl _)

-- Euclid's theorem: k[x] has infinitely many monic irreducible polynomials over ANY field k
private def prodMonicIrred (k : FieldK) : List (MonicIrred k) → Poly k
  | [] => polyOne k
  | p :: ps => polyMul p.val (prodMonicIrred k ps)

private theorem prodMonicIrred_nonzero (L : List (MonicIrred k)) :
    IsNonzero (prodMonicIrred k L) := by
  induction L with
  | nil => exact polyOne_nonzero
  | cons p ps ih => exact polyMul_nonzero (monicIrred_nonzero p) ih

private theorem mem_dvd_prodMonicIrred {L : List (MonicIrred k)} {p : MonicIrred k}
    (hp : p ∈ L) : PolyDivides p.val (prodMonicIrred k L) := by
  induction L with
  | nil => cases hp
  | cons q qs ih =>
      simp only [prodMonicIrred]
      cases hp with
      | head => exact ⟨prodMonicIrred k qs, polyEq_refl _⟩
      | tail _ hmem =>
          rcases ih hmem with ⟨w, hw⟩
          refine ⟨polyMul q.val w, ?_⟩
          refine polyEq_trans (polyEq_symm (polyMul_assoc p.val q.val w)) ?_
          refine polyEq_trans (polyMul_congr (polyMul_comm p.val q.val) (polyEq_refl w)) ?_
          exact polyEq_trans (polyMul_assoc q.val p.val w) (polyMul_congr (polyEq_refl q.val) hw)

private theorem exists_monicIrred_not_mem (L : List (MonicIrred k)) :
    ∃ q : MonicIrred k, q ∉ L := by
  let P := prodMonicIrred k L
  have hP_ne : IsNonzero P := prodMonicIrred_nonzero L
  let xP := polyMul (polyX k) P
  have hxP_ne : IsNonzero xP := polyMul_nonzero polyX_nonzero hP_ne
  have hxP_deg : polyDeg xP = 1 + polyDeg P := by
    rw [polyDeg_mul polyX_nonzero hP_ne, polyDeg_X]
  let F := polyAdd xP (polyOne k)
  have hF_deg : polyDeg F = 1 + polyDeg P := by
    apply polyDeg_eq_of_lead F (1 + polyDeg P)
    · rw [polyCoeff_add, polyCoeff_one, if_neg (by omega), f_add_zero, ← hxP_deg]
      exact polyCoeff_deg_ne_zero hxP_ne
    · intro i hi
      rw [polyCoeff_add, polyCoeff_gt_deg xP i (by omega), polyCoeff_one, if_neg (by omega), k.zero_add]
  rcases exists_monicIrred_dvd (f := F) (by omega) with ⟨q, hqF⟩
  refine ⟨q, fun hmem => ?_⟩
  have hqP : PolyDivides q.val P := mem_dvd_prodMonicIrred hmem
  rcases hqP with ⟨w1, hw1⟩
  rcases hqF with ⟨w2, hw2⟩
  -- q ∣ F - x*P = 1, impossible since deg q >= 1
  have hq1 : PolyDivides q.val (polyOne k) := by
    refine ⟨polySub w2 (polyMul (polyX k) w1), fun i => ?_⟩
    have hsub : polyCoeff (polyMul q.val (polySub w2 (polyMul (polyX k) w1))) i =
        k.add (polyCoeff (polyMul q.val w2) i) (k.neg (polyCoeff (polyMul q.val (polyMul (polyX k) w1)) i)) := by
      rw [polySub, polyLeft_distrib q.val w2 (polyNeg (polyMul (polyX k) w1)) i, polyCoeff_add]
      congr 1
      have hsc : PolyEq (polyNeg (polyMul (polyX k) w1))
          (polyScale (k.neg k.one) (polyMul (polyX k) w1)) := fun j => by
        rw [polyCoeff_neg, polyCoeff_scale, f_neg_mul, k.one_mul]
      rw [polyMul_congr (polyEq_refl q.val) hsc i, polyMul_comm q.val _ i,
          polyScale_mul (k.neg k.one) _ q.val i, polyCoeff_scale, polyMul_comm _ q.val i,
          f_neg_mul, k.one_mul]
    have hqxw : polyCoeff (polyMul q.val (polyMul (polyX k) w1)) i = polyCoeff xP i := by
      have h1 : PolyEq (polyMul q.val (polyMul (polyX k) w1)) (polyMul (polyX k) (polyMul q.val w1)) :=
        polyEq_trans (polyEq_symm (polyMul_assoc q.val (polyX k) w1))
          (polyEq_trans (polyMul_congr (polyMul_comm q.val (polyX k)) (polyEq_refl w1))
            (polyMul_assoc (polyX k) q.val w1))
      exact (polyEq_trans h1 (polyMul_congr (polyEq_refl (polyX k)) hw1)) i
    rw [hsub, hw2 i, hqxw, polyCoeff_add, k.add_comm (polyCoeff xP i),
        k.add_assoc, k.add_neg_cancel, f_add_zero]
  have hle := polyDeg_le_of_divides polyOne_nonzero hq1
  rw [polyDeg_one] at hle
  have := q.property.2.2.1
  omega

end PolyUFD

-- ============================================================================
-- Section 4: Gluing Charts, Global Sections O_X(X) = k[x], and Zariski Topology
-- ============================================================================

section GluingAndTopology

variable {k : FieldK}

private theorem embedU1_inj {p₁ p₂ : MonicIrred k}
    (h : embedU1 (k := k) p₁ = embedU1 p₂) : p₁ = p₂ := by
  unfold embedU1 at h
  rcases Decidable.em (p₁.val = polyX k) with h1 | h1
  · rw [dif_pos h1] at h
    rcases Decidable.em (p₂.val = polyX k) with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · rw [dif_neg h2] at h; cases h
  · rw [dif_neg h1] at h
    rcases Decidable.em (p₂.val = polyX k) with h2 | h2
    · rw [dif_pos h2] at h; cases h
    · rw [dif_neg h2] at h
      injection h

private theorem embedU2_inj {p₁ p₂ : MonicIrred k}
    (h : embedU2 (k := k) p₁ = embedU2 p₂) : p₁ = p₂ := by
  unfold embedU2 at h
  rcases Decidable.em (p₁.val = polyX k) with h1 | h1
  · rw [dif_pos h1] at h
    rcases Decidable.em (p₂.val = polyX k) with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · rw [dif_neg h2] at h; cases h
  · rw [dif_neg h1] at h
    rcases Decidable.em (p₂.val = polyX k) with h2 | h2
    · rw [dif_pos h2] at h; cases h
    · rw [dif_neg h2] at h
      injection h

private theorem embedU1_eq_embedU2 {p : MonicIrred k} (hne : p.val ≠ polyX k) :
    embedU1 p = embedU2 p := by
  unfold embedU1 embedU2
  rw [dif_neg hne, dif_neg hne]

private theorem charts_cover (q : DoubleOriginPt k) :
    (∃ p, embedU1 p = q) ∨ (∃ p, embedU2 p = q) := by
  cases q with
  | q1 =>
      left
      refine ⟨polyXIrred k, ?_⟩
      unfold embedU1
      have hx : (polyXIrred k).val = polyX k := rfl; rw [dif_pos hx]
  | q2 =>
      right
      refine ⟨polyXIrred k, ?_⟩
      unfold embedU2
      have hx : (polyXIrred k).val = polyX k := rfl; rw [dif_pos hx]
  | away p hne =>
      left
      refine ⟨p, ?_⟩
      unfold embedU1
      rw [dif_neg hne]

private def globalSectionEquiv (k : FieldK) : GlobalSection k ≃ CanonicalPoly k where
  toFun s := ⟨s.val.1, s.property.1⟩
  invFun f := ⟨(f.val, f.val), f.property, f.property, 0, polyEq_refl _⟩
  left_inv s := by
    apply Subtype.ext
    rcases s.property with ⟨ht1, ht2, n, hn⟩
    have heq : PolyEq s.val.1 s.val.2 :=
      polyMul_left_cancel (polyPow_nonzero polyX_nonzero n) hn
    have hlist : s.val.1 = s.val.2 := by
      rw [← ht1, ← ht2]
      exact polyTrim_eq_of_polyEq heq
    exact Prod.ext rfl hlist
  right_inv f := Subtype.ext rfl

-- Helper: any nonempty Zariski-open subset of X is cofinite on MonicIrred k (via embedU1 and embedU2)
private theorem zariskiOpen_cofinite {U : DoubleOriginPt k → Prop}
    (hopen : IsZariskiOpen U) (hne : ∃ q, U q) :
    ∃ L : List (MonicIrred k), ∀ p : MonicIrred k, p ∉ L →
      U (embedU1 p) ∧ U (embedU2 p) := by
  rcases hopen with ⟨h1, h2⟩
  rcases h1 with hall1 | ⟨L1, hL1⟩
  · rcases h2 with hall2 | ⟨L2, hL2⟩
    · rcases hne with ⟨q, hUq⟩
      rcases charts_cover q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact False.elim (hall1 p hUq)
      · exact False.elim (hall2 p hUq)
    · -- hall1 says ¬ U (embedU1 p) for all p, so for p ≠ x, ¬ U (embedU2 p), so all p ≠ x are in L2
      exfalso
      rcases exists_monicIrred_not_mem (polyXIrred k :: L2) with ⟨q, hq⟩
      have hqne : q.val ≠ polyX k := fun h => hq (List.mem_cons_self .. |> fun hm => by
        have hqx : q = polyXIrred k := Subtype.ext h
        rw [hqx]; exact hm)
      have hnotU1 : ¬ U (embedU1 q) := hall1 q
      rw [embedU1_eq_embedU2 hqne] at hnotU1
      have hin : q ∈ L2 := hL2 q hnotU1
      exact hq (List.mem_cons_of_mem _ hin)
  · rcases h2 with hall2 | ⟨L2, hL2⟩
    · exfalso
      rcases exists_monicIrred_not_mem (polyXIrred k :: L1) with ⟨q, hq⟩
      have hqne : q.val ≠ polyX k := fun h => hq (by
        have hqx : q = polyXIrred k := Subtype.ext h
        rw [hqx]; exact List.mem_cons_self ..)
      have hnotU2 : ¬ U (embedU2 q) := hall2 q
      rw [← embedU1_eq_embedU2 hqne] at hnotU2
      exact hq (List.mem_cons_of_mem _ (hL1 q hnotU2))
    · refine ⟨L1 ++ L2, fun p hp => ?_⟩
      have hp1 : p ∉ L1 := fun h => hp (List.mem_append_left L2 h)
      have hp2 : p ∉ L2 := fun h => hp (List.mem_append_right L1 h)
      exact ⟨Classical.byContradiction (fun h => hp1 (hL1 p h)),
             Classical.byContradiction (fun h => hp2 (hL2 p h))⟩

private theorem doubleOrigin_irreducible {U V : DoubleOriginPt k → Prop}
    (hU : IsZariskiOpen U) (hV : IsZariskiOpen V)
    (hneU : ∃ q, U q) (hneV : ∃ q, V q) : ∃ q, U q ∧ V q := by
  rcases zariskiOpen_cofinite hU hneU with ⟨LU, hLU⟩
  rcases zariskiOpen_cofinite hV hneV with ⟨LV, hLV⟩
  rcases exists_monicIrred_not_mem (LU ++ LV) with ⟨p, hp⟩
  have hpU : p ∉ LU := fun h => hp (List.mem_append_left LV h)
  have hpV : p ∉ LV := fun h => hp (List.mem_append_right LU h)
  exact ⟨embedU1 p, (hLU p hpU).1, (hLV p hpV).1⟩

private theorem chartU1_open_not_closed :
    IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) ∧
    ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) := by
  constructor
  · constructor
    · right
      refine ⟨[], fun p hp => False.elim (hp ⟨p, rfl⟩)⟩
    · right
      refine ⟨[polyXIrred k], fun p hp => ?_⟩
      rcases Decidable.em (p.val = polyX k) with hx | hne
      · have : p = polyXIrred k := Subtype.ext hx
        rw [this]; exact List.mem_cons_self ..
      · exact False.elim (hp ⟨p, embedU1_eq_embedU2 hne⟩)
  · intro hcl
    rcases hcl.2 with hall2 | ⟨L2, hL2⟩
    · rcases hall2 (polyXIrred k) with ⟨p, hp⟩
      unfold embedU2 at hp
      have hx : (polyXIrred k).val = polyX k := rfl; rw [dif_pos hx] at hp
      unfold embedU1 at hp
      rcases Decidable.em (p.val = polyX k) with h1 | h1
      · rw [dif_pos h1] at hp; cases hp
      · rw [dif_neg h1] at hp; cases hp
    · rcases exists_monicIrred_not_mem (polyXIrred k :: L2) with ⟨p, hp⟩
      have hne : p.val ≠ polyX k := fun h => hp (by
        have : p = polyXIrred k := Subtype.ext h
        rw [this]; exact List.mem_cons_self ..)
      have hin : p ∈ L2 := hL2 p ⟨p, embedU1_eq_embedU2 hne⟩
      exact hp (List.mem_cons_of_mem _ hin)

private theorem chartU2_open_not_closed :
    IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) ∧
    ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) := by
  constructor
  · constructor
    · right
      refine ⟨[polyXIrred k], fun p hp => ?_⟩
      rcases Decidable.em (p.val = polyX k) with hx | hne
      · have : p = polyXIrred k := Subtype.ext hx
        rw [this]; exact List.mem_cons_self ..
      · exact False.elim (hp ⟨p, (embedU1_eq_embedU2 hne).symm⟩)
    · right
      refine ⟨[], fun p hp => False.elim (hp ⟨p, rfl⟩)⟩
  · intro hcl
    rcases hcl.1 with hall1 | ⟨L1, hL1⟩
    · rcases hall1 (polyXIrred k) with ⟨p, hp⟩
      unfold embedU1 at hp
      have hx : (polyXIrred k).val = polyX k := rfl; rw [dif_pos hx] at hp
      unfold embedU2 at hp
      rcases Decidable.em (p.val = polyX k) with h1 | h1
      · rw [dif_pos h1] at hp; cases hp
      · rw [dif_neg h1] at hp; cases hp
    · rcases exists_monicIrred_not_mem (polyXIrred k :: L1) with ⟨p, hp⟩
      have hne : p.val ≠ polyX k := fun h => hp (by
        have : p = polyXIrred k := Subtype.ext h
        rw [this]; exact List.mem_cons_self ..)
      have hin : p ∈ L1 := hL1 p ⟨p, (embedU1_eq_embedU2 hne).symm⟩
      exact hp (List.mem_cons_of_mem _ hin)

private theorem infinite_closed_eq_univ {Z : DoubleOriginPt k → Prop}
    (hcl : IsZariskiClosed Z)
    (hinf : ¬ ∃ L : List (DoubleOriginPt k), ∀ q, Z q → q ∈ L) :
    ∀ q, Z q := by
  rcases hcl with ⟨h1, h2⟩
  rcases h1 with hall1 | ⟨L1, hL1⟩
  · rcases h2 with hall2 | ⟨L2, hL2⟩
    · intro q
      rcases charts_cover q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact hall1 p
      · exact hall2 p
    · exfalso
      rcases exists_monicIrred_not_mem (polyXIrred k :: L2) with ⟨p, hp⟩
      have hne : p.val ≠ polyX k := fun h => hp (by
        have : p = polyXIrred k := Subtype.ext h
        rw [this]; exact List.mem_cons_self ..)
      have hZp : Z (embedU2 p) := by rw [← embedU1_eq_embedU2 hne]; exact hall1 p
      exact hp (List.mem_cons_of_mem _ (hL2 p hZp))
  · rcases h2 with hall2 | ⟨L2, hL2⟩
    · exfalso
      rcases exists_monicIrred_not_mem (polyXIrred k :: L1) with ⟨p, hp⟩
      have hne : p.val ≠ polyX k := fun h => hp (by
        have : p = polyXIrred k := Subtype.ext h
        rw [this]; exact List.mem_cons_self ..)
      have hZp : Z (embedU1 p) := by rw [embedU1_eq_embedU2 hne]; exact hall2 p
      exact hp (List.mem_cons_of_mem _ (hL1 p hZp))
    · exfalso
      apply hinf
      refine ⟨L1.map embedU1 ++ L2.map embedU2, fun q hZq => ?_⟩
      rcases charts_cover q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := embedU1) (hL1 p hZq))
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := embedU2) (hL2 p hZq))

end GluingAndTopology

-- ============================================================================
-- Section 5: 0-Cycles, Rational Equivalence, Chow Ring A^*(X) = Z[eps]/(eps^2), and Pic(X)
-- ============================================================================

section ChowRingAndPic

variable {k : FieldK}

private theorem polyListEqb_eq_true_iff (a b : Poly k) :
    polyListEqb a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons x xs ih =>
      cases b with
      | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | cons y ys =>
          simp only [polyListEqb, Bool.and_eq_true]
          constructor
          · rintro ⟨hxy, hxs⟩
            have hx : x = y := by
              cases hd : k.decEq x y with
              | isTrue ht => exact ht
              | isFalse _ => rw [hd] at hxy; cases hxy
            rw [hx, (ih ys).1 hxs]
          · intro h
            injection h with hx hxs
            subst hx
            refine ⟨?_, (ih ys).2 hxs⟩
            cases hd : k.decEq x x with
            | isTrue _ => rfl
            | isFalse hf => exact False.elim (hf rfl)

private theorem ptEqb_eq_true_iff (q₁ q₂ : DoubleOriginPt k) :
    ptEqb q₁ q₂ = true ↔ q₁ = q₂ := by
  cases q₁ with
  | q1 =>
      cases q₂ with
      | q1 => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | q2 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | away _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | q2 =>
      cases q₂ with
      | q1 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | q2 => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | away _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | away p1 h1 =>
      cases q₂ with
      | q1 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | q2 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | away p2 h2 =>
          simp only [ptEqb]
          constructor
          · intro h
            have hval : p1.val = p2.val := (polyListEqb_eq_true_iff p1.val p2.val).1 h
            have hp : p1 = p2 := Subtype.ext hval
            subst hp; rfl
          · intro h
            injection h with hp
            subst hp
            exact (polyListEqb_eq_true_iff p1.val p1.val).2 rfl

private theorem ptEqb_self (q : DoubleOriginPt k) : ptEqb q q = true :=
  (ptEqb_eq_true_iff q q).2 rfl

private theorem ptEqb_of_ne {q₁ q₂ : DoubleOriginPt k} (h : q₁ ≠ q₂) : ptEqb q₁ q₂ = false := by
  cases hb : ptEqb q₁ q₂ with
  | false => rfl
  | true => exact False.elim (h ((ptEqb_eq_true_iff q₁ q₂).1 hb))

private theorem zcCoeff_zero (q : DoubleOriginPt k) : zcCoeff (zcZero (k := k)) q = 0 := rfl

private theorem zcCoeff_point (q₀ q : DoubleOriginPt k) :
    zcCoeff (zcPoint q₀) q = if ptEqb q₀ q then 1 else 0 := by
  unfold zcPoint
  simp only [zcCoeff, Int.add_zero]

private theorem zcCoeff_add (z₁ z₂ : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcAdd z₁ z₂) q = zcCoeff z₁ q + zcCoeff z₂ q := by
  induction z₁ with
  | nil => simp only [zcAdd, List.nil_append, zcCoeff, Int.zero_add]
  | cons e rest ih =>
      rcases e with ⟨q', c⟩
      simp only [zcAdd, List.cons_append, zcCoeff] at ih ⊢
      rw [ih, Int.add_assoc]

private theorem zcCoeff_neg (z : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcNeg z) q = -zcCoeff z q := by
  induction z with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨q', c⟩
      simp only [zcNeg, List.map_cons, zcCoeff] at ih ⊢
      rw [ih]
      cases ptEqb q' q <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem zcCoeff_smul (n : Int) (z : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcSmul n z) q = n * zcCoeff z q := by
  induction z with
  | nil => simp only [zcSmul, List.map_nil, zcCoeff, Int.mul_zero]
  | cons e rest ih =>
      rcases e with ⟨q', c⟩
      simp only [zcSmul, List.map_cons, zcCoeff] at ih ⊢
      rw [ih, Int.mul_add]
      cases ptEqb q' q
      · simp only [Bool.false_eq_true, ite_false, Int.mul_zero]
      · simp only [ite_true]

-- Underlying MonicIrred of a DoubleOriginPt
private def ptIrred : DoubleOriginPt k → MonicIrred k
  | .q1 => polyXIrred k
  | .q2 => polyXIrred k
  | .away p _ => p

private theorem ptIrred_val (q : DoubleOriginPt k) : (ptIrred q).val = ptPoly q := by
  cases q <;> rfl

-- Operations on RatFun k
private def ratFunOne (k : FieldK) : RatFun k :=
  ⟨polyOne k, polyOne k, polyOne_nonzero, polyOne_nonzero⟩

private def ratFunInv (r : RatFun k) : RatFun k :=
  ⟨r.den, r.num, r.den_ne, r.num_ne⟩

private def ratFunMul (r₁ r₂ : RatFun k) : RatFun k :=
  ⟨polyMul r₁.num r₂.num, polyMul r₁.den r₂.den,
   polyMul_nonzero r₁.num_ne r₂.num_ne, polyMul_nonzero r₁.den_ne r₂.den_ne⟩

private def ratFunPowNat (p : MonicIrred k) (n : Nat) : RatFun k :=
  ⟨polyPow p.val n, polyOne k, polyPow_nonzero (monicIrred_nonzero p) n, polyOne_nonzero⟩

private def ratFunPowInt (p : MonicIrred k) (c : Int) : RatFun k :=
  if 0 ≤ c then ratFunPowNat p c.toNat
  else ratFunInv (ratFunPowNat p (-c).toNat)

private theorem isPrincipalDivisor_of_coeff_eq {r : RatFun k} {z₁ z₂ : ZeroCycle k}
    (h : IsPrincipalDivisor r z₁) (heq : ∀ q, zcCoeff z₁ q = zcCoeff z₂ q) :
    IsPrincipalDivisor r z₂ := fun q => by
  rcases h q with ⟨a, b, ha, hb, hq⟩
  exact ⟨a, b, ha, hb, (heq q).symm.trans hq⟩

private theorem isPrincipalDivisor_one : IsPrincipalDivisor (ratFunOne k) (zcZero (k := k)) :=
  fun q => by
    refine ⟨0, 0, ?_, ?_, rfl⟩
    · rw [← ptIrred_val q]; exact hasOrdAt_one (ptIrred q)
    · rw [← ptIrred_val q]; exact hasOrdAt_one (ptIrred q)

private theorem isPrincipalDivisor_inv {r : RatFun k} {z : ZeroCycle k}
    (h : IsPrincipalDivisor r z) : IsPrincipalDivisor (ratFunInv r) (zcNeg z) := fun q => by
  rcases h q with ⟨a, b, ha, hb, hq⟩
  refine ⟨b, a, hb, ha, ?_⟩
  rw [zcCoeff_neg, hq]
  omega

private theorem isPrincipalDivisor_mul {r₁ r₂ : RatFun k} {z₁ z₂ : ZeroCycle k}
    (h₁ : IsPrincipalDivisor r₁ z₁) (h₂ : IsPrincipalDivisor r₂ z₂) :
    IsPrincipalDivisor (ratFunMul r₁ r₂) (zcAdd z₁ z₂) := fun q => by
  rcases h₁ q with ⟨a₁, b₁, ha₁, hb₁, hq₁⟩
  rcases h₂ q with ⟨a₂, b₂, ha₂, hb₂, hq₂⟩
  rw [← ptIrred_val q] at ha₁ hb₁ ha₂ hb₂
  refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_⟩
  · rw [← ptIrred_val q]; exact hasOrdAt_mul (ptIrred q) ha₁ ha₂
  · rw [← ptIrred_val q]; exact hasOrdAt_mul (ptIrred q) hb₁ hb₂
  · rw [zcCoeff_add, hq₁, hq₂]
    omega

private theorem isPrincipalDivisor_powNat (p : MonicIrred k) (n : Nat)
    (q : DoubleOriginPt k) :
    ∃ a b : Nat, HasOrdAt (ptPoly q) (ratFunPowNat p n).num a ∧
      HasOrdAt (ptPoly q) (ratFunPowNat p n).den b ∧
      (if ptIrred q = p then (n : Int) else 0) = (a : Int) - (b : Int) := by
  rw [← ptIrred_val q]
  rcases Decidable.em (ptIrred q = p) with heq | hne
  · refine ⟨n, 0, ?_, hasOrdAt_one (ptIrred q), ?_⟩
    · rw [heq]
      have h := hasOrdAt_pow p (hasOrdAt_self p) n
      rw [Nat.mul_one] at h
      exact h
    · rw [if_pos heq]; omega
  · refine ⟨0, 0, ?_, hasOrdAt_one (ptIrred q), ?_⟩
    · have h := hasOrdAt_pow (ptIrred q) (hasOrdAt_other hne) n
      rw [Nat.mul_zero] at h
      exact h
    · rw [if_neg hne]; rfl

private theorem isPrincipalDivisor_powInt (p : MonicIrred k) (c : Int)
    (q : DoubleOriginPt k) :
    ∃ a b : Nat, HasOrdAt (ptPoly q) (ratFunPowInt p c).num a ∧
      HasOrdAt (ptPoly q) (ratFunPowInt p c).den b ∧
      (if ptIrred q = p then c else 0) = (a : Int) - (b : Int) := by
  unfold ratFunPowInt
  rcases Decidable.em (0 ≤ c) with hpos | hneg
  · rw [if_pos hpos]
    rcases isPrincipalDivisor_powNat p c.toNat q with ⟨a, b, ha, hb, hval⟩
    refine ⟨a, b, ha, hb, ?_⟩
    have hc : (c.toNat : Int) = c := by omega
    rw [← hval, hc]
  · rw [if_neg hneg]
    rcases isPrincipalDivisor_powNat p (-c).toNat q with ⟨a, b, ha, hb, hval⟩
    refine ⟨b, a, hb, ha, ?_⟩
    have hc : ((-c).toNat : Int) = -c := by omega
    rcases Decidable.em (ptIrred q = p) with heq | hne
    · rw [if_pos heq] at hval ⊢; omega
    · rw [if_neg hne] at hval ⊢; omega

-- Origin-difference invariant phi(z) = z(q1) - z(q2)
private def phi (z : ZeroCycle k) : Int :=
  zcCoeff z .q1 - zcCoeff z .q2

private theorem phi_add (z₁ z₂ : ZeroCycle k) : phi (zcAdd z₁ z₂) = phi z₁ + phi z₂ := by
  unfold phi
  rw [zcCoeff_add, zcCoeff_add]
  omega

private theorem phi_neg (z : ZeroCycle k) : phi (zcNeg z) = -phi z := by
  unfold phi
  rw [zcCoeff_neg, zcCoeff_neg]
  omega

private theorem phi_smul (n : Int) (z : ZeroCycle k) : phi (zcSmul n z) = n * phi z := by
  unfold phi
  rw [zcCoeff_smul, zcCoeff_smul, Int.mul_sub]

private theorem phi_eq_zero_of_principal {r : RatFun k} {z : ZeroCycle k}
    (h : IsPrincipalDivisor r z) : phi z = 0 := by
  rcases h .q1 with ⟨a₁, b₁, ha₁, hb₁, hq₁⟩
  rcases h .q2 with ⟨a₂, b₂, ha₂, hb₂, hq₂⟩
  -- ptPoly .q1 = polyX k = ptPoly .q2!
  have ha : a₁ = a₂ := hasOrdAt_unique ha₁ ha₂
  have hb : b₁ = b₂ := hasOrdAt_unique hb₁ hb₂
  unfold phi
  rw [hq₁, hq₂, ha, hb]
  omega

private theorem phi_eq_of_ratEquiv {z₁ z₂ : ZeroCycle k} (h : RatEquiv z₁ z₂) :
    phi z₁ = phi z₂ := by
  rcases h with ⟨r, hr⟩
  have h0 := phi_eq_zero_of_principal hr
  rw [phi_add, phi_neg] at h0
  omega

-- Converse: any 0-cycle with phi(z) = 0 is a principal divisor!
private def awayRatFun : ZeroCycle k → RatFun k
  | [] => ratFunOne k
  | (.q1, _) :: rest => awayRatFun rest
  | (.q2, _) :: rest => awayRatFun rest
  | (.away p _, c) :: rest => ratFunMul (ratFunPowInt p c) (awayRatFun rest)

private theorem awayRatFun_ord (z : ZeroCycle k) (q : DoubleOriginPt k) :
    ∃ a b : Nat, HasOrdAt (ptPoly q) (awayRatFun z).num a ∧
      HasOrdAt (ptPoly q) (awayRatFun z).den b ∧
      (match q with | .q1 => 0 | .q2 => 0 | .away _ _ => zcCoeff z q) = (a : Int) - (b : Int) := by
  induction z with
  | nil =>
      refine ⟨0, 0, ?_, ?_, ?_⟩
      · rw [← ptIrred_val q]; exact hasOrdAt_one (ptIrred q)
      · rw [← ptIrred_val q]; exact hasOrdAt_one (ptIrred q)
      · cases q <;> rfl
  | cons e rest ih =>
      rcases e with ⟨q', c⟩
      cases q' with
      | q1 =>
          rcases ih with ⟨a, b, ha, hb, hval⟩
          refine ⟨a, b, ha, hb, ?_⟩
          cases q with
          | q1 => exact hval
          | q2 => exact hval
          | away p h =>
              simp only [zcCoeff, ptEqb, Bool.false_eq_true, ite_false, Int.zero_add]
              exact hval
      | q2 =>
          rcases ih with ⟨a, b, ha, hb, hval⟩
          refine ⟨a, b, ha, hb, ?_⟩
          cases q with
          | q1 => exact hval
          | q2 => exact hval
          | away p h =>
              simp only [zcCoeff, ptEqb, Bool.false_eq_true, ite_false, Int.zero_add]
              exact hval
      | away p' h' =>
          rcases isPrincipalDivisor_powInt p' c q with ⟨a₁, b₁, ha₁, hb₁, hv₁⟩
          rcases ih with ⟨a₂, b₂, ha₂, hb₂, hv₂⟩
          rw [← ptIrred_val q] at ha₁ hb₁ ha₂ hb₂
          refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_⟩
          · rw [← ptIrred_val q]; exact hasOrdAt_mul (ptIrred q) ha₁ ha₂
          · rw [← ptIrred_val q]; exact hasOrdAt_mul (ptIrred q) hb₁ hb₂
          · cases q with
            | q1 =>
                have hne : ptIrred (DoubleOriginPt.q1 (k := k)) ≠ p' := fun heq =>
                  h' (congrArg Subtype.val heq).symm
                rw [if_neg hne] at hv₁
                dsimp only at hv₂ ⊢
                omega
            | q2 =>
                have hne : ptIrred (DoubleOriginPt.q2 (k := k)) ≠ p' := fun heq =>
                  h' (congrArg Subtype.val heq).symm
                rw [if_neg hne] at hv₁
                dsimp only at hv₂ ⊢
                omega
            | away p h =>
                dsimp only at hv₂ ⊢
                simp only [zcCoeff]
                rcases Decidable.em (p = p') with rfl | hne
                · have heq : ptIrred (DoubleOriginPt.away p h) = p := rfl
                  rw [if_pos heq] at hv₁
                  have hpt : DoubleOriginPt.away p h' = DoubleOriginPt.away p h := rfl
                  rw [hpt, ptEqb_self, if_pos rfl]
                  omega
                · have hne' : ptIrred (DoubleOriginPt.away p h) ≠ p' := hne
                  rw [if_neg hne'] at hv₁
                  have hne_pt : DoubleOriginPt.away p' h' ≠ DoubleOriginPt.away p h := fun hc => by
                    injection hc with hp
                    exact hne hp.symm
                  rw [ptEqb_of_ne hne_pt]; simp only [Bool.false_eq_true, ite_false, Int.zero_add]
                  omega

private theorem isPrincipalDivisor_of_phi_eq_zero {z : ZeroCycle k} (h : phi z = 0) :
    ∃ r : RatFun k, IsPrincipalDivisor r z := by
  let m := zcCoeff z .q1
  have hm2 : zcCoeff z .q2 = m := by unfold phi at h; omega
  refine ⟨ratFunMul (ratFunPowInt (polyXIrred k) m) (awayRatFun z), fun q => ?_⟩
  rcases isPrincipalDivisor_powInt (polyXIrred k) m q with ⟨a₁, b₁, ha₁, hb₁, hv₁⟩
  rcases awayRatFun_ord z q with ⟨a₂, b₂, ha₂, hb₂, hv₂⟩
  rw [← ptIrred_val q] at ha₁ hb₁ ha₂ hb₂
  refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_⟩
  · rw [← ptIrred_val q]; exact hasOrdAt_mul (ptIrred q) ha₁ ha₂
  · rw [← ptIrred_val q]; exact hasOrdAt_mul (ptIrred q) hb₁ hb₂
  · cases q with
    | q1 =>
        have h1 : ptIrred (DoubleOriginPt.q1 (k := k)) = polyXIrred k := rfl
        rw [if_pos h1] at hv₁
        dsimp only at hv₂
        change m = ((a₁ + a₂ : Nat) : Int) - ((b₁ + b₂ : Nat) : Int)
        omega
    | q2 =>
        have h2 : ptIrred (DoubleOriginPt.q2 (k := k)) = polyXIrred k := rfl
        rw [if_pos h2] at hv₁
        dsimp only at hv₂
        rw [hm2]
        omega
    | away p hne =>
        have hne' : ptIrred (DoubleOriginPt.away p hne) ≠ polyXIrred k := fun heq => hne (congrArg Subtype.val heq)
        rw [if_neg hne'] at hv₁
        dsimp only at hv₂
        omega

private theorem ratEquiv_of_phi_eq {z₁ z₂ : ZeroCycle k} (h : phi z₁ = phi z₂) :
    RatEquiv z₁ z₂ := by
  apply isPrincipalDivisor_of_phi_eq_zero
  rw [phi_add, phi_neg, h]
  omega

-- Lift group operations and invariant to A0 k = Quot (@RatEquiv k)
private def a0Phi : A0 k → Int :=
  Quot.lift phi (fun _ _ h => phi_eq_of_ratEquiv h)

private def a0Add : A0 k → A0 k → A0 k :=
  Quot.lift
    (fun z₁ => Quot.lift (fun z₂ => classOf (zcAdd z₁ z₂))
      (fun _ _ h => Quot.sound (ratEquiv_of_phi_eq (by rw [phi_add, phi_add, phi_eq_of_ratEquiv h]))))
    (fun _ _ h => funext fun y => Quot.inductionOn y (fun z₂ =>
      Quot.sound (ratEquiv_of_phi_eq (by rw [phi_add, phi_add, phi_eq_of_ratEquiv h]))))

private def a0Neg : A0 k → A0 k :=
  Quot.lift (fun z => classOf (zcNeg z))
    (fun _ _ h => Quot.sound (ratEquiv_of_phi_eq (by rw [phi_neg, phi_neg, phi_eq_of_ratEquiv h])))

private def a0Smul (n : Int) : A0 k → A0 k :=
  Quot.lift (fun z => classOf (zcSmul n z))
    (fun _ _ h => Quot.sound (ratEquiv_of_phi_eq (by rw [phi_smul, phi_smul, phi_eq_of_ratEquiv h])))

private theorem a0Phi_add (α β : A0 k) : a0Phi (a0Add α β) = a0Phi α + a0Phi β :=
  Quot.inductionOn α fun z₁ => Quot.inductionOn β fun z₂ => phi_add z₁ z₂

private theorem a0Phi_smul (n : Int) (α : A0 k) : a0Phi (a0Smul n α) = n * a0Phi α :=
  Quot.inductionOn α fun z => phi_smul n z

private theorem a0Phi_ptClass_q1 : a0Phi (ptClass (DoubleOriginPt.q1 (k := k))) = 1 := rfl

private theorem a0Phi_ptClass_q2 : a0Phi (ptClass (DoubleOriginPt.q2 (k := k))) = -1 := rfl

private theorem a0Phi_ptClass_away (p : MonicIrred k) (h : p.val ≠ polyX k) :
    a0Phi (ptClass (DoubleOriginPt.away p h)) = 0 := rfl

private theorem a0_eq_of_phi_eq {α β : A0 k} (h : a0Phi α = a0Phi β) : α = β :=
  Quot.inductionOn α (fun _ => Quot.inductionOn β (fun _ h => Quot.sound (ratEquiv_of_phi_eq h))) h

private def chowRingEquiv (k : FieldK) : ChowRing k ≃ DualNumbersZ where
  toFun x := (x.1, a0Phi x.2)
  invFun y := (y.1, a0Smul y.2 (ptClass .q1))
  left_inv x := by
    dsimp only
    apply Prod.ext
    · rfl
    · apply a0_eq_of_phi_eq
      rw [a0Phi_smul, a0Phi_ptClass_q1, Int.mul_one]
  right_inv y := by
    dsimp only
    apply Prod.ext
    · rfl
    ·     rw [a0Phi_smul, a0Phi_ptClass_q1, Int.mul_one]

private def picEquivA0 (k : FieldK) : PicX k ≃ A0 k where
  toFun := Quot.lift (fun u => a0Smul u.2 (ptClass .q1))
    (fun _ _ ⟨_, _, _, h2⟩ => by rw [h2])
  invFun α := Quot.mk (@PicRel k) (⟨k.one, k.one_ne_zero⟩, a0Phi α)
  left_inv := fun x => Quot.inductionOn x (fun u => by
    apply Quot.sound
    refine ⟨u.1, ⟨k.one, k.one_ne_zero⟩, ?_, ?_⟩
    · dsimp only
      rw [k.one_mul, f_mul_one]
    · rw [a0Phi_smul, a0Phi_ptClass_q1, Int.mul_one])
  right_inv := fun α => by
    apply a0_eq_of_phi_eq
    rw [a0Phi_smul, a0Phi_ptClass_q1, Int.mul_one]

end ChowRingAndPic

-- ============================================================================
-- Section 6: Concrete Non-Degenerate Field Witnesses (F_2 and Q)
-- ============================================================================

section FieldWitnesses

-- F_2: characteristic-2 field on Bool
private def f2Field : FieldK where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  decEq := inferInstance
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

-- Q: purely constructive characteristic-0 field
private def qDen (n : Nat) : Int := (n : Int) + 1

private def qMulDen (m n : Nat) : Nat := m * n + m + n

private theorem qDen_mul (m n : Nat) : qDen (qMulDen m n) = qDen m * qDen n := by
  unfold qDen qMulDen
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem qMulDen_comm (m n : Nat) : qMulDen m n = qMulDen n m := by
  unfold qMulDen; rw [Nat.mul_comm m n]; omega

private theorem qMulDen_assoc (l m n : Nat) :
    qMulDen (qMulDen l m) n = qMulDen l (qMulDen m n) := by
  unfold qMulDen
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
  omega

private theorem qMulDen_zero_left (n : Nat) : qMulDen 0 n = n := by
  unfold qMulDen; omega

private theorem int_mul4 (p q r s : Int) : p * q * (r * s) = (p * r) * (q * s) := by
  rw [Int.mul_assoc, ← Int.mul_assoc q r s, Int.mul_comm q r, Int.mul_assoc r q s, ← Int.mul_assoc]

private theorem int_mul4_swap (p q r s : Int) : p * q * (r * s) = (p * s) * (q * r) := by
  rw [Int.mul_comm r s, int_mul4]

private theorem int_distrib_t1 (a b da db dc : Int) :
    (a * (b * dc)) * ((da * db) * (da * dc)) = (a * b * (da * dc)) * (da * (db * dc)) := by
  have h1 : (a * (b * dc)) * ((da * db) * (da * dc)) =
      (a * b) * (dc * ((da * db) * (da * dc))) := by
    rw [← Int.mul_assoc a b dc, Int.mul_assoc (a * b)]
  have h2 : (a * b * (da * dc)) * (da * (db * dc)) =
      (a * b) * ((da * dc) * (da * (db * dc))) := by
    rw [Int.mul_assoc (a * b)]
  rw [h1, h2]
  congr 1
  rw [Int.mul_comm (da * db) (da * dc), ← Int.mul_assoc dc (da * dc),
      Int.mul_comm dc (da * dc), Int.mul_assoc (da * dc)]
  congr 1
  rw [Int.mul_comm dc (da * db), Int.mul_assoc]

private theorem int_distrib_t2 (a c da db dc : Int) :
    (a * (c * db)) * ((da * db) * (da * dc)) = (a * c * (da * db)) * (da * (db * dc)) := by
  have h1 : (a * (c * db)) * ((da * db) * (da * dc)) =
      (a * c) * (db * ((da * db) * (da * dc))) := by
    rw [← Int.mul_assoc a c db, Int.mul_assoc (a * c)]
  have h2 : (a * c * (da * db)) * (da * (db * dc)) =
      (a * c) * ((da * db) * (da * (db * dc))) := by
    rw [Int.mul_assoc (a * c)]
  rw [h1, h2]
  congr 1
  rw [Int.mul_comm db, Int.mul_assoc (da * db), Int.mul_assoc da dc db, Int.mul_comm dc db]

private def qRel (a b : Int × Nat) : Prop :=
  a.1 * qDen b.2 = b.1 * qDen a.2

private instance (a b : Int × Nat) : Decidable (qRel a b) :=
  inferInstanceAs (Decidable (a.1 * qDen b.2 = b.1 * qDen a.2))

private abbrev QFrac : Type := Quot qRel

private theorem qRel_trans {a b c : Int × Nat} (h1 : qRel a b) (h2 : qRel b c) : qRel a c := by
  unfold qRel at h1 h2 ⊢
  have hmul : (a.1 * qDen c.2) * qDen b.2 = (c.1 * qDen a.2) * qDen b.2 := by
    calc (a.1 * qDen c.2) * qDen b.2
        = (a.1 * qDen b.2) * qDen c.2 := by rw [Int.mul_assoc, Int.mul_comm (qDen c.2) (qDen b.2), ← Int.mul_assoc]
      _ = (b.1 * qDen a.2) * qDen c.2 := by rw [h1]
      _ = (b.1 * qDen c.2) * qDen a.2 := by rw [Int.mul_assoc, Int.mul_comm (qDen a.2) (qDen c.2), ← Int.mul_assoc]
      _ = (c.1 * qDen b.2) * qDen a.2 := by rw [h2]
      _ = (c.1 * qDen a.2) * qDen b.2 := by rw [Int.mul_assoc, Int.mul_comm (qDen b.2) (qDen a.2), ← Int.mul_assoc]
  have hdiff : (a.1 * qDen c.2 - c.1 * qDen a.2) * qDen b.2 = 0 := by
    rw [Int.sub_mul, hmul, Int.sub_self]
  have hpos : qDen b.2 ≠ 0 := by unfold qDen; omega
  have hz := (Int.mul_eq_zero.mp hdiff).resolve_right hpos
  omega

private def qEqb : QFrac → QFrac → Bool :=
  Quot.lift
    (fun a => Quot.lift (fun b => decide (qRel a b))
      (fun b₁ b₂ hb => by
        rcases Decidable.em (qRel a b₁) with h1 | h1
        · have h2 : qRel a b₂ := qRel_trans h1 hb
          rw [decide_eq_true h1, decide_eq_true h2]
        · have h2 : ¬ qRel a b₂ := fun hc => h1 (qRel_trans hc hb.symm)
          rw [decide_eq_false h1, decide_eq_false h2]))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => by
      change decide (qRel a₁ b) = decide (qRel a₂ b)
      rcases Decidable.em (qRel a₁ b) with h1 | h1
      · have h2 : qRel a₂ b := qRel_trans ha.symm h1
        rw [decide_eq_true h1, decide_eq_true h2]
      · have h2 : ¬ qRel a₂ b := fun hc => h1 (qRel_trans ha hc)
        rw [decide_eq_false h1, decide_eq_false h2]))

private theorem qEqb_eq_true_iff (x y : QFrac) : qEqb x y = true ↔ x = y := by
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
  constructor
  · intro h
    exact Quot.sound (of_decide_eq_true h)
  · intro h
    rw [← h]
    exact decide_eq_true (rfl : qRel a a)

private def qDecEq : DecidableEq QFrac := fun x y =>
  match h : qEqb x y with
  | true => isTrue ((qEqb_eq_true_iff x y).1 h)
  | false => isFalse (fun heq => by
      have ht := (qEqb_eq_true_iff x y).2 heq
      rw [h] at ht; cases ht)

private def qAdd : QFrac → QFrac → QFrac :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk qRel (a.1 * qDen b.2 + b.1 * qDen a.2, qMulDen a.2 b.2))
      (fun b₁ b₂ hb => Quot.sound (by
        change (a.1 * qDen b₁.2 + b₁.1 * qDen a.2) * qDen (qMulDen a.2 b₂.2) =
          (a.1 * qDen b₂.2 + b₂.1 * qDen a.2) * qDen (qMulDen a.2 b₁.2)
        rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul]
        congr 1
        · rw [int_mul4 a.1 (qDen b₁.2) (qDen a.2) (qDen b₂.2),
              int_mul4 a.1 (qDen b₂.2) (qDen a.2) (qDen b₁.2),
              Int.mul_comm (qDen b₁.2) (qDen b₂.2)]
        · have hb' : b₁.1 * qDen b₂.2 = b₂.1 * qDen b₁.2 := hb
          rw [int_mul4_swap b₁.1 (qDen a.2) (qDen a.2) (qDen b₂.2),
              int_mul4_swap b₂.1 (qDen a.2) (qDen a.2) (qDen b₁.2), hb'])))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => Quot.sound (by
      change (a₁.1 * qDen b.2 + b.1 * qDen a₁.2) * qDen (qMulDen a₂.2 b.2) =
        (a₂.1 * qDen b.2 + b.1 * qDen a₂.2) * qDen (qMulDen a₁.2 b.2)
      rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul]
      congr 1
      · have ha' : a₁.1 * qDen a₂.2 = a₂.1 * qDen a₁.2 := ha
        rw [int_mul4 a₁.1 (qDen b.2) (qDen a₂.2) (qDen b.2),
            int_mul4 a₂.1 (qDen b.2) (qDen a₁.2) (qDen b.2), ha']
      · rw [int_mul4_swap b.1 (qDen a₁.2) (qDen a₂.2) (qDen b.2),
            int_mul4_swap b.1 (qDen a₂.2) (qDen a₁.2) (qDen b.2),
            Int.mul_comm (qDen a₁.2) (qDen a₂.2)])))

private def qNeg : QFrac → QFrac :=
  Quot.lift (fun a => Quot.mk qRel (-a.1, a.2))
    (fun _ _ ha => Quot.sound (by
      change (-_) * _ = (-_) * _
      rw [Int.neg_mul, Int.neg_mul, ha]))

private def qMul : QFrac → QFrac → QFrac :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk qRel (a.1 * b.1, qMulDen a.2 b.2))
      (fun b₁ b₂ hb => Quot.sound (by
        change (a.1 * b₁.1) * qDen (qMulDen a.2 b₂.2) =
          (a.1 * b₂.1) * qDen (qMulDen a.2 b₁.2)
        have hb' : b₁.1 * qDen b₂.2 = b₂.1 * qDen b₁.2 := hb
        rw [qDen_mul, qDen_mul,
            int_mul4 a.1 b₁.1 (qDen a.2) (qDen b₂.2),
            int_mul4 a.1 b₂.1 (qDen a.2) (qDen b₁.2), hb'])))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => Quot.sound (by
      change (a₁.1 * b.1) * qDen (qMulDen a₂.2 b.2) =
        (a₂.1 * b.1) * qDen (qMulDen a₁.2 b.2)
      have ha' : a₁.1 * qDen a₂.2 = a₂.1 * qDen a₁.2 := ha
      rw [qDen_mul, qDen_mul,
          int_mul4 a₁.1 b.1 (qDen a₂.2) (qDen b.2),
          int_mul4 a₂.1 b.1 (qDen a₁.2) (qDen b.2), ha'])))

private def qInvRaw (a : Int × Nat) : Int × Nat :=
  if 0 < a.1 then (qDen a.2, (a.1 - 1).toNat)
  else if a.1 < 0 then (-qDen a.2, (-a.1 - 1).toNat)
  else (0, 0)

private theorem qInvRaw_spec (a : Int × Nat) (ha : a.1 ≠ 0) :
    (qInvRaw a).1 * a.1 = qDen a.2 * qDen (qInvRaw a).2 := by
  unfold qInvRaw
  rcases Decidable.em (0 < a.1) with hpos | hnpos
  · rw [if_pos hpos]
    have hden : qDen (a.1 - 1).toNat = a.1 := by unfold qDen; omega
    rw [hden]
  · rw [if_neg hnpos]
    have hneg : a.1 < 0 := by omega
    rw [if_pos hneg]
    have hden : qDen (-a.1 - 1).toNat = -a.1 := by unfold qDen; omega
    rw [hden, Int.neg_mul, Int.mul_neg]

private def qInv : QFrac → QFrac :=
  Quot.lift (fun a => Quot.mk qRel (qInvRaw a))
    (fun a b hab => Quot.sound (by
      rcases Decidable.em (a.1 = 0) with ha0 | hane
      · have hb0 : b.1 = 0 := by
          have h0 : b.1 * qDen a.2 = 0 := by rw [← hab, ha0, Int.zero_mul]
          exact (Int.mul_eq_zero.mp h0).resolve_right (by unfold qDen; omega)
        unfold qInvRaw
        rw [ha0, hb0]
        rfl
      · have hbne : b.1 ≠ 0 := fun hb0 => by
          have h0 : a.1 * qDen b.2 = 0 := by rw [hab, hb0, Int.zero_mul]
          exact hane ((Int.mul_eq_zero.mp h0).resolve_right (by unfold qDen; omega))
        change (qInvRaw a).1 * qDen (qInvRaw b).2 = (qInvRaw b).1 * qDen (qInvRaw a).2
        have h1 := qInvRaw_spec a hane
        have h2 := qInvRaw_spec b hbne
        have hab' : a.1 * qDen b.2 = b.1 * qDen a.2 := hab
        have hprod : ((qInvRaw a).1 * qDen (qInvRaw b).2) * (a.1 * qDen b.2) =
            ((qInvRaw b).1 * qDen (qInvRaw a).2) * (a.1 * qDen b.2) := by
          calc ((qInvRaw a).1 * qDen (qInvRaw b).2) * (a.1 * qDen b.2)
              = ((qInvRaw a).1 * a.1) * (qDen (qInvRaw b).2 * qDen b.2) := int_mul4 _ _ _ _
            _ = (qDen a.2 * qDen (qInvRaw a).2) * (qDen (qInvRaw b).2 * qDen b.2) := by rw [h1]
            _ = (qDen b.2 * qDen (qInvRaw b).2) * (qDen (qInvRaw a).2 * qDen a.2) := by
                rw [Int.mul_comm (qDen a.2 * qDen (qInvRaw a).2),
                    Int.mul_comm (qDen (qInvRaw b).2) (qDen b.2),
                    Int.mul_comm (qDen a.2) (qDen (qInvRaw a).2)]
            _ = ((qInvRaw b).1 * b.1) * (qDen (qInvRaw a).2 * qDen a.2) := by rw [← h2]
            _ = ((qInvRaw b).1 * qDen (qInvRaw a).2) * (b.1 * qDen a.2) := int_mul4 _ _ _ _
            _ = ((qInvRaw b).1 * qDen (qInvRaw a).2) * (a.1 * qDen b.2) := by rw [← hab']
        have hdiff : ((qInvRaw a).1 * qDen (qInvRaw b).2 - (qInvRaw b).1 * qDen (qInvRaw a).2) *
            (a.1 * qDen b.2) = 0 := by
          rw [Int.sub_mul, hprod, Int.sub_self]
        have hnz : a.1 * qDen b.2 ≠ 0 := fun h0 => by
          rcases Int.mul_eq_zero.mp h0 with h | h
          · exact hane h
          · unfold qDen at h; omega
        have hz := (Int.mul_eq_zero.mp hdiff).resolve_right hnz
        omega))

private def qField : FieldK where
  Carrier := QFrac
  zero := Quot.mk qRel (0, 0)
  one := Quot.mk qRel (1, 0)
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  decEq := qDecEq
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change ((a.1 * qDen b.2 + b.1 * qDen a.2) * qDen c.2 + c.1 * qDen (qMulDen a.2 b.2)) *
          qDen (qMulDen a.2 (qMulDen b.2 c.2)) =
        (a.1 * qDen (qMulDen b.2 c.2) + (b.1 * qDen c.2 + c.1 * qDen b.2) * qDen a.2) *
          qDen (qMulDen (qMulDen a.2 b.2) c.2)
      rw [qMulDen_assoc]
      congr 1
      rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
      congr 1
      · rw [Int.mul_assoc]
      · congr 1
        · rw [Int.mul_assoc, Int.mul_comm (qDen a.2) (qDen c.2), ← Int.mul_assoc]
        · rw [Int.mul_assoc, Int.mul_comm (qDen a.2) (qDen b.2), ← Int.mul_assoc])
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change (a.1 * qDen b.2 + b.1 * qDen a.2) * qDen (qMulDen b.2 a.2) =
        (b.1 * qDen a.2 + a.1 * qDen b.2) * qDen (qMulDen a.2 b.2)
      rw [Int.add_comm, qMulDen_comm b.2 a.2])
  zero_add := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change (0 * qDen a.2 + a.1 * qDen 0) * qDen a.2 = a.1 * qDen (qMulDen 0 a.2)
      rw [qMulDen_zero_left, Int.zero_mul, Int.zero_add]
      have h0 : qDen 0 = 1 := rfl
      rw [h0, Int.mul_one])
  add_neg_cancel := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change (a.1 * qDen a.2 + (-a.1) * qDen a.2) * qDen 0 = 0 * qDen (qMulDen a.2 a.2)
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change (a.1 * b.1 * c.1) * qDen (qMulDen a.2 (qMulDen b.2 c.2)) =
        (a.1 * (b.1 * c.1)) * qDen (qMulDen (qMulDen a.2 b.2) c.2)
      rw [Int.mul_assoc a.1 b.1 c.1, qMulDen_assoc])
  mul_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change (a.1 * b.1) * qDen (qMulDen b.2 a.2) = (b.1 * a.1) * qDen (qMulDen a.2 b.2)
      rw [Int.mul_comm a.1 b.1, qMulDen_comm b.2 a.2])
  one_mul := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change (1 * a.1) * qDen a.2 = a.1 * qDen (qMulDen 0 a.2)
      rw [Int.one_mul, qMulDen_zero_left])
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change (a.1 * (b.1 * qDen c.2 + c.1 * qDen b.2)) *
          qDen (qMulDen (qMulDen a.2 b.2) (qMulDen a.2 c.2)) =
        (a.1 * b.1 * qDen (qMulDen a.2 c.2) + a.1 * c.1 * qDen (qMulDen a.2 b.2)) *
          qDen (qMulDen a.2 (qMulDen b.2 c.2))
      rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, qDen_mul,
          Int.mul_add, Int.add_mul, Int.add_mul]
      congr 1
      · exact int_distrib_t1 a.1 b.1 (qDen a.2) (qDen b.2) (qDen c.2)
      · exact int_distrib_t2 a.1 c.1 (qDen a.2) (qDen b.2) (qDen c.2))
  one_ne_zero := by
    intro h
    have ht := (qEqb_eq_true_iff _ _).2 h
    have hr : qRel (1, 0) (0, 0) := of_decide_eq_true ht
    unfold qRel qDen at hr
    omega
  mul_inv_cancel := fun x hx => Quot.inductionOn x (fun a ha => by
    have hane : a.1 ≠ 0 := fun ha0 => ha (Quot.sound (by
      change a.1 * qDen 0 = 0 * qDen a.2
      rw [ha0, Int.zero_mul, Int.zero_mul]))
    apply Quot.sound
    change (a.1 * (qInvRaw a).1) * qDen 0 = 1 * qDen (qMulDen a.2 (qInvRaw a).2)
    rw [qDen_mul, Int.one_mul, Int.mul_comm a.1 (qInvRaw a).1, qInvRaw_spec a hane]
    have h0 : qDen 0 = 1 := rfl
    rw [h0, Int.mul_one]) hx

private theorem qField_natCast_eq (n : Nat) :
    fieldNatCast qField n = Quot.mk qRel (n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [fieldNatCast]
      rw [ih]
      apply Quot.sound
      change ((n : Int) * qDen 0 + 1 * qDen 0) * qDen 0 = ((n + 1 : Nat) : Int) * qDen (qMulDen 0 0)
      unfold qDen qMulDen
      omega

private theorem qField_char_zero (n : Nat) : fieldNatCast qField (n + 1) ≠ qField.zero := by
  rw [qField_natCast_eq]
  intro h
  have hr : qRel ((n + 1 : Nat), 0) (0, 0) := of_decide_eq_true ((qEqb_eq_true_iff _ _).2 h)
  unfold qRel qDen at hr
  omega

end FieldWitnesses

end OMA.P_mo_426111

-- ============================================================================
-- Section 7: Final Solution Theorem
-- ============================================================================

open OMA.S_mo_426111 OMA.P_mo_426111 in
theorem OMA.solution : type_of% @OMA.S_mo_426111.main := by
  refine ⟨fun k => ⟨?_, ?_, ?_, ?_⟩, ⟨f2Field, rfl⟩, ⟨qField, qField_char_zero⟩⟩
  · -- Part 1: Gluing charts and global sections
    refine ⟨fun _ _ h => embedU1_inj h,
            fun _ _ h => embedU2_inj h,
            fun _ h => embedU1_eq_embedU2 h,
            fun q => charts_cover q,
            (fun h => by cases h),
            ⟨globalSectionEquiv k, fun _ => rfl⟩⟩
  · -- Part 2: Zariski topology
    refine ⟨fun _ _ hU hV hneU hneV => doubleOrigin_irreducible hU hV hneU hneV,
            fun _ _ hU hV h1 h2 => doubleOrigin_irreducible hU hV ⟨.q1, h1⟩ ⟨.q2, h2⟩,
            chartU1_open_not_closed,
            chartU2_open_not_closed,
            fun _ hcl hinf => infinite_closed_eq_univ hcl hinf⟩
  · -- Part 3: Chow ring A^*(X) = Z[eps]/(eps^2) and Pic(X) = A^1(X)
    refine ⟨a0Add, a0Neg, a0Smul, chowRingEquiv k, picEquivA0 k,
            fun _ _ => rfl,
            fun _ => rfl,
            fun _ _ => rfl,
            rfl,
            rfl,
            rfl,
            fun _ _ => rfl,
            fun x y => ?_,
            fun x y => ?_,
            ?_,
            fun p h => ?_,
            fun n hn => ?_,
            ?_,
            fun _ => rfl⟩
    · -- e preserves addition
      apply Prod.ext
      · rfl
      ·       exact a0Phi_add x.2 y.2
    · -- e preserves multiplication
      apply Prod.ext
      · rfl
      · change a0Phi (a0Add (a0Smul x.1 y.2) (a0Smul y.1 x.2)) = x.1 * a0Phi y.2 + a0Phi x.2 * y.1
        rw [a0Phi_add, a0Phi_smul, a0Phi_smul, Int.mul_comm y.1 (a0Phi x.2)]
    · -- [q1] + [q2] = 0
      apply a0_eq_of_phi_eq
      rw [a0Phi_add, a0Phi_ptClass_q1, a0Phi_ptClass_q2]
      rfl
    · -- [away p h] = 0
      apply a0_eq_of_phi_eq
      exact a0Phi_ptClass_away p h
    · -- n * [q1] ≠ 0 for n ≠ 0
      intro h0
      have hphi := congrArg a0Phi h0
      rw [a0Phi_smul, a0Phi_ptClass_q1, Int.mul_one] at hphi
      exact hn hphi
    · -- [q1]^2 = 0
      apply Prod.ext
      · rfl
      · apply a0_eq_of_phi_eq
        change a0Phi (a0Add (a0Smul 0 (ptClass .q1)) (a0Smul 0 (ptClass .q1))) = 0
        rw [a0Phi_add, a0Phi_smul, a0Phi_ptClass_q1]
        rfl
  · -- Part 4: Concrete closed point away from the double origin
    exact ⟨polyXSubOneIrred k, polyXSubOne_ne_X⟩
