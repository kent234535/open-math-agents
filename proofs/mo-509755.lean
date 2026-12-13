import OMAStatements.S_mo_509755

/-!
# Complete Constructive Proof of MathOverflow 509755:
## Eagon–Northcott Complex for `e ≤ f` and Finite `K_0` Formula

Purely constructive (`[propext, Quot.sound]`, zero `Classical.choice`, zero extra imports).
-/

namespace MO509755Proof

open OMA.S_mo_509755

/-! ### Section 0: Commutative Ring, Finite Sum, Sign, and Mask Algebra -/

private theorem ring_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a :=
  (R.add_comm a R.zero).trans (R.zero_add a)

private theorem ring_add_neg (R : CRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero :=
  (R.add_comm a (R.neg a)).trans (R.neg_add a)

private theorem ring_add_left_cancel (R : CRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_neg_eq_of_add_eq_zero (R : CRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : R.neg a = b :=
  ring_add_left_cancel R ((ring_add_neg R a).trans h.symm)

private theorem ring_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  ring_neg_eq_of_add_eq_zero R (R.zero_add R.zero)

private theorem ring_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  ring_neg_eq_of_add_eq_zero R (R.neg_add a)

private theorem ring_neg_add (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_neg_eq_of_add_eq_zero R
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
    ring_add_neg R b, ring_add_zero R, ring_add_neg R a]

private theorem ring_mul_one (R : CRing) (a : R.Carrier) : R.mul a R.one = a :=
  (R.mul_comm a R.one).trans (R.one_mul a)

private theorem ring_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero R]
  exact ring_add_left_cancel R h

private theorem ring_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero :=
  (R.mul_comm R.zero a).trans (ring_mul_zero R a)

private theorem ring_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) :=
  (ring_neg_eq_of_add_eq_zero R (by rw [← R.left_distrib, ring_add_neg R, ring_mul_zero R])).symm

private theorem ring_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg R, R.mul_comm]

private theorem ringSign_succ (R : CRing) (k : Nat) :
    ringSign R (k + 1) = R.neg (ringSign R k) := by
  unfold ringSign
  by_cases h0 : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h0, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h0, if_pos h1, ring_neg_neg R]

private theorem ringSign_add (R : CRing) (a b : Nat) :
    R.mul (ringSign R a) (ringSign R b) = ringSign R (a + b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    unfold ringSign
    rw [if_pos rfl, ring_mul_one R]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
    rw [h1, ringSign_succ R (a + b), ringSign_succ R b, ring_mul_neg R, ih]

private theorem ring_mul4_rearr (R : CRing) (s1 a1 s2 a2 d : R.Carrier) :
    R.mul s1 (R.mul a1 (R.mul s2 (R.mul a2 d))) =
    R.mul (R.mul s1 s2) (R.mul (R.mul a1 a2) d) := by
  rw [← R.mul_assoc a1 s2 (R.mul a2 d), R.mul_comm a1 s2,
    R.mul_assoc s2 a1 (R.mul a2 d), ← R.mul_assoc s1 s2,
    ← R.mul_assoc a1 a2 d]

private theorem ringSign_add_succ_eq_zero (R : CRing) (k : Nat) :
    R.add (ringSign R k) (ringSign R (k + 1)) = R.zero := by
  rw [ringSign_succ, ring_add_neg R]

private theorem ringSign_mul_self (R : CRing) (k : Nat) :
    R.mul (ringSign R k) (ringSign R k) = R.one := by
  unfold ringSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, R.one_mul]
  · rw [if_neg h, ring_neg_mul R, ring_mul_neg R, R.one_mul, ring_neg_neg R]

private theorem finSum_congr {R : CRing} {n : Nat} {f g : Fin n → R.Carrier}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (finSum _) (f _) = R.add (finSum _) (g _)
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h]

private theorem finSum_zero {R : CRing} (n : Nat) :
    finSum (R := R) (n := n) (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (finSum (fun _ => R.zero)) R.zero = R.zero
    rw [ih, R.zero_add]

private theorem finSum_add {R : CRing} {n : Nat} (f g : Fin n → R.Carrier) :
    finSum (fun i => R.add (f i) (g i)) = R.add (finSum f) (finSum g) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih =>
    change R.add (finSum _) (R.add (f _) (g _)) =
      R.add (R.add (finSum _) (f _)) (R.add (finSum _) (g _))
    rw [ih]
    rw [R.add_assoc, R.add_assoc, ← R.add_assoc (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
      R.add_comm (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f _),
      R.add_assoc]

private theorem finSum_mul_left {R : CRing} {n : Nat} (r : R.Carrier) (f : Fin n → R.Carrier) :
    finSum (fun i => R.mul r (f i)) = R.mul r (finSum f) := by
  induction n with
  | zero => exact (ring_mul_zero R r).symm
  | succ n ih =>
    change R.add (finSum _) (R.mul r (f _)) = R.mul r (R.add (finSum _) (f _))
    rw [ih, R.left_distrib]

private theorem finSum_mul_right {R : CRing} {n : Nat} (f : Fin n → R.Carrier) (r : R.Carrier) :
    finSum (fun i => R.mul (f i) r) = R.mul (finSum f) r := by
  rw [R.mul_comm, ← finSum_mul_left]
  exact finSum_congr fun i => R.mul_comm (f i) r

private theorem finSum_neg {R : CRing} {n : Nat} (f : Fin n → R.Carrier) :
    finSum (fun i => R.neg (f i)) = R.neg (finSum f) := by
  induction n with
  | zero => exact (ring_neg_zero R).symm
  | succ n ih =>
    change R.add (finSum _) (R.neg (f _)) = R.neg (R.add (finSum _) (f _))
    rw [ih, ring_neg_add R]

private theorem finSum_comm {R : CRing} {m n : Nat} (f : Fin m → Fin n → R.Carrier) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ m ih =>
    change R.add (finSum _) (finSum _) = finSum _
    rw [ih, ← finSum_add]
    rfl

private theorem finSum_single {R : CRing} {n : Nat} (k : Fin n) (v : R.Carrier) :
    finSum (fun i : Fin n => if i = k then v else R.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    change R.add (finSum _) (if ⟨n, Nat.lt_succ_self n⟩ = k then v else R.zero) = v
    by_cases hk : k.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k :=
        fun h => Nat.ne_of_lt hk (congrArg Fin.val h).symm
      rw [if_neg hne, ring_add_zero R]
      have hcongr : finSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else R.zero) =
          finSum (fun i : Fin n => if i = ⟨k.val, hk⟩ then v else R.zero) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = k.val
        · rw [if_pos (Fin.ext hi), if_pos (Fin.ext hi)]
        · rw [if_neg (fun h => hi (congrArg Fin.val h)), if_neg (fun h => hi (congrArg Fin.val h))]
      rw [hcongr]
      exact ih ⟨k.val, hk⟩
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.le_of_not_lt hk))
      rw [if_pos hkeq.symm]
      have hz : finSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else R.zero) = R.zero := by
        refine (finSum_congr fun i => ?_).trans (finSum_zero n)
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
          intro h
          have : i.val = n := (congrArg Fin.val h).trans (congrArg Fin.val hkeq)
          exact Nat.ne_of_lt i.isLt this
        rw [if_neg hne]
      rw [hz, R.zero_add]

private theorem finSum_eq_add_finSkip {R : CRing} {n : Nat} (r : Fin (n + 1))
    (f : Fin (n + 1) → R.Carrier) :
    finSum f = R.add (f r) (finSum (fun i : Fin n => f (finSkip r i))) := by
  induction n with
  | zero =>
    have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    subst hr
    change R.add R.zero (f ⟨0, Nat.zero_lt_one⟩) = R.add (f ⟨0, Nat.zero_lt_one⟩) R.zero
    rw [R.zero_add, ring_add_zero R]
  | succ n ih =>
    by_cases hr : r.val = n + 1
    · have hreq : r = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hr
      subst hreq
      change R.add (finSum _) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        R.add (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) (finSum _)
      rw [R.add_comm]
      apply congrArg (R.add (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
      apply finSum_congr
      intro i
      unfold finSkip
      rw [dif_pos i.isLt]
    · have hrlt : r.val < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) hr
      let r' : Fin (n + 1) := ⟨r.val, hrlt⟩
      change R.add (finSum (fun i : Fin (n + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        R.add (f r) (R.add (finSum (fun i : Fin n => f (finSkip r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
          (f (finSkip r ⟨n, Nat.lt_succ_self n⟩)))
      have hlast : finSkip r ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        unfold finSkip
        have hnot : ¬ (n < r.val) := Nat.not_lt_of_ge (Nat.le_of_lt_succ hrlt)
        rw [dif_neg hnot]
      rw [hlast, ih r' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), R.add_assoc]
      apply congrArg (R.add (f r))
      apply congrArg (fun x => R.add x (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
      apply finSum_congr
      intro i
      unfold finSkip
      by_cases hi : i.val < r.val
      · rw [dif_pos hi, dif_pos hi]
      · rw [dif_neg hi, dif_neg hi]

private theorem finSum_antisymm {R : CRing} {n : Nat} (g : Fin n → Fin n → R.Carrier)
    (hdiag : ∀ i, g i i = R.zero) (hanti : ∀ i j, R.add (g i j) (g j i) = R.zero) :
    finSum (fun i => finSum (fun j => g i j)) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let emb : Fin n → Fin (n + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsplit : finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) => g i j)) =
        R.add (R.add (finSum (fun i : Fin n => finSum (fun j : Fin n => g (emb i) (emb j))))
          (finSum (fun i : Fin n => R.add (g (emb i) last) (g last (emb i)))))
          (g last last) := by
      change R.add (finSum (fun i : Fin n =>
          R.add (finSum (fun j : Fin n => g (emb i) (emb j))) (g (emb i) last)))
        (R.add (finSum (fun j : Fin n => g last (emb j))) (g last last)) = _
      rw [finSum_add, finSum_add, R.add_assoc, R.add_assoc, R.add_assoc]
    rw [hsplit, ih (fun i j => g (emb i) (emb j)) (fun i => hdiag (emb i))
      (fun i j => hanti (emb i) (emb j)), hdiag last, R.zero_add, ring_add_zero R]
    rw [← finSum_zero n]
    exact finSum_congr fun i => hanti (emb i) last

private theorem natSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natSum _ + f _ = natSum _ + g _
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h]

private theorem natSum_zero (n : Nat) : natSum (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem natSum_add {n : Nat} (f g : Fin n → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natSum _ + (f _ + g _) = (natSum _ + f _) + (natSum _ + g _)
    rw [ih]
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (natSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
      Nat.add_comm (natSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f _),
      Nat.add_assoc]

private theorem natSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    natSum f ≤ natSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h _)

private theorem natSum_ones (n : Nat) : natSum (n := n) (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natSum (fun _ : Fin n => 1) + 1 = n + 1
    rw [ih]

private theorem natSum_single {n : Nat} (k : Fin n) (v : Nat) :
    natSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    change natSum _ + (if ⟨n, Nat.lt_succ_self n⟩ = k then v else 0) = v
    by_cases hk : k.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k :=
        fun h => Nat.ne_of_lt hk (congrArg Fin.val h).symm
      rw [if_neg hne, Nat.add_zero]
      have hcongr : natSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) =
          natSum (fun i : Fin n => if i = ⟨k.val, hk⟩ then v else 0) := by
        apply natSum_congr
        intro i
        by_cases hi : i.val = k.val
        · rw [if_pos (Fin.ext hi), if_pos (Fin.ext hi)]
        · rw [if_neg (fun h => hi (congrArg Fin.val h)), if_neg (fun h => hi (congrArg Fin.val h))]
      rw [hcongr]
      exact ih ⟨k.val, hk⟩
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.le_of_not_lt hk))
      rw [if_pos hkeq.symm]
      have hz : natSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) = 0 := by
        refine (natSum_congr fun i => ?_).trans (natSum_zero n)
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
          intro h
          have : i.val = n := (congrArg Fin.val h).trans (congrArg Fin.val hkeq)
          exact Nat.ne_of_lt i.isLt this
        rw [if_neg hne]
      rw [hz, Nat.zero_add]

private theorem natSum_multiInc {e : Nat} (α : Fin e → Nat) (j : Fin e) :
    natSum (multiInc α j) = natSum α + 1 := by
  have h : ∀ x : Fin e, multiInc α j x = α x + (if x = j then 1 else 0) := by
    intro x
    unfold multiInc
    by_cases hx : x = j
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, Nat.add_zero]
  rw [natSum_congr h, natSum_add, natSum_single j 1]

private theorem multiInc_comm {e : Nat} (α : Fin e → Nat) (j₁ j₂ : Fin e) :
    multiInc (multiInc α j₁) j₂ = multiInc (multiInc α j₂) j₁ := by
  funext x
  unfold multiInc
  by_cases h1 : x = j₁ <;> by_cases h2 : x = j₂
  · rw [if_pos h2, if_pos h1, if_pos h1, if_pos h2]
  · rw [if_neg h2, if_pos h1, if_pos h1, if_neg h2]
  · rw [if_pos h2, if_neg h1, if_neg h1, if_pos h2]
  · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]

private theorem boolCount_le {f : Nat} (S : Fin f → Bool) : boolCount S ≤ f := by
  have h1 : boolCount S ≤ natSum (n := f) (fun _ => 1) :=
    natSum_le fun i => by cases S i <;> decide
  rw [natSum_ones] at h1
  exact h1

private theorem boolCount_insert {f : Nat} (S : Fin f → Bool) (i : Fin f) (hi : S i = false) :
    boolCount (maskInsert S i) = boolCount S + 1 := by
  have h : ∀ x : Fin f, (if maskInsert S i x then 1 else 0) =
      (if S x then 1 else 0) + (if x = i then 1 else 0) := by
    intro x
    unfold maskInsert
    by_cases hx : x = i
    · subst hx; simp [hi]
    · rw [if_neg hx, if_neg hx, Nat.add_zero]
  unfold boolCount
  rw [natSum_congr h, natSum_add, natSum_single i 1]

private theorem maskInsert_comm {f : Nat} (S : Fin f → Bool) (i₁ i₂ : Fin f) :
    maskInsert (maskInsert S i₁) i₂ = maskInsert (maskInsert S i₂) i₁ := by
  funext x
  unfold maskInsert
  by_cases h1 : x = i₁ <;> by_cases h2 : x = i₂
  · rw [if_pos h2, if_pos h1]
  · rw [if_neg h2, if_pos h1, if_pos h1]
  · rw [if_pos h2, if_neg h1, if_pos h2]
  · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]

private theorem boolPos_insert_self {f : Nat} (S : Fin f → Bool) (i : Fin f) :
    boolPos (maskInsert S i) i = boolPos S i := by
  unfold boolPos
  apply natSum_congr
  intro j
  by_cases hlt : j.val < i.val
  · have hne : j ≠ i := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    unfold maskInsert
    rw [if_neg hne]
  · rw [if_neg (fun h => hlt h.1), if_neg (fun h => hlt h.1)]

private theorem boolPos_insert_lt {f : Nat} (S : Fin f → Bool) {i₁ i₂ : Fin f}
    (hlt : i₁.val < i₂.val) (h1 : S i₁ = false) :
    boolPos (maskInsert S i₁) i₂ = boolPos S i₂ + 1 := by
  unfold boolPos
  have h : ∀ j : Fin f,
      (if j.val < i₂.val ∧ maskInsert S i₁ j = true then 1 else 0) =
      (if j.val < i₂.val ∧ S j = true then 1 else 0) + (if j = i₁ then 1 else 0) := by
    intro j
    unfold maskInsert
    by_cases hj : j = i₁
    · subst hj
      rw [if_pos rfl, if_pos ⟨hlt, rfl⟩, if_pos rfl,
        if_neg (fun hc => Bool.noConfusion (h1.symm.trans hc.2))]
    · rw [if_neg hj, if_neg hj, Nat.add_zero]
  rw [natSum_congr h, natSum_add, natSum_single i₁ 1]

private theorem boolPos_insert_gt {f : Nat} (S : Fin f → Bool) {i₁ i₂ : Fin f}
    (hlt : i₂.val < i₁.val) :
    boolPos (maskInsert S i₁) i₂ = boolPos S i₂ := by
  unfold boolPos
  apply natSum_congr
  intro j
  by_cases hj : j.val < i₂.val
  · have hne : j ≠ i₁ := fun h =>
      Nat.ne_of_lt (Nat.lt_trans hj hlt) (congrArg Fin.val h)
    unfold maskInsert
    rw [if_neg hne]
  · rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.1)]

private def maskRemove {f : Nat} (S : Fin f → Bool) (i : Fin f) : Fin f → Bool :=
  fun x => if x = i then false else S x

private theorem maskInsert_remove {f : Nat} (S : Fin f → Bool) (i : Fin f) (hi : S i = true) :
    maskInsert (maskRemove S i) i = S := by
  funext x
  unfold maskInsert maskRemove
  by_cases hx : x = i
  · subst hx; rw [if_pos rfl, hi]
  · rw [if_neg hx, if_neg hx]

private theorem maskRemove_insert {f : Nat} (S : Fin f → Bool) (i : Fin f) (hi : S i = false) :
    maskRemove (maskInsert S i) i = S := by
  funext x
  unfold maskRemove maskInsert
  by_cases hx : x = i
  · subst hx; rw [if_pos rfl, hi]
  · rw [if_neg hx, if_neg hx]

private theorem boolCount_remove {f : Nat} (S : Fin f → Bool) (i : Fin f) (hi : S i = true) :
    boolCount (maskRemove S i) + 1 = boolCount S := by
  have h := boolCount_insert (maskRemove S i) i (by unfold maskRemove; rw [if_pos rfl])
  rw [maskInsert_remove S i hi] at h
  exact h.symm

private def multiDec {e : Nat} (α : Fin e → Nat) (j : Fin e) : Fin e → Nat :=
  fun x => if x = j then α x - 1 else α x

private theorem multiInc_dec {e : Nat} (α : Fin e → Nat) (j : Fin e) (hj : 1 ≤ α j) :
    multiInc (multiDec α j) j = α := by
  funext x
  unfold multiInc multiDec
  by_cases hx : x = j
  · subst hx; rw [if_pos rfl, if_pos rfl, Nat.sub_add_cancel hj]
  · rw [if_neg hx, if_neg hx]

private theorem multiDec_inc {e : Nat} (α : Fin e → Nat) (j : Fin e) :
    multiDec (multiInc α j) j = α := by
  funext x
  unfold multiDec multiInc
  by_cases hx : x = j
  · subst hx; rw [if_pos rfl, if_pos rfl]; exact Nat.add_sub_cancel _ 1
  · rw [if_neg hx, if_neg hx]

private theorem natSum_multiDec {e : Nat} (α : Fin e → Nat) (j : Fin e) (hj : 1 ≤ α j) :
    natSum (multiDec α j) + 1 = natSum α := by
  have h := natSum_multiInc (multiDec α j) j
  rw [multiInc_dec α j hj] at h
  exact h.symm

/-! ### Section 1: `listSum`, `enumMasks`, and `nthTrueFin` Properties -/

private theorem listSum_cons {R : CRing} {α : Type} (a : α) (l : List α) (g : α → R.Carrier) :
    listSum (a :: l) g = R.add (g a) (listSum l g) := rfl

private theorem listSum_congr {R : CRing} {α : Type} {l : List α} {f g : α → R.Carrier}
    (h : ∀ a, a ∈ l → f a = g a) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [listSum_cons, listSum_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listSum_zero {R : CRing} {α : Type} (l : List α) :
    listSum (R := R) l (fun _ => R.zero) = R.zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [listSum_cons, ih, R.zero_add]

private theorem listSum_add {R : CRing} {α : Type} (l : List α) (f g : α → R.Carrier) :
    listSum l (fun a => R.add (f a) (g a)) = R.add (listSum l f) (listSum l g) := by
  induction l with
  | nil => exact (R.zero_add R.zero).symm
  | cons a t ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih]
    rw [R.add_assoc, R.add_assoc, ← R.add_assoc (g a), R.add_comm (g a) (listSum t f), R.add_assoc]

private theorem listSum_mul_left {R : CRing} {α : Type} (l : List α) (r : R.Carrier)
    (f : α → R.Carrier) :
    listSum l (fun a => R.mul r (f a)) = R.mul r (listSum l f) := by
  induction l with
  | nil => exact (ring_mul_zero R r).symm
  | cons a t ih =>
    rw [listSum_cons, listSum_cons, ih, R.left_distrib]

private theorem listSum_finSum {R : CRing} {α : Type} {n : Nat} (l : List α)
    (f : α → Fin n → R.Carrier) :
    listSum l (fun a => finSum (fun i => f a i)) = finSum (fun i => listSum l (fun a => f a i)) := by
  induction l with
  | nil => exact (finSum_zero n).symm
  | cons a t ih =>
    rw [listSum_cons, ih, ← finSum_add]
    rfl

private def listNoDup {α : Type} : List α → Prop
  | [] => True
  | a :: t => a ∉ t ∧ listNoDup t

private theorem listNoDup_map {α β : Type} {l : List α} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) (hl : listNoDup l) : listNoDup (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    refine ⟨fun hmem => ?_, ih hl.2⟩
    have ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    exact hl.1 (hf x a hfx ▸ hx)

private theorem listNoDup_append {α : Type} {l₁ l₂ : List α}
    (h1 : listNoDup l₁) (h2 : listNoDup l₂) (hdisj : ∀ a, a ∈ l₁ → a ∉ l₂) :
    listNoDup (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    refine ⟨fun hmem => ?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    cases List.mem_append.mp hmem with
    | inl ht => exact h1.1 ht
    | inr h2m => exact hdisj a (List.mem_cons_self ..) h2m

private theorem listSum_single {R : CRing} {α : Type} {l : List α} (hnd : listNoDup l)
    {a₀ : α} (hmem : a₀ ∈ l) {g : α → R.Carrier} (hzero : ∀ a, a ∈ l → a ≠ a₀ → g a = R.zero) :
    listSum l g = g a₀ := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rw [listSum_cons]
    cases List.mem_cons.mp hmem with
    | inl ha =>
      subst ha
      have htz : listSum t g = R.zero := by
        rw [← listSum_zero t]
        exact listSum_congr fun x hx => hzero x (List.mem_cons_of_mem a₀ hx) (fun heq => hnd.1 (heq ▸ hx))
      rw [htz, ring_add_zero R]
    | inr ht =>
      have hne : a ≠ a₀ := fun heq => hnd.1 (heq ▸ ht)
      rw [hzero a (List.mem_cons_self ..) hne, R.zero_add]
      exact ih hnd.2 ht (fun x hx => hzero x (List.mem_cons_of_mem a hx))

private theorem enumMasks_mem_iff (f p : Nat) (m : Fin f → Bool) :
    m ∈ enumMasks f p ↔ boolCount m = p := by
  induction f generalizing p with
  | zero =>
    cases p with
    | zero =>
      constructor
      · intro _; rfl
      · intro _
        have hm : m = (fun i : Fin 0 => Fin.elim0 i) := funext fun i => Fin.elim0 i
        rw [hm]
        exact List.mem_cons_self ..
    | succ p =>
      constructor
      · intro h; cases h
      · intro h
        have h0 : boolCount m = 0 := rfl
        exact False.elim (Nat.noConfusion (h0.symm.trans h))
  | succ f ih =>
    let m' : Fin f → Bool := fun i => m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hcnt : boolCount m = boolCount m' + (if m ⟨f, Nat.lt_succ_self f⟩ then 1 else 0) := rfl
    cases p with
    | zero =>
      constructor
      · intro h
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          unfold boolCount
          exact natSum_zero (f + 1)
        | inr hc => cases hc
      · intro h
        have hm : m = fun _ => false := by
          funext i
          cases hmi : m i with
          | false => rfl
          | true =>
            have h1 : 1 ≤ boolCount m := by
              have hle : natSum (fun x : Fin (f + 1) => if x = i then 1 else 0) ≤ boolCount m :=
                natSum_le fun x => by
                  by_cases hx : x = i
                  · subst hx; rw [if_pos rfl, hmi]; exact Nat.le_refl 1
                  · rw [if_neg hx]; exact Nat.zero_le _
              rw [natSum_single i 1] at hle
              exact hle
            rw [h] at h1
            exact False.elim (Nat.not_succ_le_zero 0 h1)
        rw [hm]
        exact List.mem_cons_self ..
    | succ p =>
      change m ∈ (enumMasks f p).map _ ++ (enumMasks f (p + 1)).map _ ↔ _
      rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · have hk' := (ih p k).mp hk
          have hlast : (if h : f < f then k ⟨f, h⟩ else true) = true := dif_neg (Nat.lt_irrefl f)
          have hpre : (fun i : Fin f => if h : i.val < f then k ⟨i.val, h⟩ else true) = k :=
            funext fun i => dif_pos i.isLt
          change boolCount (fun i : Fin f => if h : i.val < f then k ⟨i.val, h⟩ else true) +
            (if (if h : f < f then k ⟨f, h⟩ else true) then 1 else 0) = p + 1
          rw [hpre, hlast, hk']; rfl
        · have hk' := (ih (p + 1) k).mp hk
          have hlast : (if h : f < f then k ⟨f, h⟩ else false) = false := dif_neg (Nat.lt_irrefl f)
          have hpre : (fun i : Fin f => if h : i.val < f then k ⟨i.val, h⟩ else false) = k :=
            funext fun i => dif_pos i.isLt
          change boolCount (fun i : Fin f => if h : i.val < f then k ⟨i.val, h⟩ else false) +
            (if (if h : f < f then k ⟨f, h⟩ else false) then 1 else 0) = p + 1
          rw [hpre, hlast, hk']; rfl
      · intro h
        cases hlast : m ⟨f, Nat.lt_succ_self f⟩ with
        | true =>
          left
          refine ⟨m', (ih p m').mpr ?_, ?_⟩
          · rw [hlast] at hcnt
            exact Nat.add_right_cancel (hcnt.symm.trans h)
          · funext i
            by_cases hi : i.val < f
            · rw [dif_pos hi]
            · have hieq : i = ⟨f, Nat.lt_succ_self f⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
              rw [dif_neg hi, hieq, hlast]
        | false =>
          right
          refine ⟨m', (ih (p + 1) m').mpr ?_, ?_⟩
          · rw [hlast] at hcnt
            exact hcnt.symm.trans h
          · funext i
            by_cases hi : i.val < f
            · rw [dif_pos hi]
            · have hieq : i = ⟨f, Nat.lt_succ_self f⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
              rw [dif_neg hi, hieq, hlast]

private theorem enumMasks_nodup (f p : Nat) : listNoDup (enumMasks f p) := by
  induction f generalizing p with
  | zero =>
    cases p with
    | zero => exact ⟨(fun h => nomatch h), trivial⟩
    | succ _ => trivial
  | succ f ih =>
    cases p with
    | zero => exact ⟨(fun h => nomatch h), trivial⟩
    | succ p =>
      apply listNoDup_append
      · apply listNoDup_map _ (ih p)
        intro a b hab
        funext i
        have := congrFun hab ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rw [dif_pos i.isLt, dif_pos i.isLt] at this
        exact this
      · apply listNoDup_map _ (ih (p + 1))
        intro a b hab
        funext i
        have := congrFun hab ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rw [dif_pos i.isLt, dif_pos i.isLt] at this
        exact this
      · intro a ha hb
        rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨y, _, hxy⟩
        have := congrFun hxy ⟨f, Nat.lt_succ_self f⟩
        rw [dif_neg (Nat.lt_irrefl f), dif_neg (Nat.lt_irrefl f)] at this
        exact Bool.noConfusion this

/-! ### Section 2: `nthTrueFin` Exact Properties -/

private def maskAllEq : ∀ {f : Nat}, (Fin f → Bool) → (Fin f → Bool) → Bool
  | 0, _, _ => true
  | f + 1, m₁, m₂ =>
    (m₁ ⟨f, Nat.lt_succ_self f⟩ == m₂ ⟨f, Nat.lt_succ_self f⟩) &&
    maskAllEq (fun i : Fin f => m₁ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (fun i : Fin f => m₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem maskAllEq_iff : ∀ {f : Nat} (m₁ m₂ : Fin f → Bool),
    maskAllEq m₁ m₂ = true ↔ m₁ = m₂
  | 0, m₁, m₂ => ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
  | f + 1, m₁, m₂ => by
    unfold maskAllEq
    rw [Bool.and_eq_true, beq_iff_eq, maskAllEq_iff]
    constructor
    · rintro ⟨hlast, hpre⟩
      funext i
      by_cases hi : i.val < f
      · exact congrFun hpre ⟨i.val, hi⟩
      · have hieq : i = ⟨f, Nat.lt_succ_self f⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
        rw [hieq, hlast]
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

private theorem subMask_ext {f p : Nat} {S₁ S₂ : SubMask f p} (h : S₁.mask = S₂.mask) : S₁ = S₂ := by
  cases S₁; cases S₂; cases h; rfl

private theorem enBasis_ext {e f k : Nat} {b₁ b₂ : ENBasis e f k}
    (hα : b₁.alpha = b₂.alpha) (hS : b₁.rows.mask = b₂.rows.mask) : b₁ = b₂ := by
  cases b₁ with | mk a1 ha1 r1 =>
  cases b₂ with | mk a2 ha2 r2 =>
  cases hα
  have hr : r1 = r2 := subMask_ext hS
  cases hr
  rfl

private def countSuffix {f : Nat} (S : Fin f → Bool) : ∀ (n : Nat), n ≤ f → Nat
  | 0, _ => 0
  | n + 1, hle =>
    (if S ⟨f - (n + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) hle) (Nat.zero_lt_succ n)⟩ = true
      then 1 else 0) + countSuffix S n (Nat.le_of_succ_le hle)

private theorem countSuffix_full {f : Nat} (S : Fin f → Bool) :
    countSuffix S f (Nat.le_refl f) = boolCount S := by
  have hstep : ∀ (d k : Nat) (hk : k ≤ f) (hd : d ≤ f), k + d = f →
      natSum (n := k) (fun i : Fin k => if S ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ then 1 else 0) +
        countSuffix S d hd = boolCount S := by
    intro d
    induction d with
    | zero =>
      intro k hk hd hkf
      have heq : k = f := by omega
      subst heq
      change natSum (fun i : Fin k => if S ⟨i.val, i.isLt⟩ then 1 else 0) + 0 = boolCount S
      rw [Nat.add_zero]
      rfl
    | succ d ih =>
      intro k hk hd hkf
      have hk1 : k + 1 ≤ f := by omega
      have hidx : f - (d + 1) = k := by omega
      have hcs : countSuffix S (d + 1) hd =
          (if S ⟨k, hk1⟩ = true then 1 else 0) + countSuffix S d (Nat.le_of_succ_le hd) := by
        change (if S ⟨f - (d + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ d) hd)
            (Nat.zero_lt_succ d)⟩ = true then 1 else 0) + countSuffix S d (Nat.le_of_succ_le hd) = _
        have hfin : (⟨f - (d + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ d) hd)
            (Nat.zero_lt_succ d)⟩ : Fin f) = ⟨k, hk1⟩ := Fin.ext hidx
        rw [hfin]
      rw [hcs, ← Nat.add_assoc]
      exact ih (k + 1) hk1 (Nat.le_of_succ_le hd) (by omega)
  have h0 := hstep f 0 (Nat.zero_le f) (Nat.le_refl f) (Nat.zero_add f)
  change 0 + countSuffix S f (Nat.le_refl f) = boolCount S at h0
  rw [Nat.zero_add] at h0
  exact h0

private theorem nthTrueAux_spec {f : Nat} (S : Fin f → Bool) (n : Nat) (hle : n ≤ f)
    (t : Nat) (ht : t < countSuffix S n hle) :
    let v := nthTrueAux S n hle t
    f - n ≤ v ∧ v < f ∧
    ∃ hv : v < f, S ⟨v, hv⟩ = true ∧
      natSum (n := f) (fun j : Fin f =>
        if f - n ≤ j.val ∧ j.val < v ∧ S j = true then 1 else 0) = t := by
  induction n generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero t ht)
  | succ n ih =>
    let pos := f - (n + 1)
    have hpos_lt : pos < f := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) hle) (Nat.zero_lt_succ n)
    have hpos_le : f - (n + 1) ≤ f - n := Nat.sub_le_sub_left (Nat.le_succ n) f
    have hnext : f - n = pos + 1 := by omega
    unfold nthTrueAux
    cases hS : S ⟨pos, hpos_lt⟩ with
    | true =>
      rw [if_pos hS]
      cases t with
      | zero =>
        rw [if_pos rfl]
        refine ⟨Nat.le_refl pos, hpos_lt, hpos_lt, hS, ?_⟩
        refine (natSum_congr fun j => ?_).trans (natSum_zero f)
        rw [if_neg (fun h => Nat.not_lt_of_ge h.1 h.2.1)]
      | succ t =>
        rw [if_neg (Nat.succ_ne_zero t)]
        have ht' : t < countSuffix S n (Nat.le_of_succ_le hle) := by
          change t + 1 < (if S ⟨pos, hpos_lt⟩ = true then 1 else 0) + countSuffix S n (Nat.le_of_succ_le hle) at ht
          rw [hS, if_pos rfl] at ht
          omega
        rcases ih (Nat.le_of_succ_le hle) t ht' with ⟨hge, hlt, hv, hSv, hcnt⟩
        refine ⟨Nat.le_trans hpos_le hge, hlt, hv, hSv, ?_⟩
        have hsplit : ∀ j : Fin f,
            (if pos ≤ j.val ∧ j.val < nthTrueAux S n (Nat.le_of_succ_le hle) t ∧ S j = true then 1 else 0) =
            (if f - n ≤ j.val ∧ j.val < nthTrueAux S n (Nat.le_of_succ_le hle) t ∧ S j = true then 1 else 0) +
            (if j = ⟨pos, hpos_lt⟩ then 1 else 0) := by
          intro j
          by_cases hj : j = ⟨pos, hpos_lt⟩
          · subst hj
            have hltv : pos < nthTrueAux S n (Nat.le_of_succ_le hle) t := by omega
            have hnotge : ¬ (f - n ≤ pos) := by omega
            rw [if_pos ⟨Nat.le_refl pos, hltv, hS⟩, if_pos rfl,
              if_neg (fun h => hnotge h.1)]
          · have hneq : j.val ≠ pos := fun h => hj (Fin.ext h)
            rw [if_neg hj, Nat.add_zero]
            by_cases hle' : pos ≤ j.val
            · have hge' : f - n ≤ j.val := by omega
              by_cases hrest : j.val < nthTrueAux S n (Nat.le_of_succ_le hle) t ∧ S j = true
              · rw [if_pos ⟨hle', hrest⟩, if_pos ⟨hge', hrest⟩]
              · rw [if_neg (fun h => hrest h.2), if_neg (fun h => hrest h.2)]
            · rw [if_neg (fun h => hle' h.1), if_neg (fun h => hle' (Nat.le_trans hpos_le h.1))]
        change natSum (fun j : Fin f =>
          if pos ≤ j.val ∧ j.val < nthTrueAux S n (Nat.le_of_succ_le hle) t ∧ S j = true then 1 else 0) = t + 1
        rw [natSum_congr hsplit, natSum_add, hcnt, natSum_single ⟨pos, hpos_lt⟩ 1]
    | false =>
      rw [if_neg (by rw [hS]; decide)]
      have ht' : t < countSuffix S n (Nat.le_of_succ_le hle) := by
        change t < (if S ⟨pos, hpos_lt⟩ = true then 1 else 0) + countSuffix S n (Nat.le_of_succ_le hle) at ht
        rw [hS] at ht
        simp at ht
        exact ht
      rcases ih (Nat.le_of_succ_le hle) t ht' with ⟨hge, hlt, hv, hSv, hcnt⟩
      refine ⟨Nat.le_trans hpos_le hge, hlt, hv, hSv, ?_⟩
      refine (natSum_congr fun j => ?_).trans hcnt
      by_cases hj : j = ⟨pos, hpos_lt⟩
      · subst hj
        rw [if_neg (fun h => Bool.noConfusion (hS.symm.trans h.2.2)),
          if_neg (fun h => Bool.noConfusion (hS.symm.trans h.2.2))]
      · have hneq : j.val ≠ pos := fun h => hj (Fin.ext h)
        by_cases hle' : pos ≤ j.val
        · have hge' : f - n ≤ j.val := by omega
          by_cases hrest : j.val < nthTrueAux S n (Nat.le_of_succ_le hle) t ∧ S j = true
          · rw [if_pos ⟨hle', hrest⟩, if_pos ⟨hge', hrest⟩]
          · rw [if_neg (fun h => hrest h.2), if_neg (fun h => hrest h.2)]
        · rw [if_neg (fun h => hle' h.1), if_neg (fun h => hle' (Nat.le_trans hpos_le h.1))]

private theorem nthTrueFin_spec {f p : Nat} (S : SubMask f p) (k : Fin p) :
    S.mask (nthTrueFin S k) = true ∧ boolPos S.mask (nthTrueFin S k) = k.val := by
  have ht : k.val < countSuffix S.mask f (Nat.le_refl f) := by
    rw [countSuffix_full, S.card_eq]
    exact k.isLt
  rcases nthTrueAux_spec S.mask f (Nat.le_refl f) k.val ht with ⟨_, hlt, hv, hSv, hcnt⟩
  unfold nthTrueFin
  rw [dif_pos hlt]
  refine ⟨hSv, ?_⟩
  unfold boolPos
  refine (natSum_congr ?_).trans hcnt
  intro j
  have hz : f - f = 0 := Nat.sub_self f
  rw [hz]
  by_cases h : j.val < nthTrueAux S.mask f (Nat.le_refl f) k.val ∧ S.mask j = true
  · rw [if_pos h, if_pos ⟨Nat.zero_le j.val, h⟩]
  · rw [if_neg h, if_neg (fun hc => h hc.2)]

private theorem boolPos_lt_of_lt {f : Nat} (S : Fin f → Bool) {x y : Fin f}
    (hlt : x.val < y.val) (hx : S x = true) : boolPos S x < boolPos S y := by
  unfold boolPos
  have hle : natSum (fun j : Fin f => if j.val < x.val ∧ S j = true then 1 else 0) +
      natSum (fun j : Fin f => if j = x then 1 else 0) ≤
      natSum (fun j : Fin f => if j.val < y.val ∧ S j = true then 1 else 0) := by
    rw [← natSum_add]
    apply natSum_le
    intro j
    by_cases hj : j = x
    · subst hj
      rw [if_neg (fun h => Nat.lt_irrefl _ h.1), if_pos rfl, if_pos ⟨hlt, hx⟩]
      exact Nat.le_refl 1
    · rw [if_neg hj, Nat.add_zero]
      by_cases h1 : j.val < x.val ∧ S j = true
      · rw [if_pos h1, if_pos ⟨Nat.lt_trans h1.1 hlt, h1.2⟩]
        exact Nat.le_refl 1
      · rw [if_neg h1]
        exact Nat.zero_le _
  rw [natSum_single x 1] at hle
  exact hle

private theorem nthTrueFin_eq_of_mem_pos {f p : Nat} (S : SubMask f p) (x : Fin f)
    (hx : S.mask x = true) (k : Fin p) (hpos : boolPos S.mask x = k.val) :
    nthTrueFin S k = x := by
  rcases nthTrueFin_spec S k with ⟨hmk, hpk⟩
  apply Fin.ext
  by_cases h1 : (nthTrueFin S k).val < x.val
  · have := boolPos_lt_of_lt S.mask h1 hmk
    rw [hpk, hpos] at this
    exact False.elim (Nat.lt_irrefl k.val this)
  · by_cases h2 : x.val < (nthTrueFin S k).val
    · have := boolPos_lt_of_lt S.mask h2 hx
      rw [hpos, hpk] at this
      exact False.elim (Nat.lt_irrefl k.val this)
    · omega

private theorem boolPos_lt_card {f p : Nat} (S : SubMask f p) (x : Fin f) (hx : S.mask x = true) :
    boolPos S.mask x < p := by
  have hle : boolPos S.mask x + 1 ≤ boolCount S.mask := by
    unfold boolPos boolCount
    have h1 : natSum (fun j : Fin f => if j.val < x.val ∧ S.mask j = true then 1 else 0) +
        natSum (fun j : Fin f => if j = x then 1 else 0) ≤
        natSum (fun j : Fin f => if S.mask j then 1 else 0) := by
      rw [← natSum_add]
      apply natSum_le
      intro j
      by_cases hj : j = x
      · subst hj
        rw [if_neg (fun h => Nat.lt_irrefl _ h.1), if_pos rfl, hx]
        exact Nat.le_refl 1
      · rw [if_neg hj, Nat.add_zero]
        by_cases h1 : j.val < x.val ∧ S.mask j = true
        · rw [if_pos h1, h1.2]
          exact Nat.le_refl 1
        · rw [if_neg h1]
          exact Nat.zero_le _
    rw [natSum_single x 1] at h1
    exact h1
  exact Nat.lt_of_lt_of_eq hle S.card_eq

private theorem nthTrueFin_insert_skip {f p : Nat} (S : SubMask f p) (i : Fin f)
    (hi : S.mask i = false) (hm : boolCount (maskInsert S.mask i) = p + 1) :
    let S' : SubMask f (p + 1) := ⟨maskInsert S.mask i, hm⟩
    let r : Fin (p + 1) := ⟨boolPos S'.mask i, boolPos_lt_card S' i (by change maskInsert S.mask i i = true; unfold maskInsert; rw [if_pos rfl])⟩
    nthTrueFin S' r = i ∧ ∀ k : Fin p, nthTrueFin S' (finSkip r k) = nthTrueFin S k := by
  intro S' r
  refine ⟨nthTrueFin_eq_of_mem_pos S' i (by change maskInsert S.mask i i = true; unfold maskInsert; rw [if_pos rfl]) r rfl, fun k => ?_⟩
  rcases nthTrueFin_spec S k with ⟨hmk, hpk⟩
  have hne : nthTrueFin S k ≠ i := fun h => Bool.noConfusion (hmk.symm.trans (h ▸ hi))
  have hm' : S'.mask (nthTrueFin S k) = true := by
    change maskInsert S.mask i (nthTrueFin S k) = true
    unfold maskInsert
    rw [if_neg hne, hmk]
  apply nthTrueFin_eq_of_mem_pos S' (nthTrueFin S k) hm' (finSkip r k)
  unfold finSkip
  by_cases hlt : (nthTrueFin S k).val < i.val
  · have hklt : k.val < r.val := by
      have h1 := boolPos_lt_of_lt S'.mask hlt hm'
      have h2 : boolPos S'.mask (nthTrueFin S k) = k.val := by
        change boolPos (maskInsert S.mask i) (nthTrueFin S k) = k.val
        rw [boolPos_insert_gt S.mask hlt, hpk]
      rw [h2] at h1
      exact h1
    rw [dif_pos hklt]
    change boolPos (maskInsert S.mask i) (nthTrueFin S k) = k.val
    rw [boolPos_insert_gt S.mask hlt, hpk]
  · have hgt : i.val < (nthTrueFin S k).val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
    have hkge : ¬ (k.val < r.val) := by
      have h1 := boolPos_lt_of_lt S'.mask hgt (by change maskInsert S.mask i i = true; unfold maskInsert; rw [if_pos rfl])
      have h2 : boolPos S'.mask (nthTrueFin S k) = k.val + 1 := by
        change boolPos (maskInsert S.mask i) (nthTrueFin S k) = k.val + 1
        rw [boolPos_insert_lt S.mask hgt hi, hpk]
      rw [h2] at h1
      change ¬ (k.val < boolPos S'.mask i)
      omega
    rw [dif_neg hkge]
    change boolPos (maskInsert S.mask i) (nthTrueFin S k) = k.val + 1
    rw [boolPos_insert_lt S.mask hgt hi, hpk]

/-! ### Section 3: Determinant Identities (`matDet`) and Part 1 (`d² = 0`, Linearity, `im(d₁) = I_e(A)`) -/

private theorem matDet_congr {R : CRing} {n : Nat} {M N : Fin n → Fin n → R.Carrier}
    (h : ∀ i j, M i j = N i j) : matDet M = matDet N := by
  have heq : M = N := funext fun i => funext fun j => h i j
  rw [heq]

private def swapFin {n : Nat} (c₁ c₂ : Fin n) (j : Fin n) : Fin n :=
  if j = c₁ then c₂ else if j = c₂ then c₁ else j

private theorem finSkip_comm_lt {n : Nat} {a b : Fin (n + 2)} (hab : a.val < b.val) :
    let b' : Fin (n + 1) := ⟨b.val - 1, by omega⟩
    let a' : Fin (n + 1) := ⟨a.val, by omega⟩
    ∀ k : Fin n, finSkip a (finSkip b' k) = finSkip b (finSkip a' k) := by
  intro b' a' k
  unfold finSkip
  apply Fin.ext
  by_cases h1 : k.val < a.val
  · have h2 : k.val < b.val - 1 := by omega
    rw [dif_pos h2, dif_pos h1, dif_pos h1, dif_pos (Nat.lt_trans h1 hab)]
  · by_cases h2 : k.val < b.val - 1
    · have h3 : ¬ (k.val + 1 < a.val) := by omega
      have h4 : k.val + 1 < b.val := by omega
      rw [dif_pos h2, dif_neg h1, dif_neg h1, dif_pos h4]
    · have h3 : ¬ (k.val + 1 < a.val) := by omega
      have h4 : ¬ (k.val + 1 < b.val) := by omega
      rw [dif_neg h2, dif_neg h3, dif_neg h1, dif_neg h4]

private theorem matDet_eq_col01 {R : CRing} {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → R.Carrier)
    (heq : ∀ i, M i ⟨0, Nat.zero_lt_succ _⟩ = M i ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) :
    matDet M = R.zero := by
  let c0 : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
  let c1 : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
  let c0' : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hskip0 : ∀ k : Fin (n + 1), finSkip c0 k = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
    intro k; unfold finSkip; rw [dif_neg (Nat.not_lt_zero k.val)]
  let g : Fin (n + 2) → Fin (n + 2) → R.Carrier := fun i j =>
    if hlt : i.val < j.val then
      let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      R.mul (ringSign R (i.val + j.val - 1))
        (R.mul (R.mul (M i c0) (M j c1)) (matDet (matMinor (matMinor M i c0) j' c0')))
    else if hgt : j.val < i.val then
      let j' : Fin (n + 1) := ⟨j.val, by omega⟩
      R.mul (ringSign R (i.val + j.val))
        (R.mul (R.mul (M i c0) (M j c1)) (matDet (matMinor (matMinor M i c0) j' c0')))
    else R.zero
  have hdet : matDet M = finSum (fun i => finSum (fun j => g i j)) := by
    unfold matDet
    apply finSum_congr
    intro i
    unfold matDet
    rw [← finSum_mul_left, ← finSum_mul_left]
    rw [finSum_eq_add_finSkip i (fun j => g i j)]
    have hgii : g i i = R.zero := by
      dsimp only [g]
      rw [dif_neg (Nat.lt_irrefl i.val), dif_neg (Nat.lt_irrefl i.val)]
    rw [hgii, R.zero_add]
    apply finSum_congr
    intro k
    dsimp only [g]
    unfold finSkip
    by_cases hk : k.val < i.val
    · rw [dif_pos hk]
      have hnot : ¬ (i.val < k.val) := Nat.not_lt_of_ge (Nat.le_of_lt hk)
      rw [dif_neg hnot, dif_pos hk]
      have hcol : matMinor M i c0 k c0' = M ⟨k.val, Nat.lt_trans hk i.isLt⟩ c1 := by
        unfold matMinor; rw [hskip0]; unfold finSkip; rw [dif_pos hk]
      rw [hcol]
      rw [ring_mul4_rearr R, ringSign_add R]
    · rw [dif_neg hk]
      have hlt : i.val < k.val + 1 := by omega
      rw [dif_pos hlt]
      have hcol : matMinor M i c0 k c0' = M ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ c1 := by
        unfold matMinor; rw [hskip0]; unfold finSkip; rw [dif_neg hk]
      rw [hcol]
      have hsub : i.val + (k.val + 1) - 1 = i.val + k.val := by omega
      rw [hsub]
      have hksub : (⟨(k.val + 1) - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
      rw [hksub, ring_mul4_rearr R, ringSign_add R]
  rw [hdet]
  apply finSum_antisymm g
  · intro i; dsimp only [g]; rw [dif_neg (Nat.lt_irrefl i.val), dif_neg (Nat.lt_irrefl i.val)]
  · intro i j
    dsimp only [g]
    by_cases hlt : i.val < j.val
    · have hnot : ¬ (j.val < i.val) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
      rw [dif_pos hlt, dif_neg hnot, dif_pos hlt]
      have hmin : matMinor (matMinor M i c0) ⟨j.val - 1, by omega⟩ c0' =
          matMinor (matMinor M j c0) ⟨i.val, by omega⟩ c0' := by
        funext r c
        unfold matMinor
        rw [finSkip_comm_lt hlt r]
      rw [hmin]
      have hprod : R.mul (M i c0) (M j c1) = R.mul (M j c0) (M i c1) := by
        rw [heq i, heq j, R.mul_comm]
      rw [hprod]
      have hidx : j.val + i.val = (i.val + j.val - 1) + 1 := by omega
      rw [hidx, ← ring_right_distrib R, ringSign_add_succ_eq_zero R, ring_zero_mul R]
    · by_cases hgt : j.val < i.val
      · rw [dif_neg hlt, dif_pos hgt, dif_pos hgt]
        have hmin : matMinor (matMinor M j c0) ⟨i.val - 1, by omega⟩ c0' =
            matMinor (matMinor M i c0) ⟨j.val, by omega⟩ c0' := by
          funext r c
          unfold matMinor
          rw [finSkip_comm_lt hgt r]
        rw [hmin]
        have hprod : R.mul (M i c0) (M j c1) = R.mul (M j c0) (M i c1) := by
          rw [heq i, heq j, R.mul_comm]
        rw [hprod]
        have hidx : i.val + j.val = (j.val + i.val - 1) + 1 := by omega
        rw [hidx, ← ring_right_distrib R, R.add_comm, ringSign_add_succ_eq_zero R, ring_zero_mul R]
      · rw [dif_neg hlt, dif_neg hgt, dif_neg hgt, dif_neg hlt, R.zero_add]

private theorem matDet_swap_col01 {R : CRing} {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → R.Carrier) :
    let c0 : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
    let c1 : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
    matDet (fun i j => M i (swapFin c0 c1 j)) = R.neg (matDet M) := by
  intro c0 c1
  let c0' : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hskip0 : ∀ k : Fin (n + 1), finSkip c0 k = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
    intro k; unfold finSkip; rw [dif_neg (Nat.not_lt_zero k.val)]
  -- Build M' with col 0 and col 1 swapped; then expand M and M' both on cols 0 and 1!
  let M' : Fin (n + 2) → Fin (n + 2) → R.Carrier := fun i j => M i (swapFin c0 c1 j)
  have hM'0 : ∀ i, M' i c0 = M i c1 := fun i => by dsimp only [M', swapFin]; rw [if_pos rfl]
  have hM'1 : ∀ i, M' i c1 = M i c0 := fun i => by
    dsimp only [M', swapFin]; rw [if_neg (fun h => Nat.noConfusion (congrArg Fin.val h)), if_pos rfl]
  have hM'ge2 : ∀ i (j : Fin n), M' i (finSkip c0 (finSkip c0' j)) = M i (finSkip c0 (finSkip c0' j)) := by
    intro i j
    dsimp only [M', swapFin]
    have hval : (finSkip c0 (finSkip c0' j)).val = j.val + 2 := by
      rw [hskip0]; unfold finSkip; rw [dif_neg (Nat.not_lt_zero j.val)]
    have hne0 : finSkip c0 (finSkip c0' j) ≠ c0 := fun h => by
      have := congrArg Fin.val h; change (finSkip c0 (finSkip c0' j)).val = 0 at this; omega
    have hne1 : finSkip c0 (finSkip c0' j) ≠ c1 := fun h => by
      have := congrArg Fin.val h; change (finSkip c0 (finSkip c0' j)).val = 1 at this; omega
    rw [if_neg hne0, if_neg hne1]
  have hminEq : ∀ (i : Fin (n + 2)) (k : Fin (n + 1)),
      matMinor (matMinor M' i c0) k c0' = matMinor (matMinor M i c0) k c0' := by
    intro i k; funext r c; unfold matMinor; exact hM'ge2 _ c
  -- Now show `R.add (matDet M') (matDet M) = R.zero` using the exact same double expansion!
  suffices hsum : R.add (matDet M') (matDet M) = R.zero by
    exact (ring_neg_eq_of_add_eq_zero R ((R.add_comm _ _).trans hsum)).symm
  let term : (Fin (n + 2) → Fin (n + 2) → R.Carrier) → Fin (n + 2) → Fin (n + 2) → R.Carrier :=
    fun N i j =>
      if hlt : i.val < j.val then
        let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
        R.mul (ringSign R (i.val + j.val - 1))
          (R.mul (R.mul (N i c0) (N j c1)) (matDet (matMinor (matMinor N i c0) j' c0')))
      else if hgt : j.val < i.val then
        let j' : Fin (n + 1) := ⟨j.val, by omega⟩
        R.mul (ringSign R (i.val + j.val))
          (R.mul (R.mul (N i c0) (N j c1)) (matDet (matMinor (matMinor N i c0) j' c0')))
      else R.zero
  have hexp : ∀ N : Fin (n + 2) → Fin (n + 2) → R.Carrier,
      matDet N = finSum (fun i => finSum (fun j => term N i j)) := by
    intro N
    unfold matDet
    apply finSum_congr
    intro i
    unfold matDet
    rw [← finSum_mul_left, ← finSum_mul_left, finSum_eq_add_finSkip i (fun j => term N i j)]
    have hdiag : term N i i = R.zero := by
      dsimp only [term]; rw [dif_neg (Nat.lt_irrefl i.val), dif_neg (Nat.lt_irrefl i.val)]
    rw [hdiag, R.zero_add]
    apply finSum_congr
    intro k
    dsimp only [term]
    unfold finSkip
    by_cases hk : k.val < i.val
    · rw [dif_pos hk, dif_neg (Nat.not_lt_of_ge (Nat.le_of_lt hk)), dif_pos hk]
      have hcol : matMinor N i c0 k c0' = N ⟨k.val, Nat.lt_trans hk i.isLt⟩ c1 := by
        unfold matMinor; rw [hskip0]; unfold finSkip; rw [dif_pos hk]
      rw [hcol]
      rw [ring_mul4_rearr R, ringSign_add R]
    · rw [dif_neg hk, dif_pos (by omega : i.val < k.val + 1)]
      have hcol : matMinor N i c0 k c0' = N ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ c1 := by
        unfold matMinor; rw [hskip0]; unfold finSkip; rw [dif_neg hk]
      rw [hcol]
      have hsub : i.val + (k.val + 1) - 1 = i.val + k.val := by omega
      rw [hsub]
      have hksub : (⟨(k.val + 1) - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
      rw [hksub, ring_mul4_rearr R, ringSign_add R]
  rw [hexp M', hexp M, finSum_comm (fun i j => term M' i j), ← finSum_add]
  rw [← finSum_zero (n + 2)]
  apply finSum_congr
  intro i
  rw [← finSum_add, ← finSum_zero (n + 2)]
  apply finSum_congr
  intro j
  dsimp only [term]
  by_cases hlt : i.val < j.val
  · have hnot : ¬ (j.val < i.val) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
    rw [dif_neg hnot, dif_pos hlt, dif_pos hlt, hM'0, hM'1, hminEq]
    have hmin : matMinor (matMinor M j c0) ⟨i.val, by omega⟩ c0' =
        matMinor (matMinor M i c0) ⟨j.val - 1, by omega⟩ c0' := by
      funext r c; unfold matMinor; rw [finSkip_comm_lt hlt r]
    rw [hmin, R.mul_comm (M j c1) (M i c0)]
    have hidx : j.val + i.val = (i.val + j.val - 1) + 1 := by omega
    rw [hidx, ← ring_right_distrib R, R.add_comm, ringSign_add_succ_eq_zero R, ring_zero_mul R]
  · by_cases hgt : j.val < i.val
    · rw [dif_pos hgt, dif_neg hlt, dif_pos hgt, hM'0, hM'1, hminEq]
      have hmin : matMinor (matMinor M j c0) ⟨i.val - 1, by omega⟩ c0' =
          matMinor (matMinor M i c0) ⟨j.val, by omega⟩ c0' := by
        funext r c; unfold matMinor; rw [finSkip_comm_lt hgt r]
      rw [hmin, R.mul_comm (M j c1) (M i c0)]
      have hidx : i.val + j.val = (j.val + i.val - 1) + 1 := by omega
      rw [hidx, ← ring_right_distrib R, ringSign_add_succ_eq_zero R, ring_zero_mul R]
    · rw [dif_neg hgt, dif_neg hlt, dif_neg hlt, dif_neg hgt, R.zero_add]

private theorem matDet_swap_adj_cols {R : CRing} :
    ∀ {n : Nat} (M : Fin (n + 2) → Fin (n + 2) → R.Carrier) (c : Fin (n + 1)),
      let c₁ : Fin (n + 2) := ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
      let c₂ : Fin (n + 2) := ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩
      matDet (fun i j => M i (swapFin c₁ c₂ j)) = R.neg (matDet M)
  | 0, M, c => by
    have hc : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
    subst hc
    exact matDet_swap_col01 M
  | n + 1, M, c => by
    intro c₁ c₂
    by_cases hc0 : c.val = 0
    · have hce : c = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hc0
      have hc1 : c₁ = ⟨0, Nat.zero_lt_succ (n + 2)⟩ := Fin.ext hc0
      have hc2 : c₂ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (n + 1))⟩ := Fin.ext (by change c.val + 1 = 1; omega)
      rw [hc1, hc2]
      exact matDet_swap_col01 M
    · let c' := c.val - 1
      have hc : c.val = c' + 1 := by omega
      let c0 : Fin (n + 3) := ⟨0, Nat.zero_lt_succ (n + 2)⟩
      let cprev : Fin (n + 1) := ⟨c', by omega⟩
      let c1' : Fin (n + 2) := ⟨cprev.val, Nat.lt_succ_of_lt cprev.isLt⟩
      let c2' : Fin (n + 2) := ⟨cprev.val + 1, Nat.succ_lt_succ cprev.isLt⟩
      have hc1ne : c0 ≠ c₁ := fun h => by have := congrArg Fin.val h; change 0 = c.val at this; omega
      have hc2ne : c0 ≠ c₂ := fun h => Nat.noConfusion (congrArg Fin.val h)
      unfold matDet
      rw [← finSum_neg]
      apply finSum_congr
      intro i
      have hcol0 : swapFin c₁ c₂ c0 = c0 := by
        unfold swapFin; rw [if_neg hc1ne, if_neg hc2ne]
      dsimp only
      change R.mul (ringSign R i.val) (R.mul (M i (swapFin c₁ c₂ c0)) (matDet (matMinor (fun i j => M i (swapFin c₁ c₂ j)) i c0))) =
        R.neg (R.mul (ringSign R i.val) (R.mul (M i c0) (matDet (matMinor M i c0))))
      rw [hcol0]
      have hmin : matMinor (fun i j => M i (swapFin c₁ c₂ j)) i c0 =
          fun r j => matMinor M i c0 r (swapFin c1' c2' j) := by
        funext r j
        unfold matMinor
        dsimp only
        congr 1
        have hskip0 : ∀ x : Fin (n + 2), finSkip c0 x = ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩ := by
          intro x; unfold finSkip; rw [dif_neg (Nat.not_lt_zero x.val)]
        have hc1v : c₁.val = c' + 1 := hc
        have hc2v : c₂.val = c' + 2 := by change c.val + 1 = c' + 2; omega
        have hc1'v : c1'.val = c' := rfl
        have hc2'v : c2'.val = c' + 1 := rfl
        rw [hskip0]
        unfold swapFin
        by_cases hj1 : j = c1'
        · subst hj1
          have h1 : (⟨c1'.val + 1, Nat.succ_lt_succ c1'.isLt⟩ : Fin (n + 3)) = c₁ :=
            Fin.ext (by change c1'.val + 1 = c₁.val; omega)
          rw [if_pos h1, if_pos rfl, hskip0]
          exact Fin.ext (by change c₂.val = c2'.val + 1; omega)
        · by_cases hj2 : j = c2'
          · subst hj2
            have h1 : (⟨c2'.val + 1, Nat.succ_lt_succ c2'.isLt⟩ : Fin (n + 3)) ≠ c₁ :=
              fun h => by have := congrArg Fin.val h; change c2'.val + 1 = c₁.val at this; omega
            have h2 : (⟨c2'.val + 1, Nat.succ_lt_succ c2'.isLt⟩ : Fin (n + 3)) = c₂ :=
              Fin.ext (by change c2'.val + 1 = c₂.val; omega)
            rw [if_neg h1, if_pos h2, if_neg hj1, if_pos rfl, hskip0]
            exact Fin.ext (by change c₁.val = c1'.val + 1; omega)
          · have h1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 3)) ≠ c₁ :=
              fun h => hj1 (Fin.ext (by have := congrArg Fin.val h; change j.val + 1 = c₁.val at this; omega))
            have h2 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 3)) ≠ c₂ :=
              fun h => hj2 (Fin.ext (by have := congrArg Fin.val h; change j.val + 1 = c₂.val at this; omega))
            rw [if_neg h1, if_neg h2, if_neg hj1, if_neg hj2, hskip0]
      rw [hmin, matDet_swap_adj_cols (matMinor M i c0) cprev, ring_mul_neg R, ring_mul_neg R]

private theorem matDet_eq_col0 {R : CRing} {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → R.Carrier) (c : Fin (n + 1))
    (heq : ∀ i, M i ⟨0, Nat.zero_lt_succ (n + 1)⟩ = M i ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩) :
    matDet M = R.zero := by
  have hgen : ∀ (k : Nat) (hk : k < n + 1) (N : Fin (n + 2) → Fin (n + 2) → R.Carrier),
      (∀ i, N i ⟨0, Nat.zero_lt_succ (n + 1)⟩ = N i ⟨k + 1, Nat.succ_lt_succ hk⟩) →
      matDet N = R.zero := by
    intro k
    induction k with
    | zero => intro _ N hN; exact matDet_eq_col01 N hN
    | succ k ih =>
      intro hk N hN
      let csw : Fin (n + 1) := ⟨k + 1, hk⟩
      let c1 : Fin (n + 2) := ⟨k + 1, Nat.lt_succ_of_lt hk⟩
      let c2 : Fin (n + 2) := ⟨k + 2, Nat.succ_lt_succ hk⟩
      let N' : Fin (n + 2) → Fin (n + 2) → R.Carrier := fun i j => N i (swapFin c1 c2 j)
      have hswap := matDet_swap_adj_cols N csw
      have hN' : ∀ i, N' i ⟨0, Nat.zero_lt_succ (n + 1)⟩ = N' i ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt hk)⟩ := by
        intro i
        dsimp only [N', swapFin]
        have h01 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ c1 := fun h => Nat.noConfusion (congrArg Fin.val h)
        have h02 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ c2 := fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [if_neg h01, if_neg h02, if_pos rfl]
        exact hN i
      have hz : matDet N' = R.zero := ih (Nat.lt_of_succ_lt hk) N' hN'
      have hneg : R.neg (matDet N) = R.zero := hswap.symm.trans hz
      exact (ring_neg_neg R (matDet N)).symm.trans ((congrArg R.neg hneg).trans (ring_neg_zero R))
  exact hgen c.val c.isLt M heq

private theorem finSum_filter_mask {R : CRing} {f p : Nat} (S : SubMask f p)
    (F : Fin f → R.Carrier) :
    finSum (fun i : Fin f => if S.mask i = true then F i else R.zero) =
    finSum (fun r : Fin p => F (nthTrueFin S r)) := by
  have hL : finSum (fun i : Fin f => if S.mask i = true then F i else R.zero) =
      finSum (fun i : Fin f => finSum (fun r : Fin p => if nthTrueFin S r = i then F i else R.zero)) := by
    apply finSum_congr
    intro i
    by_cases hi : S.mask i = true
    · rw [if_pos hi]
      let r0 : Fin p := ⟨boolPos S.mask i, boolPos_lt_card S i hi⟩
      have hr0 : nthTrueFin S r0 = i := nthTrueFin_eq_of_mem_pos S i hi r0 rfl
      have huniq : ∀ r : Fin p, nthTrueFin S r = i ↔ r = r0 := by
        intro r
        constructor
        · intro hr
          have hpos := (nthTrueFin_spec S r).2
          rw [hr] at hpos
          exact Fin.ext hpos.symm
        · intro hr; rw [hr, hr0]
      symm
      refine (finSum_congr fun r => ?_).trans (finSum_single r0 (F i))
      by_cases hr : r = r0
      · rw [if_pos ((huniq r).mpr hr), if_pos hr]
      · rw [if_neg (fun h => hr ((huniq r).mp h)), if_neg hr]
    · rw [if_neg hi]
      symm
      refine (finSum_congr fun r => ?_).trans (finSum_zero p)
      have hne : nthTrueFin S r ≠ i := fun h => hi (h ▸ (nthTrueFin_spec S r).1)
      rw [if_neg hne]
  rw [hL, finSum_comm]
  apply finSum_congr
  intro r
  refine (finSum_congr fun i => ?_).trans (finSum_single (nthTrueFin S r) (F (nthTrueFin S r)))
  by_cases hi : i = nthTrueFin S r
  · subst hi; rw [if_pos rfl]
  · rw [if_neg (fun h => hi h.symm), if_neg hi]

private theorem enDiff_comp_zero {R : CRing} {e f : Nat} (he : 1 ≤ e) (_hef : e ≤ f)
    (A : Fin f → Fin e → R.Carrier) (k : Nat) (v : ENMod R e f (k + 2)) :
    enDiff A k (enDiff A (k + 1) v) = enZero R e f k := by
  cases k with
  | zero =>
    funext _
    unfold enDiff enDiff1 enDiffSucc enZero
    have hα0 : natSum (fun _ : Fin e => 0) = 0 := natSum_zero e
    have hstep1 : listSum (enumMasks f e) (fun m =>
        if h : boolCount m = e then
          R.mul (finSum fun j : Fin e => finSum fun i : Fin f =>
            if m i = false then
              let α := multiInc (fun _ : Fin e => 0) j
              let m' := maskInsert m i
              if hα : natSum α = 1 then
                if hm' : boolCount m' = e + 1 then
                  R.mul (ringSign R (boolPos m' i)) (R.mul (A i j) (v ⟨α, hα, ⟨m', hm'⟩⟩))
                else R.zero
              else R.zero
            else R.zero) (minorDet A ⟨m, h⟩)
        else R.zero) =
      finSum fun j : Fin e =>
        listSum (enumMasks f e) fun m =>
          R.mul (finSum fun i : Fin f =>
            if m i = false then
              let α := multiInc (fun _ : Fin e => 0) j
              let m' := maskInsert m i
              if hα : natSum α = 1 then
                if hm' : boolCount m' = e + 1 then
                  R.mul (ringSign R (boolPos m' i)) (R.mul (A i j) (v ⟨α, hα, ⟨m', hm'⟩⟩))
                else R.zero
              else R.zero
            else R.zero) (maskMinorOrZero A m) := by
      rw [← listSum_finSum]
      apply listSum_congr
      intro m hm
      have hcnt : boolCount m = e := (enumMasks_mem_iff f e m).mp hm
      rw [dif_pos hcnt]
      unfold maskMinorOrZero
      rw [dif_pos hcnt, ← finSum_mul_right]
    change listSum (enumMasks f e) (fun m =>
      if h : boolCount m = e then
        R.mul (finSum fun j : Fin e => finSum fun i : Fin f =>
          if m i = false then
            let α := multiInc (fun _ : Fin e => 0) j
            let m' := maskInsert m i
            if hα : natSum α = 1 then
              if hm' : boolCount m' = e + 1 then
                R.mul (ringSign R (boolPos m' i)) (R.mul (A i j) (v ⟨α, hα, ⟨m', hm'⟩⟩))
              else R.zero
            else R.zero
          else R.zero) (minorDet A ⟨m, h⟩)
      else R.zero) = R.zero
    rw [hstep1]
    refine (finSum_congr fun j => ?_).trans (finSum_zero e)
    have hα1 : natSum (multiInc (fun _ : Fin e => 0) j) = 1 := by
      rw [natSum_multiInc, natSum_zero]
    let gi : (Fin f → Bool) → (Fin f → Bool) → Fin f → R.Carrier := fun m m' i =>
      if m i = false then
        if _hmeq : maskAllEq (maskInsert m i) m' = true then
          if hm' : boolCount m' = e + 1 then
            R.mul (R.mul (ringSign R (boolPos m' i))
              (R.mul (A i j) (v ⟨multiInc (fun _ => 0) j, hα1, ⟨m', hm'⟩⟩)))
              (maskMinorOrZero A m)
          else R.zero
        else R.zero
      else R.zero
    have hL : listSum (enumMasks f e) (fun m =>
        R.mul (finSum fun i : Fin f =>
          if m i = false then
            let α := multiInc (fun _ : Fin e => 0) j
            let m' := maskInsert m i
            if hα : natSum α = 1 then
              if hm' : boolCount m' = e + 1 then
                R.mul (ringSign R (boolPos m' i)) (R.mul (A i j) (v ⟨α, hα, ⟨m', hm'⟩⟩))
              else R.zero
            else R.zero
          else R.zero) (maskMinorOrZero A m)) =
        listSum (enumMasks f e) (fun m => listSum (enumMasks f (e + 1)) (fun m' => finSum (fun i => gi m m' i))) := by
      apply listSum_congr
      intro m hm
      have hcm : boolCount m = e := (enumMasks_mem_iff f e m).mp hm
      rw [← finSum_mul_right, listSum_finSum]
      apply finSum_congr
      intro i
      by_cases hi : m i = false
      · rw [if_pos hi]
        have hcm' : boolCount (maskInsert m i) = e + 1 := by
          rw [boolCount_insert m i hi, hcm]
        rw [dif_pos hα1, dif_pos hcm']
        have hmem' : maskInsert m i ∈ enumMasks f (e + 1) := (enumMasks_mem_iff f (e + 1) _).mpr hcm'
        rw [listSum_single (enumMasks_nodup f (e + 1)) hmem']
        · dsimp only [gi]; rw [if_pos hi, dif_pos ((maskAllEq_iff _ _).mpr rfl), dif_pos hcm']
        · intro m' _ hne
          dsimp only [gi]; rw [if_pos hi, dif_neg (fun heq => hne ((maskAllEq_iff _ _).mp heq).symm)]
      · rw [if_neg hi, ring_zero_mul R]
        symm
        exact (listSum_congr fun m' _ => by dsimp only [gi]; rw [if_neg hi]).trans (listSum_zero _)
    have hswap : ∀ (l₁ l₂ : List (Fin f → Bool)),
        listSum l₁ (fun m => listSum l₂ (fun m' => finSum (fun i => gi m m' i))) =
        listSum l₂ (fun m' => listSum l₁ (fun m => finSum (fun i => gi m m' i))) := by
      intro l₁ l₂
      induction l₁ with
      | nil => exact (listSum_zero l₂).symm
      | cons a t ih => rw [listSum_cons, ih, ← listSum_add]; rfl
    rw [hL, hswap]
    refine (listSum_congr fun m' hm'mem => ?_).trans (listSum_zero _)
    have hm' : boolCount m' = e + 1 := (enumMasks_mem_iff f (e + 1) m').mp hm'mem
    let S' : SubMask f (e + 1) := ⟨m', hm'⟩
    let M : Fin (e + 1) → Fin (e + 1) → R.Carrier := fun r c =>
      if _ : c.val = 0 then A (nthTrueFin S' r) j
      else A (nthTrueFin S' r) ⟨c.val - 1, by omega⟩
    rw [listSum_finSum]
    have hbyi : finSum (fun i : Fin f => listSum (enumMasks f e) (fun m => gi m m' i)) =
        finSum (fun i : Fin f =>
          if m' i = true then
            let m0 := maskRemove m' i
            R.mul (v ⟨multiInc (fun _ => 0) j, hα1, S'⟩)
              (R.mul (ringSign R (boolPos m' i)) (R.mul (A i j) (maskMinorOrZero A m0)))
          else R.zero) := by
      apply finSum_congr
      intro i
      by_cases hm'i : m' i = true
      · rw [if_pos hm'i]
        let m0 := maskRemove m' i
        have hcm0 : boolCount m0 = e := Nat.add_right_cancel ((boolCount_remove m' i hm'i).trans hm')
        have hm0mem : m0 ∈ enumMasks f e := (enumMasks_mem_iff f e m0).mpr hcm0
        have hm0i : m0 i = false := by unfold m0 maskRemove; rw [if_pos rfl]
        have hins0 : maskInsert m0 i = m' := maskInsert_remove m' i hm'i
        rw [listSum_single (enumMasks_nodup f e) hm0mem]
        · dsimp only [gi]
          rw [if_pos hm0i, dif_pos ((maskAllEq_iff _ _).mpr hins0), dif_pos hm']
          -- Rearrange (s * (a * v)) * det = v * (s * (a * det))
          rw [R.mul_assoc (ringSign R (boolPos m' i)), R.mul_assoc (A i j),
            R.mul_comm (v ⟨multiInc (fun _ => 0) j, hα1, S'⟩) (maskMinorOrZero A m0),
            ← R.mul_assoc (A i j), R.mul_comm (R.mul (A i j) (maskMinorOrZero A m0)),
            ← R.mul_assoc (ringSign R (boolPos m' i)),
            R.mul_comm (ringSign R (boolPos m' i)), R.mul_assoc (v ⟨multiInc (fun _ => 0) j, hα1, S'⟩)]
        · intro m _ hne
          dsimp only [gi]
          by_cases hmi : m i = false
          · rw [if_pos hmi]
            have hneins : maskInsert m i ≠ m' := by
              intro hins
              apply hne
              rw [← maskRemove_insert m i hmi, hins]
            rw [dif_neg (fun h => hneins ((maskAllEq_iff _ _).mp h))]
          · rw [if_neg hmi]
      · rw [if_neg hm'i]
        refine (listSum_congr fun m _ => ?_).trans (listSum_zero _)
        dsimp only [gi]
        by_cases hmi : m i = false
        · rw [if_pos hmi]
          have hneins : maskInsert m i ≠ m' := by
            intro hins
            have h1 : maskInsert m i i = true := by unfold maskInsert; rw [if_pos rfl]
            rw [hins] at h1
            exact hm'i h1
          rw [dif_neg (fun h => hneins ((maskAllEq_iff _ _).mp h))]
        · rw [if_neg hmi]
    rw [hbyi, finSum_filter_mask S']
    have hlap : finSum (fun r : Fin (e + 1) =>
        R.mul (v ⟨multiInc (fun _ => 0) j, hα1, S'⟩)
          (R.mul (ringSign R (boolPos m' (nthTrueFin S' r)))
            (R.mul (A (nthTrueFin S' r) j) (maskMinorOrZero A (maskRemove m' (nthTrueFin S' r)))))) =
        R.mul (v ⟨multiInc (fun _ => 0) j, hα1, S'⟩) (matDet M) := by
      rw [finSum_mul_left]
      congr 1
      unfold matDet
      apply finSum_congr
      intro r
      have hspec := nthTrueFin_spec S' r
      have hmi : m' (nthTrueFin S' r) = true := hspec.1
      have hpos : boolPos m' (nthTrueFin S' r) = r.val := hspec.2
      rw [hpos]
      have hM0 : M r ⟨0, Nat.zero_lt_succ e⟩ = A (nthTrueFin S' r) j := by
        dsimp only [M]; rw [dif_pos rfl]
      rw [hM0]
      congr 2
      let m0 := maskRemove m' (nthTrueFin S' r)
      have hcm0 : boolCount m0 = e := Nat.add_right_cancel ((boolCount_remove m' (nthTrueFin S' r) hmi).trans hm')
      unfold maskMinorOrZero
      rw [dif_pos hcm0]
      unfold minorDet
      apply matDet_congr
      intro r' c'
      unfold subMat matMinor
      have hcskip : (finSkip (⟨0, Nat.zero_lt_succ e⟩ : Fin (e + 1)) c').val = c'.val + 1 := by
        unfold finSkip; rw [dif_neg (Nat.not_lt_zero c'.val)]
      dsimp only [M]
      rw [dif_neg (by omega : (finSkip ⟨0, Nat.zero_lt_succ e⟩ c').val ≠ 0)]
      have hcval : (⟨(finSkip (⟨0, Nat.zero_lt_succ e⟩ : Fin (e + 1)) c').val - 1, by omega⟩ : Fin e) = c' :=
        Fin.ext (by change (finSkip (⟨0, Nat.zero_lt_succ e⟩ : Fin (e + 1)) c').val - 1 = c'.val; omega)
      rw [hcval]
      congr 1
      let S0 : SubMask f e := ⟨m0, hcm0⟩
      have hm0i : S0.mask (nthTrueFin S' r) = false := by
        change maskRemove m' (nthTrueFin S' r) (nthTrueFin S' r) = false
        unfold maskRemove; rw [if_pos rfl]
      have hins0 : maskInsert S0.mask (nthTrueFin S' r) = m' := maskInsert_remove m' (nthTrueFin S' r) hmi
      have hcm0' : boolCount (maskInsert S0.mask (nthTrueFin S' r)) = e + 1 := hins0.symm ▸ hm'
      have hskip := (nthTrueFin_insert_skip S0 (nthTrueFin S' r) hm0i hcm0').2 r'
      have hS'eq : (⟨maskInsert S0.mask (nthTrueFin S' r), hcm0'⟩ : SubMask f (e + 1)) = S' :=
        subMask_ext hins0
      have hreq : (⟨boolPos (maskInsert S0.mask (nthTrueFin S' r)) (nthTrueFin S' r),
          boolPos_lt_card ⟨maskInsert S0.mask (nthTrueFin S' r), hcm0'⟩ (nthTrueFin S' r)
            (by change maskInsert S0.mask (nthTrueFin S' r) (nthTrueFin S' r) = true; unfold maskInsert; rw [if_pos rfl])⟩ : Fin (e + 1)) = r :=
        Fin.ext (by change boolPos (maskInsert S0.mask (nthTrueFin S' r)) (nthTrueFin S' r) = r.val; rw [hins0]; exact hpos)
      rw [hreq] at hskip
      rw [hS'eq] at hskip
      exact hskip.symm
    rw [hlap]
    have hM0 : matDet M = R.zero := by
      cases e with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 he)
      | succ e' =>
        apply matDet_eq_col0 M j
        intro r
        dsimp only [M]
        rw [dif_pos rfl, dif_neg (Nat.succ_ne_zero j.val)]
        rfl
    rw [hM0, ring_mul_zero R]
  | succ k =>
    funext b''
    unfold enDiff enDiffSucc enZero
    let T : Fin e → Fin e → Fin f → Fin f → R.Carrier := fun j₁ j₂ i₁ i₂ =>
      if hi₁ : b''.rows.mask i₁ = false then
        if hi₂ : b''.rows.mask i₂ = false then
          if hne : i₁ ≠ i₂ then
            let α₂ := multiInc (multiInc b''.alpha j₁) j₂
            let m₂ := maskInsert (maskInsert b''.rows.mask i₁) i₂
            have hα₂ : natSum α₂ = k + 2 := by
              rw [natSum_multiInc, natSum_multiInc, b''.alpha_sum]; omega
            have hm₁ : boolCount (maskInsert b''.rows.mask i₁) = e + (k + 1) := by
              rw [boolCount_insert _ i₁ hi₁, b''.rows.card_eq]; omega
            have hi₂' : maskInsert b''.rows.mask i₁ i₂ = false := by
              unfold maskInsert; rw [if_neg hne.symm, hi₂]
            have hm₂ : boolCount m₂ = e + (k + 2) := by
              rw [boolCount_insert _ i₂ hi₂', hm₁]; omega
            R.mul (R.mul (ringSign R (boolPos (maskInsert b''.rows.mask i₁) i₁))
                (ringSign R (boolPos m₂ i₂)))
              (R.mul (R.mul (A i₁ j₁) (A i₂ j₂)) (v ⟨α₂, hα₂, ⟨m₂, hm₂⟩⟩))
          else R.zero
        else R.zero
      else R.zero
    have h1 : ∀ (j₁ : Fin e) (i₁ : Fin f),
        (if b''.rows.mask i₁ = false then
          let α₁ := multiInc b''.alpha j₁
          let m₁ := maskInsert b''.rows.mask i₁
          if hα₁ : natSum α₁ = k + 1 then
            if hm₁ : boolCount m₁ = e + (k + 1) then
              R.mul (ringSign R (boolPos m₁ i₁))
                (R.mul (A i₁ j₁)
                  (finSum fun j₂ : Fin e =>
                    finSum fun i₂ : Fin f =>
                      if m₁ i₂ = false then
                        let α₂ := multiInc α₁ j₂
                        let m₂ := maskInsert m₁ i₂
                        if hα₂ : natSum α₂ = k + 2 then
                          if hm₂ : boolCount m₂ = e + (k + 2) then
                            R.mul (ringSign R (boolPos m₂ i₂))
                              (R.mul (A i₂ j₂) (v ⟨α₂, hα₂, ⟨m₂, hm₂⟩⟩))
                          else R.zero
                        else R.zero
                      else R.zero))
            else R.zero
          else R.zero
        else R.zero) =
        finSum fun j₂ : Fin e => finSum fun i₂ : Fin f => T j₁ j₂ i₁ i₂ := by
      intro j₁ i₁
      by_cases hi₁ : b''.rows.mask i₁ = false
      · have hα₁ : natSum (multiInc b''.alpha j₁) = k + 1 := by
          rw [natSum_multiInc, b''.alpha_sum]; omega
        have hm₁ : boolCount (maskInsert b''.rows.mask i₁) = e + (k + 1) := by
          rw [boolCount_insert _ i₁ hi₁, b''.rows.card_eq]; omega
        rw [if_pos hi₁, dif_pos hα₁, dif_pos hm₁, ← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr
        intro j₂
        rw [← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr
        intro i₂
        dsimp only [T]
        rw [dif_pos hi₁]
        by_cases hi₂ : b''.rows.mask i₂ = false
        · rw [dif_pos hi₂]
          by_cases hne : i₁ = i₂
          · subst hne
            have hfalse : ¬ (maskInsert b''.rows.mask i₁ i₁ = false) := by
              unfold maskInsert; rw [if_pos rfl]; decide
            rw [if_neg hfalse, dif_neg (fun h => h rfl), ring_mul_zero R, ring_mul_zero R]
          · have hi₂' : maskInsert b''.rows.mask i₁ i₂ = false := by
              unfold maskInsert; rw [if_neg (fun h => hne h.symm), hi₂]
            have hα₂ : natSum (multiInc (multiInc b''.alpha j₁) j₂) = k + 2 := by
              rw [natSum_multiInc, natSum_multiInc, b''.alpha_sum]; omega
            have hm₂ : boolCount (maskInsert (maskInsert b''.rows.mask i₁) i₂) = e + (k + 2) := by
              rw [boolCount_insert _ i₂ hi₂', hm₁]; omega
            rw [if_pos hi₂', dif_pos hα₂, dif_pos hm₂, dif_pos hne]
            rw [← R.mul_assoc (A i₁ j₁), R.mul_comm (A i₁ j₁) (ringSign R _),
              R.mul_assoc (ringSign R _), ← R.mul_assoc (ringSign R _),
              R.mul_assoc (A i₁ j₁) (A i₂ j₂)]
        · have hi₂' : ¬ (maskInsert b''.rows.mask i₁ i₂ = false) := by
            unfold maskInsert
            by_cases heq : i₂ = i₁
            · rw [if_pos heq]; decide
            · rw [if_neg heq]; exact hi₂
          rw [if_neg hi₂', dif_neg hi₂, ring_mul_zero R, ring_mul_zero R]
      · rw [if_neg hi₁]
        symm
        refine (finSum_congr fun j₂ => ?_).trans (finSum_zero e)
        refine (finSum_congr fun i₂ => ?_).trans (finSum_zero f)
        dsimp only [T]; rw [dif_neg hi₁]
    have hTanti : ∀ j₁ j₂ i₁ i₂, R.add (T j₁ j₂ i₁ i₂) (T j₂ j₁ i₂ i₁) = R.zero := by
      intro j₁ j₂ i₁ i₂
      dsimp only [T]
      by_cases hi₁ : b''.rows.mask i₁ = false
      · by_cases hi₂ : b''.rows.mask i₂ = false
        · by_cases hne : i₁ = i₂
          · subst hne
            have hne0 : ¬ (i₁ ≠ i₁) := fun h => h rfl
            simp only [dif_pos hi₁, dif_neg hne0]
            exact R.zero_add R.zero
          · have hne2 : i₂ ≠ i₁ := fun h => hne h.symm
            rw [dif_pos hi₁, dif_pos hi₂, dif_pos hne, dif_pos hi₂, dif_pos hi₁, dif_pos hne2]
            have hαeq : multiInc (multiInc b''.alpha j₁) j₂ = multiInc (multiInc b''.alpha j₂) j₁ :=
              multiInc_comm b''.alpha j₁ j₂
            have hmeq : maskInsert (maskInsert b''.rows.mask i₁) i₂ = maskInsert (maskInsert b''.rows.mask i₂) i₁ :=
              maskInsert_comm b''.rows.mask i₁ i₂
            have hbeq : (⟨multiInc (multiInc b''.alpha j₁) j₂,
                by rw [natSum_multiInc, natSum_multiInc, b''.alpha_sum]; omega,
                ⟨maskInsert (maskInsert b''.rows.mask i₁) i₂,
                  by
                    have hm₁ : boolCount (maskInsert b''.rows.mask i₁) = e + (k + 1) := by
                      rw [boolCount_insert _ i₁ hi₁, b''.rows.card_eq]; omega
                    have hi₂' : maskInsert b''.rows.mask i₁ i₂ = false := by
                      unfold maskInsert; rw [if_neg hne2, hi₂]
                    rw [boolCount_insert _ i₂ hi₂', hm₁]; omega⟩⟩ : ENBasis e f (k + 3)) =
              ⟨multiInc (multiInc b''.alpha j₂) j₁,
                by rw [natSum_multiInc, natSum_multiInc, b''.alpha_sum]; omega,
                ⟨maskInsert (maskInsert b''.rows.mask i₂) i₁,
                  by
                    have hm₂ : boolCount (maskInsert b''.rows.mask i₂) = e + (k + 1) := by
                      rw [boolCount_insert _ i₂ hi₂, b''.rows.card_eq]; omega
                    have hi₁' : maskInsert b''.rows.mask i₂ i₁ = false := by
                      unfold maskInsert; rw [if_neg hne, hi₁]
                    rw [boolCount_insert _ i₁ hi₁', hm₂]; omega⟩⟩ :=
              enBasis_ext hαeq hmeq
            rw [hbeq, R.mul_comm (A i₂ j₂) (A i₁ j₁), ← ring_right_distrib R]
            rw [ringSign_add R, ringSign_add R]
            rw [boolPos_insert_self, boolPos_insert_self, boolPos_insert_self, boolPos_insert_self]
            by_cases hlt : i₁.val < i₂.val
            · rw [boolPos_insert_lt b''.rows.mask hlt hi₁, boolPos_insert_gt b''.rows.mask hlt]
              have hexp : boolPos b''.rows.mask i₁ + (boolPos b''.rows.mask i₂ + 1) =
                  (boolPos b''.rows.mask i₂ + boolPos b''.rows.mask i₁) + 1 := by omega
              rw [hexp, R.add_comm, ringSign_add_succ_eq_zero R, ring_zero_mul R]
            · have hgt : i₂.val < i₁.val :=
                Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
              rw [boolPos_insert_gt b''.rows.mask hgt, boolPos_insert_lt b''.rows.mask hgt hi₂]
              have hexp : boolPos b''.rows.mask i₂ + (boolPos b''.rows.mask i₁ + 1) =
                  (boolPos b''.rows.mask i₁ + boolPos b''.rows.mask i₂) + 1 := by omega
              rw [hexp, ringSign_add_succ_eq_zero R, ring_zero_mul R]
        · rw [dif_pos hi₁, dif_neg hi₂, dif_neg hi₂, R.zero_add]
      · rw [dif_neg hi₁]
        by_cases hi₂ : b''.rows.mask i₂ = false
        · rw [dif_pos hi₂, dif_neg hi₁, R.zero_add]
        · rw [dif_neg hi₂, R.zero_add]
    have hrearr : finSum (fun j₁ : Fin e => finSum (fun i₁ : Fin f =>
        finSum (fun j₂ : Fin e => finSum (fun i₂ : Fin f => T j₁ j₂ i₁ i₂)))) =
        finSum (fun j₁ : Fin e => finSum (fun j₂ : Fin e =>
          finSum (fun i₁ : Fin f => finSum (fun i₂ : Fin f => T j₁ j₂ i₁ i₂)))) := by
      apply finSum_congr; intro j₁
      exact finSum_comm (fun i₁ j₂ => finSum (fun i₂ => T j₁ j₂ i₁ i₂))
    have htot : finSum (fun j₁ : Fin e => finSum (fun i₁ : Fin f =>
        if b''.rows.mask i₁ = false then
          let α₁ := multiInc b''.alpha j₁
          let m₁ := maskInsert b''.rows.mask i₁
          if hα₁ : natSum α₁ = k + 1 then
            if hm₁ : boolCount m₁ = e + (k + 1) then
              R.mul (ringSign R (boolPos m₁ i₁))
                (R.mul (A i₁ j₁)
                  (finSum fun j₂ : Fin e =>
                    finSum fun i₂ : Fin f =>
                      if m₁ i₂ = false then
                        let α₂ := multiInc α₁ j₂
                        let m₂ := maskInsert m₁ i₂
                        if hα₂ : natSum α₂ = k + 2 then
                          if hm₂ : boolCount m₂ = e + (k + 2) then
                            R.mul (ringSign R (boolPos m₂ i₂))
                              (R.mul (A i₂ j₂) (v ⟨α₂, hα₂, ⟨m₂, hm₂⟩⟩))
                          else R.zero
                        else R.zero
                      else R.zero))
            else R.zero
          else R.zero
        else R.zero)) =
      finSum (fun j₁ : Fin e => finSum (fun i₁ : Fin f =>
        finSum (fun j₂ : Fin e => finSum (fun i₂ : Fin f => T j₁ j₂ i₁ i₂)))) :=
      finSum_congr (fun j₁ => finSum_congr (fun i₁ => h1 j₁ i₁))
    change finSum (fun j₁ : Fin e => finSum (fun i₁ : Fin f => _)) = R.zero
    rw [htot, hrearr]
    apply finSum_antisymm (fun j₁ j₂ => finSum (fun i₁ => finSum (fun i₂ => T j₁ j₂ i₁ i₂)))
    · intro j
      apply finSum_antisymm (fun i₁ i₂ => T j j i₁ i₂)
      · intro i; dsimp only [T]
        by_cases hi : b''.rows.mask i = false
        · rw [dif_pos hi, dif_pos hi, dif_neg (fun h => h rfl)]
        · rw [dif_neg hi]
      · intro i₁ i₂; exact hTanti j j i₁ i₂
    · intro j₁ j₂
      rw [finSum_comm (fun i₁ i₂ => T j₂ j₁ i₁ i₂), ← finSum_add]
      refine (finSum_congr fun i₁ => ?_).trans (finSum_zero f)
      rw [← finSum_add]
      refine (finSum_congr fun i₂ => hTanti j₁ j₂ i₁ i₂).trans (finSum_zero f)

private theorem enDiff_linear {R : CRing} {e f : Nat} (A : Fin f → Fin e → R.Carrier)
    (k : Nat) (r : R.Carrier) (u v : ENMod R e f (k + 1)) :
    enDiff A k (enAdd u v) = enAdd (enDiff A k u) (enDiff A k v) ∧
    enDiff A k (enSmul r u) = enSmul r (enDiff A k u) := by
  cases k with
  | zero =>
    constructor
    · funext _
      unfold enDiff enDiff1 enAdd
      rw [← listSum_add]
      apply listSum_congr
      intro m _
      by_cases h : boolCount m = e
      · simp only [dif_pos h]; exact ring_right_distrib R _ _ _
      · simp only [dif_neg h]; exact (R.zero_add R.zero).symm
    · funext _
      unfold enDiff enDiff1 enSmul
      rw [← listSum_mul_left]
      apply listSum_congr
      intro m _
      by_cases h : boolCount m = e
      · simp only [dif_pos h]; exact R.mul_assoc _ _ _
      · simp only [dif_neg h]; exact (ring_mul_zero R r).symm
  | succ k =>
    constructor
    · funext b'
      unfold enDiff enDiffSucc enAdd
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [← finSum_add]
      apply finSum_congr; intro i
      by_cases hi : b'.rows.mask i = false
      · simp only [if_pos hi]
        by_cases hα : natSum (multiInc b'.alpha j) = k + 1
        · simp only [dif_pos hα]
          by_cases hm : boolCount (maskInsert b'.rows.mask i) = e + (k + 1)
          · simp only [dif_pos hm]; rw [R.left_distrib, R.left_distrib]
          · simp only [dif_neg hm]; exact (R.zero_add R.zero).symm
        · simp only [dif_neg hα]; exact (R.zero_add R.zero).symm
      · simp only [if_neg hi]; exact (R.zero_add R.zero).symm
    · funext b'
      unfold enDiff enDiffSucc enSmul
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      by_cases hi : b'.rows.mask i = false
      · simp only [if_pos hi]
        by_cases hα : natSum (multiInc b'.alpha j) = k + 1
        · simp only [dif_pos hα]
          by_cases hm : boolCount (maskInsert b'.rows.mask i) = e + (k + 1)
          · simp only [dif_pos hm]
            rw [← R.mul_assoc r, R.mul_comm r (ringSign R _), R.mul_assoc (ringSign R _),
              ← R.mul_assoc r, R.mul_comm r (A i j), R.mul_assoc (A i j)]
          · simp only [dif_neg hm]; exact (ring_mul_zero R r).symm
        · simp only [dif_neg hα]; exact (ring_mul_zero R r).symm
      · simp only [if_neg hi]; exact (ring_mul_zero R r).symm

private theorem enDiff1_im_iff {R : CRing} {e f : Nat} (A : Fin f → Fin e → R.Carrier)
    (x : R.Carrier) :
    (∃ v : ENMod R e f 1, enDiff A 0 v PUnit.unit = x) ↔ InMinorIdeal A x := by
  have hα0 : natSum (fun _ : Fin e => 0) = 0 := natSum_zero e
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun m => if h : boolCount m = e then v ⟨fun _ => 0, hα0, ⟨m, h⟩⟩ else R.zero, ?_⟩
    rw [← hv]
    unfold enDiff enDiff1
    apply listSum_congr
    intro m _
    unfold maskMinorOrZero
    by_cases h : boolCount m = e
    · simp only [dif_pos h]
    · simp only [dif_neg h]; exact (ring_zero_mul R R.zero).symm
  · rintro ⟨coeff, hcoeff⟩
    refine ⟨fun b => coeff b.rows.mask, ?_⟩
    rw [hcoeff]
    unfold enDiff enDiff1
    apply listSum_congr
    intro m _
    unfold maskMinorOrZero
    by_cases h : boolCount m = e
    · simp only [dif_pos h]
    · simp only [dif_neg h]; exact (ring_mul_zero R _).symm


/-! ### Section 4: Part 2 — Exact Ranks (`FinCard`), Finite Length, and Euler Characteristic -/

private def finCard_equiv {α β : Type} {n : Nat}
    (toB : α → β) (ofB : β → α) (hl : ∀ a, ofB (toB a) = a) (hr : ∀ b, toB (ofB b) = b)
    (c : FinCard β n) : FinCard α n where
  toFin a := c.toFin (toB a)
  ofFin i := ofB (c.ofFin i)
  left_inv a := by rw [c.left_inv, hl]
  right_inv i := by rw [hr, c.right_inv]

private def finCard_prod {α β : Type} {m n : Nat} (c₁ : FinCard α m) (c₂ : FinCard β n) :
    FinCard (α × β) (m * n) where
  toFin p :=
    let i := c₁.toFin p.1
    let j := c₂.toFin p.2
    ⟨i.val * n + j.val, by
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      have h1 : i.val * n + n = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
      have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
      omega⟩
  ofFin k :=
    if hn : n = 0 then
      False.elim (by rw [hn, Nat.mul_zero] at k; exact Nat.not_lt_zero k.val k.isLt)
    else
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hq : k.val / n < m := (Nat.div_lt_iff_lt_mul hnpos).mpr k.isLt
      have hr : k.val % n < n := Nat.mod_lt k.val hnpos
      (c₁.ofFin ⟨k.val / n, hq⟩, c₂.ofFin ⟨k.val % n, hr⟩)
  left_inv p := by
    let i := c₁.toFin p.1
    let j := c₂.toFin p.2
    have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hne : n ≠ 0 := Nat.ne_of_gt hnpos
    rw [dif_neg hne]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hnpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hi : (⟨(i.val * n + j.val) / n, (Nat.div_lt_iff_lt_mul hnpos).mpr (by
      have h1 : i.val * n + n = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
      have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
      omega)⟩ : Fin m) = i := Fin.ext hdiv
    have hj : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = j := Fin.ext hmod
    cases p with | mk a b =>
    dsimp only
    rw [hi, hj, c₁.left_inv, c₂.left_inv]
  right_inv k := by
    by_cases hn : n = 0
    · exfalso; rw [hn, Nat.mul_zero] at k; exact Nat.not_lt_zero k.val k.isLt
    · rw [dif_neg hn]
      apply Fin.ext
      dsimp only
      rw [c₁.right_inv, c₂.right_inv]
      dsimp only
      rw [Nat.mul_comm]
      exact Nat.div_add_mod k.val n

private def finCard_sum {α β : Type} {m n : Nat} (c₁ : FinCard α m) (c₂ : FinCard β n) :
    FinCard (Sum α β) (m + n) where
  toFin
    | Sum.inl a => ⟨(c₁.toFin a).val, Nat.lt_of_lt_of_le (c₁.toFin a).isLt (Nat.le_add_right m n)⟩
    | Sum.inr b => ⟨m + (c₂.toFin b).val, Nat.add_lt_add_left (c₂.toFin b).isLt m⟩
  ofFin k :=
    if h : k.val < m then Sum.inl (c₁.ofFin ⟨k.val, h⟩)
    else Sum.inr (c₂.ofFin ⟨k.val - m, by omega⟩)
  left_inv
    | Sum.inl a => by
      dsimp only
      rw [dif_pos (c₁.toFin a).isLt]
      congr 1
      exact c₁.left_inv a
    | Sum.inr b => by
      dsimp only
      have hge : ¬ (m + (c₂.toFin b).val < m) := by omega
      rw [dif_neg hge]
      congr 1
      have hsub : (⟨m + (c₂.toFin b).val - m, by omega⟩ : Fin n) = c₂.toFin b := Fin.ext (Nat.add_sub_cancel_left m (c₂.toFin b).val)
      rw [hsub]
      exact c₂.left_inv b
  right_inv k := by
    by_cases h : k.val < m
    · rw [dif_pos h]
      dsimp only
      rw [c₁.right_inv]
    · rw [dif_neg h]
      dsimp only
      rw [c₂.right_inv]
      apply Fin.ext
      dsimp only
      omega

private def finCard_subMask : ∀ (f p : Nat), FinCard (SubMask f p) (natChoose f p)
  | 0, 0 =>
    { toFin := fun _ => ⟨0, Nat.zero_lt_one⟩
      ofFin := fun _ => ⟨fun i => Fin.elim0 i, rfl⟩
      left_inv := fun S => subMask_ext (funext fun i => Fin.elim0 i)
      right_inv := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
  | 0, _ + 1 =>
    { toFin := fun S => False.elim (Nat.noConfusion S.card_eq)
      ofFin := fun i => Fin.elim0 i
      left_inv := fun S => False.elim (Nat.noConfusion S.card_eq)
      right_inv := fun i => Fin.elim0 i }
  | f + 1, 0 =>
    { toFin := fun _ => ⟨0, Nat.zero_lt_one⟩
      ofFin := fun _ => ⟨fun _ => false, natSum_zero (f + 1)⟩
      left_inv := fun S => subMask_ext (by
        funext i
        cases hmi : S.mask i with
        | false => rfl
        | true =>
          have h1 : 1 ≤ boolCount S.mask := by
            have hle : natSum (fun x : Fin (f + 1) => if x = i then 1 else 0) ≤ boolCount S.mask :=
              natSum_le fun x => by
                by_cases hx : x = i
                · subst hx; rw [if_pos rfl, hmi]; exact Nat.le_refl 1
                · rw [if_neg hx]; exact Nat.zero_le _
            rw [natSum_single i 1] at hle
            exact hle
          rw [S.card_eq] at h1
          exact False.elim (Nat.not_succ_le_zero 0 h1))
      right_inv := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
  | f + 1, p + 1 =>
    let toSum : SubMask (f + 1) (p + 1) → Sum (SubMask f p) (SubMask f (p + 1)) := fun S =>
      let m' : Fin f → Bool := fun i => S.mask ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hcnt : boolCount S.mask = boolCount m' + (if S.mask ⟨f, Nat.lt_succ_self f⟩ then 1 else 0) := rfl
      if h : S.mask ⟨f, Nat.lt_succ_self f⟩ = true then
        Sum.inl ⟨m', by rw [h, if_pos rfl] at hcnt; exact Nat.add_right_cancel (hcnt.symm.trans S.card_eq)⟩
      else
        Sum.inr ⟨m', by
          have hf : S.mask ⟨f, Nat.lt_succ_self f⟩ = false := by cases hb : S.mask ⟨f, Nat.lt_succ_self f⟩ <;> simp_all
          rw [hf] at hcnt; exact hcnt.symm.trans S.card_eq⟩
    let ofSum : Sum (SubMask f p) (SubMask f (p + 1)) → SubMask (f + 1) (p + 1)
      | Sum.inl S =>
        ⟨fun i => if h : i.val < f then S.mask ⟨i.val, h⟩ else true, by
          change boolCount (fun i : Fin f => if h : i.val < f then S.mask ⟨i.val, h⟩ else true) +
            (if (if h : f < f then S.mask ⟨f, h⟩ else true) = true then 1 else 0) = p + 1
          have hpre : (fun i : Fin f => if h : i.val < f then S.mask ⟨i.val, h⟩ else true) = S.mask :=
            funext fun i => dif_pos i.isLt
          rw [hpre, dif_neg (Nat.lt_irrefl f), if_pos rfl, S.card_eq]⟩
      | Sum.inr S =>
        ⟨fun i => if h : i.val < f then S.mask ⟨i.val, h⟩ else false, by
          change boolCount (fun i : Fin f => if h : i.val < f then S.mask ⟨i.val, h⟩ else false) +
            (if (if h : f < f then S.mask ⟨f, h⟩ else false) = true then 1 else 0) = p + 1
          have hpre : (fun i : Fin f => if h : i.val < f then S.mask ⟨i.val, h⟩ else false) = S.mask :=
            funext fun i => dif_pos i.isLt
          rw [hpre, dif_neg (Nat.lt_irrefl f), S.card_eq]; rfl⟩
    finCard_equiv toSum ofSum
      (fun S => by
        dsimp only [toSum]
        by_cases h : S.mask ⟨f, Nat.lt_succ_self f⟩ = true
        · rw [dif_pos h]
          dsimp only [ofSum]
          apply subMask_ext
          funext i
          dsimp only
          by_cases hi : i.val < f
          · rw [dif_pos hi]
          · have hieq : i = ⟨f, Nat.lt_succ_self f⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
            rw [dif_neg hi, hieq, h]
        · rw [dif_neg h]
          dsimp only [ofSum]
          apply subMask_ext
          funext i
          dsimp only
          by_cases hi : i.val < f
          · rw [dif_pos hi]
          · have hieq : i = ⟨f, Nat.lt_succ_self f⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
            have hf : S.mask ⟨f, Nat.lt_succ_self f⟩ = false := by cases hb : S.mask ⟨f, Nat.lt_succ_self f⟩ <;> simp_all
            rw [dif_neg hi, hieq, hf])
      (fun x => by
        cases x with
        | inl S =>
          dsimp only [ofSum, toSum]
          rw [dif_pos (dif_neg (Nat.lt_irrefl f))]
          congr 1
          apply subMask_ext
          funext i
          exact dif_pos i.isLt
        | inr S =>
          dsimp only [ofSum, toSum]
          have hfalse : ¬ ((if h : f < f then S.mask ⟨f, h⟩ else false) = true) := by
            rw [dif_neg (Nat.lt_irrefl f)]; decide
          rw [dif_neg hfalse]
          congr 1
          apply subMask_ext
          funext i
          exact dif_pos i.isLt)
      (finCard_sum (finCard_subMask f p) (finCard_subMask f (p + 1)))

private theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold natChoose
    have hgt : ∀ a b, a < b → natChoose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => exact False.elim (Nat.lt_irrefl 0 hb) | succ _ => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero _ hb)
        | succ b =>
          unfold natChoose
          rw [ih b (Nat.lt_of_succ_lt_succ hb), ih (b + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ hb) (Nat.lt_succ_self b))]
    rw [natChoose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem natChoose_gt_zero : ∀ a b : Nat, a < b → natChoose a b = 0
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
    unfold natChoose
    rw [natChoose_gt_zero a b (Nat.lt_of_succ_lt_succ h),
      natChoose_gt_zero a (b + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self b))]

private def finCard_comp : ∀ (e' d : Nat),
    FinCard { α : Fin (e' + 1) → Nat // natSum α = d } (natChoose (e' + d) d)
  | 0, d =>
    have h1 : 1 = natChoose (0 + d) d := by rw [Nat.zero_add]; exact (natChoose_self d).symm
    let base : FinCard { α : Fin 1 → Nat // natSum α = d } 1 :=
      { toFin := fun _ => ⟨0, Nat.zero_lt_one⟩
        ofFin := fun _ => ⟨fun _ => d, by change 0 + d = d; exact Nat.zero_add d⟩
        left_inv := fun ⟨α, hα⟩ => by
          apply Subtype.ext
          funext i
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          rw [hi]
          change d = α ⟨0, Nat.zero_lt_one⟩
          change 0 + α ⟨0, Nat.zero_lt_one⟩ = d at hα
          omega
        right_inv := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
    h1 ▸ base
  | e' + 1, 0 =>
    { toFin := fun _ => ⟨0, Nat.zero_lt_one⟩
      ofFin := fun _ => ⟨fun _ => 0, natSum_zero (e' + 2)⟩
      left_inv := fun ⟨α, hα⟩ => by
        apply Subtype.ext
        funext i
        have hle : α i ≤ natSum α := by
          have h1 : natSum (fun x : Fin (e' + 2) => if x = i then α i else 0) ≤ natSum α :=
            natSum_le fun x => by
              by_cases hx : x = i
              · subst hx; rw [if_pos rfl]; exact Nat.le_refl _
              · rw [if_neg hx]; exact Nat.zero_le _
          rw [natSum_single i (α i)] at h1
          exact h1
        change 0 = α i
        omega
      right_inv := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
  | e' + 1, d + 1 =>
    let toSum : { α : Fin (e' + 2) → Nat // natSum α = d + 1 } →
        Sum { β : Fin (e' + 2) → Nat // natSum β = d }
            { β : Fin (e' + 1) → Nat // natSum β = d + 1 } := fun ⟨α, hα⟩ =>
      if h : 1 ≤ α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ then
        Sum.inl ⟨multiDec α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩, by
          have := natSum_multiDec α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ h
          omega⟩
      else
        Sum.inr ⟨fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by
          have h0 : α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ = 0 := by omega
          change natSum (fun i : Fin (e' + 1) => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
            α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ = d + 1 at hα
          omega⟩
    let ofSum : Sum { β : Fin (e' + 2) → Nat // natSum β = d }
                    { β : Fin (e' + 1) → Nat // natSum β = d + 1 } →
        { α : Fin (e' + 2) → Nat // natSum α = d + 1 }
      | Sum.inl ⟨β, hβ⟩ =>
        ⟨multiInc β ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩, by rw [natSum_multiInc, hβ]⟩
      | Sum.inr ⟨β, hβ⟩ =>
        ⟨fun i => if hi : i.val < e' + 1 then β ⟨i.val, hi⟩ else 0, by
          change natSum (fun i : Fin (e' + 1) => if hi : i.val < e' + 1 then β ⟨i.val, hi⟩ else 0) +
            (if hi : e' + 1 < e' + 1 then β ⟨e' + 1, hi⟩ else 0) = d + 1
          have hpre : (fun i : Fin (e' + 1) => if hi : i.val < e' + 1 then β ⟨i.val, hi⟩ else 0) = β :=
            funext fun i => dif_pos i.isLt
          rw [hpre, dif_neg (Nat.lt_irrefl (e' + 1)), Nat.add_zero, hβ]⟩
    have hrec : natChoose (e' + 1 + d) d + natChoose (e' + (d + 1)) (d + 1) =
        natChoose (e' + 1 + (d + 1)) (d + 1) := by
      have h1 : e' + 1 + (d + 1) = (e' + 1 + d) + 1 := by omega
      have h2 : e' + 1 + d = e' + (d + 1) := by omega
      rw [h1, natChoose, h2]
    let step : FinCard { α : Fin (e' + 2) → Nat // natSum α = d + 1 }
        (natChoose (e' + 1 + d) d + natChoose (e' + (d + 1)) (d + 1)) :=
      finCard_equiv toSum ofSum
        (fun ⟨α, hα⟩ => by
          dsimp only [toSum]
          by_cases h : 1 ≤ α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩
          · rw [dif_pos h]
            dsimp only [ofSum]
            exact Subtype.ext (multiInc_dec α ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ h)
          · rw [dif_neg h]
            dsimp only [ofSum]
            apply Subtype.ext
            funext i
            dsimp only
            by_cases hi : i.val < e' + 1
            · rw [dif_pos hi]
            · have hieq : i = ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
              rw [dif_neg hi, hieq]
              omega)
        (fun x => by
          cases x with
          | inl y =>
            rcases y with ⟨β, hβ⟩
            dsimp only [ofSum, toSum]
            have h1 : 1 ≤ multiInc β ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩ := by
              unfold multiInc; rw [if_pos rfl]; omega
            rw [dif_pos h1]
            congr 1
            exact Subtype.ext (multiDec_inc β ⟨e' + 1, Nat.lt_succ_self (e' + 1)⟩)
          | inr y =>
            rcases y with ⟨β, hβ⟩
            dsimp only [ofSum, toSum]
            have h0 : ¬ (1 ≤ (if hi : e' + 1 < e' + 1 then β ⟨e' + 1, hi⟩ else 0)) := by
              rw [dif_neg (Nat.lt_irrefl (e' + 1))]; omega
            rw [dif_neg h0]
            congr 1
            apply Subtype.ext
            funext i
            exact dif_pos i.isLt)
        (finCard_sum (finCard_comp (e' + 1) d) (finCard_comp e' (d + 1)))
    hrec ▸ step

private def finCard_ENBasis (e f k : Nat) (he : 1 ≤ e) (hk : 1 ≤ k) :
    FinCard (ENBasis e f k) (natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1)) :=
  match e, he with
  | e' + 1, _ =>
    have hidx : e' + (k - 1) = e' + 1 + k - 2 := by omega
    let cComp : FinCard { α : Fin (e' + 1) → Nat // natSum α = k - 1 } (natChoose (e' + 1 + k - 2) (k - 1)) :=
      hidx ▸ finCard_comp e' (k - 1)
    let cMask : FinCard (SubMask f (e' + 1 + k - 1)) (natChoose f (e' + 1 + k - 1)) :=
      finCard_subMask f (e' + 1 + k - 1)
    finCard_equiv
      (fun b : ENBasis (e' + 1) f k => ((⟨b.alpha, b.alpha_sum⟩ : { α : Fin (e' + 1) → Nat // natSum α = k - 1 }), b.rows))
      (fun p : { α : Fin (e' + 1) → Nat // natSum α = k - 1 } × SubMask f (e' + 1 + k - 1) => ⟨p.1.1, p.1.2, p.2⟩)
      (fun b => by cases b; rfl)
      (fun p => by rcases p with ⟨⟨_, _⟩, _⟩; rfl)
      (finCard_prod cComp cMask)

private theorem enBasis_empty_gt (e f k : Nat) (he : 1 ≤ e) (hef : e ≤ f)
    (hk : f - e + 1 < k) (b : ENBasis e f k) : False := by
  have hle := boolCount_le b.rows.mask
  rw [b.rows.card_eq] at hle
  omega

/-! #### Euler Characteristic Identity -/

private theorem intAltSum_congr (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    intAltSum n f = intAltSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intAltSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem intAltSum_add (n : Nat) (f g : Nat → Int) :
    intAltSum n (fun i => f i + g i) = intAltSum n f + intAltSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intAltSum
    dsimp only
    rw [ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

private theorem intAltSum_shift (n : Nat) (f : Nat → Int) :
    intAltSum (n + 1) f = f 0 - intAltSum n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    change (0 + if 0 % 2 = 0 then f 0 else -f 0) = f 0 - 0
    simp
  | succ n ih =>
    change intAltSum (n + 1) f + (if (n + 1) % 2 = 0 then f (n + 1) else -f (n + 1)) =
      f 0 - (intAltSum n (fun i => f (i + 1)) + (if n % 2 = 0 then f (n + 1) else -f (n + 1)))
    rw [ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      rw [if_pos h, if_neg h1]; omega
    · have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h1]; omega

private theorem intAltSum_choose_zero (f : Nat) (hf : 1 ≤ f) :
    intAltSum (f + 1) (fun j => (natChoose f j : Int)) = 0 := by
  induction f with
  | zero => omega
  | succ f ih =>
    cases f with
    | zero =>
      unfold intAltSum natChoose
      decide
    | succ f =>
      have hsplit : intAltSum (f + 2 + 1) (fun j => (natChoose (f + 2) j : Int)) =
          (natChoose (f + 2) 0 : Int) -
          intAltSum (f + 2) (fun j => (natChoose (f + 1) j : Int) + (natChoose (f + 1) (j + 1) : Int)) := by
        rw [intAltSum_shift]
        exact congrArg (fun z => (natChoose (f + 2) 0 : Int) - z)
          (intAltSum_congr (f + 2) fun j _ => Int.natCast_add (natChoose (f + 1) j) (natChoose (f + 1) (j + 1)))
      rw [hsplit, intAltSum_add, ih (Nat.succ_le_succ (Nat.zero_le f))]
      have hshift := intAltSum_shift (f + 1) (fun j => (natChoose (f + 1) j : Int))
      rw [ih (Nat.succ_le_succ (Nat.zero_le f))] at hshift
      have hlast : intAltSum (f + 2) (fun j => (natChoose (f + 1) (j + 1) : Int)) =
          intAltSum (f + 1) (fun j => (natChoose (f + 1) (j + 1) : Int)) := by
        change intAltSum (f + 1) (fun j => (natChoose (f + 1) (j + 1) : Int)) +
          (if (f + 1) % 2 = 0 then (natChoose (f + 1) (f + 2) : Int) else -(natChoose (f + 1) (f + 2) : Int)) = _
        rw [natChoose_gt_zero (f + 1) (f + 2) (Nat.lt_succ_self (f + 1))]
        simp
      rw [hlast]
      have h0a : (natChoose (f + 2) 0 : Int) = 1 := rfl
      have h0b : (natChoose (f + 1) 0 : Int) = 1 := rfl
      omega

private def enEulerS (e f : Nat) : Int :=
  intAltSum (f - e + 1) (fun j => ((natChoose (e + j - 1) j * natChoose f (e + j) : Nat) : Int))

private theorem enEulerS_eq_one : ∀ (f e : Nat), 1 ≤ e → e ≤ f → enEulerS e f = 1 := by
  intro f
  induction f with
  | zero => intro e he hef; omega
  | succ f ih =>
    intro e he hef
    by_cases heq : e = f + 1
    · subst heq
      unfold enEulerS
      have hsub : f + 1 - (f + 1) + 1 = 1 := by omega
      rw [hsub]
      unfold intAltSum
      simp only [Nat.zero_mod, ↓reduceIte, Nat.add_zero]
      rw [natChoose, natChoose_self (f + 1)]
      rfl
    · have hef' : e ≤ f := by omega
      have hlen : f + 1 - e + 1 = (f - e + 1) + 1 := by omega
      unfold enEulerS
      rw [hlen]
      have hpascal : intAltSum ((f - e + 1) + 1) (fun j => ((natChoose (e + j - 1) j * natChoose (f + 1) (e + j) : Nat) : Int)) =
          intAltSum ((f - e + 1) + 1) (fun j =>
            ((natChoose (e + j - 1) j * natChoose f (e + j - 1) : Nat) : Int) +
            ((natChoose (e + j - 1) j * natChoose f (e + j) : Nat) : Int)) := by
        apply intAltSum_congr
        intro j _
        have hej : e + j = (e + j - 1) + 1 := by omega
        have hstep : natChoose (f + 1) (e + j) = natChoose f (e + j - 1) + natChoose f (e + j) := by
          conv => lhs; rw [hej]
          rw [natChoose, ← hej]
        rw [hstep, Nat.mul_add]
        exact Int.natCast_add _ _
      rw [hpascal, intAltSum_add]
      have hB : intAltSum ((f - e + 1) + 1) (fun j => ((natChoose (e + j - 1) j * natChoose f (e + j) : Nat) : Int)) = 1 := by
        change intAltSum (f - e + 1) (fun j => ((natChoose (e + j - 1) j * natChoose f (e + j) : Nat) : Int)) +
          (if (f - e + 1) % 2 = 0 then ((natChoose (e + (f - e + 1) - 1) (f - e + 1) * natChoose f (e + (f - e + 1)) : Nat) : Int)
           else -((natChoose (e + (f - e + 1) - 1) (f - e + 1) * natChoose f (e + (f - e + 1)) : Nat) : Int)) = 1
        have hgt : f < e + (f - e + 1) := by omega
        rw [natChoose_gt_zero f _ hgt, Nat.mul_zero]
        simp only [Int.ofNat_zero, Int.neg_zero, ite_self, Int.add_zero]
        exact ih e he hef'
      rw [hB]
      have hA : intAltSum ((f - e + 1) + 1) (fun j => ((natChoose (e + j - 1) j * natChoose f (e + j - 1) : Nat) : Int)) = 0 := by
        by_cases he1 : e = 1
        · subst he1
          have hsub : f - 1 + 1 + 1 = f + 1 := by omega
          rw [hsub]
          have hcongr : intAltSum (f + 1) (fun j => ((natChoose (1 + j - 1) j * natChoose f (1 + j - 1) : Nat) : Int)) =
              intAltSum (f + 1) (fun j => (natChoose f j : Int)) := by
            apply intAltSum_congr
            intro j _
            have hj : 1 + j - 1 = j := by omega
            rw [hj, natChoose_self j, Nat.one_mul]
          rw [hcongr]
          exact intAltSum_choose_zero f hef'
        · have he2 : 2 ≤ e := by omega
          have hlen2 : (f - e + 1) + 1 = f - (e - 1) + 1 := by omega
          have hsplitA : intAltSum ((f - e + 1) + 1) (fun j => ((natChoose (e + j - 1) j * natChoose f (e + j - 1) : Nat) : Int)) =
              intAltSum (f - (e - 1) + 1) (fun j =>
                ((natChoose ((e - 1) + j - 1) j * natChoose f ((e - 1) + j) : Nat) : Int) +
                (if j = 0 then (0 : Int) else ((natChoose (e + j - 2) (j - 1) * natChoose f (e + j - 1) : Nat) : Int))) := by
            rw [hlen2]
            apply intAltSum_congr
            intro j _
            cases j with
            | zero =>
              have h1 : e + 0 - 1 = (e - 1) + 0 := by omega
              rw [h1, if_pos rfl, Int.add_zero, natChoose, natChoose]
            | succ j =>
              rw [if_neg (Nat.succ_ne_zero j)]
              have h1 : e + (j + 1) - 1 = (e + j - 1) + 1 := by omega
              have h2 : (e - 1) + (j + 1) - 1 = e + j - 1 := by omega
              have h3 : e + (j + 1) - 2 = e + j - 1 := by omega
              have h4 : (e - 1) + (j + 1) = e + (j + 1) - 1 := by omega
              have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
              rw [h2, h3, h4, hsub]
              have hc : natChoose (e + (j + 1) - 1) (j + 1) =
                  natChoose (e + j - 1) j + natChoose (e + j - 1) (j + 1) := by
                rw [h1, natChoose]
              rw [hc, Nat.add_mul, Nat.add_comm]
              exact Int.natCast_add _ _
          rw [hsplitA, intAltSum_add]
          have hA1 : intAltSum (f - (e - 1) + 1) (fun j => ((natChoose ((e - 1) + j - 1) j * natChoose f ((e - 1) + j) : Nat) : Int)) = 1 :=
            ih (e - 1) (by omega) (by omega)
          have hA2 : intAltSum (f - (e - 1) + 1) (fun j =>
              if j = 0 then (0 : Int) else ((natChoose (e + j - 2) (j - 1) * natChoose f (e + j - 1) : Nat) : Int)) = -1 := by
            have hsh : f - (e - 1) + 1 = (f - e + 1) + 1 := by omega
            rw [hsh, intAltSum_shift, if_pos rfl]
            have hcongr : intAltSum (f - e + 1) (fun j =>
                if j + 1 = 0 then (0 : Int) else ((natChoose (e + (j + 1) - 2) (j + 1 - 1) * natChoose f (e + (j + 1) - 1) : Nat) : Int)) =
                enEulerS e f := by
              unfold enEulerS
              apply intAltSum_congr
              intro j _
              rw [if_neg (Nat.succ_ne_zero j)]
              have h1 : e + (j + 1) - 2 = e + j - 1 := by omega
              have h2 : e + (j + 1) - 1 = e + j := by omega
              rw [h1, h2, Nat.add_sub_cancel]
            rw [hcongr, ih e he hef']
            omega
          omega
      omega

private theorem enEuler_eq_zero (e f : Nat) (he : 1 ≤ e) (hef : e ≤ f) :
    intAltSum (f - e + 2) (fun k =>
      if k = 0 then (1 : Int)
      else ((natChoose (e + k - 2) (k - 1) * natChoose f (e + k - 1) : Nat) : Int)) = 0 := by
  have hlen : f - e + 2 = (f - e + 1) + 1 := by omega
  rw [hlen, intAltSum_shift, if_pos rfl]
  have hcongr : intAltSum (f - e + 1) (fun j =>
      if j + 1 = 0 then (1 : Int)
      else ((natChoose (e + (j + 1) - 2) (j + 1 - 1) * natChoose f (e + (j + 1) - 1) : Nat) : Int)) =
      enEulerS e f := by
    unfold enEulerS
    apply intAltSum_congr
    intro j _
    rw [if_neg (Nat.succ_ne_zero j)]
    have h1 : e + (j + 1) - 2 = e + j - 1 := by omega
    have h2 : e + (j + 1) - 1 = e + j := by omega
    rw [h1, h2, Nat.add_sub_cancel]
  rw [hcongr, enEulerS_eq_one f e he hef]
  omega

/-! ### Section 5: Part 5 — Exact Finite `K_0` Formula -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add]

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add G.zero
  rw [ab_add_zero G] at h
  exact h

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg b), G.add_comm (G.neg b) a, G.add_assoc a,
      G.neg_add, ab_add_zero G, G.neg_add]
  have h2 := congrArg (fun x => G.add x (G.neg (G.add a b))) h1
  rw [G.add_assoc, ab_add_neg G, ab_add_zero G, G.zero_add] at h2
  exact h2.symm

private theorem ab_neg_neg (G : AbGrp) (a : G.Carrier) : G.neg (G.neg a) = a := by
  have h := congrArg (fun x => G.add x (G.neg (G.neg a))) (G.neg_add a)
  rw [G.add_comm (G.neg a) a, G.add_assoc, ab_add_neg G, ab_add_zero G, G.zero_add] at h
  exact h.symm

private theorem k0_finite_exact_res (K : K0Structure) (c : Nat) (M : K.Obj) (P : Nat → K.Obj)
    (res : FiniteExactRes K c M P) :
    K.cl M = abAltSum K.K0 (c + 1) (fun k => K.cl (P k)) := by
  have hinv : ∀ m : Nat, m ≤ c + 1 →
      K.cl M = K.K0.add (abAltSum K.K0 m (fun k => K.cl (P k)))
        (if m % 2 = 0 then K.cl (res.syz m) else K.K0.neg (K.cl (res.syz m))) := by
    intro m
    induction m with
    | zero =>
      intro _
      unfold abAltSum
      rw [K.K0.zero_add, if_pos rfl, res.syz_zero]
    | succ m ih =>
      intro hm
      have hle : m ≤ c := Nat.le_of_succ_le_succ hm
      rw [ih (Nat.le_of_succ_le hm)]
      have hses : K.cl (P m) = K.K0.add (K.cl (res.syz (m + 1))) (K.cl (res.syz m)) :=
        K.cl_ses (res.ses m hle)
      have hsyz : K.cl (res.syz m) = K.K0.add (K.cl (P m)) (K.K0.neg (K.cl (res.syz (m + 1)))) := by
        rw [hses, K.K0.add_comm (K.cl (res.syz (m + 1))), K.K0.add_assoc, ab_add_neg K.K0, ab_add_zero K.K0]
      change K.K0.add (abAltSum K.K0 m (fun k => K.cl (P k)))
          (if m % 2 = 0 then K.cl (res.syz m) else K.K0.neg (K.cl (res.syz m))) =
        K.K0.add (K.K0.add (abAltSum K.K0 m (fun k => K.cl (P k)))
          (if m % 2 = 0 then K.cl (P m) else K.K0.neg (K.cl (P m))))
          (if (m + 1) % 2 = 0 then K.cl (res.syz (m + 1)) else K.K0.neg (K.cl (res.syz (m + 1))))
      by_cases hpar : m % 2 = 0
      · have hpar1 : (m + 1) % 2 ≠ 0 := by omega
        rw [if_pos hpar, if_pos hpar, if_neg hpar1, hsyz, K.K0.add_assoc]
      · have hpar1 : (m + 1) % 2 = 0 := by omega
        rw [if_neg hpar, if_neg hpar, if_pos hpar1, hsyz, ab_neg_add K.K0, ab_neg_neg K.K0, K.K0.add_assoc]
  have htop := hinv (c + 1) (Nat.le_refl (c + 1))
  rw [res.syz_top, K.cl_zero, ab_neg_zero K.K0] at htop
  by_cases hpar : (c + 1) % 2 = 0
  · rw [if_pos hpar, ab_add_zero K.K0] at htop; exact htop
  · rw [if_neg hpar, ab_add_zero K.K0] at htop; exact htop


/-! ### Section 6: Part 3 — Acyclicity (Contracting Homotopy) for `canonInclMat R f e` -/

private theorem matDet_id {R : CRing} :
    ∀ n : Nat, matDet (fun r c : Fin n => if r.val = c.val then R.one else R.zero) = R.one
  | 0 => rfl
  | n + 1 => by
    unfold matDet
    have hterm : ∀ i : Fin (n + 1),
        R.mul (ringSign R i.val)
          (R.mul (if i.val = 0 then R.one else R.zero)
            (matDet (matMinor (fun r c : Fin (n + 1) => if r.val = c.val then R.one else R.zero) i ⟨0, Nat.zero_lt_succ n⟩))) =
        if i = ⟨0, Nat.zero_lt_succ n⟩ then R.one else R.zero := by
      intro i
      by_cases hi : i = ⟨0, Nat.zero_lt_succ n⟩
      · subst hi
        change R.mul (ringSign R 0) (R.mul (if 0 = 0 then R.one else R.zero) _) = if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then R.one else R.zero
        rw [if_pos rfl, if_pos rfl, R.one_mul]
        unfold ringSign
        rw [if_pos rfl, R.one_mul]
        have hmin : matMinor (fun r c : Fin (n + 1) => if r.val = c.val then R.one else R.zero)
            ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ =
            fun r c : Fin n => if r.val = c.val then R.one else R.zero := by
          funext r c
          unfold matMinor finSkip
          dsimp only
          rw [dif_neg (Nat.not_lt_zero r.val), dif_neg (Nat.not_lt_zero c.val)]
          dsimp only
          by_cases hrc : r.val = c.val
          · rw [if_pos (by omega), if_pos hrc]
          · rw [if_neg (by omega), if_neg hrc]
        rw [hmin, matDet_id n]
      · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [if_neg hne, if_neg hi, ring_zero_mul R, ring_mul_zero R]
    exact (finSum_congr hterm).trans (finSum_single ⟨0, Nat.zero_lt_succ n⟩ R.one)

private theorem matDet_zero_row {R : CRing} :
    ∀ {n : Nat} (M : Fin n → Fin n → R.Carrier) (r0 : Fin n),
      (∀ c : Fin n, M r0 c = R.zero) → matDet M = R.zero
  | 0, _, r0, _ => Fin.elim0 r0
  | n + 1, M, r0, hzero => by
    unfold matDet
    refine (finSum_congr fun i => ?_).trans (finSum_zero (n + 1))
    by_cases hi : i = r0
    · subst hi
      rw [hzero ⟨0, Nat.zero_lt_succ n⟩, ring_zero_mul R, ring_mul_zero R]
    · cases n with
      | zero =>
        exfalso
        exact hi (Fin.ext (by omega))
      | succ n =>
        have hlt_or_gt : r0.val < i.val ∨ i.val < r0.val := by
          have hne : r0.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          omega
        rcases hlt_or_gt with hlt | hgt
        · let r0' : Fin (n + 1) := ⟨r0.val, by omega⟩
          have hskip : finSkip i r0' = r0 := by
            unfold finSkip; rw [dif_pos hlt]
          have hzr : ∀ c : Fin (n + 1), matMinor M i ⟨0, Nat.zero_lt_succ (n + 1)⟩ r0' c = R.zero := by
            intro c; unfold matMinor; rw [hskip]; exact hzero _
          rw [matDet_zero_row _ r0' hzr, ring_mul_zero R, ring_mul_zero R]
        · let r0' : Fin (n + 1) := ⟨r0.val - 1, by omega⟩
          have hskip : finSkip i r0' = r0 := by
            unfold finSkip
            have hnot : ¬ (r0.val - 1 < i.val) := by omega
            rw [dif_neg hnot]
            exact Fin.ext (by change (r0.val - 1) + 1 = r0.val; omega)
          have hzr : ∀ c : Fin (n + 1), matMinor M i ⟨0, Nat.zero_lt_succ (n + 1)⟩ r0' c = R.zero := by
            intro c; unfold matMinor; rw [hskip]; exact hzero _
          rw [matDet_zero_row _ r0' hzr, ring_mul_zero R, ring_mul_zero R]

private def topMask (f e : Nat) : Fin f → Bool :=
  fun i => decide (i.val < e)

private theorem boolCount_topMask (f e : Nat) (hef : e ≤ f) :
    boolCount (topMask f e) = e := by
  have hgen : ∀ (n : Nat) (hn : n ≤ f),
      natSum (n := n) (fun i : Fin n => if decide (i.val < e) = true then 1 else 0) = min n e := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      change natSum (n := n) (fun i : Fin n => if decide (i.val < e) = true then 1 else 0) +
        (if decide (n < e) = true then 1 else 0) = min (n + 1) e
      rw [ih (Nat.le_of_succ_le hn)]
      by_cases hne : n < e
      · rw [decide_eq_true hne, if_pos rfl]; omega
      · rw [decide_eq_false hne]; simp; omega
  have hf := hgen f (Nat.le_refl f)
  change natSum (n := f) (fun i : Fin f => if decide (i.val < e) = true then 1 else 0) = e
  rw [hf]
  omega

private theorem boolPos_topMask (f e : Nat) (i : Fin f) (hi : i.val < e) :
    boolPos (topMask f e) i = i.val := by
  unfold boolPos topMask
  have hgen : ∀ (n : Nat) (hn : n ≤ f),
      natSum (n := n) (fun j : Fin n => if j.val < i.val ∧ decide (j.val < e) = true then 1 else 0) = min n i.val := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      change natSum (n := n) (fun j : Fin n => if j.val < i.val ∧ decide (j.val < e) = true then 1 else 0) +
        (if n < i.val ∧ decide (n < e) = true then 1 else 0) = min (n + 1) i.val
      rw [ih (Nat.le_of_succ_le hn)]
      by_cases hni : n < i.val
      · have hne : n < e := Nat.lt_trans hni hi
        rw [if_pos ⟨hni, decide_eq_true hne⟩]; omega
      · rw [if_neg (fun h => hni h.1)]; omega
  have hf := hgen f (Nat.le_refl f)
  rw [hf]
  have hil : i.val < f := i.isLt
  omega

private theorem nthTrueFin_topMask (f e : Nat) (hef : e ≤ f) (r : Fin e) :
    nthTrueFin ⟨topMask f e, boolCount_topMask f e hef⟩ r = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hef⟩ := by
  apply nthTrueFin_eq_of_mem_pos
  · change decide (r.val < e) = true; exact decide_eq_true r.isLt
  · exact boolPos_topMask f e ⟨r.val, Nat.lt_of_lt_of_le r.isLt hef⟩ r.isLt

private theorem minorDet_canonIncl_top (R : CRing) (f e : Nat) (hef : e ≤ f) :
    minorDet (canonInclMat R f e) ⟨topMask f e, boolCount_topMask f e hef⟩ = R.one := by
  unfold minorDet
  have hsub : subMat (canonInclMat R f e) ⟨topMask f e, boolCount_topMask f e hef⟩ =
      fun r c : Fin e => if r.val = c.val then R.one else R.zero := by
    funext r c
    unfold subMat canonInclMat
    rw [nthTrueFin_topMask f e hef r]
  rw [hsub]
  exact matDet_id e

private theorem minorDet_canonIncl_ne_top (R : CRing) (f e : Nat) (hef : e ≤ f)
    (S : SubMask f e) (hne : S.mask ≠ topMask f e) :
    minorDet (canonInclMat R f e) S = R.zero := by
  -- Since boolCount S.mask = e = boolCount (topMask f e) and S.mask ≠ topMask f e,
  -- there must exist some i : Fin f with i.val ≥ e and S.mask i = true.
  have hex : ∃ i : Fin f, e ≤ i.val ∧ S.mask i = true := by
    have hsplit : ∀ (m : Fin f → Bool),
        boolCount m =
        natSum (fun i : Fin f => if i.val < e ∧ m i = true then 1 else 0) +
        natSum (fun i : Fin f => if e ≤ i.val ∧ m i = true then 1 else 0) := by
      intro m
      unfold boolCount
      rw [← natSum_add]
      apply natSum_congr
      intro i
      by_cases hi : i.val < e
      · have hnot : ¬ (e ≤ i.val) := by omega
        cases hm : m i <;> simp [hi, hnot]
      · have hge : e ≤ i.val := by omega
        cases hm : m i <;> simp [hi, hge]
    have hge_pos : 0 < natSum (fun i : Fin f => if e ≤ i.val ∧ S.mask i = true then 1 else 0) := by
      by_cases h0 : natSum (fun i : Fin f => if e ≤ i.val ∧ S.mask i = true then 1 else 0) = 0
      · exfalso
        have hlt_eq : natSum (fun i : Fin f => if i.val < e ∧ S.mask i = true then 1 else 0) = e := by
          have := hsplit S.mask
          rw [S.card_eq, h0, Nat.add_zero] at this
          exact this.symm
        apply hne
        funext i
        unfold topMask
        by_cases hi : i.val < e
        · rw [decide_eq_true hi]
          cases hm : S.mask i with
          | true => rfl
          | false =>
            have hle : natSum (fun j : Fin f => if j.val < e ∧ S.mask j = true then 1 else 0) +
                natSum (fun j : Fin f => if j = i then 1 else 0) ≤
                natSum (fun j : Fin f => if decide (j.val < e) = true then 1 else 0) := by
              rw [← natSum_add]
              apply natSum_le
              intro j
              by_cases hj : j = i
              · subst hj; rw [if_neg (fun h => Bool.noConfusion (hm.symm.trans h.2)), if_pos rfl, decide_eq_true hi, if_pos rfl]; exact Nat.le_refl 1
              · rw [if_neg hj, Nat.add_zero]
                by_cases hjlt : j.val < e
                · rw [decide_eq_true hjlt, if_pos rfl]
                  cases S.mask j <;> simp [hjlt]
                · rw [if_neg (fun h => hjlt h.1)]; exact Nat.zero_le _
            rw [natSum_single i 1] at hle
            have htop := boolCount_topMask f e hef
            unfold boolCount topMask at htop
            omega
        · rw [decide_eq_false hi]
          cases hm : S.mask i with
          | false => rfl
          | true =>
            have h1 : natSum (fun j : Fin f => if j = i then 1 else 0) ≤
                natSum (fun j : Fin f => if e ≤ j.val ∧ S.mask j = true then 1 else 0) := by
              apply natSum_le
              intro j
              by_cases hj : j = i
              · subst hj; have hge : e ≤ j.val := by omega
                rw [if_pos rfl, if_pos ⟨hge, hm⟩]; exact Nat.le_refl 1
              · rw [if_neg hj]; exact Nat.zero_le _
            rw [natSum_single i 1] at h1
            omega
      · omega
    -- Constructively extract an i : Fin f with e ≤ i.val ∧ S.mask i = true from hge_pos
    have hexGen : ∀ (n : Nat) (g : Fin n → Nat), 0 < natSum g → ∃ i : Fin n, 0 < g i := by
      intro n
      induction n with
      | zero => intro g hg; exact False.elim (Nat.lt_irrefl 0 hg)
      | succ n ih =>
        intro g hg
        change 0 < natSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩ at hg
        by_cases hlast : 0 < g ⟨n, Nat.lt_succ_self n⟩
        · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
        · have hpre : 0 < natSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by omega
          rcases ih _ hpre with ⟨i, hi⟩
          exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    rcases hexGen f _ hge_pos with ⟨i, hi⟩
    by_cases hcond : e ≤ i.val ∧ S.mask i = true
    · exact ⟨i, hcond⟩
    · rw [if_neg hcond] at hi; exact False.elim (Nat.lt_irrefl 0 hi)
  rcases hex with ⟨i, hige, hSi⟩
  let r0 : Fin e := ⟨boolPos S.mask i, boolPos_lt_card S i hSi⟩
  have hr0 : nthTrueFin S r0 = i := nthTrueFin_eq_of_mem_pos S i hSi r0 rfl
  unfold minorDet
  apply matDet_zero_row (subMat (canonInclMat R f e) S) r0
  intro c
  unfold subMat canonInclMat
  rw [hr0]
  have hne' : i.val ≠ c.val := by omega
  rw [if_neg hne']

private theorem inMinorIdeal_canonIncl (R : CRing) (e f : Nat) (_he : 1 ≤ e) (hef : e ≤ f) :
    InMinorIdeal (canonInclMat R f e) R.one := by
  refine ⟨fun m => if maskAllEq m (topMask f e) = true then R.one else R.zero, ?_⟩
  have hmem : topMask f e ∈ enumMasks f e :=
    (enumMasks_mem_iff f e _).mpr (boolCount_topMask f e hef)
  symm
  rw [listSum_single (enumMasks_nodup f e) hmem]
  · dsimp only
    rw [if_pos ((maskAllEq_iff _ _).mpr rfl), R.one_mul]
    unfold maskMinorOrZero
    rw [dif_pos (boolCount_topMask f e hef), minorDet_canonIncl_top R f e hef]
  · intro m _ hne
    dsimp only
    rw [if_neg (fun h => hne ((maskAllEq_iff m _).mp h)), ring_zero_mul R]

private def maskHasLT {f : Nat} (S : Fin f → Bool) : Nat → Bool
  | 0 => true
  | b + 1 => (if h : b < f then S ⟨b, h⟩ else false) && maskHasLT S b

private theorem maskHasLT_iff {f : Nat} (S : Fin f → Bool) (m : Nat) (hm : m ≤ f) :
    maskHasLT S m = true ↔ ∀ i : Fin f, i.val < m → S i = true := by
  induction m with
  | zero =>
    constructor
    · intro _ i hi; exact False.elim (Nat.not_lt_zero i.val hi)
    · intro _; rfl
  | succ m ih =>
    unfold maskHasLT
    rw [Bool.and_eq_true, dif_pos (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm), ih (Nat.le_of_succ_le hm)]
    constructor
    · rintro ⟨hlast, hpre⟩ i hi
      by_cases hilt : i.val < m
      · exact hpre i hilt
      · have hieq : i = ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ := Fin.ext (by change i.val = m; omega)
        rw [hieq]; exact hlast
    · intro hall
      exact ⟨hall ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ (Nat.lt_succ_self m),
        fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private theorem boolPos_of_maskHasLT {f : Nat} (S : Fin f → Bool) (i : Fin f)
    (hpre : ∀ j : Fin f, j.val < i.val → S j = true) :
    boolPos S i = i.val := by
  unfold boolPos
  have hgen : ∀ (n : Nat) (hn : n ≤ f),
      natSum (n := n) (fun j : Fin n => if j.val < i.val ∧ S ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ = true then 1 else 0) = min n i.val := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      change natSum (n := n) (fun j : Fin n => if j.val < i.val ∧ S ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hn)⟩ = true then 1 else 0) +
        (if n < i.val ∧ S ⟨n, hn⟩ = true then 1 else 0) = min (n + 1) i.val
      rw [ih (Nat.le_of_succ_le hn)]
      by_cases hni : n < i.val
      · rw [if_pos ⟨hni, hpre ⟨n, hn⟩ hni⟩]; omega
      · rw [if_neg (fun h => hni h.1)]; omega
  have hf := hgen f (Nat.le_refl f)
  change natSum (n := f) (fun j : Fin f => if j.val < i.val ∧ S ⟨j.val, j.isLt⟩ = true then 1 else 0) = i.val
  rw [hf]
  have hil : i.val < f := i.isLt
  omega

private def firstPosAux {e : Nat} (α : Fin e → Nat) : ∀ (n : Nat), n ≤ e → Nat
  | 0, _ => e
  | n + 1, hle =>
    let idx : Fin e := ⟨e - (n + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) hle) (Nat.zero_lt_succ n)⟩
    if 1 ≤ α idx then idx.val else firstPosAux α n (Nat.le_of_succ_le hle)

private def firstPos {e : Nat} (α : Fin e → Nat) : Nat :=
  firstPosAux α e (Nat.le_refl e)

private theorem firstPosAux_spec {e : Nat} (α : Fin e → Nat) (n : Nat) (hle : n ≤ e) :
    (firstPosAux α n hle = e ∧ ∀ j : Fin e, e - n ≤ j.val → α j = 0) ∨
    (∃ hlt : firstPosAux α n hle < e,
      e - n ≤ firstPosAux α n hle ∧
      1 ≤ α ⟨firstPosAux α n hle, hlt⟩ ∧
      ∀ j : Fin e, e - n ≤ j.val → j.val < firstPosAux α n hle → α j = 0) := by
  induction n with
  | zero =>
    left
    refine ⟨rfl, fun j hj => by exfalso; have := j.isLt; omega⟩
  | succ n ih =>
    unfold firstPosAux
    let pos := e - (n + 1)
    have hpos_lt : pos < e := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) hle) (Nat.zero_lt_succ n)
    by_cases h1 : 1 ≤ α ⟨pos, hpos_lt⟩
    · have h1' : 1 ≤ α ⟨e - (n + 1), hpos_lt⟩ := h1
      simp only [if_pos h1']
      right
      exact ⟨hpos_lt, Nat.le_refl pos, h1, fun j hj1 hj2 => False.elim (by omega)⟩
    · have h1' : ¬ (1 ≤ α ⟨e - (n + 1), hpos_lt⟩) := h1
      simp only [if_neg h1']
      rcases ih (Nat.le_of_succ_le hle) with ⟨heq, hall⟩ | ⟨hlt, hge, hα, hpre⟩
      · left
        refine ⟨heq, fun j hj => ?_⟩
        by_cases hjeq : j.val = pos
        · have : j = ⟨pos, hpos_lt⟩ := Fin.ext hjeq
          rw [this]; omega
        · exact hall j (by omega)
      · right
        refine ⟨hlt, by omega, hα, fun j hj1 hj2 => ?_⟩
        by_cases hjeq : j.val = pos
        · have : j = ⟨pos, hpos_lt⟩ := Fin.ext hjeq
          rw [this]; omega
        · exact hpre j (by omega) hj2

private theorem firstPos_spec {e : Nat} (α : Fin e → Nat) (hsum : 1 ≤ natSum α) :
    ∃ hlt : firstPos α < e,
      1 ≤ α ⟨firstPos α, hlt⟩ ∧
      ∀ j : Fin e, j.val < firstPos α → α j = 0 := by
  rcases firstPosAux_spec α e (Nat.le_refl e) with ⟨_, hall⟩ | ⟨hlt, _, hα, hpre⟩
  · exfalso
    have hz : natSum α = 0 := by
      refine (natSum_congr fun j => hall j (by omega)).trans (natSum_zero e)
    omega
  · exact ⟨hlt, hα, fun j hj => hpre j (by omega) hj⟩

private theorem firstPos_eq_of_spec {e : Nat} (α : Fin e → Nat) (j₀ : Fin e)
    (h1 : 1 ≤ α j₀) (hpre : ∀ j : Fin e, j.val < j₀.val → α j = 0) :
    firstPos α = j₀.val := by
  have hsum : 1 ≤ natSum α := by
    have hle : natSum (fun x : Fin e => if x = j₀ then 1 else 0) ≤ natSum α :=
      natSum_le fun x => by
        by_cases hx : x = j₀
        · subst hx; rw [if_pos rfl]; exact h1
        · rw [if_neg hx]; exact Nat.zero_le _
    rw [natSum_single j₀ 1] at hle
    exact hle
  rcases firstPos_spec α hsum with ⟨hlt, hα, hfp⟩
  by_cases hlt1 : firstPos α < j₀.val
  · have := hpre ⟨firstPos α, hlt⟩ hlt1
    omega
  · by_cases hlt2 : j₀.val < firstPos α
    · have := hfp j₀ hlt2
      omega
    · omega

private theorem firstFalse_exists {f : Nat} (S : Fin f → Bool) (m : Nat) (hm : m ≤ f)
    (hfalse : maskHasLT S m = false) :
    ∃ j₀ : Fin f, j₀.val < m ∧ S j₀ = false ∧ ∀ i : Fin f, i.val < j₀.val → S i = true := by
  induction m with
  | zero => exact Bool.noConfusion hfalse
  | succ m ih =>
    by_cases hpre : maskHasLT S m = true
    · have hlast : S ⟨m, hm⟩ = false := by
        change ((if h : m < f then S ⟨m, h⟩ else false) && maskHasLT S m) = false at hfalse
        rw [dif_pos (Nat.lt_of_succ_le hm), hpre, Bool.and_true] at hfalse
        exact hfalse
      exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hlast, (maskHasLT_iff S m (Nat.le_of_succ_le hm)).mp hpre⟩
    · have hpre' : maskHasLT S m = false := by cases hb : maskHasLT S m <;> simp_all
      rcases ih (Nat.le_of_succ_le hm) hpre' with ⟨j₀, hjlt, hjf, hjpre⟩
      exact ⟨j₀, Nat.lt_succ_of_lt hjlt, hjf, hjpre⟩

private def canonHomotopy (R : CRing) (e f : Nat) (hef : e ≤ f) :
    ∀ k : Nat, ENMod R e f k → ENMod R e f (k + 1)
  | 0, v => fun b =>
      if maskAllEq b.rows.mask (topMask f e) = true then v PUnit.unit else R.zero
  | k + 1, v => fun b =>
      let fp := firstPos b.alpha
      if hfp : fp < e then
        if hpre : maskHasLT b.rows.mask (fp + 1) = true then
          let j0 : Fin e := ⟨fp, hfp⟩
          let i0 : Fin f := ⟨fp, Nat.lt_of_lt_of_le hfp hef⟩
          if hαj : 1 ≤ b.alpha j0 then
            let α' := multiDec b.alpha j0
            let m' := maskRemove b.rows.mask i0
            have hα' : natSum α' = k := by
              have h1 := natSum_multiDec b.alpha j0 hαj
              have h2 := b.alpha_sum
              change natSum (multiDec b.alpha j0) = k
              omega
            have hi0 : b.rows.mask i0 = true :=
              (maskHasLT_iff b.rows.mask (fp + 1) (Nat.le_trans hfp hef)).mp hpre i0 (Nat.lt_succ_self fp)
            have hm' : boolCount m' = e + k := by
              have h1 := boolCount_remove b.rows.mask i0 hi0
              have h2 := b.rows.card_eq
              change boolCount (maskRemove b.rows.mask i0) = e + k
              omega
            R.mul (ringSign R fp) (v ⟨α', hα', ⟨m', hm'⟩⟩)
          else R.zero
        else R.zero
      else R.zero

private theorem canonHomotopy_succ_pos {R : CRing} {e f : Nat} (hef : e ≤ f) (k : Nat)
    (v : ENMod R e f (k + 1)) (b : ENBasis e f (k + 2)) (j0 : Fin e)
    (hfp : firstPos b.alpha = j0.val)
    (hpre : maskHasLT b.rows.mask (j0.val + 1) = true)
    (hαj : 1 ≤ b.alpha j0) :
    let i0 : Fin f := ⟨j0.val, Nat.lt_of_lt_of_le j0.isLt hef⟩
    let α' := multiDec b.alpha j0
    let m' := maskRemove b.rows.mask i0
    have hα' : natSum α' = k := by
      have h1 := natSum_multiDec b.alpha j0 hαj; have h2 := b.alpha_sum
      change natSum (multiDec b.alpha j0) = k; omega
    have hi0 : b.rows.mask i0 = true :=
      (maskHasLT_iff b.rows.mask (j0.val + 1) (Nat.le_trans j0.isLt hef)).mp hpre i0 (Nat.lt_succ_self j0.val)
    have hm' : boolCount m' = e + k := by
      have h1 := boolCount_remove b.rows.mask i0 hi0; have h2 := b.rows.card_eq
      change boolCount (maskRemove b.rows.mask i0) = e + k; omega
    canonHomotopy R e f hef (k + 1) v b = R.mul (ringSign R j0.val) (v ⟨α', hα', ⟨m', hm'⟩⟩) := by
  intro i0 α' m' hα' hi0 hm'
  unfold canonHomotopy
  dsimp only
  have hlt : firstPos b.alpha < e := hfp.symm ▸ j0.isLt
  have hpre' : maskHasLT b.rows.mask (firstPos b.alpha + 1) = true := hfp.symm ▸ hpre
  have hj_eq : (⟨firstPos b.alpha, hlt⟩ : Fin e) = j0 := Fin.ext hfp
  have hi_eq : (⟨firstPos b.alpha, Nat.lt_of_lt_of_le hlt hef⟩ : Fin f) = i0 := Fin.ext hfp
  have hαj' : 1 ≤ b.alpha ⟨firstPos b.alpha, hlt⟩ := hj_eq.symm ▸ hαj
  rw [dif_pos hlt, dif_pos hpre', dif_pos hαj']
  congr 1
  · rw [hfp]
  · congr 1
    exact enBasis_ext (congrArg (multiDec b.alpha) hj_eq) (congrArg (maskRemove b.rows.mask) hi_eq)

private theorem canonHomotopy_succ_neg {R : CRing} {e f : Nat} (hef : e ≤ f) (k : Nat)
    (v : ENMod R e f (k + 1)) (b : ENBasis e f (k + 2)) (j0 : Fin e)
    (hfp : firstPos b.alpha = j0.val)
    (hnotpre : ¬ (maskHasLT b.rows.mask (j0.val + 1) = true)) :
    canonHomotopy R e f hef (k + 1) v b = R.zero := by
  unfold canonHomotopy
  dsimp only
  have hlt : firstPos b.alpha < e := hfp.symm ▸ j0.isLt
  have hnotpre' : ¬ (maskHasLT b.rows.mask (firstPos b.alpha + 1) = true) := hfp.symm ▸ hnotpre
  rw [dif_pos hlt, dif_neg hnotpre']

private theorem enDiffSucc_canonIncl {R : CRing} {e f : Nat} (hef : e ≤ f) (k : Nat)
    (w : ENMod R e f (k + 2)) (b : ENBasis e f (k + 1)) :
    enDiff (canonInclMat R f e) (k + 1) w b =
    finSum fun j : Fin e =>
      let ij : Fin f := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hef⟩
      if hj : b.rows.mask ij = false then
        let α := multiInc b.alpha j
        let m := maskInsert b.rows.mask ij
        have hα : natSum α = k + 1 := by rw [natSum_multiInc, b.alpha_sum]; omega
        have hm : boolCount m = e + (k + 1) := by rw [boolCount_insert _ ij hj, b.rows.card_eq]; omega
        R.mul (ringSign R (boolPos m ij)) (w ⟨α, hα, ⟨m, hm⟩⟩)
      else R.zero := by
  unfold enDiff enDiffSucc
  apply finSum_congr
  intro j
  let ij : Fin f := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hef⟩
  have hsingle : ∀ i : Fin f,
      (if b.rows.mask i = false then
        let α := multiInc b.alpha j
        let m := maskInsert b.rows.mask i
        if hα : natSum α = k + 1 then
          if hm : boolCount m = e + (k + 1) then
            R.mul (ringSign R (boolPos m i))
              (R.mul (canonInclMat R f e i j) (w ⟨α, hα, ⟨m, hm⟩⟩))
          else R.zero
        else R.zero
      else R.zero) =
      if i = ij then
        if hj : b.rows.mask ij = false then
          let α := multiInc b.alpha j
          let m := maskInsert b.rows.mask ij
          have hα : natSum α = k + 1 := by rw [natSum_multiInc, b.alpha_sum]; omega
          have hm : boolCount m = e + (k + 1) := by rw [boolCount_insert _ ij hj, b.rows.card_eq]; omega
          R.mul (ringSign R (boolPos m ij)) (w ⟨α, hα, ⟨m, hm⟩⟩)
        else R.zero
      else R.zero := by
    intro i
    by_cases hi : i = ij
    · subst hi
      rw [if_pos rfl]
      by_cases hj : b.rows.mask ij = false
      · have hα : natSum (multiInc b.alpha j) = k + 1 := by rw [natSum_multiInc, b.alpha_sum]; omega
        have hm : boolCount (maskInsert b.rows.mask ij) = e + (k + 1) := by
          rw [boolCount_insert _ ij hj, b.rows.card_eq]; omega
        rw [if_pos hj, dif_pos hα, dif_pos hm, dif_pos hj]
        unfold canonInclMat
        rw [if_pos rfl, R.one_mul]
      · rw [if_neg hj, dif_neg hj]
    · rw [if_neg hi]
      have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
      unfold canonInclMat
      rw [if_neg hne]
      by_cases hmi : b.rows.mask i = false
      · rw [if_pos hmi]
        by_cases hα : natSum (multiInc b.alpha j) = k + 1
        · rw [dif_pos hα]
          by_cases hm : boolCount (maskInsert b.rows.mask i) = e + (k + 1)
          · rw [dif_pos hm, ring_zero_mul R, ring_mul_zero R]
          · rw [dif_neg hm]
        · rw [dif_neg hα]
      · rw [if_neg hmi]
  exact (finSum_congr hsingle).trans (finSum_single ij _)

private theorem canonHomotopy_zero (R : CRing) (e f : Nat) (hef : e ≤ f) (v : ENMod R e f 0) :
    enDiff (canonInclMat R f e) 0 (canonHomotopy R e f hef 0 v) = v := by
  funext u
  cases u
  unfold enDiff enDiff1 canonHomotopy
  dsimp only
  have hmem : topMask f e ∈ enumMasks f e :=
    (enumMasks_mem_iff f e _).mpr (boolCount_topMask f e hef)
  rw [listSum_single (enumMasks_nodup f e) hmem]
  · rw [dif_pos (boolCount_topMask f e hef), if_pos ((maskAllEq_iff _ _).mpr rfl),
      minorDet_canonIncl_top R f e hef, ring_mul_one R]
  · intro m _ hne
    by_cases hc : boolCount m = e
    · rw [dif_pos hc, if_neg (fun h => hne ((maskAllEq_iff m _).mp h)), ring_zero_mul R]
    · rw [dif_neg hc]

private theorem canonHomotopy_succ (R : CRing) (e f : Nat) (hef : e ≤ f)
    (k : Nat) (v : ENMod R e f (k + 1)) :
    enAdd (enDiff (canonInclMat R f e) (k + 1) (canonHomotopy R e f hef (k + 1) v))
          (canonHomotopy R e f hef k (enDiff (canonInclMat R f e) k v)) = v := by
  funext (b : ENBasis e f (k + 1))
  unfold enAdd
  cases k with
  | zero =>
    -- b : ENBasis e f 1
    have hα0 : b.alpha = fun _ => 0 := by
      funext j
      have hle : b.alpha j ≤ natSum b.alpha := by
        have h1 : natSum (fun x : Fin e => if x = j then b.alpha j else 0) ≤ natSum b.alpha :=
          natSum_le fun x => by
            by_cases hx : x = j
            · subst hx; rw [if_pos rfl]; exact Nat.le_refl _
            · rw [if_neg hx]; exact Nat.zero_le _
        rw [natSum_single j (b.alpha j)] at h1
        exact h1
      have hz : natSum b.alpha = 0 := b.alpha_sum
      change b.alpha j = 0
      omega
    by_cases htop : b.rows.mask = topMask f e
    · -- d_2 (h_1 v) b = 0, h_0 (d_1 v) b = v b
      have hd2 : enDiff (canonInclMat R f e) 1 (canonHomotopy R e f hef 1 v) b = R.zero := by
        rw [enDiffSucc_canonIncl (R := R) hef 0 (canonHomotopy R e f hef 1 v) b]
        refine (finSum_congr fun j => ?_).trans (finSum_zero e)
        have htrue : b.rows.mask ⟨j.val, Nat.lt_of_lt_of_le j.isLt hef⟩ = true := by
          rw [htop]; unfold topMask; exact decide_eq_true j.isLt
        rw [dif_neg (by rw [htrue]; decide)]
      have hh0 : canonHomotopy R e f hef 0 (enDiff (canonInclMat R f e) 0 v) b = v b := by
        unfold canonHomotopy enDiff enDiff1
        dsimp only
        rw [if_pos ((maskAllEq_iff _ _).mpr htop)]
        have hmem : topMask f e ∈ enumMasks f e :=
          (enumMasks_mem_iff f e _).mpr (boolCount_topMask f e hef)
        rw [listSum_single (enumMasks_nodup f e) hmem]
        · rw [dif_pos (boolCount_topMask f e hef), minorDet_canonIncl_top R f e hef, ring_mul_one R]
          congr 1
          exact enBasis_ext hα0.symm htop.symm
        · intro m _ hne
          by_cases hc : boolCount m = e
          · rw [dif_pos hc, minorDet_canonIncl_ne_top R f e hef ⟨m, hc⟩ hne, ring_mul_zero R]
          · rw [dif_neg hc]
      rw [hd2, hh0, R.zero_add]
    · -- h_0 (d_1 v) b = 0, and in d_2 (h_1 v) b only the smallest j0 with b.rows.mask j0 = false survives!
      have hh0 : canonHomotopy R e f hef 0 (enDiff (canonInclMat R f e) 0 v) b = R.zero := by
        unfold canonHomotopy
        dsimp only
        rw [if_neg (fun h => htop ((maskAllEq_iff _ _).mp h))]
      rw [hh0, ring_add_zero R, enDiffSucc_canonIncl (R := R) hef 0 (canonHomotopy R e f hef 1 v) b]
      have hnotpre : maskHasLT b.rows.mask e = false := by
        cases hm : maskHasLT b.rows.mask e with
        | false => rfl
        | true =>
          exfalso
          have hall := (maskHasLT_iff b.rows.mask e hef).mp hm
          apply htop
          funext i
          unfold topMask
          by_cases hi : i.val < e
          · rw [decide_eq_true hi]; exact hall i hi
          · rw [decide_eq_false hi]
            cases hmi : b.rows.mask i with
            | false => rfl
            | true =>
              have hge : e + 1 ≤ boolCount b.rows.mask := by
                have hle : natSum (fun x : Fin f => if x.val < e then 1 else 0) +
                    natSum (fun x : Fin f => if x = i then 1 else 0) ≤ boolCount b.rows.mask := by
                  rw [← natSum_add]
                  apply natSum_le
                  intro x
                  by_cases hx : x = i
                  · subst hx; rw [if_neg hi, if_pos rfl, hmi]; decide
                  · rw [if_neg hx, Nat.add_zero]
                    by_cases hxlt : x.val < e
                    · rw [if_pos hxlt, hall x hxlt]; exact Nat.le_refl 1
                    · rw [if_neg hxlt]; exact Nat.zero_le _
                have htopc : natSum (fun x : Fin f => if x.val < e then 1 else 0) = e := by
                  have h1 := boolCount_topMask f e hef
                  unfold boolCount topMask at h1
                  refine (natSum_congr fun x => ?_).trans h1
                  by_cases hx : x.val < e
                  · rw [if_pos hx, decide_eq_true hx, if_pos rfl]
                  · rw [if_neg hx, decide_eq_false hx]; rfl
                rw [htopc, natSum_single i 1] at hle
                exact hle
              have hc : boolCount b.rows.mask = e := b.rows.card_eq
              omega
      rcases firstFalse_exists b.rows.mask e hef hnotpre with ⟨i0, hi0lt, hi0f, hi0pre⟩
      let j0 : Fin e := ⟨i0.val, hi0lt⟩
      have hj0v : j0.val = i0.val := rfl
      refine (finSum_congr fun j => ?_).trans (finSum_single j0 (v b))
      by_cases hjeq : j = j0
      · subst hjeq
        have hij : (⟨j0.val, Nat.lt_of_lt_of_le j0.isLt hef⟩ : Fin f) = i0 := Fin.ext rfl
        rw [if_pos rfl, hij, dif_pos hi0f]
        have hfp : firstPos (multiInc b.alpha j0) = j0.val := by
          apply firstPos_eq_of_spec
          · unfold multiInc; rw [if_pos rfl]; omega
          · intro x hx
            unfold multiInc
            rw [if_neg (fun h => Nat.ne_of_lt hx (congrArg Fin.val h)), hα0]
        have hpre' : maskHasLT (maskInsert b.rows.mask i0) (j0.val + 1) = true := by
          rw [maskHasLT_iff _ _ (Nat.le_trans j0.isLt hef)]
          intro x hx
          unfold maskInsert
          by_cases hxi : x = i0
          · rw [if_pos hxi]
          · rw [if_neg hxi]
            exact hi0pre x (by have : x.val ≠ i0.val := fun h => hxi (Fin.ext h); change x.val < i0.val + 1 at hx; omega)
        have hα1 : 1 ≤ multiInc b.alpha j0 j0 := by unfold multiInc; rw [if_pos rfl]; omega
        dsimp only
        rw [canonHomotopy_succ_pos hef 0 v _ j0 hfp hpre' hα1]
        have hpos : boolPos (maskInsert b.rows.mask i0) i0 = j0.val := by
          rw [boolPos_insert_self]
          exact boolPos_of_maskHasLT b.rows.mask i0 hi0pre
        rw [hpos, ← R.mul_assoc, ringSign_mul_self R, R.one_mul]
        congr 1
        exact enBasis_ext (multiDec_inc b.alpha j0) (maskRemove_insert b.rows.mask i0 hi0f)
      · rw [if_neg hjeq]
        let ij : Fin f := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hef⟩
        by_cases hjlt : j.val < j0.val
        · have htrue : b.rows.mask ij = true := hi0pre ij hjlt
          rw [dif_neg (by rw [htrue]; decide)]
        · have hjgt : j0.val < j.val := by
            have hne : j.val ≠ j0.val := fun h => hjeq (Fin.ext h)
            omega
          by_cases hmf : b.rows.mask ij = false
          · rw [dif_pos hmf]
            have hfp : firstPos (multiInc b.alpha j) = j.val := by
              apply firstPos_eq_of_spec
              · unfold multiInc; rw [if_pos rfl]; omega
              · intro x hx
                unfold multiInc
                rw [if_neg (fun h => Nat.ne_of_lt hx (congrArg Fin.val h)), hα0]
            have hnotpre' : ¬ (maskHasLT (maskInsert b.rows.mask ij) (j.val + 1) = true) := by
              intro hp
              have htrue := (maskHasLT_iff _ _ (Nat.le_trans j.isLt hef)).mp hp i0 (by change i0.val < j.val + 1; omega)
              unfold maskInsert at htrue
              have hne : i0 ≠ ij := fun h => by have := congrArg Fin.val h; change i0.val = j.val at this; omega
              rw [if_neg hne, hi0f] at htrue
              exact Bool.noConfusion htrue
            dsimp only
            rw [canonHomotopy_succ_neg hef 0 v _ j hfp hnotpre', ring_mul_zero R]
          · rw [dif_neg hmf]
  | succ k =>
    -- b : ENBasis e f (k + 2), so natSum b.alpha = k + 1 ≥ 1
    have hsum1 : 1 ≤ natSum b.alpha := by rw [b.alpha_sum]; omega
    rcases firstPos_spec b.alpha hsum1 with ⟨hfp_lt, hα_fp, hα_pre⟩
    let jstar : Fin e := ⟨firstPos b.alpha, hfp_lt⟩
    let istar : Fin f := ⟨jstar.val, Nat.lt_of_lt_of_le hfp_lt hef⟩
    by_cases hpre : maskHasLT b.rows.mask (jstar.val + 1) = true
    · -- Subcase A: maskHasLT b.rows.mask (jstar + 1) = true
      have hall_pre : ∀ x : Fin f, x.val < jstar.val + 1 → b.rows.mask x = true :=
        (maskHasLT_iff b.rows.mask (jstar.val + 1) (Nat.le_trans hfp_lt hef)).mp hpre
      have histar_t : b.rows.mask istar = true := hall_pre istar (Nat.lt_succ_self jstar.val)
      -- Simplify h_{k+1} (d_{k+2} v) b
      let α0 := multiDec b.alpha jstar
      let m0 := maskRemove b.rows.mask istar
      have hα0 : natSum α0 = k := by
        have := natSum_multiDec b.alpha jstar hα_fp; have := b.alpha_sum
        change natSum (multiDec b.alpha jstar) = k; omega
      have hm0 : boolCount m0 = e + k := by
        have := boolCount_remove b.rows.mask istar histar_t; have := b.rows.card_eq
        change boolCount (maskRemove b.rows.mask istar) = e + k; omega
      let b0 : ENBasis e f (k + 1) := ⟨α0, hα0, ⟨m0, hm0⟩⟩
      have hh_eq : canonHomotopy R e f hef (k + 1) (enDiff (canonInclMat R f e) (k + 1) v) b =
          R.mul (ringSign R jstar.val) (enDiff (canonInclMat R f e) (k + 1) v b0) := by
        unfold canonHomotopy
        dsimp only
        rw [dif_pos hfp_lt, dif_pos hpre, dif_pos hα_fp]
      rw [hh_eq,
        enDiffSucc_canonIncl (R := R) hef (k + 1) (canonHomotopy R e f hef (k + 2) v) b,
        enDiffSucc_canonIncl (R := R) hef k v b0, ← finSum_mul_left, ← finSum_add]
      -- Now combine term-by-term for each j : Fin e!
      -- j < jstar: 0 + 0 = 0
      -- j = jstar: 0 + v b = v b
      -- j > jstar: term1 + term2 = 0
      refine (finSum_congr fun j => ?_).trans (finSum_single jstar (v b))
      let ij : Fin f := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hef⟩
      by_cases hjeq : j = jstar
      · subst hjeq
        rw [if_pos rfl]
        have ht1 : ¬ (b.rows.mask istar = false) := by rw [histar_t]; decide
        have ht2 : b0.rows.mask istar = false := by
          change maskRemove b.rows.mask istar istar = false
          unfold maskRemove; rw [if_pos rfl]
        rw [dif_neg ht1, R.zero_add, dif_pos ht2]
        have hins : maskInsert m0 istar = b.rows.mask := maskInsert_remove b.rows.mask istar histar_t
        have hpos : boolPos (maskInsert m0 istar) istar = jstar.val := by
          rw [hins]
          exact boolPos_of_maskHasLT b.rows.mask istar (fun x hx => hall_pre x (Nat.lt_succ_of_lt hx))
        change R.mul (ringSign R jstar.val)
          (R.mul (ringSign R (boolPos (maskInsert m0 istar) istar))
            (v ⟨multiInc α0 jstar, _, ⟨maskInsert m0 istar, _⟩⟩)) = v b
        rw [hpos, ← R.mul_assoc, ringSign_mul_self R, R.one_mul]
        congr 1
        exact enBasis_ext (multiInc_dec b.alpha jstar hα_fp) hins
      · rw [if_neg hjeq]
        by_cases hjlt : j.val < jstar.val
        · have ht1 : b.rows.mask ij = true := hall_pre ij (Nat.lt_succ_of_lt hjlt)
          have hne : ij ≠ istar := fun h => by have := congrArg Fin.val h; change j.val = jstar.val at this; omega
          have ht2 : b0.rows.mask ij = true := by
            change maskRemove b.rows.mask istar ij = true
            unfold maskRemove; rw [if_neg hne, ht1]
          rw [dif_neg (by rw [ht1]; decide), dif_neg (by rw [ht2]; decide), ring_mul_zero R, R.zero_add]
        · have hjgt : jstar.val < j.val := by
            have hne : j.val ≠ jstar.val := fun h => hjeq (Fin.ext h)
            omega
          have hne : ij ≠ istar := fun h => by have := congrArg Fin.val h; change j.val = jstar.val at this; omega
          have hm0j : b0.rows.mask ij = b.rows.mask ij := by
            change maskRemove b.rows.mask istar ij = b.rows.mask ij
            unfold maskRemove; rw [if_neg hne]
          by_cases hmf : b.rows.mask ij = false
          · have hmf0 : b0.rows.mask ij = false := hm0j.trans hmf
            rw [dif_pos hmf, dif_pos hmf0]
            -- Evaluate canonHomotopy (k + 2) v on (multiInc b.alpha j, maskInsert b.rows.mask ij)
            have hfp' : firstPos (multiInc b.alpha j) = jstar.val := by
              apply firstPos_eq_of_spec
              · unfold multiInc; rw [if_neg (fun h => hjeq h.symm)]; exact hα_fp
              · intro x hx
                unfold multiInc
                have hxne : x ≠ j := fun h => by have := congrArg Fin.val h; omega
                rw [if_neg hxne]
                exact hα_pre x hx
            have hpre' : maskHasLT (maskInsert b.rows.mask ij) (jstar.val + 1) = true := by
              rw [maskHasLT_iff _ _ (Nat.le_trans hfp_lt hef)]
              intro x hx
              unfold maskInsert
              by_cases hxi : x = ij
              · rw [if_pos hxi]
              · rw [if_neg hxi]; exact hall_pre x hx
            have hαj' : 1 ≤ multiInc b.alpha j jstar := by
              unfold multiInc; rw [if_neg (fun h => hjeq h.symm)]; exact hα_fp
            dsimp only
            rw [canonHomotopy_succ_pos hef (k + 1) v _ jstar hfp' hpre' hαj']
            -- Compare the two basis elements:
            -- multiDec (multiInc b.alpha j) jstar = multiInc (multiDec b.alpha jstar) j
            have hαeq : multiDec (multiInc b.alpha j) jstar = multiInc α0 j := by
              funext x
              unfold α0 multiDec multiInc
              dsimp only
              by_cases hx1 : x = jstar <;> by_cases hx2 : x = j
              · exfalso; exact hjeq (hx2.symm.trans hx1)
              · rw [if_pos hx1, if_neg hx2, if_neg hx2, if_pos hx1]
              · rw [if_neg hx1, if_pos hx2, if_pos hx2, if_neg hx1]
              · rw [if_neg hx1, if_neg hx2, if_neg hx2, if_neg hx1]
            -- maskRemove (maskInsert b.rows.mask ij) istar = maskInsert (maskRemove b.rows.mask istar) ij
            have hmeq : maskRemove (maskInsert b.rows.mask ij) istar = maskInsert m0 ij := by
              funext x
              unfold m0 maskRemove maskInsert
              dsimp only
              by_cases hx1 : x = istar <;> by_cases hx2 : x = ij
              · exfalso; exact hne (hx2.symm.trans hx1)
              · rw [if_pos hx1, if_neg hx2, if_pos hx1]
              · rw [if_neg hx1, if_pos hx2, if_pos hx2]
              · rw [if_neg hx1, if_neg hx2, if_neg hx2, if_neg hx1]
            have hbeq : ∀ (ha1 ha2 hm1 hm2),
                (⟨multiDec (multiInc b.alpha j) jstar, ha1,
                  ⟨maskRemove (maskInsert b.rows.mask ij) istar, hm1⟩⟩ : ENBasis e f (k + 2)) =
                ⟨multiInc α0 j, ha2, ⟨maskInsert m0 ij, hm2⟩⟩ :=
              fun _ _ _ _ => enBasis_ext hαeq hmeq
            -- Compare signs: boolPos (maskInsert b.rows.mask ij) ij = boolPos (maskInsert m0 ij) ij + 1!
            have hpos_rel : boolPos (maskInsert b.rows.mask ij) ij =
                boolPos (maskInsert m0 ij) ij + 1 := by
              rw [boolPos_insert_self, boolPos_insert_self]
              have h1 := boolPos_insert_lt m0 (show istar.val < ij.val from hjgt)
                (by unfold m0 maskRemove; rw [if_pos rfl])
              rw [maskInsert_remove b.rows.mask istar histar_t] at h1
              exact h1
            -- Rearrange signs and cancel!
            change R.add
              (R.mul (ringSign R (boolPos (maskInsert b.rows.mask ij) ij))
                (R.mul (ringSign R jstar.val) (v ⟨multiDec (multiInc b.alpha j) jstar, _, ⟨maskRemove (maskInsert b.rows.mask ij) istar, _⟩⟩)))
              (R.mul (ringSign R jstar.val)
                (R.mul (ringSign R (boolPos (maskInsert m0 ij) ij)) (v ⟨multiInc α0 j, _, ⟨maskInsert m0 ij, _⟩⟩))) = R.zero
            have ha2 : natSum (multiInc α0 j) = k + 2 - 1 := by rw [natSum_multiInc, hα0]; omega
            have hm2 : boolCount (maskInsert m0 ij) = e + (k + 2) - 1 := by
              rw [boolCount_insert m0 ij hmf0, hm0]; omega
            rw [hbeq _ ha2 _ hm2, hpos_rel, ← R.mul_assoc, ← R.mul_assoc,
              ringSign_add R, ringSign_add R, ← ring_right_distrib R]
            have hexp : (boolPos (maskInsert m0 ij) ij + 1) + jstar.val =
                (jstar.val + boolPos (maskInsert m0 ij) ij) + 1 := by omega
            rw [hexp, R.add_comm, ringSign_add_succ_eq_zero R, ring_zero_mul R]
          · have hmf0 : ¬ (b0.rows.mask ij = false) := by rw [hm0j]; exact hmf
            rw [dif_neg hmf, dif_neg hmf0, ring_mul_zero R, R.zero_add]
    · -- Subcase B: maskHasLT b.rows.mask (jstar + 1) = false
      have hh0 : canonHomotopy R e f hef (k + 1) (enDiff (canonInclMat R f e) (k + 1) v) b = R.zero := by
        unfold canonHomotopy
        dsimp only
        rw [dif_pos hfp_lt, dif_neg hpre]
      rw [hh0, ring_add_zero R, enDiffSucc_canonIncl (R := R) hef (k + 1) (canonHomotopy R e f hef (k + 2) v) b]
      have hpre_f : maskHasLT b.rows.mask (jstar.val + 1) = false := by
        cases hm : maskHasLT b.rows.mask (jstar.val + 1) <;> simp_all
      rcases firstFalse_exists b.rows.mask (jstar.val + 1) (Nat.le_trans hfp_lt hef) hpre_f with
        ⟨i0, hi0lt, hi0f, hi0pre⟩
      have hi0e : i0.val < e := by omega
      let j0 : Fin e := ⟨i0.val, hi0e⟩
      have hj0v : j0.val = i0.val := rfl
      have hjstarv : jstar.val = firstPos b.alpha := rfl
      refine (finSum_congr fun j => ?_).trans (finSum_single j0 (v b))
      let ij : Fin f := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hef⟩
      by_cases hjeq : j = j0
      · subst hjeq
        have hij : (⟨j0.val, Nat.lt_of_lt_of_le j0.isLt hef⟩ : Fin f) = i0 := Fin.ext rfl
        rw [if_pos rfl]
        dsimp only
        rw [hij, dif_pos hi0f]
        have hfp' : firstPos (multiInc b.alpha j0) = j0.val := by
          apply firstPos_eq_of_spec
          · unfold multiInc; rw [if_pos rfl]; omega
          · intro x hx
            unfold multiInc
            rw [if_neg (fun h => Nat.ne_of_lt hx (congrArg Fin.val h))]
            exact hα_pre x (by omega)
        have hpre' : maskHasLT (maskInsert b.rows.mask i0) (j0.val + 1) = true := by
          rw [maskHasLT_iff _ _ (Nat.le_trans j0.isLt hef)]
          intro x hx
          unfold maskInsert
          by_cases hxi : x = i0
          · rw [if_pos hxi]
          · rw [if_neg hxi]
            exact hi0pre x (by have : x.val ≠ i0.val := fun h => hxi (Fin.ext h); change x.val < i0.val + 1 at hx; omega)
        have hα1 : 1 ≤ multiInc b.alpha j0 j0 := by unfold multiInc; rw [if_pos rfl]; omega
        rw [canonHomotopy_succ_pos hef (k + 1) v _ j0 hfp' hpre' hα1]
        have hpos : boolPos (maskInsert b.rows.mask i0) i0 = j0.val := by
          rw [boolPos_insert_self]
          exact boolPos_of_maskHasLT b.rows.mask i0 hi0pre
        rw [hpos, ← R.mul_assoc, ringSign_mul_self R, R.one_mul]
        congr 1
        exact enBasis_ext (multiDec_inc b.alpha j0) (maskRemove_insert b.rows.mask i0 hi0f)
      · rw [if_neg hjeq]
        by_cases hjlt : j.val < j0.val
        · have htrue : b.rows.mask ij = true := hi0pre ij hjlt
          rw [dif_neg (by rw [htrue]; decide)]
        · have hjgt : j0.val < j.val := by
            have hne : j.val ≠ j0.val := fun h => hjeq (Fin.ext h)
            omega
          by_cases hmf : b.rows.mask ij = false
          · rw [dif_pos hmf]
            unfold canonHomotopy
            dsimp only
            have hsum' : 1 ≤ natSum (multiInc b.alpha j) := by rw [natSum_multiInc]; omega
            rcases firstPos_spec (multiInc b.alpha j) hsum' with ⟨hfp'_lt, hα', hpre_α'⟩
            rw [dif_pos hfp'_lt]
            have hfp_ge : i0.val ≤ firstPos (multiInc b.alpha j) := by
              by_cases hlt : firstPos (multiInc b.alpha j) < i0.val
              · exfalso
                let x : Fin e := ⟨firstPos (multiInc b.alpha j), hfp'_lt⟩
                have hxne : x ≠ j := fun h => by have := congrArg Fin.val h; change firstPos (multiInc b.alpha j) = j.val at this; omega
                have h0 : multiInc b.alpha j x = 0 := by
                  unfold multiInc
                  rw [if_neg hxne]
                  exact hα_pre x (by change firstPos (multiInc b.alpha j) < firstPos b.alpha; omega)
                change 1 ≤ multiInc b.alpha j x at hα'
                omega
              · omega
            have hnotpre' : ¬ (maskHasLT (maskInsert b.rows.mask ij) (firstPos (multiInc b.alpha j) + 1) = true) := by
              intro hp
              have htrue := (maskHasLT_iff _ _ (Nat.le_trans hfp'_lt hef)).mp hp i0 (by omega)
              unfold maskInsert at htrue
              have hne : i0 ≠ ij := fun h => by have := congrArg Fin.val h; change i0.val = j.val at this; omega
              rw [if_neg hne, hi0f] at htrue
              exact Bool.noConfusion htrue
            rw [dif_neg hnotpre', ring_mul_zero R]
          · rw [dif_neg hmf]

/-! ### Section 7: Part 4 — Classical Special Cases (`e = 1` Koszul and `e = f` Determinant) -/

private theorem koszul_card (f k : Nat) (hk1 : 1 ≤ k) (_hkf : k ≤ f) :
    Nonempty (FinCard (ENBasis 1 f k) (natChoose f k)) := by
  have h1 : natChoose (1 + k - 2) (k - 1) * natChoose f (1 + k - 1) = natChoose f k := by
    have ha : 1 + k - 2 = k - 1 := by omega
    have hb : 1 + k - 1 = k := by omega
    rw [ha, hb, natChoose_self (k - 1), Nat.one_mul]
  exact ⟨h1 ▸ finCard_ENBasis 1 f k (Nat.le_refl 1) hk1⟩

private def singleMask {f : Nat} (i : Fin f) : Fin f → Bool :=
  fun x => decide (x = i)

private theorem boolCount_singleMask {f : Nat} (i : Fin f) :
    boolCount (singleMask i) = 1 := by
  unfold boolCount singleMask
  refine (natSum_congr fun x => ?_).trans (natSum_single i 1)
  by_cases hx : x = i
  · rw [if_pos hx, decide_eq_true hx, if_pos rfl]
  · rw [if_neg hx, decide_eq_false hx]; rfl

private theorem nthTrueFin_singleMask {f : Nat} (i : Fin f) :
    nthTrueFin ⟨singleMask i, boolCount_singleMask i⟩ ⟨0, Nat.zero_lt_one⟩ = i := by
  apply nthTrueFin_eq_of_mem_pos
  · change decide (i = i) = true; exact decide_eq_true rfl
  · unfold boolPos singleMask
    refine (natSum_congr fun j => ?_).trans (natSum_zero f)
    by_cases hj : j = i
    · subst hj; rw [if_neg (fun h => Nat.lt_irrefl _ h.1)]
    · rw [if_neg (fun h => by have h2 := h.2; dsimp only at h2; rw [decide_eq_false hj] at h2; exact Bool.noConfusion h2)]

private theorem singleMask_of_card_one {f : Nat} (m : Fin f → Bool) (hm : boolCount m = 1) :
    let i0 : Fin f := nthTrueFin ⟨m, hm⟩ ⟨0, Nat.zero_lt_one⟩
    m = singleMask i0 := by
  intro i0
  have hi0 : m i0 = true := (nthTrueFin_spec ⟨m, hm⟩ ⟨0, Nat.zero_lt_one⟩).1
  funext x
  unfold singleMask
  by_cases hx : x = i0
  · subst hx; rw [decide_eq_true rfl, hi0]
  · rw [decide_eq_false hx]
    cases hmx : m x with
    | false => rfl
    | true =>
      exfalso
      have hge : 2 ≤ boolCount m := by
        have hle : natSum (fun j : Fin f => if j = i0 then 1 else 0) +
            natSum (fun j : Fin f => if j = x then 1 else 0) ≤ boolCount m := by
          rw [← natSum_add]
          apply natSum_le
          intro j
          by_cases hj1 : j = i0
          · subst hj1; rw [if_pos rfl, if_neg (fun h => hx h.symm), hi0]; decide
          · by_cases hj2 : j = x
            · subst hj2; rw [if_neg hj1, if_pos rfl, hmx]; decide
            · rw [if_neg hj1, if_neg hj2]; exact Nat.zero_le _
        rw [natSum_single i0 1, natSum_single x 1] at hle
        exact hle
      omega

private theorem minorDet_e1 {R : CRing} {f : Nat} (A : Fin f → Fin 1 → R.Carrier) (i : Fin f) :
    minorDet A ⟨singleMask i, boolCount_singleMask i⟩ = A i ⟨0, Nat.zero_lt_one⟩ := by
  unfold minorDet matDet
  change R.add R.zero (R.mul (ringSign R 0) (R.mul (subMat A ⟨singleMask i, boolCount_singleMask i⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) R.one)) = _
  rw [R.zero_add]
  unfold ringSign
  rw [if_pos rfl, R.one_mul, ring_mul_one R]
  unfold subMat
  rw [nthTrueFin_singleMask i]

private theorem koszul_minorIdeal_iff {R : CRing} {f : Nat} (A : Fin f → Fin 1 → R.Carrier)
    (x : R.Carrier) :
    InMinorIdeal A x ↔
    ∃ c : Fin f → R.Carrier, x = finSum (fun i : Fin f => R.mul (c i) (A i ⟨0, Nat.zero_lt_one⟩)) := by
  have hbridge : ∀ coeff : (Fin f → Bool) → R.Carrier,
      listSum (enumMasks f 1) (fun m => R.mul (coeff m) (maskMinorOrZero A m)) =
      finSum (fun i : Fin f => R.mul (coeff (singleMask i)) (A i ⟨0, Nat.zero_lt_one⟩)) := by
    intro coeff
    have hL' : listSum (enumMasks f 1) (fun m => R.mul (coeff m) (maskMinorOrZero A m)) =
        listSum (enumMasks f 1) (fun m =>
          finSum (fun i : Fin f => if maskAllEq m (singleMask i) = true then
            R.mul (coeff (singleMask i)) (A i ⟨0, Nat.zero_lt_one⟩) else R.zero)) := by
      apply listSum_congr
      intro m hm
      have hcnt : boolCount m = 1 := (enumMasks_mem_iff f 1 m).mp hm
      let i0 : Fin f := nthTrueFin ⟨m, hcnt⟩ ⟨0, Nat.zero_lt_one⟩
      have hmeq : m = singleMask i0 := singleMask_of_card_one m hcnt
      have hfin : finSum (fun i : Fin f => if maskAllEq m (singleMask i) = true then
            R.mul (coeff (singleMask i)) (A i ⟨0, Nat.zero_lt_one⟩) else R.zero) =
          R.mul (coeff (singleMask i0)) (A i0 ⟨0, Nat.zero_lt_one⟩) := by
        refine (finSum_congr fun i => ?_).trans (finSum_single i0 _)
        by_cases hi : i = i0
        · subst hi; rw [if_pos ((maskAllEq_iff m _).mpr hmeq), if_pos rfl]
        · have hne : m ≠ singleMask i := by
            intro heq
            have h1 : singleMask i0 i = true := by
              rw [← hmeq, heq]; unfold singleMask; exact decide_eq_true rfl
            unfold singleMask at h1
            exact hi (of_decide_eq_true h1)
          rw [if_neg (fun h => hne ((maskAllEq_iff m _).mp h)), if_neg hi]
      rw [hfin]
      unfold maskMinorOrZero
      rw [dif_pos hcnt]
      have hS : (⟨m, hcnt⟩ : SubMask f 1) = ⟨singleMask i0, boolCount_singleMask i0⟩ := subMask_ext hmeq
      rw [hS, minorDet_e1 A i0, hmeq]
    rw [hL', listSum_finSum]
    apply finSum_congr
    intro i
    have hmem : singleMask i ∈ enumMasks f 1 :=
      (enumMasks_mem_iff f 1 _).mpr (boolCount_singleMask i)
    rw [listSum_single (enumMasks_nodup f 1) hmem]
    · rw [if_pos ((maskAllEq_iff _ _).mpr rfl)]
    · intro m _ hne
      rw [if_neg (fun h => hne ((maskAllEq_iff m _).mp h))]
  constructor
  · rintro ⟨coeff, hcoeff⟩
    exact ⟨fun i => coeff (singleMask i), hcoeff.trans (hbridge coeff)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun m => if h : boolCount m = 1 then c (nthTrueFin ⟨m, h⟩ ⟨0, Nat.zero_lt_one⟩) else R.zero, ?_⟩
    rw [hbridge, hc]
    apply finSum_congr
    intro i
    rw [dif_pos (boolCount_singleMask i), nthTrueFin_singleMask i]

private theorem det_case_card (e : Nat) (he : 1 ≤ e) :
    Nonempty (FinCard (ENBasis e e 1) 1) := by
  have h1 : natChoose (e + 1 - 2) (1 - 1) * natChoose e (e + 1 - 1) = 1 := by
    have hb : e + 1 - 1 = e := Nat.add_sub_cancel e 1
    rw [hb, natChoose_self e, Nat.mul_one]
    change natChoose (e + 1 - 2) 0 = 1
    cases (e + 1 - 2) <;> rfl
  exact ⟨cast (congrArg (FinCard (ENBasis e e 1)) h1) (finCard_ENBasis e e 1 he (Nat.le_refl 1))⟩

private theorem det_case_diff1 {R : CRing} {e : Nat} (A : Fin e → Fin e → R.Carrier) :
    enDiff A 0 (fun _ => R.one) PUnit.unit = matDet A := by
  unfold enDiff enDiff1
  dsimp only
  let allTrue : Fin e → Bool := fun _ => true
  have hall : boolCount allTrue = e := natSum_ones e
  have hmem : allTrue ∈ enumMasks e e := (enumMasks_mem_iff e e allTrue).mpr hall
  rw [listSum_single (enumMasks_nodup e e) hmem]
  · rw [dif_pos hall, R.one_mul]
    unfold minorDet
    have hsub : subMat A ⟨allTrue, hall⟩ = A := by
      funext r c
      unfold subMat
      have hr : nthTrueFin ⟨allTrue, hall⟩ r = r := by
        apply nthTrueFin_eq_of_mem_pos
        · rfl
        · exact boolPos_of_maskHasLT allTrue r (fun _ _ => rfl)
      rw [hr]
    rw [hsub]
  · intro m hm hne
    exfalso
    have hcnt : boolCount m = e := (enumMasks_mem_iff e e m).mp hm
    apply hne
    funext i
    cases hmi : m i with
    | true => rfl
    | false =>
      have hlt : boolCount m + 1 ≤ e := by
        have hle : boolCount m + natSum (fun x : Fin e => if x = i then 1 else 0) ≤
            natSum (n := e) (fun _ => 1) := by
          unfold boolCount
          rw [← natSum_add]
          apply natSum_le
          intro x
          by_cases hx : x = i
          · subst hx; rw [hmi, if_pos rfl]; decide
          · rw [if_neg hx, Nat.add_zero]; cases m x <;> decide
        rw [natSum_single i 1, natSum_ones e] at hle
        exact hle
      omega

end MO509755Proof

/-- Complete constructive proof of MathOverflow 509755 (Eagon–Northcott complex for `e ≤ f`). -/
theorem OMA.solution : type_of% @OMA.S_mo_509755.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Chain complex (d² = 0), R-linearity, and im(d_1) = I_e(A)
    intro R e f he hef A
    exact ⟨fun k v => MO509755Proof.enDiff_comp_zero he hef A k v,
      fun k r u v => MO509755Proof.enDiff_linear A k r u v,
      fun x => MO509755Proof.enDiff1_im_iff A x⟩
  · -- Part 2: Exact ranks, finite length f - e + 1, and Euler characteristic = 0
    intro e f he hef
    exact ⟨fun k hk1 _ => ⟨MO509755Proof.finCard_ENBasis e f k he hk1⟩,
      fun k hk b => MO509755Proof.enBasis_empty_gt e f k he hef hk b,
      MO509755Proof.enEuler_eq_zero e f he hef⟩
  · -- Part 3: Acyclicity (explicit contracting homotopy) for canonInclMat R f e
    intro R e f he hef
    exact ⟨⟨MO509755Proof.canonHomotopy R e f hef,
      fun v => MO509755Proof.canonHomotopy_zero R e f hef v,
      fun k v => MO509755Proof.canonHomotopy_succ R e f hef k v⟩,
      MO509755Proof.inMinorIdeal_canonIncl R e f he hef⟩
  · -- Part 4a: e = 1 (Koszul complex)
    intro R f _hf A
    exact ⟨fun k hk1 hkf => MO509755Proof.koszul_card f k hk1 hkf,
      fun x => MO509755Proof.koszul_minorIdeal_iff A x⟩
  · -- Part 4b: e = f (determinantal hypersurface)
    intro R e he A
    exact ⟨MO509755Proof.det_case_card e he,
      fun k hk b => MO509755Proof.enBasis_empty_gt e e k he (Nat.le_refl e) (by omega) b,
      MO509755Proof.det_case_diff1 A⟩
  · -- Part 5: Exact finite K_0 formula for any Eagon–Northcott resolution
    intro K e f _he _hef O_D EN res
    have hlen : f - e + 2 = (f - e + 1) + 1 := by omega
    rw [hlen]
    exact MO509755Proof.k0_finite_exact_res K (f - e + 1) O_D EN res
