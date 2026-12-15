import OMAStatements.S_mo_358938

/-!
# Proof of `mo-358938` (Shklyarov's Euler Class in the Geometric Setting)

Purely constructive (`[propext, Quot.sound]`), 0 custom structures, single leaf import via
`OMAStatements.S_mo_358938`.
-/

namespace OMA.P_mo_358938

open OMA.S_mo_358938

/-! ### 1. Elementary `AddCommGroup`, `Ring`, `CommRing`, and `sumNat` helpers -/

private lemma map_zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f (0 + 0) = f 0 + f 0 := hf 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => t + -f 0) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private lemma map_neg_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h : f (-x) + f x = 0 := by
    rw [← hf (-x) x, neg_add_cancel, map_zero_of_add hf]
  have h2 := congrArg (fun t => t + -f x) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

private lemma map_sub_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, map_neg_of_add hf]

private lemma neg_zero_g {G : Type} [AddCommGroup G] : -(0 : G) = 0 := by
  have h := neg_add_cancel (0 : G)
  rw [add_zero] at h
  exact h

private lemma neg_neg_g {G : Type} [AddCommGroup G] (x : G) : -(-x) = x := by
  have h := neg_add_cancel (-x)
  have h2 := congrArg (fun t => t + x) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma neg_add_g {G : Type} [AddCommGroup G] (x y : G) : -(x + y) = -x + -y := by
  have h : (-x + -y) + (x + y) = 0 := by
    rw [add_assoc, ← add_assoc (-y) x y, add_comm (-y) x, add_assoc x (-y) y,
      neg_add_cancel, add_zero, neg_add_cancel]
  have h2 := congrArg (fun t => t + -(x + y)) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2.symm

private lemma eq_of_sub_eq_zero {G : Type} [AddCommGroup G] {x y : G} (h : x - y = 0) : x = y := by
  rw [sub_eq_add_neg] at h
  have h2 := congrArg (fun t => t + y) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma zero_mul_r {A : Type} [Ring A] (a : A) : (0 : A) * a = 0 :=
  map_zero_of_add (f := fun x => x * a) (fun x y => add_mul x y a)

private lemma mul_zero_r {A : Type} [Ring A] (a : A) : a * (0 : A) = 0 :=
  map_zero_of_add (f := fun y => a * y) (fun x y => mul_add a x y)

private lemma neg_mul_r {A : Type} [Ring A] (a b : A) : (-a) * b = -(a * b) :=
  map_neg_of_add (f := fun x => x * b) (fun x y => add_mul x y b) a

private lemma mul_neg_r {A : Type} [Ring A] (a b : A) : a * (-b) = -(a * b) :=
  map_neg_of_add (f := fun y => a * y) (fun x y => mul_add a x y) b

private lemma sumNat_congr {G : Type} [AddCommGroup G] (m : Nat) (f g : Nat → G)
    (h : ∀ i, i < m → f i = g i) : sumNat m f = sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumNat m f + f m = sumNat m g + g m
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private lemma sumNat_zero {G : Type} [AddCommGroup G] (m : Nat) (f : Nat → G)
    (h : ∀ i, i < m → f i = 0) : sumNat m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumNat m f + f m = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), add_zero]

private lemma sumNat_add {G : Type} [AddCommGroup G] (m : Nat) (f g : Nat → G) :
    sumNat m (fun i => f i + g i) = sumNat m f + sumNat m g := by
  induction m with
  | zero => exact (add_zero 0).symm
  | succ m ih =>
    change sumNat m (fun i => f i + g i) + (f m + g m) = (sumNat m f + f m) + (sumNat m g + g m)
    rw [ih, add_assoc (sumNat m f), ← add_assoc (sumNat m g), add_comm (sumNat m g) (f m),
      add_assoc (f m), ← add_assoc (sumNat m f)]

private lemma sumNat_split {G : Type} [AddCommGroup G] (r s : Nat) (f : Nat → G) :
    sumNat (r + s) f = sumNat r f + sumNat s (fun j => f (r + j)) := by
  induction s with
  | zero =>
    change sumNat r f = sumNat r f + 0
    exact (add_zero _).symm
  | succ s ih =>
    change sumNat (r + s) f + f (r + s) = sumNat r f + (sumNat s (fun j => f (r + j)) + f (r + s))
    rw [ih, add_assoc]

private lemma sumNat_succ_head {G : Type} [AddCommGroup G] (m : Nat) (f : Nat → G) :
    sumNat (m + 1) f = f 0 + sumNat m (fun i => f (i + 1)) := by
  have h := sumNat_split 1 m f
  rw [Nat.add_comm 1 m] at h
  rw [h]
  change (0 + f 0) + sumNat m (fun j => f (1 + j)) = f 0 + sumNat m (fun i => f (i + 1))
  rw [zero_add]
  congr 1
  exact sumNat_congr m _ _ (fun j _ => by rw [Nat.add_comm 1 j])

private lemma sumNat_comm {G : Type} [AddCommGroup G] (r s : Nat) (f : Nat → Nat → G) :
    sumNat r (fun i => sumNat s (fun j => f i j)) =
      sumNat s (fun j => sumNat r (fun i => f i j)) := by
  induction r with
  | zero =>
    exact (sumNat_zero s (fun _ => 0) (fun _ _ => rfl)).symm
  | succ r ih =>
    change sumNat r (fun i => sumNat s (fun j => f i j)) + sumNat s (fun j => f r j) =
      sumNat s (fun j => sumNat r (fun i => f i j) + f r j)
    rw [ih, sumNat_add]

private lemma sumNat_mul_left {A : Type} [Ring A] (c : A) (m : Nat) (f : Nat → A) :
    c * sumNat m f = sumNat m (fun i => c * f i) := by
  induction m with
  | zero => exact mul_zero_r c
  | succ m ih =>
    change c * (sumNat m f + f m) = sumNat m (fun i => c * f i) + c * f m
    rw [mul_add, ih]

private lemma sumNat_mul_right {A : Type} [Ring A] (m : Nat) (f : Nat → A) (c : A) :
    sumNat m f * c = sumNat m (fun i => f i * c) := by
  induction m with
  | zero => exact zero_mul_r c
  | succ m ih =>
    change (sumNat m f + f m) * c = sumNat m (fun i => f i * c) + f m * c
    rw [add_mul, ih]

private lemma sumNat_rev {G : Type} [AddCommGroup G] (m : Nat) (f : Nat → G) :
    sumNat (m + 1) f = sumNat (m + 1) (fun i => f (m - i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumNat_succ_head (m + 1) (fun i => f (m + 1 - i))]
    change sumNat (m + 1) f + f (m + 1) = f (m + 1) + sumNat (m + 1) (fun i => f (m + 1 - (i + 1)))
    rw [add_comm (f (m + 1)), ih]
    congr 1
    exact sumNat_congr (m + 1) _ _ (fun i _ => by rw [Nat.succ_sub_succ])

private lemma sumNat_tri_assoc {G : Type} [AddCommGroup G] (m : Nat) (F : Nat → Nat → Nat → G) :
    sumNat (m + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i) (m - k))) =
      sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun j => F i j (m - i - j))) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    change sumNat (m + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i) (m + 1 - k))) +
        sumNat (m + 2) (fun i => F i (m + 1 - i) (m + 1 - (m + 1))) =
      sumNat (m + 2) (fun i => sumNat (m + 1 - i + 1) (fun j => F i j (m + 1 - i - j)))
    rw [Nat.sub_self]
    have h1 : sumNat (m + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i) (m + 1 - k))) =
        sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun j => F i j (m - i - j + 1))) := by
      have hcongr : sumNat (m + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i) (m + 1 - k))) =
          sumNat (m + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i) (m - k + 1))) := by
        apply sumNat_congr (m + 1)
        intro k hk
        have hsub : m + 1 - k = m - k + 1 := by omega
        rw [hsub]
      rw [hcongr]
      exact ih (fun i j t => F i j (t + 1))
    rw [h1]
    change sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun j => F i j (m - i - j + 1))) +
        (sumNat (m + 1) (fun i => F i (m + 1 - i) 0) + F (m + 1) (m + 1 - (m + 1)) 0) =
      sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun j => F i j (m + 1 - i - j))) +
        sumNat (m + 1 - (m + 1) + 1) (fun j => F (m + 1) j (m + 1 - (m + 1) - j))
    rw [← add_assoc, ← sumNat_add]
    congr 1
    · apply sumNat_congr (m + 1)
      intro i hi
      have hlen : m + 1 - i = m - i + 1 := by omega
      rw [hlen]
      change sumNat (m - i + 1) (fun j => F i j (m - i - j + 1)) + F i (m - i + 1) 0 =
        sumNat (m - i + 1) (fun j => F i j (m - i + 1 - j)) + F i (m - i + 1) (m - i + 1 - (m - i + 1))
      rw [Nat.sub_self]
      congr 1
      apply sumNat_congr (m - i + 1)
      intro j hj
      have hs : m - i - j + 1 = m - i + 1 - j := by omega
      rw [hs]
    · have hz : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
      rw [hz]
      change F (m + 1) 0 0 = 0 + F (m + 1) 0 0
      exact (zero_add _).symm

/-! ### 2. Part (1): `HH_0(A) = A / [A, A]`, universal trace, Morita invariance & additivity -/

private lemma commSum_append {A : Type} [Ring A] (cs1 cs2 : List (A × A)) :
    commSum (cs1 ++ cs2) = commSum cs1 + commSum cs2 := by
  induction cs1 with
  | nil => exact (zero_add _).symm
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    change (x * y - y * x) + commSum (ps ++ cs2) = ((x * y - y * x) + commSum ps) + commSum cs2
    rw [ih, add_assoc]

private lemma commSum_neg {A : Type} [Ring A] (cs : List (A × A)) :
    -(commSum cs) = commSum (cs.map (fun p => (p.2, p.1))) := by
  induction cs with
  | nil => exact neg_zero_g
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    change -((x * y - y * x) + commSum ps) = (y * x - x * y) + commSum (ps.map (fun q => (q.2, q.1)))
    rw [neg_add_g, ih, sub_eq_add_neg, neg_add_g, neg_neg_g, add_comm (-(x * y)) (y * x), ← sub_eq_add_neg]

private lemma hh0Rel_sumNat {A : Type} [Ring A] (m : Nat) (f g : Nat → A)
    (h : ∀ i, i < m → HH0Rel A (f i) (g i)) :
    HH0Rel A (sumNat m f) (sumNat m g) := by
  induction m with
  | zero =>
    refine ⟨[], ?_⟩
    change (0 : A) - 0 = 0
    rw [sub_eq_add_neg, neg_zero_g, add_zero]
  | succ m ih =>
    rcases ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) with ⟨cs1, hcs1⟩
    rcases h m (Nat.lt_succ_self m) with ⟨cs2, hcs2⟩
    refine ⟨cs1 ++ cs2, ?_⟩
    change (sumNat m f + f m) - (sumNat m g + g m) = commSum (cs1 ++ cs2)
    rw [commSum_append, ← hcs1, ← hcs2, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_g]
    rw [add_assoc (sumNat m f), ← add_assoc (f m), add_comm (f m) (-sumNat m g),
      add_assoc (-sumNat m g), ← add_assoc (sumNat m f)]

private lemma part1 (A : Type) [Ring A] :
    ∃ (hhAdd : HH0 A → HH0 A → HH0 A) (hhZero : HH0 A) (hhNeg : HH0 A → HH0 A),
      (∀ x y z, hhAdd (hhAdd x y) z = hhAdd x (hhAdd y z)) ∧
      (∀ x y, hhAdd x y = hhAdd y x) ∧
      (∀ x, hhAdd hhZero x = x ∧ hhAdd (hhNeg x) x = hhZero) ∧
      (∀ a b : A, hh0Mk (a * b) = hh0Mk (b * a)) ∧
      (∀ (G : Type) [AddCommGroup G] (τ : A → G),
        (∀ x y, τ (x + y) = τ x + τ y) →
        (∀ x y, τ (x * y) = τ (y * x)) →
        ∃ τBar : HH0 A → G,
          (∀ a, τBar (hh0Mk a) = τ a) ∧
          (∀ ψ : HH0 A → G, (∀ a, ψ (hh0Mk a) = τ a) → ∀ q, ψ q = τBar q)) ∧
      (∀ (r s : Nat) (U V : Nat → Nat → A),
        eulerClassMat r (matMul s U V) = eulerClassMat s (matMul r V U)) ∧
      (∀ (r s : Nat) (P Q : Nat → Nat → A),
        eulerClassMat (r + s) (matBlockDiag r P Q) =
          hhAdd (eulerClassMat r P) (eulerClassMat s Q)) := by
  let addRight : A → HH0 A → HH0 A := fun a =>
    Quot.lift (fun b => hh0Mk (a + b)) (by
      intro b1 b2 ⟨cs, hcs⟩
      apply Quot.sound
      refine ⟨cs, ?_⟩
      rw [sub_eq_add_neg, neg_add_g, add_comm a b1, add_assoc b1 a, ← add_assoc a (-a),
        add_neg_cancel, zero_add, ← sub_eq_add_neg, hcs])
  let hhAdd : HH0 A → HH0 A → HH0 A :=
    Quot.lift addRight (by
      intro a1 a2 ⟨cs, hcs⟩
      funext q
      induction q using Quot.ind with
      | _ b =>
        apply Quot.sound
        refine ⟨cs, ?_⟩
        rw [sub_eq_add_neg, neg_add_g, add_assoc a1 b, ← add_assoc b (-a2),
          add_comm b (-a2), add_assoc (-a2) b, add_neg_cancel, add_zero, ← sub_eq_add_neg, hcs])
  let hhZero : HH0 A := hh0Mk 0
  let hhNeg : HH0 A → HH0 A :=
    Quot.lift (fun a => hh0Mk (-a)) (by
      intro a1 a2 ⟨cs, hcs⟩
      apply Quot.sound
      refine ⟨cs.map (fun p => (p.2, p.1)), ?_⟩
      rw [← commSum_neg, ← hcs, sub_eq_add_neg, sub_eq_add_neg, neg_add_g])
  refine ⟨hhAdd, hhZero, hhNeg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c => exact congrArg hh0Mk (add_assoc a b c)
  · intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact congrArg hh0Mk (add_comm a b)
  · intro x
    constructor
    · induction x using Quot.ind with
      | _ a => exact congrArg hh0Mk (zero_add a)
    · induction x using Quot.ind with
      | _ a => exact congrArg hh0Mk (neg_add_cancel a)
  · intro a b
    apply Quot.sound
    refine ⟨[(a, b)], ?_⟩
    change a * b - b * a = (a * b - b * a) + 0
    exact (add_zero _).symm
  · intro G _ τ hτAdd hτComm
    have hComm0 : ∀ cs : List (A × A), τ (commSum cs) = 0 := by
      intro cs
      induction cs with
      | nil => exact map_zero_of_add hτAdd
      | cons p ps ih =>
        rcases p with ⟨x, y⟩
        change τ ((x * y - y * x) + commSum ps) = 0
        rw [hτAdd, ih, add_zero, map_sub_of_add hτAdd, hτComm x y, sub_eq_add_neg, add_neg_cancel]
    let τBar : HH0 A → G :=
      Quot.lift τ (by
        intro a b ⟨cs, hcs⟩
        apply eq_of_sub_eq_zero
        rw [← map_sub_of_add hτAdd, hcs, hComm0 cs])
    refine ⟨τBar, fun _ => rfl, ?_⟩
    intro ψ hψ q
    induction q using Quot.ind with
    | _ a => exact hψ a
  · intro r s U V
    unfold eulerClassMat matMul
    rw [sumNat_comm s r (fun j i => V j i * U i j)]
    apply Quot.sound
    apply hh0Rel_sumNat r
    intro i _
    apply hh0Rel_sumNat s
    intro j _
    refine ⟨[(U i j, V j i)], ?_⟩
    change U i j * V j i - V j i * U i j = (U i j * V j i - V j i * U i j) + 0
    exact (add_zero _).symm
  · intro r s P Q
    unfold eulerClassMat matBlockDiag
    rw [sumNat_split r s]
    change hh0Mk (sumNat r (fun i => if i < r ∧ i < r then P i i else if r ≤ i ∧ r ≤ i then Q (i - r) (i - r) else 0) +
      sumNat s (fun j => if r + j < r ∧ r + j < r then P (r + j) (r + j) else if r ≤ r + j ∧ r ≤ r + j then Q (r + j - r) (r + j - r) else 0)) =
      hh0Mk (sumNat r (fun i => P i i) + sumNat s (fun j => Q j j))
    congr 1
    congr 1
    · apply sumNat_congr r
      intro i hi
      simp only [hi, and_self, ↓reduceIte]
    · apply sumNat_congr s
      intro j _
      have h1 : ¬(r + j < r) := by omega
      have h2 : r ≤ r + j := Nat.le_add_right r j
      have h3 : r + j - r = j := Nat.add_sub_cancel_left r j
      simp only [h1, and_self, ↓reduceIte, h2, h3]

/-! ### 3. Part (2): Truncated Hodge ring `TruncPoly R n` & Mukai involution -/

private lemma truncPow_vanish {R : Type} [CommRing R] {n : Nat}
    (x : TruncPoly R n) (hx : x ⟨0, Nat.zero_lt_succ n⟩ = 0) (m : Nat) :
    ∀ p : Fin (n + 1), p.1 < m → truncPow x m p = 0 := by
  induction m with
  | zero => intro p hp; exact absurd hp (Nat.not_lt_zero p.1)
  | succ m ih =>
    intro p hp
    change sumNat (p.1 + 1) (fun i =>
      if hi : i ≤ p.1 then
        truncPow x m ⟨i, Nat.lt_of_le_of_lt hi p.2⟩ *
          x ⟨p.1 - i, Nat.lt_of_le_of_lt (Nat.sub_le p.1 i) p.2⟩
      else 0) = 0
    apply sumNat_zero (p.1 + 1)
    intro i hi
    have hle : i ≤ p.1 := Nat.lt_succ_iff.mp hi
    simp only [hle, ↓reduceDIte]
    by_cases heq : i = p.1
    · have hsub : p.1 - i = 0 := by omega
      have hfin : (⟨p.1 - i, Nat.lt_of_le_of_lt (Nat.sub_le p.1 i) p.2⟩ : Fin (n + 1)) =
          ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hsub
      rw [hfin, hx, mul_zero_r]
    · have hlt : i < m := by omega
      rw [ih ⟨i, Nat.lt_of_le_of_lt hle p.2⟩ hlt, zero_mul_r]

private lemma truncMul_assoc {R : Type} [CommRing R] {n : Nat} (a b c : TruncPoly R n) :
    truncMul (truncMul a b) c = truncMul a (truncMul b c) := by
  funext p
  unfold truncMul
  let F : Nat → Nat → Nat → R := fun i j t =>
    if hi : i ≤ p.1 then
      if hj : j ≤ p.1 then
        if ht : t ≤ p.1 then
          a ⟨i, Nat.lt_of_le_of_lt hi p.2⟩ *
            (b ⟨j, Nat.lt_of_le_of_lt hj p.2⟩ * c ⟨t, Nat.lt_of_le_of_lt ht p.2⟩)
        else 0
      else 0
    else 0
  have hL : sumNat (p.1 + 1) (fun k =>
      if hk : k ≤ p.1 then
        sumNat (k + 1) (fun i =>
          if hi : i ≤ k then
            a ⟨i, Nat.lt_of_le_of_lt hi (Nat.lt_of_le_of_lt hk p.2)⟩ *
              b ⟨k - i, Nat.lt_of_le_of_lt (Nat.sub_le k i) (Nat.lt_of_le_of_lt hk p.2)⟩
          else 0) * c ⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le p.1 k) p.2⟩
      else 0) =
      sumNat (p.1 + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i) (p.1 - k))) := by
    apply sumNat_congr (p.1 + 1)
    intro k hk
    have hkle : k ≤ p.1 := Nat.lt_succ_iff.mp hk
    simp only [hkle, ↓reduceDIte]
    rw [sumNat_mul_right]
    apply sumNat_congr (k + 1)
    intro i hi
    have hile : i ≤ k := Nat.lt_succ_iff.mp hi
    have hip : i ≤ p.1 := Nat.le_trans hile hkle
    have hkip : k - i ≤ p.1 := Nat.le_trans (Nat.sub_le k i) hkle
    have hpkp : p.1 - k ≤ p.1 := Nat.sub_le p.1 k
    simp only [hile, ↓reduceDIte, F, hip, hkip, hpkp, mul_assoc]
  have hR : sumNat (p.1 + 1) (fun i =>
      if hi : i ≤ p.1 then
        a ⟨i, Nat.lt_of_le_of_lt hi p.2⟩ *
          sumNat (p.1 - i + 1) (fun j =>
            if hj : j ≤ p.1 - i then
              b ⟨j, Nat.lt_of_le_of_lt hj (Nat.lt_of_le_of_lt (Nat.sub_le p.1 i) p.2)⟩ *
                c ⟨p.1 - i - j, Nat.lt_of_le_of_lt (Nat.sub_le (p.1 - i) j)
                  (Nat.lt_of_le_of_lt (Nat.sub_le p.1 i) p.2)⟩
            else 0)
      else 0) =
      sumNat (p.1 + 1) (fun i => sumNat (p.1 - i + 1) (fun j => F i j (p.1 - i - j))) := by
    apply sumNat_congr (p.1 + 1)
    intro i hi
    have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
    simp only [hip, ↓reduceDIte]
    rw [sumNat_mul_left]
    apply sumNat_congr (p.1 - i + 1)
    intro j hj
    have hjle : j ≤ p.1 - i := Nat.lt_succ_iff.mp hj
    have hjp : j ≤ p.1 := Nat.le_trans hjle (Nat.sub_le p.1 i)
    have htp : p.1 - i - j ≤ p.1 := Nat.le_trans (Nat.sub_le (p.1 - i) j) (Nat.sub_le p.1 i)
    simp only [hjle, ↓reduceDIte, F, hip, hjp, htp]
  rw [hL, hR]
  exact sumNat_tri_assoc p.1 F

private lemma truncMul_comm {R : Type} [CommRing R] {n : Nat} (a b : TruncPoly R n) :
    truncMul a b = truncMul b a := by
  funext p
  unfold truncMul
  rw [sumNat_rev p.1]
  apply sumNat_congr (p.1 + 1)
  intro i hi
  have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
  have hsub : p.1 - i ≤ p.1 := Nat.sub_le p.1 i
  have hsub2 : p.1 - (p.1 - i) = i := Nat.sub_sub_self hip
  simp only [hip, hsub, ↓reduceDIte]
  rw [mul_comm]
  congr 2
  exact Fin.ext hsub2

private lemma truncMul_one_left {R : Type} [CommRing R] {n : Nat} (a : TruncPoly R n) :
    truncMul truncOne a = a := by
  funext p
  unfold truncMul truncOne
  rw [sumNat_succ_head]
  have h0 : (0 : Nat) ≤ p.1 := Nat.zero_le p.1
  have hrest : sumNat p.1 (fun i =>
      if hi : i + 1 ≤ p.1 then
        (if (i + 1) = 0 then (1 : R) else 0) *
          a ⟨p.1 - (i + 1), Nat.lt_of_le_of_lt (Nat.sub_le p.1 (i + 1)) p.2⟩
      else 0) = 0 := by
    apply sumNat_zero p.1
    intro i hi
    have hle : i + 1 ≤ p.1 := hi
    simp only [hle, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte, zero_mul_r]
  rw [hrest, add_zero]
  simp only [h0, ↓reduceDIte, ↓reduceIte, one_mul, Nat.sub_zero]

private lemma truncMul_add_right {R : Type} [CommRing R] {n : Nat} (a b c : TruncPoly R n) :
    truncMul a (truncAdd b c) = truncAdd (truncMul a b) (truncMul a c) := by
  funext p
  unfold truncMul truncAdd
  rw [← sumNat_add]
  apply sumNat_congr (p.1 + 1)
  intro i hi
  have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
  simp only [hip, ↓reduceDIte, mul_add]

private lemma part2 (R : Type) [CommRing R] (n : Nat) :
    (∀ a b c : TruncPoly R n, truncMul (truncMul a b) c = truncMul a (truncMul b c)) ∧
    (∀ a b : TruncPoly R n, truncMul a b = truncMul b a) ∧
    (∀ a : TruncPoly R n, truncMul truncOne a = a) ∧
    (∀ a b c : TruncPoly R n, truncMul a (truncAdd b c) = truncAdd (truncMul a b) (truncMul a c)) ∧
    (truncPow (R := R) (n := n) hClass (n + 1) = truncZero) ∧
    (∀ a : TruncPoly R n, mukaiDual (mukaiDual a) = a) ∧
    (∀ a b : TruncPoly R n, mukaiDual (truncMul a b) = truncMul (mukaiDual a) (mukaiDual b)) := by
  refine ⟨truncMul_assoc, truncMul_comm, truncMul_one_left, truncMul_add_right, ?_, ?_, ?_⟩
  · funext p
    exact truncPow_vanish (R := R) (n := n) hClass (by rfl) (n + 1) p p.2
  · intro a
    funext p
    unfold mukaiDual
    split
    · rfl
    · exact neg_neg_g (a p)
  · intro a b
    funext p
    unfold mukaiDual truncMul
    have hSign : ∀ (k : Nat) (x : R), (if k % 2 = 0 then x else -x) =
        (if k % 2 = 0 then (1 : R) else -1) * x := by
      intro k x
      split
      · exact (one_mul x).symm
      · rw [neg_mul_r, one_mul]
    rw [hSign p.1, sumNat_mul_left]
    apply sumNat_congr (p.1 + 1)
    intro i hi
    have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
    simp only [hip, ↓reduceDIte]
    rw [hSign i, hSign (p.1 - i)]
    rw [← mul_assoc ((if i % 2 = 0 then (1 : R) else -1) * a _),
      mul_assoc (if i % 2 = 0 then (1 : R) else -1),
      mul_comm (a _) (if (p.1 - i) % 2 = 0 then (1 : R) else -1),
      ← mul_assoc (if i % 2 = 0 then (1 : R) else -1), mul_assoc]
    congr 1
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : (p.1 - i) % 2 = 0
    · have hp : p.1 % 2 = 0 := by omega
      simp only [h1, h2, hp, ↓reduceIte, one_mul]
    · have hp : ¬(p.1 % 2 = 0) := by omega
      simp only [h1, h2, hp, ↓reduceIte, one_mul]
    · have hp : ¬(p.1 % 2 = 0) := by omega
      simp only [h1, h2, hp, ↓reduceIte, mul_one]
    · have hp : p.1 % 2 = 0 := by omega
      simp only [h1, h2, hp, ↓reduceIte, neg_mul_r, mul_neg_r, one_mul, neg_neg_g]

/-! ### 4. Part (3): Explicit Euler class `ch(𝒪_{ℙ^n}(k))` & Koszul relation -/

private lemma natCastR_add (R : Type) [CommRing R] (a b : Nat) :
    natCastR R (a + b) = natCastR R a + natCastR R b := by
  induction b with
  | zero => exact (add_zero _).symm
  | succ b ih =>
    change natCastR R (a + b) + 1 = natCastR R a + (natCastR R b + 1)
    rw [ih, add_assoc]

private lemma natCastR_mul (R : Type) [CommRing R] (a b : Nat) :
    natCastR R (a * b) = natCastR R a * natCastR R b := by
  induction b with
  | zero => exact (mul_zero_r _).symm
  | succ b ih =>
    rw [Nat.mul_succ, natCastR_add, ih]
    change natCastR R a * natCastR R b + natCastR R a = natCastR R a * (natCastR R b + 1)
    rw [mul_add, mul_one]

private lemma chooseNat_mul_fact (p i : Nat) (hi : i ≤ p) :
    chooseNat p i * (factNat i * factNat (p - i)) = factNat p := by
  induction p generalizing i with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    rw [hi0]; rfl
  | succ p ih =>
    cases i with
    | zero =>
      simp only [chooseNat, factNat, Nat.sub_zero, Nat.one_mul]
    | succ i =>
      by_cases hlt : i + 1 ≤ p
      · have h1 := ih i (Nat.le_of_succ_le hlt)
        have h2 := ih (i + 1) hlt
        have hsub : p - i = (p - (i + 1)) + 1 := by omega
        calc chooseNat (p + 1) (i + 1) * (factNat (i + 1) * factNat (p + 1 - (i + 1)))
            = (chooseNat p i + chooseNat p (i + 1)) * (factNat (i + 1) * factNat (p - i)) := by
                rw [chooseNat, Nat.succ_sub_succ]
          _ = chooseNat p i * (factNat (i + 1) * factNat (p - i)) +
              chooseNat p (i + 1) * (factNat (i + 1) * factNat (p - i)) := Nat.add_mul _ _ _
          _ = (i + 1) * (chooseNat p i * (factNat i * factNat (p - i))) +
              (p - i) * (chooseNat p (i + 1) * (factNat (i + 1) * factNat (p - (i + 1)))) := by
                congr 1
                · change chooseNat p i * (((i + 1) * factNat i) * factNat (p - i)) =
                    (i + 1) * (chooseNat p i * (factNat i * factNat (p - i)))
                  rw [Nat.mul_assoc (i + 1), Nat.mul_left_comm (chooseNat p i) (i + 1)]
                · rw [hsub]
                  change chooseNat p (i + 1) * (factNat (i + 1) * ((p - (i + 1) + 1) * factNat (p - (i + 1)))) =
                    (p - (i + 1) + 1) * (chooseNat p (i + 1) * (factNat (i + 1) * factNat (p - (i + 1))))
                  rw [Nat.mul_left_comm (factNat (i + 1)) (p - (i + 1) + 1),
                    Nat.mul_left_comm (chooseNat p (i + 1)) (p - (i + 1) + 1)]
          _ = (i + 1) * factNat p + (p - i) * factNat p := by rw [h1, h2]
          _ = ((i + 1) + (p - i)) * factNat p := (Nat.add_mul _ _ _).symm
          _ = (p + 1) * factNat p := by congr 1; omega
          _ = factNat (p + 1) := rfl
      · have heq : i = p := by omega
        rw [heq]
        have hdiag : ∀ m, chooseNat m m = 1 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            have h0 : chooseNat m (m + 1) = 0 := by
              have hgt : ∀ a b, a < b → chooseNat a b = 0 := by
                intro a
                induction a with
                | zero => intro b hb; cases b with | zero => omega | succ b => rfl
                | succ a iha =>
                  intro b hb
                  cases b with
                  | zero => omega
                  | succ b =>
                    change chooseNat a b + chooseNat a (b + 1) = 0
                    rw [iha b (by omega), iha (b + 1) (by omega)]
              exact hgt m (m + 1) (Nat.lt_succ_self m)
            change chooseNat m m + chooseNat m (m + 1) = 1
            rw [ihm, h0]
        rw [hdiag (p + 1), Nat.sub_self, factNat, Nat.mul_one, Nat.one_mul]

private lemma chooseNat_gt_zero (a b : Nat) (h : a < b) : chooseNat a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      change chooseNat a b + chooseNat a (b + 1) = 0
      rw [ih b (by omega), ih (b + 1) (by omega)]

private lemma powR_add_binom {R : Type} [CommRing R] (x y : R) (p : Nat) :
    powR (x + y) p = sumNat (p + 1) (fun i =>
      natCastR R (chooseNat p i) * (powR x i * powR y (p - i))) := by
  induction p with
  | zero =>
    change (1 : R) = 0 + (0 + 1) * (1 * 1)
    rw [zero_add, zero_add, mul_one, mul_one]
  | succ p ih =>
    change powR (x + y) p * (x + y) = _
    rw [ih, mul_add, sumNat_mul_right, sumNat_mul_right]
    -- First sum: multiply each term by x (shifts i -> i + 1)
    have hX : sumNat (p + 1) (fun i => natCastR R (chooseNat p i) * (powR x i * powR y (p - i)) * x) =
        sumNat (p + 2) (fun i =>
          if i = 0 then 0 else natCastR R (chooseNat p (i - 1)) * (powR x i * powR y (p + 1 - i))) := by
      rw [sumNat_succ_head (p + 1)]
      simp only [↓reduceIte, zero_add]
      apply sumNat_congr (p + 1)
      intro i _
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ]
      change natCastR R (chooseNat p i) * (powR x i * powR y (p - i)) * x =
        natCastR R (chooseNat p i) * ((powR x i * x) * powR y (p - i))
      rw [mul_assoc (natCastR R (chooseNat p i)), mul_assoc (powR x i), mul_comm (powR y (p - i)) x,
        ← mul_assoc (powR x i)]
    -- Second sum: multiply each term by y (extends to p + 2 with 0 at i = p + 1)
    have hY : sumNat (p + 1) (fun i => natCastR R (chooseNat p i) * (powR x i * powR y (p - i)) * y) =
        sumNat (p + 2) (fun i =>
          natCastR R (chooseNat p i) * (powR x i * powR y (p + 1 - i))) := by
      change _ = sumNat (p + 1) (fun i => natCastR R (chooseNat p i) * (powR x i * powR y (p + 1 - i))) +
        natCastR R (chooseNat p (p + 1)) * (powR x (p + 1) * powR y (p + 1 - (p + 1)))
      rw [chooseNat_gt_zero p (p + 1) (Nat.lt_succ_self p)]
      change _ = _ + (0 : R) * _
      rw [zero_mul_r, add_zero]
      apply sumNat_congr (p + 1)
      intro i hi
      have hsub : p + 1 - i = (p - i) + 1 := by omega
      rw [hsub]
      change natCastR R (chooseNat p i) * (powR x i * powR y (p - i)) * y =
        natCastR R (chooseNat p i) * (powR x i * (powR y (p - i) * y))
      rw [mul_assoc (natCastR R (chooseNat p i)), mul_assoc (powR x i)]
    rw [hX, hY, ← sumNat_add]
    apply sumNat_congr (p + 2)
    intro i _
    cases i with
    | zero =>
      simp only [↓reduceIte, zero_add, chooseNat]
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      change natCastR R (chooseNat p i) * (powR x (i + 1) * powR y (p + 1 - (i + 1))) +
          natCastR R (chooseNat p (i + 1)) * (powR x (i + 1) * powR y (p + 1 - (i + 1))) =
        natCastR R (chooseNat p i + chooseNat p (i + 1)) * (powR x (i + 1) * powR y (p + 1 - (i + 1)))
      rw [← add_mul, natCastR_add]

private lemma chO_mul {R : Type} [CommRing R] {n : Nat} (invFact : Nat → R)
    (hInv : ∀ p, p ≤ n → natCastR R (factNat p) * invFact p = 1) (k ℓ : R) :
    truncMul (chO (n := n) invFact k) (chO (n := n) invFact ℓ) =
      chO (n := n) invFact (k + ℓ) := by
  funext p
  have hp : p.1 ≤ n := Nat.lt_succ_iff.mp p.2
  have hcancel : ∀ x y : R, natCastR R (factNat p.1) * x = natCastR R (factNat p.1) * y → x = y := by
    intro x y hxy
    have h1 := congrArg (fun t => invFact p.1 * t) hxy
    rw [← mul_assoc, ← mul_assoc, mul_comm (invFact p.1), hInv p.1 hp, one_mul, one_mul] at h1
    exact h1
  apply hcancel
  unfold truncMul chO
  rw [sumNat_mul_left]
  have hL : sumNat (p.1 + 1) (fun i =>
      natCastR R (factNat p.1) *
        (if hi : i ≤ p.1 then
          (powR k i * invFact i) * (powR ℓ (p.1 - i) * invFact (p.1 - i))
        else 0)) =
      sumNat (p.1 + 1) (fun i =>
        natCastR R (chooseNat p.1 i) * (powR k i * powR ℓ (p.1 - i))) := by
    apply sumNat_congr (p.1 + 1)
    intro i hi
    have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
    have h1 : i ≤ n := Nat.le_trans hip hp
    have h2 : p.1 - i ≤ n := Nat.le_trans (Nat.sub_le p.1 i) hp
    simp only [hip, ↓reduceDIte]
    have hfact := chooseNat_mul_fact p.1 i hip
    rw [← hfact, natCastR_mul, natCastR_mul]
    calc natCastR R (chooseNat p.1 i) * (natCastR R (factNat i) * natCastR R (factNat (p.1 - i))) *
            (powR k i * invFact i * (powR ℓ (p.1 - i) * invFact (p.1 - i)))
        = natCastR R (chooseNat p.1 i) * (powR k i * powR ℓ (p.1 - i)) *
            ((natCastR R (factNat i) * invFact i) * (natCastR R (factNat (p.1 - i)) * invFact (p.1 - i))) := by
              -- Pure commutative ring rearrangement
              rw [mul_assoc (natCastR R (chooseNat p.1 i)),
                  mul_assoc (natCastR R (chooseNat p.1 i))]
              congr 1
              rw [mul_comm (powR k i) (invFact i), mul_comm (powR ℓ (p.1 - i)) (invFact (p.1 - i))]
              rw [mul_assoc (invFact i), ← mul_assoc (powR k i) (invFact (p.1 - i)),
                  mul_comm (powR k i) (invFact (p.1 - i)), mul_assoc (invFact (p.1 - i)),
                  ← mul_assoc (invFact i)]
              rw [mul_comm (invFact i * invFact (p.1 - i)) (powR k i * powR ℓ (p.1 - i))]
              rw [← mul_assoc (natCastR R (factNat i) * natCastR R (factNat (p.1 - i))),
                  mul_comm (natCastR R (factNat i) * natCastR R (factNat (p.1 - i))) (powR k i * powR ℓ (p.1 - i)),
                  mul_assoc (powR k i * powR ℓ (p.1 - i))]
              congr 1
              rw [mul_assoc (natCastR R (factNat i)), ← mul_assoc (natCastR R (factNat (p.1 - i))),
                  mul_comm (natCastR R (factNat (p.1 - i))) (invFact i),
                  mul_assoc (invFact i), ← mul_assoc (natCastR R (factNat i))]
      _ = natCastR R (chooseNat p.1 i) * (powR k i * powR ℓ (p.1 - i)) * (1 * 1) := by
              rw [hInv i h1, hInv (p.1 - i) h2]
      _ = natCastR R (chooseNat p.1 i) * (powR k i * powR ℓ (p.1 - i)) := by
              rw [one_mul, mul_one]
  rw [hL, ← powR_add_binom k ℓ p.1]
  rw [mul_comm (powR (k + ℓ) p.1) (invFact p.1), ← mul_assoc, hInv p.1 hp, one_mul]

private lemma chO_mukaiDual {R : Type} [CommRing R] {n : Nat} (invFact : Nat → R) (k : R) :
    mukaiDual (chO (n := n) invFact k) = chO (n := n) invFact (-k) := by
  have hpow : ∀ m : Nat, powR (-k) m = if m % 2 = 0 then powR k m else -powR k m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change powR (-k) m * (-k) = if (m + 1) % 2 = 0 then powR k m * k else -(powR k m * k)
      rw [ih]
      by_cases hm : m % 2 = 0
      · have h1 : ¬((m + 1) % 2 = 0) := by omega
        simp only [hm, h1, ↓reduceIte, mul_neg_r]
      · have h1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, h1, ↓reduceIte, neg_mul_r, mul_neg_r, neg_neg_g]
  funext p
  unfold mukaiDual chO
  rw [hpow p.1]
  split
  · rfl
  · exact (neg_mul_r (powR k p.1) (invFact p.1)).symm

private lemma truncMul_sumNat_left {R : Type} [CommRing R] {n : Nat}
    (m : Nat) (f : Nat → TruncPoly R n) (b : TruncPoly R n) :
    truncMul (fun p => sumNat m (fun j => f j p)) b =
      fun p => sumNat m (fun j => truncMul (f j) b p) := by
  induction m with
  | zero =>
    funext p
    unfold truncMul
    exact sumNat_zero (p.1 + 1) _ (fun i hi => by
      have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
      simp only [hip, ↓reduceDIte]
      exact zero_mul_r _)
  | succ m ih =>
    let S : TruncPoly R n := fun p => sumNat m (fun j => f j p)
    change truncMul (truncAdd S (f m)) b =
      fun p => sumNat m (fun j => truncMul (f j) b p) + truncMul (f m) b p
    rw [truncMul_comm, truncMul_add_right b S (f m), truncMul_comm b S, truncMul_comm b (f m), ih]
    rfl

private lemma truncMul_smul_left {R : Type} [CommRing R] {n : Nat}
    (c : R) (a b : TruncPoly R n) :
    truncMul (fun p => c * a p) b = fun p => c * truncMul a b p := by
  funext p
  unfold truncMul
  rw [sumNat_mul_left]
  apply sumNat_congr (p.1 + 1)
  intro i hi
  have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
  simp only [hip, ↓reduceDIte, mul_assoc]

private lemma part3 (R : Type) [CommRing R] (n : Nat) (invFact : Nat → R)
    (hInv : ∀ p, p ≤ n → natCastR R (factNat p) * invFact p = 1) :
    (∀ k ℓ : R, truncMul (chO (n := n) invFact k) (chO (n := n) invFact ℓ) =
      chO (n := n) invFact (k + ℓ)) ∧
    (∀ k : R, mukaiDual (chO (n := n) invFact k) = chO (n := n) invFact (-k)) ∧
    (∀ (k : R) (p : Fin (n + 1)),
      sumNat (n + 2) (fun j =>
        (if j % 2 = 0 then (1 : R) else -1) *
          natCastR R (chooseNat (n + 1) j) *
          chO (n := n) invFact (k - natCastR R j) p) = 0) := by
  refine ⟨chO_mul invFact hInv, chO_mukaiDual invFact, ?_⟩
  -- Koszul-complex relation via (1 - chO(-1))^{n+1} = 0 in R[h]/(h^{n+1})
  let u : TruncPoly R n := truncAdd truncOne (fun p => -chO (n := n) invFact (-1) p)
  have hInv0 : invFact 0 = 1 := by
    have h0 := hInv 0 (Nat.zero_le n)
    change (0 + 1) * invFact 0 = 1 at h0
    rw [zero_add, one_mul] at h0
    exact h0
  have hu0 : u ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
    change (1 : R) + -(1 * invFact 0) = 0
    rw [hInv0, one_mul, add_neg_cancel]
  have hPowExp : ∀ m : Nat, truncPow u m = fun p =>
      sumNat (m + 1) (fun j =>
        (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
          chO (n := n) invFact (-natCastR R j) p) := by
    intro m
    induction m with
    | zero =>
      funext p
      change truncOne p = 0 + 1 * (0 + 1) * chO (n := n) invFact (-0) p
      rw [zero_add, zero_add, one_mul, one_mul, neg_zero_g]
      unfold truncOne chO
      cases h : p.1 with
      | zero =>
        change (1 : R) = 1 * invFact 0
        rw [hInv0, one_mul]
      | succ q =>
        change (0 : R) = powR (0 : R) (q + 1) * invFact (q + 1)
        change (0 : R) = (powR (0 : R) q * 0) * invFact (q + 1)
        rw [mul_zero_r, zero_mul_r]
    | succ m ih =>
      let S : TruncPoly R n := fun p =>
        sumNat (m + 1) (fun j =>
          (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
            chO (n := n) invFact (-natCastR R j) p)
      let v : TruncPoly R n := fun p => -chO (n := n) invFact (-1) p
      change truncMul (truncPow u m) (truncAdd truncOne v) = _
      rw [ih]
      change truncMul S (truncAdd truncOne v) = _
      rw [truncMul_add_right S truncOne v, truncMul_comm S truncOne, truncMul_one_left S]
      have hNegMul : truncMul S v =
          fun p => sumNat (m + 1) (fun j =>
            -((if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j)) *
              chO (n := n) invFact (-natCastR R (j + 1)) p) := by
        have hSsplit := truncMul_sumNat_left (m + 1)
          (fun j q => (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
            chO (n := n) invFact (-natCastR R j) q) v
        change truncMul (fun q => sumNat (m + 1) (fun j =>
          (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
            chO (n := n) invFact (-natCastR R j) q)) v = _
        rw [hSsplit]
        funext p
        apply sumNat_congr (m + 1)
        intro j _
        have h1 : v = (fun q => (-1 : R) * chO (n := n) invFact (-1) q) := by
          funext q; change -chO (n := n) invFact (-1) q = (-1 : R) * chO (n := n) invFact (-1) q
          rw [neg_mul_r, one_mul]
        rw [h1]
        have hs1 := congrFun (truncMul_smul_left
          ((if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j))
          (chO (n := n) invFact (-natCastR R j))
          (fun q => (-1 : R) * chO (n := n) invFact (-1) q)) p
        have hs2 := congrFun (truncMul_smul_left (-1 : R)
          (chO (n := n) invFact (-1))
          (chO (n := n) invFact (-natCastR R j))) p
        have hc1 := congrFun (truncMul_comm (chO (n := n) invFact (-natCastR R j))
          (fun q => (-1 : R) * chO (n := n) invFact (-1) q)) p
        have hc2 := congrFun (truncMul_comm (chO (n := n) invFact (-1))
          (chO (n := n) invFact (-natCastR R j))) p
        rw [hs1, hc1, hs2, hc2, chO_mul invFact hInv (-natCastR R j) (-1)]
        have harg : -natCastR R j + -1 = -natCastR R (j + 1) := by
          change -natCastR R j + -1 = -(natCastR R j + 1)
          exact (neg_add_g (natCastR R j) 1).symm
        rw [harg, neg_mul_r, one_mul, mul_neg_r, ← neg_mul_r]
      rw [hNegMul]
      funext p
      unfold truncAdd
      -- Shift the second sum by 1 and merge via Pascal's recurrence
      have hShift : sumNat (m + 1) (fun j =>
          -((if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j)) *
            chO (n := n) invFact (-natCastR R (j + 1)) p) =
          sumNat (m + 2) (fun j =>
            if j = 0 then 0 else
              (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m (j - 1)) *
                chO (n := n) invFact (-natCastR R j) p) := by
        rw [sumNat_succ_head (m + 1)]
        simp only [↓reduceIte, zero_add]
        apply sumNat_congr (m + 1)
        intro j _
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 1
        rw [← neg_mul_r]
        congr 1
        by_cases hj : j % 2 = 0
        · have h1 : ¬((j + 1) % 2 = 0) := by omega
          simp only [hj, h1, ↓reduceIte]
        · have h1 : (j + 1) % 2 = 0 := by omega
          simp only [hj, h1, ↓reduceIte, neg_neg_g]
      have hExt : sumNat (m + 1) (fun j =>
          (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
            chO (n := n) invFact (-natCastR R j) p) =
          sumNat (m + 2) (fun j =>
            (if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
              chO (n := n) invFact (-natCastR R j) p) := by
        change _ = _ + (if (m + 1) % 2 = 0 then (1 : R) else -1) *
          natCastR R (chooseNat m (m + 1)) * chO (n := n) invFact (-natCastR R (m + 1)) p
        rw [chooseNat_gt_zero m (m + 1) (Nat.lt_succ_self m)]
        change _ = _ + _ * (0 : R) * _
        rw [mul_zero_r, zero_mul_r, add_zero]
      dsimp only [S]
      rw [hShift, hExt, ← sumNat_add]
      apply sumNat_congr (m + 2)
      intro j _
      cases j with
      | zero => simp only [↓reduceIte, add_zero, chooseNat]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change (if (j + 1) % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m (j + 1)) *
            chO (n := n) invFact (-natCastR R (j + 1)) p +
          (if (j + 1) % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j) *
            chO (n := n) invFact (-natCastR R (j + 1)) p =
          (if (j + 1) % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat m j + chooseNat m (j + 1)) *
            chO (n := n) invFact (-natCastR R (j + 1)) p
        rw [← add_mul, ← mul_add, add_comm (natCastR R (chooseNat m (j + 1))), ← natCastR_add R (chooseNat m j) (chooseNat m (j + 1))]
  intro k p
  have hVanish : truncPow u (n + 1) = truncZero := by
    funext q; exact truncPow_vanish u hu0 (n + 1) q q.2
  have hMul0 : truncMul (truncPow u (n + 1)) (chO (n := n) invFact k) p = 0 := by
    rw [hVanish]
    unfold truncMul truncZero
    exact sumNat_zero (p.1 + 1) _ (fun i hi => by
      have hip : i ≤ p.1 := Nat.lt_succ_iff.mp hi
      simp only [hip, ↓reduceDIte, zero_mul_r])
  rw [hPowExp (n + 1)] at hMul0
  have hSplit := congrFun
    (truncMul_sumNat_left (n + 2)
      (fun j q => (if j % 2 = 0 then (1 : R) else -1) *
        natCastR R (chooseNat (n + 1) j) * chO (n := n) invFact (-natCastR R j) q)
      (chO (n := n) invFact k)) p
  rw [hSplit] at hMul0
  rw [← hMul0]
  apply sumNat_congr (n + 2)
  intro j _
  have hSmul := congrFun
    (truncMul_smul_left
      ((if j % 2 = 0 then (1 : R) else -1) * natCastR R (chooseNat (n + 1) j))
      (chO (n := n) invFact (-natCastR R j))
      (chO (n := n) invFact k)) p
  rw [hSmul, chO_mul invFact hInv (-natCastR R j) k,
    add_comm (-natCastR R j) k, ← sub_eq_add_neg]

/-! ### 5. Part (4): Explicit Shklyarov HRR / Mukai pairing on `ℙ^1`, `ℙ^2`, `ℙ^3` -/

private lemma part4 (R : Type) [CommRing R] (invFact : Nat → R)
    (hInv : ∀ p, p ≤ 3 → natCastR R (factNat p) * invFact p = 1) (k ℓ : R) :
    let td1 : TruncPoly R 1 := fun p => if p.1 = 0 then 1 else 1
    let td2 : TruncPoly R 2 := fun p =>
      if p.1 = 0 then 1 else if p.1 = 1 then natCastR R 3 * invFact 2 else 1
    let td3 : TruncPoly R 3 := fun p =>
      if p.1 = 0 then 1
      else if p.1 = 1 then natCastR R 2
      else if p.1 = 2 then natCastR R 11 * invFact 3
      else 1
    mukaiPairing td1 (chO invFact k) (chO invFact ℓ) = (ℓ - k) + 1 ∧
    natCastR R 2 * mukaiPairing td2 (chO invFact k) (chO invFact ℓ) =
      ((ℓ - k) + natCastR R 2) * ((ℓ - k) + 1) ∧
    natCastR R 6 * mukaiPairing td3 (chO invFact k) (chO invFact ℓ) =
      ((ℓ - k) + natCastR R 3) * ((ℓ - k) + natCastR R 2) * ((ℓ - k) + 1) := by
  have hInv0 : invFact 0 = 1 := by
    have h := hInv 0 (by omega)
    change (0 + 1) * invFact 0 = 1 at h
    rw [zero_add, one_mul] at h; exact h
  have hInv1 : invFact 1 = 1 := by
    have h := hInv 1 (by omega)
    change (0 + 1) * invFact 1 = 1 at h
    rw [zero_add, one_mul] at h; exact h
  have hInv2 : natCastR R 2 * invFact 2 = 1 := hInv 2 (by omega)
  have hInv3 : natCastR R 6 * invFact 3 = 1 := hInv 3 (by omega)
  let x : R := ℓ - k
  have hPair : ∀ (n : Nat) (hn : n ≤ 3) (td : TruncPoly R n),
      mukaiPairing td (chO invFact k) (chO invFact ℓ) =
        truncMul (chO (n := n) invFact x) td ⟨n, Nat.lt_succ_self n⟩ := by
    intro n hn td
    unfold mukaiPairing
    rw [chO_mukaiDual invFact k,
      chO_mul invFact (fun p hp => hInv p (Nat.le_trans hp hn)) (-k) ℓ,
      add_comm (-k) ℓ, ← sub_eq_add_neg]
  intro td1 td2 td3
  refine ⟨?_, ?_, ?_⟩
  · -- ℙ^1
    rw [hPair 1 (by omega) td1]
    change (0 + (1 * invFact 0) * 1) + ((1 * x) * invFact 1) * 1 = x + 1
    rw [hInv0, hInv1, zero_add, one_mul, one_mul, one_mul, mul_one, mul_one, add_comm]
  · -- ℙ^2
    rw [hPair 2 (by omega) td2]
    change natCastR R 2 *
      (((0 + (1 * invFact 0) * 1) + ((1 * x) * invFact 1) * (natCastR R 3 * invFact 2)) +
        (((1 * x) * x) * invFact 2) * 1) =
      (x + natCastR R 2) * (x + 1)
    simp only [hInv0, hInv1, zero_add, one_mul, mul_one]
    rw [mul_add, mul_add, mul_one]
    have ht1 : natCastR R 2 * (x * (natCastR R 3 * invFact 2)) = natCastR R 3 * x := by
      rw [mul_comm (natCastR R 3) (invFact 2), ← mul_assoc x,
        mul_comm x (invFact 2), mul_assoc (invFact 2),
        ← mul_assoc (natCastR R 2), hInv2, one_mul, mul_comm x (natCastR R 3)]
    have ht2 : natCastR R 2 * (x * x * invFact 2) = x * x := by
      rw [mul_comm (x * x) (invFact 2), ← mul_assoc, hInv2, one_mul]
    rw [ht1, ht2]
    have h3 : natCastR R 3 = 1 + natCastR R 2 := by
      change ((0 + 1) + 1) + 1 = 1 + ((0 + 1) + 1)
      rw [zero_add, add_comm (1 + 1) 1]
    rw [h3, add_mul, one_mul, mul_add, add_mul, add_mul, mul_one, mul_one]
    rw [add_comm (natCastR R 2) (x + natCastR R 2 * x),
      add_comm (x + natCastR R 2 * x + natCastR R 2) (x * x),
      ← add_assoc (x * x), add_comm x (natCastR R 2 * x),
      ← add_assoc (x * x), add_assoc (x * x + natCastR R 2 * x)]
  · -- ℙ^3
    rw [hPair 3 (by omega) td3]
    change natCastR R 6 *
      ((((0 + (1 * invFact 0) * 1) +
         ((1 * x) * invFact 1) * (natCastR R 11 * invFact 3)) +
        (((1 * x) * x) * invFact 2) * natCastR R 2) +
       ((((1 * x) * x) * x) * invFact 3) * 1) =
      (x + natCastR R 3) * (x + natCastR R 2) * (x + 1)
    simp only [hInv0, hInv1, zero_add, one_mul, mul_one]
    rw [mul_add, mul_add, mul_add, mul_one]
    have ht1 : natCastR R 6 * (x * (natCastR R 11 * invFact 3)) = natCastR R 11 * x := by
      rw [mul_comm (natCastR R 11) (invFact 3), ← mul_assoc x,
        mul_comm x (invFact 3), mul_assoc (invFact 3),
        ← mul_assoc (natCastR R 6), hInv3, one_mul, mul_comm x (natCastR R 11)]
    have ht2 : natCastR R 6 * (x * x * invFact 2 * natCastR R 2) = natCastR R 6 * (x * x) := by
      rw [mul_assoc (x * x) (invFact 2) (natCastR R 2), mul_comm (invFact 2) (natCastR R 2),
        hInv2, mul_one]
    have ht3 : natCastR R 6 * (x * x * x * invFact 3) = x * x * x := by
      rw [mul_comm (x * x * x) (invFact 3), ← mul_assoc, hInv3, one_mul]
    rw [ht1, ht2, ht3]
    -- Expand RHS = x^3 + 6 x^2 + 11 x + 6
    have h6eq : natCastR R 6 = natCastR R 3 * natCastR R 2 := by
      rw [← natCastR_mul]
    have h5eq : natCastR R 3 + natCastR R 2 = natCastR R 5 := by
      rw [← natCastR_add]
    have h6eq2 : natCastR R 5 + 1 = natCastR R 6 := rfl
    have h11eq : natCastR R 5 + natCastR R 6 = natCastR R 11 := by
      rw [← natCastR_add]
    have hRHS1 : (x + natCastR R 3) * (x + natCastR R 2) =
        x * x + natCastR R 5 * x + natCastR R 6 := by
      rw [mul_add, add_mul, add_mul, h6eq, ← h5eq, add_mul, mul_comm x (natCastR R 2)]
      rw [add_assoc (x * x), add_assoc (x * x), ← add_assoc (natCastR R 3 * x)]
    rw [hRHS1, mul_add, mul_one, add_mul, add_mul]
    rw [mul_comm (natCastR R 5 * x) x, ← mul_assoc x (natCastR R 5) x,
      mul_comm x (natCastR R 5), mul_assoc (natCastR R 5)]
    -- Now RHS = (x*x*x + 5*(x*x) + 6*x) + (x*x + 5*x + 6)
    have h51 : natCastR R 5 * (x * x) + x * x = natCastR R 6 * (x * x) := by
      rw [← h6eq2, add_mul, one_mul]
    have h65 : natCastR R 6 * x + natCastR R 5 * x = natCastR R 11 * x := by
      rw [← h11eq, add_mul, add_comm (natCastR R 5 * x)]
    calc natCastR R 6 + natCastR R 11 * x + natCastR R 6 * (x * x) + x * x * x
        = x * x * x + (natCastR R 6 * (x * x) + (natCastR R 11 * x + natCastR R 6)) := by
            rw [add_comm _ (x * x * x),
              add_comm (natCastR R 6 + natCastR R 11 * x) (natCastR R 6 * (x * x)),
              add_comm (natCastR R 6) (natCastR R 11 * x)]
      _ = x * x * x + ((natCastR R 5 * (x * x) + x * x) + ((natCastR R 6 * x + natCastR R 5 * x) + natCastR R 6)) := by
            rw [h51, h65]
      _ = (x * x * x + natCastR R 5 * (x * x) + natCastR R 6 * x) + (x * x + natCastR R 5 * x + natCastR R 6) := by
            simp only [add_assoc]
            rw [← add_assoc (x * x) (natCastR R 6 * x), add_comm (x * x) (natCastR R 6 * x),
              add_assoc (natCastR R 6 * x)]

end OMA.P_mo_358938

theorem OMA.solution : type_of% @OMA.S_mo_358938.main :=
  ⟨OMA.P_mo_358938.part1,
   OMA.P_mo_358938.part2,
   OMA.P_mo_358938.part3,
   OMA.P_mo_358938.part4⟩
